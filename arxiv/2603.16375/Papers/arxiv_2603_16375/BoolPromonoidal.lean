/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Earnshaw, Chad Nester, Mario
   Román, "Monoidal categories graded by partial commutative monoids", arXiv:2603.16375,
   https://arxiv.org/abs/2603.16375, DOI: https://doi.org/10.46298/entics.19580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2603_16375.PartialCommMonoid
public import Mathlib.CategoryTheory.Products.Associator
public import Mathlib.CategoryTheory.Products.Unitor
public import Mathlib.CategoryTheory.Types.Basic

/-!
# `Bool`-Promonoidal Categories over Partial Commutative Monoids

Formalization of Definitions `\label{def:boolprof}` and `\label{def:boolprom}` and Proposition
`\label{pcmprom}` (with Appendix `\label{app:pcmprom}`) of Matthew Earnshaw, Chad Nester, and
Mario Román, *Monoidal categories graded by partial commutative monoids* (`arXiv:2603.16375v1`),
under standard Lean axioms.

## Main declarations

* `BoolProfunctor`, `BoolProfunctor.rel`, `BoolProfunctor.mkOfRel`, `BoolProfunctor.comp`,
  `BoolProfunctor.prod`, `setToBool`, `boolProfId`: `Bool`-enriched profunctors
  `Cᵒᵖ × D ⥤ Bool`, relational composition, products, and change-of-base identity `bid_C`.
* `BoolPromonoidalCat`: `Bool`-promonoidal categories `(C, P, I)` with associativity and
  right/left unitality laws on `Bool`-profunctors.
* `pcmAddExtLE`, `pcmBoolPromonoidal`: the thin `Bool`-promonoidal category `((E, ≤), P, I)`
  associated to a partial commutative monoid `(E, ⊕, 0)`.

## Source correspondence

* `BoolProfunctor`, `BoolProfunctor.comp`: Section 6, Definition `\label{def:boolprof}`
  (`arxivmain.tex` L1504–1509).
* `BoolPromonoidalCat`, `setToBool`, `boolProfId`: Section 6, Definition `\label{def:boolprom}`
  (`arxivmain.tex` L1511–1519).
* `pcmAddExtLE`, `pcmBoolPromonoidal`: Section 6, Proposition `\label{pcmprom}` and Appendix
  `\label{app:pcmprom}` (`arxivmain.tex` L1523–1538, L1960–1976).
-/

@[expose] public section

namespace Papers.arxiv_2603_16375

open CategoryTheory Opposite

universe v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

/-! ### `Bool`-profunctors -/

/-- A `Bool`-profunctor `C ⇸ D` is a functor `Cᵒᵖ × D ⥤ Bool`, where `Bool` carries its
canonical truth-value poset category structure `{false ≤ true}`. -/
abbrev BoolProfunctor (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :=
  Cᵒᵖ × D ⥤ Bool

namespace BoolProfunctor

section Basic

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {B : Type u₃} [Category.{v₃} B] {A : Type u₄} [Category.{v₄} A]

/-- The underlying relation `P(c; d) = true` of a `Bool`-profunctor `P : C ⇸ D`. -/
def rel (P : BoolProfunctor C D) (c : C) (d : D) : Prop :=
  P.obj (op c, d) = true

theorem rel_iff (P : BoolProfunctor C D) (c : C) (d : D) :
    P.rel c d ↔ P.obj (op c, d) = true := Iff.rfl

/-- Functoriality of a `Bool`-profunctor expressed on its underlying relation: contravariant in
the source category and covariant in the target category. -/
theorem rel_mono (P : BoolProfunctor C D) {c c' : C} {d d' : D}
    (f : c' ⟶ c) (g : d ⟶ d') (h : P.rel c d) : P.rel c' d' := by
  have hle : P.obj (op c, d) ≤ P.obj (op c', d') := leOfHom (P.map (Prod.mkHom f.op g))
  rw [rel_iff] at h ⊢
  rw [h] at hle
  cases hval : P.obj (op c', d')
  · rw [hval] at hle
    exact absurd hle (by decide)
  · rfl

/-- Two `Bool`-profunctors are equal iff they induce the same relation on objects. -/
theorem ext {P Q : BoolProfunctor C D} (h : ∀ (c : C) (d : D), P.rel c d ↔ Q.rel c d) :
    P = Q := by
  refine CategoryTheory.Functor.ext (fun ⟨⟨c⟩, d⟩ ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact Bool.eq_iff_iff.mpr (h c d)

/-- Construct a `Bool`-profunctor from a contravariant-covariant monotone relation. -/
noncomputable def mkOfRel (R : C → D → Prop)
    (hmono : ∀ {c c' : C} {d d' : D}, (c' ⟶ c) → (d ⟶ d') → R c d → R c' d') :
    BoolProfunctor C D where
  obj X := @decide (R X.1.unop X.2) (Classical.propDecidable _)
  map {X Y} fg := homOfLE (by
    classical
    change decide (R X.1.unop X.2) ≤ decide (R Y.1.unop Y.2)
    by_cases h : R X.1.unop X.2
    · simp [h, hmono fg.1.unop fg.2 h]
    · simp [h])
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

@[simp]
theorem mkOfRel_rel (R : C → D → Prop)
    (hmono : ∀ {c c' : C} {d d' : D}, (c' ⟶ c) → (d ⟶ d') → R c d → R c' d')
    (c : C) (d : D) :
    (mkOfRel R hmono).rel c d ↔ R c d := by
  classical
  exact decide_eq_true_iff

/-- Relational composition `Q ∘ P : C ⇸ B` of `Bool`-profunctors `P : C ⇸ D` and `Q : D ⇸ B`,
given by `(Q ∘ P)(c; b) := ∃ e : D, P(c; e) ∧ Q(e; b)`. -/
noncomputable def comp (Q : BoolProfunctor D B) (P : BoolProfunctor C D) :
    BoolProfunctor C B :=
  mkOfRel (fun c b ↦ ∃ e : D, P.rel c e ∧ Q.rel e b)
    (fun f g ⟨e, hP, hQ⟩ ↦ ⟨e, P.rel_mono f (𝟙 e) hP, Q.rel_mono (𝟙 e) g hQ⟩)

@[simp]
theorem comp_rel (Q : BoolProfunctor D B) (P : BoolProfunctor C D) (c : C) (b : B) :
    (comp Q P).rel c b ↔ ∃ e : D, P.rel c e ∧ Q.rel e b := by
  classical exact decide_eq_true_iff

/-- Associativity of relational composition of `Bool`-profunctors. -/
theorem comp_assoc (R : BoolProfunctor B A) (Q : BoolProfunctor D B) (P : BoolProfunctor C D) :
    comp R (comp Q P) = comp (comp R Q) P := by
  apply ext; intro c a; simp only [comp_rel]
  exact ⟨fun ⟨b, ⟨d, hP, hQ⟩, hR⟩ ↦ ⟨d, hP, b, hQ, hR⟩,
    fun ⟨d, hP, b, hQ, hR⟩ ↦ ⟨b, ⟨d, hP, hQ⟩, hR⟩⟩

/-- Cartesian product `P₁ × P₂ : C₁ × C₂ ⇸ D₁ × D₂` of two `Bool`-profunctors. -/
noncomputable def prod {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
    {D₁ : Type u₃} [Category.{v₃} D₁] {D₂ : Type u₄} [Category.{v₄} D₂]
    (P₁ : BoolProfunctor C₁ D₁) (P₂ : BoolProfunctor C₂ D₂) :
    BoolProfunctor (C₁ × C₂) (D₁ × D₂) :=
  mkOfRel (fun c d ↦ P₁.rel c.1 d.1 ∧ P₂.rel c.2 d.2)
    (fun f g ⟨h₁, h₂⟩ ↦ ⟨P₁.rel_mono f.1 g.1 h₁, P₂.rel_mono f.2 g.2 h₂⟩)

@[simp]
theorem prod_rel {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
    {D₁ : Type u₃} [Category.{v₃} D₁] {D₂ : Type u₄} [Category.{v₄} D₂]
    (P₁ : BoolProfunctor C₁ D₁) (P₂ : BoolProfunctor C₂ D₂)
    (c : C₁ × C₂) (d : D₁ × D₂) :
    (prod P₁ P₂).rel c d ↔ P₁.rel c.1 d.1 ∧ P₂.rel c.2 d.2 :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Precomposition of a `Bool`-profunctor `P : C ⇸ D` along a functor `F : B ⥤ C`. -/
def precomp (F : B ⥤ C) (P : BoolProfunctor C D) : BoolProfunctor B D :=
  (F.op.prod (𝟭 D)) ⋙ P

@[simp]
theorem precomp_rel (F : B ⥤ C) (P : BoolProfunctor C D) (b : B) (d : D) :
    (precomp F P).rel b d ↔ P.rel (F.obj b) d := Iff.rfl

end Basic

end BoolProfunctor

/-- The change-of-base functor `Set → Bool` sending `∅` to `false` and nonempty types to `true`. -/
noncomputable def setToBool : Type v ⥤ Bool where
  obj X := @decide (Nonempty X) (Classical.propDecidable _)
  map {X Y} f := homOfLE (by
    classical
    change decide (Nonempty X) ≤ decide (Nonempty Y)
    by_cases h : Nonempty X
    · rcases h with ⟨x⟩
      simp [Nonempty.intro x, Nonempty.intro (f x)]
    · simp [h])
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

@[simp]
theorem setToBool_obj_eq_true_iff (X : Type v) :
    setToBool.obj X = true ↔ Nonempty X := by
  classical
  exact decide_eq_true_iff

/-- The Hom functor `Cᵒᵖ × C ⥤ Type v` of a category `C`. -/
def homFunctor (C : Type u) [Category.{v} C] : Cᵒᵖ × C ⥤ Type v where
  obj X := X.1.unop ⟶ X.2
  map fg := TypeCat.ofHom fun h ↦ fg.1.unop ≫ h ≫ fg.2
  map_id _ := by ext h; simp
  map_comp _ _ := by ext h; simp [Category.assoc]

/-- The identity `Bool`-profunctor `bid_C : C ⇸ C`, obtained by change of base of `Hom_C`
along `setToBool : Type v ⥤ Bool`. -/
noncomputable def boolProfId (C : Type u) [Category.{v} C] : BoolProfunctor C C :=
  homFunctor C ⋙ setToBool.{v}

@[simp]
theorem boolProfId_rel (C : Type u) [Category.{v} C] (x y : C) :
    (boolProfId C).rel x y ↔ Nonempty (x ⟶ y) :=
  setToBool_obj_eq_true_iff (x ⟶ y)

theorem BoolProfunctor.id_comp {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (P : BoolProfunctor C D) :
    BoolProfunctor.comp (boolProfId D) P = P := by
  apply BoolProfunctor.ext
  intro c d
  simp only [BoolProfunctor.comp_rel, boolProfId_rel]
  exact ⟨fun ⟨e, hP, ⟨g⟩⟩ ↦ P.rel_mono (𝟙 c) g hP, fun hP ↦ ⟨d, hP, ⟨𝟙 d⟩⟩⟩

theorem BoolProfunctor.comp_id {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (P : BoolProfunctor C D) :
    BoolProfunctor.comp P (boolProfId C) = P := by
  apply BoolProfunctor.ext
  intro c d
  simp only [BoolProfunctor.comp_rel, boolProfId_rel]
  exact ⟨fun ⟨e, ⟨f⟩, hP⟩ ↦ P.rel_mono f (𝟙 d) hP, fun hP ↦ ⟨c, ⟨𝟙 c⟩, hP⟩⟩

/-! ### `Bool`-promonoidal categories -/

/-- A `Bool`-promonoidal category `(C, P, I)` consists of a category `C` equipped with
`Bool`-profunctors `P : C × C ⇸ C` and `I : 1 ⇸ C` satisfying associativity and right/left
unitality up to the canonical product associator and unitors. -/
@[ext]
structure BoolPromonoidalCat (C : Type u) [Category.{v} C] : Type (max u v) where
  /-- The promonoidal tensor `Bool`-profunctor `P : C × C ⇸ C`. -/
  P : BoolProfunctor (C × C) C
  /-- The promonoidal unit `Bool`-profunctor `I : 1 ⇸ C`. -/
  I : BoolProfunctor (Discrete PUnit.{1}) C
  /-- Associativity `P ∘ (P × bid_C) = P ∘ (bid_C × P)` along `prod.associator`. -/
  assoc :
    BoolProfunctor.comp P (BoolProfunctor.prod P (boolProfId C)) =
      BoolProfunctor.precomp (CategoryTheory.prod.associator C C C)
        (BoolProfunctor.comp P (BoolProfunctor.prod (boolProfId C) P))
  /-- Right unitality `P ∘ (bid_C × I) = bid_C` along `prod.rightUnitor`. -/
  right_unital :
    BoolProfunctor.comp P (BoolProfunctor.prod (boolProfId C) I) =
      BoolProfunctor.precomp (CategoryTheory.prod.rightUnitor C) (boolProfId C)
  /-- Left unitality `P ∘ (I × bid_C) = bid_C` along `prod.leftUnitor`. -/
  left_unital :
    BoolProfunctor.comp P (BoolProfunctor.prod I (boolProfId C)) =
      BoolProfunctor.precomp (CategoryTheory.prod.leftUnitor C) (boolProfId C)

namespace BoolPromonoidalCat

variable {C : Type u} [Category.{v} C]

/-- Construct a `BoolPromonoidalCat` from relational associativity and unitality equivalences. -/
def mkOfRelLaws (P : BoolProfunctor (C × C) C) (I : BoolProfunctor (Discrete PUnit.{1}) C)
    (hassoc : ∀ a b c d : C,
      (∃ x : C, P.rel (a, b) x ∧ P.rel (x, c) d) ↔
        (∃ y : C, P.rel (b, c) y ∧ P.rel (a, y) d))
    (hright : ∀ a b : C,
      (∃ u : C, I.rel ⟨PUnit.unit⟩ u ∧ P.rel (a, u) b) ↔ Nonempty (a ⟶ b))
    (hleft : ∀ a b : C,
      (∃ u : C, I.rel ⟨PUnit.unit⟩ u ∧ P.rel (u, a) b) ↔ Nonempty (a ⟶ b)) :
    BoolPromonoidalCat C where
  P := P
  I := I
  assoc := by
    apply BoolProfunctor.ext
    rintro ⟨⟨a, b⟩, c⟩ d
    simp only [BoolProfunctor.comp_rel, BoolProfunctor.prod_rel, boolProfId_rel,
      BoolProfunctor.precomp_rel, CategoryTheory.prod.associator_obj]
    have hL : (∃ e : C × C, (P.rel (a, b) e.1 ∧ Nonempty (c ⟶ e.2)) ∧ P.rel e d) ↔
        ∃ x : C, P.rel (a, b) x ∧ P.rel (x, c) d :=
      ⟨fun ⟨⟨x, _⟩, ⟨h₁, ⟨g⟩⟩, h₂⟩ ↦ ⟨x, h₁, P.rel_mono (Prod.mkHom (𝟙 x) g) (𝟙 d) h₂⟩,
       fun ⟨x, h₁, h₂⟩ ↦ ⟨(x, c), ⟨h₁, ⟨𝟙 c⟩⟩, h₂⟩⟩
    have hR : (∃ e : C × C, (Nonempty (a ⟶ e.1) ∧ P.rel (b, c) e.2) ∧ P.rel e d) ↔
        ∃ y : C, P.rel (b, c) y ∧ P.rel (a, y) d :=
      ⟨fun ⟨⟨_, y⟩, ⟨⟨f⟩, h₁⟩, h₂⟩ ↦ ⟨y, h₁, P.rel_mono (Prod.mkHom f (𝟙 y)) (𝟙 d) h₂⟩,
       fun ⟨y, h₁, h₂⟩ ↦ ⟨(a, y), ⟨⟨𝟙 a⟩, h₁⟩, h₂⟩⟩
    exact hL.trans ((hassoc a b c d).trans hR.symm)
  right_unital := by
    apply BoolProfunctor.ext
    rintro ⟨a, ⟨⟨⟩⟩⟩ b
    simp only [BoolProfunctor.comp_rel, BoolProfunctor.prod_rel, boolProfId_rel,
      BoolProfunctor.precomp_rel, CategoryTheory.prod.rightUnitor_obj]
    exact Iff.trans
      ⟨fun ⟨⟨_, u⟩, ⟨⟨f⟩, hI⟩, hP⟩ ↦ ⟨u, hI, P.rel_mono (Prod.mkHom f (𝟙 u)) (𝟙 b) hP⟩,
       fun ⟨u, hI, hP⟩ ↦ ⟨(a, u), ⟨⟨𝟙 a⟩, hI⟩, hP⟩⟩ (hright a b)
  left_unital := by
    apply BoolProfunctor.ext
    rintro ⟨⟨⟨⟩⟩, a⟩ b
    simp only [BoolProfunctor.comp_rel, BoolProfunctor.prod_rel, boolProfId_rel,
      BoolProfunctor.precomp_rel, CategoryTheory.prod.leftUnitor_obj]
    exact Iff.trans
      ⟨fun ⟨⟨u, _⟩, ⟨hI, ⟨f⟩⟩, hP⟩ ↦ ⟨u, hI, P.rel_mono (Prod.mkHom (𝟙 u) f) (𝟙 b) hP⟩,
       fun ⟨u, hI, hP⟩ ↦ ⟨(u, a), ⟨hI, ⟨𝟙 a⟩⟩, hP⟩⟩ (hleft a b)

/-- Relational associativity law extracted from a `BoolPromonoidalCat`. -/
theorem assoc_rel_iff (M : BoolPromonoidalCat C) (a b c d : C) :
    (∃ x : C, M.P.rel (a, b) x ∧ M.P.rel (x, c) d) ↔
      (∃ y : C, M.P.rel (b, c) y ∧ M.P.rel (a, y) d) := by
  have h := congrArg (fun Q ↦ Q.rel ((a, b), c) d) M.assoc
  simp only [BoolProfunctor.comp_rel, BoolProfunctor.prod_rel, boolProfId_rel,
    BoolProfunctor.precomp_rel, CategoryTheory.prod.associator_obj] at h
  exact ⟨fun ⟨x, h₁, h₂⟩ ↦
      let ⟨⟨_, y⟩, ⟨⟨f⟩, h₁'⟩, h₂'⟩ := Eq.mp h ⟨(x, c), ⟨h₁, ⟨𝟙 c⟩⟩, h₂⟩
      ⟨y, h₁', M.P.rel_mono (Prod.mkHom f (𝟙 y)) (𝟙 d) h₂'⟩,
    fun ⟨y, h₁, h₂⟩ ↦
      let ⟨⟨x, _⟩, ⟨h₁', ⟨g⟩⟩, h₂'⟩ := Eq.mpr h ⟨(a, y), ⟨⟨𝟙 a⟩, h₁⟩, h₂⟩
      ⟨x, h₁', M.P.rel_mono (Prod.mkHom (𝟙 x) g) (𝟙 d) h₂'⟩⟩

/-- Relational right unitality law extracted from a `BoolPromonoidalCat`. -/
theorem right_unital_rel_iff (M : BoolPromonoidalCat C) (a b : C) :
    (∃ u : C, M.I.rel ⟨PUnit.unit⟩ u ∧ M.P.rel (a, u) b) ↔ Nonempty (a ⟶ b) := by
  have h := congrArg (fun Q ↦ Q.rel (a, ⟨PUnit.unit⟩) b) M.right_unital
  simp only [BoolProfunctor.comp_rel, BoolProfunctor.prod_rel, boolProfId_rel,
    BoolProfunctor.precomp_rel, CategoryTheory.prod.rightUnitor_obj] at h
  exact ⟨fun ⟨u, hI, hP⟩ ↦ Eq.mp h ⟨(a, u), ⟨⟨𝟙 a⟩, hI⟩, hP⟩,
    fun hab ↦ let ⟨⟨_, u⟩, ⟨⟨f⟩, hI⟩, hP⟩ := Eq.mpr h hab
      ⟨u, hI, M.P.rel_mono (Prod.mkHom f (𝟙 u)) (𝟙 b) hP⟩⟩

/-- Relational left unitality law extracted from a `BoolPromonoidalCat`. -/
theorem left_unital_rel_iff (M : BoolPromonoidalCat C) (a b : C) :
    (∃ u : C, M.I.rel ⟨PUnit.unit⟩ u ∧ M.P.rel (u, a) b) ↔ Nonempty (a ⟶ b) := by
  have h := congrArg (fun Q ↦ Q.rel (⟨PUnit.unit⟩, a) b) M.left_unital
  simp only [BoolProfunctor.comp_rel, BoolProfunctor.prod_rel, boolProfId_rel,
    BoolProfunctor.precomp_rel, CategoryTheory.prod.leftUnitor_obj] at h
  exact ⟨fun ⟨u, hI, hP⟩ ↦ Eq.mp h ⟨(u, a), ⟨hI, ⟨𝟙 a⟩⟩, hP⟩,
    fun hab ↦ let ⟨⟨u, _⟩, ⟨hI, ⟨f⟩⟩, hP⟩ := Eq.mpr h hab
      ⟨u, hI, M.P.rel_mono (Prod.mkHom (𝟙 u) f) (𝟙 b) hP⟩⟩

end BoolPromonoidalCat

/-! ### Partial commutative monoids as thin `Bool`-promonoidal categories -/

/-- The ternary relation `a ⊕ b ≤ c` on a partial commutative monoid `E`: `a ⊕ b` is defined
and extends to `c` in the extension preorder. -/
def pcmAddExtLE (E : PartialCommMonoid.{u}) (a b c : E) : Prop :=
  ∃ h : E.Orth a b, E.extLE (E.add h) c

theorem pcmAddExtLE_iff (E : PartialCommMonoid.{u}) (a b c : E) :
    pcmAddExtLE E a b c ↔ ∃ h : E.Orth a b, E.extLE (E.add h) c := Iff.rfl

/-- Equivalent `Option`-level characterization of `a ⊕ b ≤ c`. -/
theorem pcmAddExtLE_iff_add? (E : PartialCommMonoid.{u}) (a b c : E) :
    pcmAddExtLE E a b c ↔ ∃ ab : E, E.add? a b = some ab ∧ E.extLE ab c :=
  ⟨fun ⟨h, hle⟩ ↦ ⟨E.add h, E.add?_eq_some_add h, hle⟩,
   fun ⟨ab, hab, hle⟩ ↦ ⟨(E.orth_iff a b).mpr ⟨ab, hab⟩,
     (E.add_eq_of_add?_eq_some hab).symm ▸ hle⟩⟩

namespace pcmAddExtLE

variable {E : PartialCommMonoid.{u}}

/-- Reflexive witness `a ⊕ b ≤ a ⊕ b` whenever `a ⊥ b`. -/
theorem self {a b : E} (h : E.Orth a b) : pcmAddExtLE E a b (E.add h) :=
  ⟨h, E.extLE_refl _⟩

/-- Symmetry `a ⊕ b ≤ c → b ⊕ a ≤ c`. -/
theorem comm {a b c : E} (h : pcmAddExtLE E a b c) : pcmAddExtLE E b a c :=
  ⟨E.orth_comm h.1, E.add_comm_eq h.1 ▸ h.2⟩

theorem comm_iff (a b c : E) : pcmAddExtLE E a b c ↔ pcmAddExtLE E b a c :=
  ⟨comm, comm⟩

/-- Right transitivity `a ⊕ b ≤ c → c ≤ d → a ⊕ b ≤ d`. -/
theorem trans_extLE {a b c d : E} (h : pcmAddExtLE E a b c) (hcd : E.extLE c d) :
    pcmAddExtLE E a b d :=
  ⟨h.1, E.extLE_trans h.2 hcd⟩

/-- Contravariant monotonicity in the first summand via `PartialCommMonoid.le_cong`. -/
theorem mono_left {a a' b c : E} (ha : E.extLE a' a) (h : pcmAddExtLE E a b c) :
    pcmAddExtLE E a' b c :=
  let ⟨ha'b, hle⟩ := E.le_cong ha h.1
  ⟨ha'b, E.extLE_trans hle h.2⟩

/-- Contravariant monotonicity in the second summand. -/
theorem mono_right {a b b' c : E} (hb : E.extLE b' b) (h : pcmAddExtLE E a b c) :
    pcmAddExtLE E a b' c :=
  (h.comm.mono_left hb).comm

/-- Joint monotonicity of `a ⊕ b ≤ c` (contravariant in `a, b`, covariant in `c`). -/
theorem mono {a a' b b' c c' : E}
    (ha : E.extLE a' a) (hb : E.extLE b' b) (hc : E.extLE c c')
    (h : pcmAddExtLE E a b c) : pcmAddExtLE E a' b' c' :=
  ((h.mono_left ha).mono_right hb).trans_extLE hc

/-- If `a ⊕ b ≤ c`, then `a ≤ c`. -/
theorem extLE_left {a b c : E} (h : pcmAddExtLE E a b c) : E.extLE a c :=
  E.extLE_trans (E.extLE_add_left h.1) h.2

/-- If `a ⊕ b ≤ c`, then `b ≤ c`. -/
theorem extLE_right {a b c : E} (h : pcmAddExtLE E a b c) : E.extLE b c :=
  E.extLE_trans (E.extLE_add_right h.1) h.2

/-- Explicit reassociation to the right: from `a ⊕ b ≤ x` and `x ⊕ c ≤ d`, `b ⊥ c` holds and
`a ⊕ (b ⊕ c) ≤ d`. -/
theorem assoc_right {a b x c d : E}
    (habx : pcmAddExtLE E a b x) (hxcd : pcmAddExtLE E x c d) :
    ∃ hbc : E.Orth b c, pcmAddExtLE E a (E.add hbc) d := by
  rcases habx with ⟨hab, hab_x⟩
  rcases hxcd.mono_left hab_x with ⟨hab_c, habc_d⟩
  let hbc : E.Orth b c := E.orth_assoc_right hab hab_c
  have hbind : (E.add? a b).bind (fun z ↦ E.add? z c) = some (E.add hab_c) := by
    rw [E.add?_eq_some_add hab]
    exact E.add?_eq_some_add hab_c
  rw [E.add?_assoc, E.add?_eq_some_add hbc] at hbind
  have ha_bc : E.Orth a (E.add hbc) := (E.orth_iff a (E.add hbc)).mpr ⟨E.add hab_c, hbind⟩
  exact ⟨hbc, ha_bc, E.add_assoc_eq hab hab_c hbc ha_bc ▸ habc_d⟩

/-- Explicit reassociation to the left: from `b ⊕ c ≤ y` and `a ⊕ y ≤ d`, `a ⊥ b` holds and
`(a ⊕ b) ⊕ c ≤ d`. -/
theorem assoc_left {a b c y d : E}
    (hbcy : pcmAddExtLE E b c y) (hayd : pcmAddExtLE E a y d) :
    ∃ hab : E.Orth a b, pcmAddExtLE E (E.add hab) c d := by
  rcases hbcy with ⟨hbc, hbc_y⟩
  rcases hayd.mono_right hbc_y with ⟨ha_bc, habc_d⟩
  let hab : E.Orth a b := E.orth_assoc_left hbc ha_bc
  have hbind : (E.add? b c).bind (fun z ↦ E.add? a z) = some (E.add ha_bc) := by
    rw [E.add?_eq_some_add hbc]
    exact E.add?_eq_some_add ha_bc
  rw [← E.add?_assoc, E.add?_eq_some_add hab] at hbind
  have hab_c : E.Orth (E.add hab) c := (E.orth_iff (E.add hab) c).mpr ⟨E.add ha_bc, hbind⟩
  exact ⟨hab, hab_c, (E.add_assoc_eq hab hab_c hbc ha_bc).symm ▸ habc_d⟩

end pcmAddExtLE

@[simp]
theorem pcmAddExtLE_zero_left (E : PartialCommMonoid.{u}) (a c : E) :
    pcmAddExtLE E E.zero a c ↔ E.extLE a c :=
  ⟨fun h ↦ h.extLE_right, fun h ↦ ⟨E.zero_orth a, by simpa using h⟩⟩

@[simp]
theorem pcmAddExtLE_zero_right (E : PartialCommMonoid.{u}) (a c : E) :
    pcmAddExtLE E a E.zero c ↔ E.extLE a c := by
  rw [pcmAddExtLE.comm_iff, pcmAddExtLE_zero_left]

/-- Relational associativity equivalence for `pcmAddExtLE`. -/
theorem pcmAddExtLE_assoc_iff (E : PartialCommMonoid.{u}) (a b c d : E) :
    (∃ x : E, pcmAddExtLE E a b x ∧ pcmAddExtLE E x c d) ↔
      (∃ y : E, pcmAddExtLE E b c y ∧ pcmAddExtLE E a y d) :=
  ⟨fun ⟨_, habx, hxcd⟩ ↦
    let ⟨hbc, ha_bcd⟩ := habx.assoc_right hxcd
    ⟨E.add hbc, pcmAddExtLE.self hbc, ha_bcd⟩,
   fun ⟨_, hbcy, hayd⟩ ↦
    let ⟨hab, hab_cd⟩ := hbcy.assoc_left hayd
    ⟨E.add hab, pcmAddExtLE.self hab, hab_cd⟩⟩

/-- Relational right unitality equivalence `(∃ x, a ⊕ x ≤ b) ↔ a ≤ b`. -/
theorem pcmAddExtLE_exists_right_iff (E : PartialCommMonoid.{u}) (a b : E) :
    (∃ x : E, pcmAddExtLE E a x b) ↔ E.extLE a b :=
  ⟨fun ⟨_, h⟩ ↦ h.extLE_left, fun h ↦ ⟨E.zero, (pcmAddExtLE_zero_right E a b).mpr h⟩⟩

/-- Relational left unitality equivalence `(∃ x, x ⊕ a ≤ b) ↔ a ≤ b`. -/
theorem pcmAddExtLE_exists_left_iff (E : PartialCommMonoid.{u}) (a b : E) :
    (∃ x : E, pcmAddExtLE E x a b) ↔ E.extLE a b :=
  ⟨fun ⟨_, h⟩ ↦ h.extLE_right, fun h ↦ ⟨E.zero, (pcmAddExtLE_zero_left E a b).mpr h⟩⟩

/-- The promonoidal multiplication `Bool`-profunctor `P` on `ExtensionOrder E` sending
`((a, b), c)` to `true` iff `a ⊕ b ≤ c`. -/
noncomputable def pcmBoolP (E : PartialCommMonoid.{u}) :
    BoolProfunctor (ExtensionOrder E × ExtensionOrder E) (ExtensionOrder E) :=
  BoolProfunctor.mkOfRel (fun ab c ↦ pcmAddExtLE E ab.1.val ab.2.val c.val)
    (fun f g h ↦ h.mono (leOfHom f.1) (leOfHom f.2) (leOfHom g))

@[simp]
theorem pcmBoolP_rel (E : PartialCommMonoid.{u})
    (ab : ExtensionOrder E × ExtensionOrder E) (c : ExtensionOrder E) :
    (pcmBoolP E).rel ab c ↔ pcmAddExtLE E ab.1.val ab.2.val c.val := by
  classical exact decide_eq_true_iff

/-- The promonoidal unit `Bool`-profunctor `I` on `ExtensionOrder E`, constantly `true`
(reflecting `0 ≤ c` for all `c ∈ E`). -/
def pcmBoolI (E : PartialCommMonoid.{u}) :
    BoolProfunctor (Discrete PUnit.{1}) (ExtensionOrder E) :=
  (CategoryTheory.Functor.const _).obj true

theorem pcmBoolI_rel (E : PartialCommMonoid.{u})
    (u : Discrete PUnit.{1}) (c : ExtensionOrder E) :
    (pcmBoolI E).rel u c := rfl

/-- Every partial commutative monoid `E` induces a thin `Bool`-promonoidal category structure
on its extension preorder `ExtensionOrder E`. -/
noncomputable def pcmBoolPromonoidal (E : PartialCommMonoid.{u}) :
    BoolPromonoidalCat (ExtensionOrder E) :=
  BoolPromonoidalCat.mkOfRelLaws (pcmBoolP E) (pcmBoolI E)
    (fun a b c d ↦ by
      simp only [pcmBoolP_rel]
      exact ⟨fun ⟨x, h₁, h₂⟩ ↦
        let ⟨y, hy₁, hy₂⟩ := (pcmAddExtLE_assoc_iff E a.val b.val c.val d.val).mp ⟨x.val, h₁, h₂⟩
        ⟨⟨y⟩, hy₁, hy₂⟩,
        fun ⟨y, h₁, h₂⟩ ↦
        let ⟨x, hx₁, hx₂⟩ := (pcmAddExtLE_assoc_iff E a.val b.val c.val d.val).mpr ⟨y.val, h₁, h₂⟩
        ⟨⟨x⟩, hx₁, hx₂⟩⟩)
    (fun a b ↦ by
      simp only [pcmBoolI_rel, true_and, pcmBoolP_rel]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨homOfLE h.extLE_left⟩,
        fun ⟨f⟩ ↦ ⟨⊥, (pcmAddExtLE_zero_right E a.val b.val).mpr (leOfHom f)⟩⟩)
    (fun a b ↦ by
      simp only [pcmBoolI_rel, true_and, pcmBoolP_rel]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨homOfLE h.extLE_right⟩,
        fun ⟨f⟩ ↦ ⟨⊥, (pcmAddExtLE_zero_left E a.val b.val).mpr (leOfHom f)⟩⟩)

@[simp]
theorem pcmBoolPromonoidal_P_rel (E : PartialCommMonoid.{u})
    (a b c : ExtensionOrder E) :
    (pcmBoolPromonoidal E).P.rel (a, b) c ↔ pcmAddExtLE E a.val b.val c.val :=
  pcmBoolP_rel E (a, b) c

theorem pcmBoolPromonoidal_I_rel (E : PartialCommMonoid.{u})
    (u : Discrete PUnit.{1}) (c : ExtensionOrder E) :
    (pcmBoolPromonoidal E).I.rel u c := rfl

/-! ### Non-trivial concrete verification on the two-element PCM `pcmTwo` -/

section ConcreteVerification

/-- On the two-element partial commutative monoid `pcmTwo`, `1 ⊕ 1 ≤ c` is false for every
grade `c`, confirming genuine partiality of `pcmBoolPromonoidal pcmTwo`. -/
@[simp]
theorem pcmTwo_not_pcmAddExtLE_one_one (c : pcmTwo.{u}) :
    ¬ pcmAddExtLE pcmTwo.{u} pcmTwoOne pcmTwoOne c := by
  rintro ⟨h, _⟩
  exact (pcmTwo_orth_iff pcmTwoOne pcmTwoOne).mp h ⟨rfl, rfl⟩

/-- On `pcmTwo`, `0 ⊕ 1 ≤ 1` holds in `pcmBoolPromonoidal pcmTwo`. -/
theorem pcmTwo_pcmAddExtLE_zero_one :
    (pcmBoolPromonoidal pcmTwo.{u}).P.rel (⟨pcmTwoZero⟩, ⟨pcmTwoOne⟩) ⟨pcmTwoOne⟩ := by
  rw [pcmBoolPromonoidal_P_rel]
  exact (pcmAddExtLE_zero_left pcmTwo.{u} pcmTwoOne pcmTwoOne).mpr (pcmTwo.extLE_refl _)

end ConcreteVerification

end Papers.arxiv_2603_16375

end
