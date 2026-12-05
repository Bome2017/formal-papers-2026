module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark V. Lawson, "Some étale groupoids as
   groupoids of fractions", arXiv:2609.34813, https://arxiv.org/abs/2609.34813. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.IsoCat
public import Papers.arxiv_2609_34813.PartialAction

/-!
# Groupoids of Fractions and Partial Monoid Groupoids

This module formalizes the groupoid-of-fractions constructions from Section 1 and Section 2 of
Mark V. Lawson's *"Some étale groupoids as groupoids of fractions"* (`arXiv:2609.34813`) under
standard Lean axioms:

1. **Groupoid of fractions of a left reversible cancellative category**: Given a left reversible
   cancellative category `C`, we form `LeftFracPair X Y` (pairs `(x, y)` with common codomain
   `mid` representing `x ≫ y⁻¹`), prove that `LeftFracRel` is an equivalence relation
   (`leftFracSetoid`), construct the groupoid `LeftFracGroupoid C` (`instGroupoid`), and build the
   canonical embedding functor `leftFracInclusion C : C ⥤ LeftFracGroupoid C`. We show that
   `leftFracInclusion C` is faithful (`leftFracInclusion_faithful`), bijective on objects
   (`leftFracInclusion_obj_bijective`), and satisfies $\iota(C)\iota(C)^{-1} = G$ both pointwise
   (`exists_leftFracInclusion_comp_inv`) and on total arrows
   (`total_univ_eq_leftFracInclusion_mul_inv`).
2. **Uniqueness of the groupoid of fractions**: Any groupoid `H` equipped with a faithful functor
   `θ : C ⥤ H` that is bijective on objects and satisfies `θ(C)θ(C)⁻¹ = H`
   (`IsGroupoidOfFractions θ`) is strictly isomorphic as a category to `LeftFracGroupoid C` via
   `isoCatOfGroupoidOfFractions`, compatibly with `leftFracInclusion C`
   (`leftFracInclusion_comp_isoCatOfGroupoidOfFractions_functor`), and `fracFunctor θ` is the
   unique functor `LeftFracGroupoid C ⥤ H` extending `θ`
   (`existsUnique_functor_of_comp_eq`).
3. **The Renault–Williams groupoid `X × N × X` and isomorphism theorem**: We formalize the pair
   groupoid `TripleGroupoid X G` on `X × G × X` and the subgroupoid `RWGroupoid P φ` for a
   directed strongly partial action `P : PartialOp X M` and group homomorphism `φ : M →* N`.
   Using `isCancelMul_of_injective_monoidHom` when `φ` is injective, `partialActionToRWGroupoid`
   exhibits `RWGroupoid P φ` as a groupoid of fractions of `PartialActionCat P`, yielding the
   strict category isomorphism `rwGroupoidIsoCat : IsoCat (LeftFracGroupoid (PartialActionCat P))
   (RWGroupoid P φ)`.
4. **Non-degenerate instantiations**: Explicit realizations via `natToIntMultHom` into
   `Multiplicative ℤ` for both the global shift action `shiftPartialOp` on `ℕ → Bool` and the
   non-global directed strongly partial subtraction action `subPartialOp` on `ℕ`.

## Main declarations

- `LeftFracPair`, `LeftFracRel`, `leftFracSetoid`, `LeftFracGroupoid`,
  `LeftFracGroupoid.instGroupoid`: the groupoid of left fractions of a left reversible cancellative
  category `C`.
- `LeftFracGroupoid.frac`, `LeftFracGroupoid.frac_eq_iff`, `LeftFracGroupoid.frac_comp_eq`,
  `LeftFracGroupoid.inv_frac`, `LeftFracGroupoid.id_eq_frac`, `LeftFracGroupoid.fracTotal`:
  ergonomic fraction and total-arrow API.
- `leftFracInclusion`, `leftFracInclusion_faithful`, `leftFracInclusion_obj_bijective`,
  `exists_leftFracInclusion_comp_inv`, `total_univ_eq_leftFracInclusion_mul_inv`: embedding of `C`
  as a wide subcategory generating `LeftFracGroupoid C`.
- `IsGroupoidOfFractions`, `fracFunctor`, `functor_eq_fracFunctor_of_comp_eq`,
  `existsUnique_functor_of_comp_eq`, `isoCatOfGroupoidOfFractions`,
  `leftFracInclusion_comp_isoCatOfGroupoidOfFractions_functor`,
  `existsUnique_isoCat_of_comp_eq`: uniqueness up to unique isomorphism of categories.
- `TripleGroupoid`, `rwTotalSet`, `RWGroupoid`, `RWGroupoid.instGroupoid`,
  `rwGroupoidToTripleGroupoid`, `isCancelMul_of_injective_monoidHom`,
  `partialActionToRWGroupoid`, `rwGroupoidIsoCat`: the subgroupoid of `X × N × X` and its
  isomorphism with the groupoid of fractions of `C(X, M)`.

## Source correspondence

- `PMA.tex` (`arXiv:2609.34813`, lines 116–120 and 260–351):
  - Section 1 (`PMA.tex` lines 118–120): `TripleGroupoid`.
  - Theorem `them:four` (`PMA.tex` lines 269–321): `LeftFracPair`, `LeftFracRel`,
    `LeftFracGroupoid`, `leftFracInclusion`, `leftFracInclusion_faithful`,
    `leftFracInclusion_obj_bijective`, `exists_leftFracInclusion_comp_inv`,
    `IsGroupoidOfFractions`, `isoCatOfGroupoidOfFractions`, `existsUnique_functor_of_comp_eq`.
  - Section 2 (`PMA.tex` lines 326–334): `rwTotalSet`, `RWGroupoid`, `RWGroupoid.instGroupoid`,
    `rwGroupoidToTripleGroupoid`.
  - Theorem `them:five` (`PMA.tex` lines 336–351): `isCancelMul_of_injective_monoidHom`,
    `partialActionToRWGroupoid`, `isGroupoidOfFractions_partialActionToRWGroupoid`,
    `rwGroupoidIsoCat`, `leftFracInclusion_comp_rwGroupoidIsoCat_functor`.

## Formalization Notes

None in the theorem statements. In the proof prose of `them:five` (`PMA.tex` line 343),
`$C(X,N)$` is a minor misprint for `$C(X,M)$` (written as `$C(X,M)$` in line 346 of the same
proof).
-/

@[expose] public section

open CategoryTheory

namespace Papers.arxiv_2609_34813

universe u v w u₂ v₂

/-! ### 1. Fraction Pairs, Equivalence Relation, and the Groupoid of Fractions -/

/-- A left fraction pair `(x, y)` representing the formal fraction `x ≫ y⁻¹ : X ⟶ Y` in the
groupoid of fractions of `C`, consisting of a common codomain `mid : C` and morphisms
`num : X ⟶ mid` and `den : Y ⟶ mid`. -/
@[ext]
structure LeftFracPair {C : Type u} [Category.{v} C] (X Y : C) : Type max u v where
  /-- Common codomain of the numerator and denominator morphisms. -/
  mid : C
  /-- Numerator morphism `X ⟶ mid`. -/
  num : X ⟶ mid
  /-- Denominator morphism `Y ⟶ mid`. -/
  den : Y ⟶ mid

namespace LeftFracPair

variable {C : Type u} [Category.{v} C]

/-- Swap numerator and denominator of a fraction pair, representing inversion
`x ≫ y⁻¹ ↦ y ≫ x⁻¹`. -/
def symm {X Y : C} (p : LeftFracPair X Y) : LeftFracPair Y X :=
  ⟨p.mid, p.den, p.num⟩

/-- Definitional unfolding of `LeftFracPair.symm`. -/
theorem symm_def {X Y : C} (p : LeftFracPair X Y) :
    p.symm = ⟨p.mid, p.den, p.num⟩ :=
  rfl

@[simp, grind =]
theorem symm_mid {X Y : C} (p : LeftFracPair X Y) : p.symm.mid = p.mid :=
  rfl

@[simp, grind =]
theorem symm_num {X Y : C} (p : LeftFracPair X Y) : p.symm.num = p.den :=
  rfl

@[simp, grind =]
theorem symm_den {X Y : C} (p : LeftFracPair X Y) : p.symm.den = p.num :=
  rfl

@[simp, grind =]
theorem symm_symm {X Y : C} (p : LeftFracPair X Y) : p.symm.symm = p :=
  rfl

end LeftFracPair

section FractionRelation

variable {C : Type u} [Category.{v} C]

/-- Equivalence relation on left fraction pairs `LeftFracPair X Y`: `p₁ ~ p₂` if and only if
there exist an object `W : C` and morphisms `a : p₁.mid ⟶ W`, `b : p₂.mid ⟶ W` such that
`p₁.num ≫ a = p₂.num ≫ b` and `p₁.den ≫ a = p₂.den ≫ b`. -/
def LeftFracRel {X Y : C} (p₁ p₂ : LeftFracPair X Y) : Prop :=
  ∃ (W : C) (a : p₁.mid ⟶ W) (b : p₂.mid ⟶ W),
    p₁.num ≫ a = p₂.num ≫ b ∧ p₁.den ≫ a = p₂.den ≫ b

/-- Definitional unfolding of `LeftFracRel`. -/
theorem leftFracRel_def {X Y : C} (p₁ p₂ : LeftFracPair X Y) :
    LeftFracRel p₁ p₂ =
      (∃ (W : C) (a : p₁.mid ⟶ W) (b : p₂.mid ⟶ W),
        p₁.num ≫ a = p₂.num ≫ b ∧ p₁.den ≫ a = p₂.den ≫ b) :=
  rfl

@[simp, grind =]
theorem leftFracRel_iff {X Y : C} (p₁ p₂ : LeftFracPair X Y) :
    LeftFracRel p₁ p₂ ↔
      ∃ (W : C) (a : p₁.mid ⟶ W) (b : p₂.mid ⟶ W),
        p₁.num ≫ a = p₂.num ≫ b ∧ p₁.den ≫ a = p₂.den ≫ b :=
  Iff.rfl

/-- Reflexivity of `LeftFracRel`. -/
theorem leftFracRel_refl {X Y : C} (p : LeftFracPair X Y) : LeftFracRel p p :=
  ⟨p.mid, 𝟙 p.mid, 𝟙 p.mid, rfl, rfl⟩

/-- Symmetry of `LeftFracRel`. -/
theorem leftFracRel_symm {X Y : C} {p₁ p₂ : LeftFracPair X Y}
    (h : LeftFracRel p₁ p₂) : LeftFracRel p₂ p₁ := by
  obtain ⟨W, a, b, hnum, hden⟩ := h
  exact ⟨W, b, a, hnum.symm, hden.symm⟩

/-- Swapping numerator and denominator preserves `LeftFracRel`. -/
@[grind =]
theorem leftFracRel_symm_iff {X Y : C} (p₁ p₂ : LeftFracPair X Y) :
    LeftFracRel p₁.symm p₂.symm ↔ LeftFracRel p₁ p₂ := by
  constructor
  · rintro ⟨W, a, b, hnum, hden⟩
    exact ⟨W, a, b, hden, hnum⟩
  · rintro ⟨W, a, b, hnum, hden⟩
    exact ⟨W, a, b, hden, hnum⟩

/-- Extending numerator and denominator on the right by a common morphism yields an equivalent
fraction pair. -/
theorem leftFracRel_comp_right {X Y M W : C} (x : X ⟶ M) (y : Y ⟶ M) (c : M ⟶ W) :
    LeftFracRel ⟨W, x ≫ c, y ≫ c⟩ ⟨M, x, y⟩ :=
  ⟨W, 𝟙 W, c, Category.comp_id _, Category.comp_id _⟩

/-- Transitivity of `LeftFracRel` in any left reversible category. -/
theorem leftFracRel_trans [IsLeftReversibleCategory C] {X Y : C}
    {p₁ p₂ p₃ : LeftFracPair X Y} (h₁₂ : LeftFracRel p₁ p₂) (h₂₃ : LeftFracRel p₂ p₃) :
    LeftFracRel p₁ p₃ := by
  obtain ⟨W₁₂, a₁, b₁, hnum₁, hden₁⟩ := h₁₂
  obtain ⟨W₂₃, a₂, b₂, hnum₂, hden₂⟩ := h₂₃
  obtain ⟨W, c, d, hcd⟩ := IsLeftReversibleCategory.exists_common_right_multiple b₁ a₂
  refine ⟨W, a₁ ≫ c, b₂ ≫ d, ?_, ?_⟩
  · calc p₁.num ≫ (a₁ ≫ c)
        = (p₁.num ≫ a₁) ≫ c := (Category.assoc _ _ _).symm
      _ = p₂.num ≫ (b₁ ≫ c) := by rw [hnum₁, Category.assoc]
      _ = (p₂.num ≫ a₂) ≫ d := by rw [hcd, ← Category.assoc]
      _ = p₃.num ≫ (b₂ ≫ d) := by rw [hnum₂, Category.assoc]
  · calc p₁.den ≫ (a₁ ≫ c)
        = (p₁.den ≫ a₁) ≫ c := (Category.assoc _ _ _).symm
      _ = p₂.den ≫ (b₁ ≫ c) := by rw [hden₁, Category.assoc]
      _ = (p₂.den ≫ a₂) ≫ d := by rw [hcd, ← Category.assoc]
      _ = p₃.den ≫ (b₂ ≫ d) := by rw [hden₂, Category.assoc]

/-- `LeftFracRel` is an equivalence relation on `LeftFracPair X Y` when `C` is left
reversible. -/
theorem equivalence_leftFracRel [IsLeftReversibleCategory C] (X Y : C) :
    Equivalence (@LeftFracRel C _ X Y) :=
  ⟨leftFracRel_refl, fun h ↦ leftFracRel_symm h, fun h₁ h₂ ↦ leftFracRel_trans h₁ h₂⟩

/-- Setoid on `LeftFracPair X Y` defined by `LeftFracRel` for a left reversible category `C`. -/
def leftFracSetoid [IsLeftReversibleCategory C] (X Y : C) : Setoid (LeftFracPair X Y) where
  r := LeftFracRel
  iseqv := equivalence_leftFracRel X Y

/-- Definitional unfolding of `leftFracSetoid`. -/
theorem leftFracSetoid_def [IsLeftReversibleCategory C] (X Y : C) :
    (leftFracSetoid X Y).r = @LeftFracRel C _ X Y :=
  rfl

end FractionRelation

/-- Object wrapper for the groupoid of fractions of a category `C`, separating its groupoid
structure from the category structure on `C`. -/
@[ext]
structure LeftFracGroupoid (C : Type u) : Type u where
  /-- Wrap an object of `C` as an object of the groupoid of fractions of `C`. -/
  ofObj ::
  /-- Underlying object of `C`. -/
  toObj : C

namespace LeftFracGroupoid

section Equiv

variable (C : Type u)

/-- Canonical bijection between objects of `LeftFracGroupoid C` and objects of `C`. -/
def equivC : LeftFracGroupoid C ≃ C where
  toFun := toObj
  invFun := ofObj
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `LeftFracGroupoid.equivC`. -/
theorem equivC_def : equivC C = ⟨toObj, ofObj, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl

@[simp, grind =]
theorem equivC_apply (x : LeftFracGroupoid C) : equivC C x = x.toObj :=
  rfl

@[simp, grind =]
theorem equivC_symm_apply (x : C) : (equivC C).symm x = ofObj x :=
  rfl

end Equiv

section QuiverAndFractions

variable {C : Type u} [Category.{v} C] [IsLeftReversibleCategory C]

/-- Quiver structure on `LeftFracGroupoid C`, whose morphisms `x ⟶ y` are equivalence classes of
left fraction pairs `LeftFracPair x.toObj y.toObj`. -/
instance instQuiver : Quiver (LeftFracGroupoid C) where
  Hom x y := Quotient (leftFracSetoid x.toObj y.toObj)

/-- Construct a morphism `frac x y : ofObj X ⟶ ofObj Y` representing `x ≫ y⁻¹` from a cospan
`x : X ⟶ M`, `y : Y ⟶ M`. -/
def frac {X Y M : C} (x : X ⟶ M) (y : Y ⟶ M) : ofObj X ⟶ ofObj Y :=
  Quotient.mk (leftFracSetoid X Y) ⟨M, x, y⟩

/-- Definitional unfolding of `LeftFracGroupoid.frac`. -/
theorem frac_def {X Y M : C} (x : X ⟶ M) (y : Y ⟶ M) :
    frac x y = Quotient.mk (leftFracSetoid X Y) ⟨M, x, y⟩ :=
  rfl

/-- Equality criterion for fractions in `LeftFracGroupoid C`. -/
theorem frac_eq_iff {X Y M₁ M₂ : C} (x₁ : X ⟶ M₁) (y₁ : Y ⟶ M₁)
    (x₂ : X ⟶ M₂) (y₂ : Y ⟶ M₂) :
    frac x₁ y₁ = frac x₂ y₂ ↔
      ∃ (W : C) (a : M₁ ⟶ W) (b : M₂ ⟶ W), x₁ ≫ a = x₂ ≫ b ∧ y₁ ≫ a = y₂ ≫ b :=
  Quotient.eq (r := leftFracSetoid X Y)

/-- Extending both numerator and denominator of a fraction on the right by `c` leaves the fraction
unchanged. -/
@[simp, grind =]
theorem frac_comp_right {X Y M W : C} (x : X ⟶ M) (y : Y ⟶ M) (c : M ⟶ W) :
    frac (x ≫ c) (y ≫ c) = frac x y :=
  Quotient.sound (leftFracRel_comp_right x y c)

/-- Every morphism `x ⟶ y` in `LeftFracGroupoid C` has the form `frac num den` for some cospan
`num : x.toObj ⟶ mid`, `den : y.toObj ⟶ mid`. -/
theorem exists_eq_frac {x y : LeftFracGroupoid C} (g : x ⟶ y) :
    ∃ (mid : C) (num : x.toObj ⟶ mid) (den : y.toObj ⟶ mid),
      g = frac (X := x.toObj) (Y := y.toObj) num den := by
  induction g using Quotient.inductionOn with
  | h p => exact ⟨p.mid, p.num, p.den, rfl⟩

/-- Total-arrow presentation of a fraction formed from two total arrows of `C` sharing the same
target object. -/
def fracTotal (a b : Quiver.Total C) (h : a.right = b.right) :
    Quiver.Total (LeftFracGroupoid C) :=
  ⟨ofObj a.left, ofObj b.left, frac a.hom (b.hom ≫ eqToHom h.symm)⟩

/-- Definitional unfolding of `LeftFracGroupoid.fracTotal`. -/
theorem fracTotal_def (a b : Quiver.Total C) (h : a.right = b.right) :
    fracTotal a b h = ⟨ofObj a.left, ofObj b.left, frac a.hom (b.hom ≫ eqToHom h.symm)⟩ :=
  rfl

@[simp, grind =]
theorem fracTotal_left (a b : Quiver.Total C) (h : a.right = b.right) :
    (fracTotal a b h).left = ofObj a.left :=
  rfl

@[simp, grind =]
theorem fracTotal_right (a b : Quiver.Total C) (h : a.right = b.right) :
    (fracTotal a b h).right = ofObj b.left :=
  rfl

@[simp, grind =]
theorem fracTotal_hom (a b : Quiver.Total C) (h : a.right = b.right) :
    (fracTotal a b h).hom = frac a.hom (b.hom ≫ eqToHom h.symm) :=
  rfl

/-- Every total arrow of `LeftFracGroupoid C` arises from `fracTotal a b h`. -/
theorem exists_fracTotal (g : Quiver.Total (LeftFracGroupoid C)) :
    ∃ (a b : Quiver.Total C) (h : a.right = b.right), g = fracTotal a b h := by
  rcases g with ⟨⟨X⟩, ⟨Y⟩, f⟩
  obtain ⟨M, num, den, rfl⟩ := exists_eq_frac f
  exact ⟨⟨X, M, num⟩, ⟨Y, M, den⟩, rfl, by simp [fracTotal_def]⟩

end QuiverAndFractions

section GroupoidStructure

variable {C : Type u} [Category.{v} C] [IsLeftReversibleCategory C] [IsCancellativeCategory C]

private theorem leftFracRel_comp_of_eq {X Y Z : C} (p₁ : LeftFracPair X Y)
    (p₂ : LeftFracPair Y Z) {W₁ W₂ : C} {a₁ : p₁.mid ⟶ W₁} {b₁ : p₂.mid ⟶ W₁}
    {a₂ : p₁.mid ⟶ W₂} {b₂ : p₂.mid ⟶ W₂}
    (h₁ : p₁.den ≫ a₁ = p₂.num ≫ b₁) (h₂ : p₁.den ≫ a₂ = p₂.num ≫ b₂) :
    LeftFracRel ⟨W₁, p₁.num ≫ a₁, p₂.den ≫ b₁⟩ ⟨W₂, p₁.num ≫ a₂, p₂.den ≫ b₂⟩ := by
  obtain ⟨W, c, d, hcd⟩ := IsLeftReversibleCategory.exists_common_right_multiple a₁ a₂
  have hb : b₁ ≫ c = b₂ ≫ d := by
    apply IsCancellativeCategory.left_cancel p₂.num
    calc p₂.num ≫ (b₁ ≫ c)
        = (p₂.num ≫ b₁) ≫ c := (Category.assoc _ _ _).symm
      _ = (p₁.den ≫ a₁) ≫ c := by rw [h₁]
      _ = p₁.den ≫ (a₁ ≫ c) := Category.assoc _ _ _
      _ = p₁.den ≫ (a₂ ≫ d) := by rw [hcd]
      _ = p₂.num ≫ (b₂ ≫ d) := by rw [← Category.assoc, h₂, Category.assoc]
  refine ⟨W, c, d, ?_, ?_⟩
  · simp only [Category.assoc, hcd]
  · simp only [Category.assoc, hb]

private theorem chosenComp_rel_of_eq {X Y Z : C} (p₁ : LeftFracPair X Y) (p₂ : LeftFracPair Y Z)
    {W : C} {a : p₁.mid ⟶ W} {b : p₂.mid ⟶ W} (h : p₁.den ≫ a = p₂.num ≫ b) :
    let hc := IsLeftReversibleCategory.exists_common_right_multiple p₁.den p₂.num
    LeftFracRel ⟨hc.choose, p₁.num ≫ hc.choose_spec.choose,
      p₂.den ≫ hc.choose_spec.choose_spec.choose⟩ ⟨W, p₁.num ≫ a, p₂.den ≫ b⟩ :=
  let hc := IsLeftReversibleCategory.exists_common_right_multiple p₁.den p₂.num
  leftFracRel_comp_of_eq p₁ p₂ hc.choose_spec.choose_spec.choose_spec h

private theorem chosenComp_respects_rel {X Y Z : C} {p₁ q₁ : LeftFracPair X Y}
    {p₂ q₂ : LeftFracPair Y Z} (hp : LeftFracRel p₁ q₁) (hq : LeftFracRel p₂ q₂) :
    let hpC := IsLeftReversibleCategory.exists_common_right_multiple p₁.den p₂.num
    let hqC := IsLeftReversibleCategory.exists_common_right_multiple q₁.den q₂.num
    LeftFracRel
      ⟨hpC.choose, p₁.num ≫ hpC.choose_spec.choose, p₂.den ≫ hpC.choose_spec.choose_spec.choose⟩
      ⟨hqC.choose, q₁.num ≫ hqC.choose_spec.choose,
        q₂.den ≫ hqC.choose_spec.choose_spec.choose⟩ := by
  obtain ⟨W₁, r₁, s₁, hnum₁, hden₁⟩ := hp
  obtain ⟨W₂, r₂, s₂, hnum₂, hden₂⟩ := hq
  let hqChoice := IsLeftReversibleCategory.exists_common_right_multiple q₁.den q₂.num
  let aq := hqChoice.choose_spec.choose
  let bq := hqChoice.choose_spec.choose_spec.choose
  have haq : q₁.den ≫ aq = q₂.num ≫ bq := hqChoice.choose_spec.choose_spec.choose_spec
  obtain ⟨W₃, c₁, d₁, hcd₁⟩ := IsLeftReversibleCategory.exists_common_right_multiple s₁ aq
  obtain ⟨W₄, c₂, d₂, hcd₂⟩ :=
    IsLeftReversibleCategory.exists_common_right_multiple (bq ≫ d₁) s₂
  have hap : p₁.den ≫ (r₁ ≫ c₁ ≫ c₂) = p₂.num ≫ (r₂ ≫ d₂) := by
    calc p₁.den ≫ (r₁ ≫ c₁ ≫ c₂)
        = q₁.den ≫ ((s₁ ≫ c₁) ≫ c₂) := by
          simp only [← Category.assoc, hden₁]
      _ = (q₂.num ≫ (bq ≫ d₁)) ≫ c₂ := by
          rw [hcd₁]; simp only [← Category.assoc, haq]
      _ = p₂.num ≫ (r₂ ≫ d₂) := by
          rw [Category.assoc q₂.num, hcd₂, ← Category.assoc, ← hnum₂, Category.assoc]
  have hrel1 := chosenComp_rel_of_eq p₁ p₂ hap
  have hrel2 : LeftFracRel ⟨W₄, p₁.num ≫ (r₁ ≫ c₁ ≫ c₂), p₂.den ≫ (r₂ ≫ d₂)⟩
      ⟨hqChoice.choose, q₁.num ≫ aq, q₂.den ≫ bq⟩ := by
    refine ⟨W₄, 𝟙 W₄, d₁ ≫ c₂, ?_, ?_⟩
    · dsimp only
      rw [Category.comp_id, ← Category.assoc, hnum₁, Category.assoc, ← Category.assoc s₁, hcd₁]
      simp only [Category.assoc]
    · dsimp only
      rw [Category.comp_id, ← Category.assoc, hden₂, Category.assoc, ← hcd₂]
      simp only [Category.assoc]
  exact leftFracRel_trans hrel1 hrel2

/-- The groupoid of fractions `LeftFracGroupoid C` forms a `Groupoid` with `𝟙 = [𝟙, 𝟙]`,
`[x, y]⁻¹ = [y, x]`, and `[x, y] ≫ [u, v] = [x ≫ a, v ≫ b]` where `y ≫ a = u ≫ b`. -/
noncomputable instance instGroupoid : Groupoid.{max u v} (LeftFracGroupoid C) where
  id x := frac (𝟙 x.toObj) (𝟙 x.toObj)
  comp {x y z} f g :=
    Quotient.liftOn₂ f g
      (fun p₁ p₂ ↦
        let h := IsLeftReversibleCategory.exists_common_right_multiple p₁.den p₂.num
        Quotient.mk (leftFracSetoid x.toObj z.toObj)
          ⟨h.choose, p₁.num ≫ h.choose_spec.choose, p₂.den ≫ h.choose_spec.choose_spec.choose⟩)
      (fun _ _ _ _ hp hq ↦ by exact Quotient.sound (chosenComp_respects_rel hp hq))
  inv {x y} f :=
    Quotient.liftOn f (fun p ↦ Quotient.mk (leftFracSetoid y.toObj x.toObj) p.symm)
      (fun _ _ h ↦ by exact Quotient.sound ((leftFracRel_symm_iff _ _).mpr h))
  id_comp {x y} f := by
    induction f using Quotient.inductionOn with
    | h p =>
      apply Quotient.sound
      have hrel := chosenComp_rel_of_eq ⟨x.toObj, 𝟙 x.toObj, 𝟙 x.toObj⟩ p
        (show 𝟙 x.toObj ≫ p.num = p.num ≫ 𝟙 p.mid by simp)
      refine leftFracRel_trans hrel ?_
      simp only [Category.id_comp, Category.comp_id]
      exact leftFracRel_refl p
  comp_id {x y} f := by
    induction f using Quotient.inductionOn with
    | h p =>
      apply Quotient.sound
      have hrel := chosenComp_rel_of_eq p ⟨y.toObj, 𝟙 y.toObj, 𝟙 y.toObj⟩
        (show p.den ≫ 𝟙 p.mid = 𝟙 y.toObj ≫ p.den by simp)
      refine leftFracRel_trans hrel ?_
      simp only [Category.id_comp, Category.comp_id]
      exact leftFracRel_refl p
  assoc {w x y z} f g h := by
    induction f using Quotient.inductionOn with
    | h p₁ =>
      induction g using Quotient.inductionOn with
      | h p₂ =>
        induction h using Quotient.inductionOn with
        | h p₃ =>
          apply Quotient.sound
          let h₁ := IsLeftReversibleCategory.exists_common_right_multiple p₁.den p₂.num
          let a₁ := h₁.choose_spec.choose
          let b₁ := h₁.choose_spec.choose_spec.choose
          have ha₁ : p₁.den ≫ a₁ = p₂.num ≫ b₁ := h₁.choose_spec.choose_spec.choose_spec
          let p₁₂ : LeftFracPair w.toObj y.toObj := ⟨h₁.choose, p₁.num ≫ a₁, p₂.den ≫ b₁⟩
          let h₂ := IsLeftReversibleCategory.exists_common_right_multiple p₁₂.den p₃.num
          let a₂ := h₂.choose_spec.choose
          let b₂ := h₂.choose_spec.choose_spec.choose
          have ha₂ : (p₂.den ≫ b₁) ≫ a₂ = p₃.num ≫ b₂ :=
            h₂.choose_spec.choose_spec.choose_spec
          have ha₂' : p₂.den ≫ (b₁ ≫ a₂) = p₃.num ≫ b₂ := by
            simpa only [Category.assoc] using ha₂
          have hrel23 := chosenComp_rel_of_eq p₂ p₃ ha₂'
          have hrhs := chosenComp_respects_rel (leftFracRel_refl p₁) hrel23
          have ha₁' : p₁.den ≫ (a₁ ≫ a₂) = (p₂.num ≫ (b₁ ≫ a₂)) ≫ 𝟙 _ := by
            calc p₁.den ≫ (a₁ ≫ a₂)
                = (p₁.den ≫ a₁) ≫ a₂ := (Category.assoc _ _ _).symm
              _ = (p₂.num ≫ b₁) ≫ a₂ := by rw [ha₁]
              _ = (p₂.num ≫ (b₁ ≫ a₂)) ≫ 𝟙 _ := by simp only [Category.assoc, Category.comp_id]
          have hrhs' := chosenComp_rel_of_eq p₁ ⟨_, p₂.num ≫ (b₁ ≫ a₂), p₃.den ≫ b₂⟩ ha₁'
          have hmid := leftFracRel_trans hrhs hrhs'
          simp only [Category.comp_id] at hmid ⊢
          have hmid' : LeftFracRel
              (⟨_, (p₁.num ≫ a₁) ≫ a₂, p₃.den ≫ b₂⟩ : LeftFracPair w.toObj z.toObj)
              (⟨_, p₁.num ≫ (a₁ ≫ a₂), p₃.den ≫ b₂⟩ : LeftFracPair w.toObj z.toObj) := by
            simp only [Category.assoc]
            exact leftFracRel_refl _
          exact leftFracRel_symm (leftFracRel_trans hmid (leftFracRel_symm hmid'))
  inv_comp {x y} f := by
    induction f using Quotient.inductionOn with
    | h p =>
      apply Quotient.sound
      have hrel := chosenComp_rel_of_eq p.symm p
        (show p.num ≫ 𝟙 p.mid = p.num ≫ 𝟙 p.mid from rfl)
      refine leftFracRel_trans hrel ?_
      exact ⟨p.mid, 𝟙 p.mid, p.den, by simp, by simp⟩
  comp_inv {x y} f := by
    induction f using Quotient.inductionOn with
    | h p =>
      apply Quotient.sound
      have hrel := chosenComp_rel_of_eq p p.symm
        (show p.den ≫ 𝟙 p.mid = p.den ≫ 𝟙 p.mid from rfl)
      refine leftFracRel_trans hrel ?_
      exact ⟨p.mid, 𝟙 p.mid, p.num, by simp, by simp⟩

/-- Computation rule for composition of fractions in `LeftFracGroupoid C` using any common right
multiple `y ≫ a = u ≫ b`. -/
theorem frac_comp_eq {X Y Z M₁ M₂ W : C} (x : X ⟶ M₁) (y : Y ⟶ M₁)
    (u : Y ⟶ M₂) (v : Z ⟶ M₂) (a : M₁ ⟶ W) (b : M₂ ⟶ W) (h : y ≫ a = u ≫ b) :
    frac x y ≫ frac u v = frac (x ≫ a) (v ≫ b) :=
  Quotient.sound (chosenComp_rel_of_eq ⟨M₁, x, y⟩ ⟨M₂, u, v⟩ h)

/-- Inversion reverses numerator and denominator in `LeftFracGroupoid C`. -/
@[simp, grind =]
theorem inv_frac {X Y M : C} (x : X ⟶ M) (y : Y ⟶ M) :
    inv (frac x y) = frac y x :=
  (Groupoid.inv_eq_inv (frac x y)).symm

/-- Identity morphisms in `LeftFracGroupoid C` expressed as `frac (𝟙 X) (𝟙 X)`. -/
theorem id_eq_frac (X : C) : 𝟙 (ofObj X) = frac (𝟙 X) (𝟙 X) :=
  rfl

/-- Any fraction with equal numerator and denominator is the identity morphism. -/
@[simp, grind =]
theorem frac_self {X M : C} (x : X ⟶ M) : frac x x = 𝟙 (ofObj X) := by
  rw [id_eq_frac, frac_eq_iff]
  exact ⟨M, 𝟙 M, x, by simp, by simp⟩

/-- Any fraction `frac x y` factors as `frac x (𝟙 M) ≫ inv (frac y (𝟙 M))`. -/
theorem frac_eq_frac_id_comp_inv {X Y M : C} (x : X ⟶ M) (y : Y ⟶ M) :
    frac x y = frac x (𝟙 M) ≫ inv (frac y (𝟙 M)) := by
  rw [inv_frac]
  exact ((frac_comp_eq x (𝟙 M) (𝟙 M) y (𝟙 M) (𝟙 M) rfl).trans (by simp)).symm

end GroupoidStructure

end LeftFracGroupoid

/-! ### 2. Canonical Embedding and Uniqueness of the Groupoid of Fractions -/

section InclusionAndUniqueness

/-- The canonical embedding functor `ι : C ⥤ LeftFracGroupoid C` sending an object `X` to
`LeftFracGroupoid.ofObj X` and a morphism `f : X ⟶ Y` to `frac f (𝟙 Y)`. -/
def leftFracInclusion (C : Type u) [Category.{v} C]
    [IsLeftReversibleCategory C] [IsCancellativeCategory C] :
    C ⥤ LeftFracGroupoid C where
  obj := LeftFracGroupoid.ofObj
  map f := LeftFracGroupoid.frac f (𝟙 _)
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    simpa only [Category.comp_id] using
      (LeftFracGroupoid.frac_comp_eq f (𝟙 Y) g (𝟙 Z) g (𝟙 Z) (by simp)).symm

section InclusionAPI

variable {C : Type u} [Category.{v} C] [IsLeftReversibleCategory C] [IsCancellativeCategory C]

@[simp, grind =]
theorem leftFracInclusion_obj (X : C) :
    (leftFracInclusion C).obj X = LeftFracGroupoid.ofObj X :=
  rfl

@[simp, grind =]
theorem leftFracInclusion_map {X Y : C} (f : X ⟶ Y) :
    (leftFracInclusion C).map f = LeftFracGroupoid.frac f (𝟙 Y) :=
  rfl

/-- The canonical inclusion `leftFracInclusion C : C ⥤ LeftFracGroupoid C` is faithful. -/
instance instFaithfulLeftFracInclusion : (leftFracInclusion C).Faithful where
  map_injective {X Y} f g h := by
    change LeftFracGroupoid.frac f (𝟙 Y) = LeftFracGroupoid.frac g (𝟙 Y) at h
    rw [LeftFracGroupoid.frac_eq_iff] at h
    obtain ⟨W, a, b, hnum, hden⟩ := h
    simp only [Category.id_comp] at hden
    subst hden
    exact IsCancellativeCategory.right_cancel a hnum

/-- `leftFracInclusion C` is faithful. -/
theorem leftFracInclusion_faithful : (leftFracInclusion C).Faithful :=
  inferInstance

/-- `leftFracInclusion C` is bijective on objects, so its image is a wide subcategory. -/
theorem leftFracInclusion_obj_bijective : (leftFracInclusion C).obj.Bijective :=
  Function.bijective_iff_has_inverse.mpr ⟨LeftFracGroupoid.toObj, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Any fraction `frac x y` factors as `(leftFracInclusion C).map x ≫ inv ((leftFracInclusion
C).map y)`. -/
theorem frac_eq_leftFracInclusion_comp_inv {X Y M : C} (x : X ⟶ M) (y : Y ⟶ M) :
    LeftFracGroupoid.frac x y =
      (leftFracInclusion C).map x ≫ inv ((leftFracInclusion C).map y) := by
  rw [← Groupoid.inv_eq_inv]
  change LeftFracGroupoid.frac x y =
    LeftFracGroupoid.frac x (𝟙 M) ≫ LeftFracGroupoid.frac (𝟙 M) y
  exact ((LeftFracGroupoid.frac_comp_eq x (𝟙 M) (𝟙 M) y (𝟙 M) (𝟙 M) rfl).trans
    (by simp)).symm

/-- Every morphism in `LeftFracGroupoid C` has the form `ι(x) ≫ ι(y)⁻¹`. -/
theorem exists_leftFracInclusion_comp_inv {X Y : C}
    (g : LeftFracGroupoid.ofObj X ⟶ LeftFracGroupoid.ofObj Y) :
    ∃ (M : C) (x : X ⟶ M) (y : Y ⟶ M),
      g = (leftFracInclusion C).map x ≫ inv ((leftFracInclusion C).map y) := by
  obtain ⟨M, num, den, rfl⟩ := LeftFracGroupoid.exists_eq_frac g
  exact ⟨M, num, den, frac_eq_leftFracInclusion_comp_inv num den⟩

end InclusionAPI

/-- Action of `leftFracInclusion C` on total arrows `Quiver.Total C`. -/
def leftFracInclusionTotal (C : Type u) [Category.{v} C]
    [IsLeftReversibleCategory C] [IsCancellativeCategory C]
    (a : Quiver.Total C) : Quiver.Total (LeftFracGroupoid C) :=
  ⟨LeftFracGroupoid.ofObj a.left, LeftFracGroupoid.ofObj a.right,
    (leftFracInclusion C).map a.hom⟩

section InclusionTotalAPI

variable {C : Type u} [Category.{v} C] [IsLeftReversibleCategory C] [IsCancellativeCategory C]

/-- Definitional unfolding of `leftFracInclusionTotal`. -/
theorem leftFracInclusionTotal_def (a : Quiver.Total C) :
    leftFracInclusionTotal C a =
      ⟨LeftFracGroupoid.ofObj a.left, LeftFracGroupoid.ofObj a.right,
        (leftFracInclusion C).map a.hom⟩ :=
  rfl

@[simp, grind =]
theorem leftFracInclusionTotal_left (a : Quiver.Total C) :
    (leftFracInclusionTotal C a).left = LeftFracGroupoid.ofObj a.left :=
  rfl

@[simp, grind =]
theorem leftFracInclusionTotal_right (a : Quiver.Total C) :
    (leftFracInclusionTotal C a).right = LeftFracGroupoid.ofObj a.right :=
  rfl

@[simp, grind =]
theorem leftFracInclusionTotal_hom (a : Quiver.Total C) :
    (leftFracInclusionTotal C a).hom = (leftFracInclusion C).map a.hom :=
  rfl

/-- `leftFracInclusionTotal C` is injective on total arrows. -/
theorem leftFracInclusionTotal_injective : Function.Injective (leftFracInclusionTotal C) := by
  intro a b h
  rcases a with ⟨x₁, y₁, f₁⟩
  rcases b with ⟨x₂, y₂, f₂⟩
  have hx : x₁ = x₂ := congrArg (fun t ↦ t.left.toObj) h
  have hy : y₁ = y₂ := congrArg (fun t ↦ t.right.toObj) h
  subst hx hy
  have hf : (leftFracInclusion C).map f₁ = (leftFracInclusion C).map f₂ := by
    simpa [leftFracInclusionTotal_def] using h
  exact congrArg (Quiver.Total.mk x₁ y₁) ((leftFracInclusion C).map_injective hf)

end InclusionTotalAPI

/-- Action of `leftFracInclusion C` followed by inversion on a total arrow `Quiver.Total C`. -/
noncomputable def leftFracInclusionInvTotal (C : Type u) [Category.{v} C]
    [IsLeftReversibleCategory C] [IsCancellativeCategory C]
    (b : Quiver.Total C) : Quiver.Total (LeftFracGroupoid C) :=
  ⟨(leftFracInclusion C).obj b.right, (leftFracInclusion C).obj b.left,
    inv ((leftFracInclusion C).map b.hom)⟩

section InclusionInvTotalAPI

variable {C : Type u} [Category.{v} C] [IsLeftReversibleCategory C] [IsCancellativeCategory C]

/-- Definitional unfolding of `leftFracInclusionInvTotal`. -/
theorem leftFracInclusionInvTotal_def (b : Quiver.Total C) :
    leftFracInclusionInvTotal C b =
      ⟨(leftFracInclusion C).obj b.right, (leftFracInclusion C).obj b.left,
        inv ((leftFracInclusion C).map b.hom)⟩ :=
  rfl

@[simp, grind =]
theorem leftFracInclusionInvTotal_left (b : Quiver.Total C) :
    (leftFracInclusionInvTotal C b).left = LeftFracGroupoid.ofObj b.right :=
  rfl

@[simp, grind =]
theorem leftFracInclusionInvTotal_right (b : Quiver.Total C) :
    (leftFracInclusionInvTotal C b).right = LeftFracGroupoid.ofObj b.left :=
  rfl

@[simp, grind =]
theorem leftFracInclusionInvTotal_hom (b : Quiver.Total C) :
    (leftFracInclusionInvTotal C b).hom = inv ((leftFracInclusion C).map b.hom) :=
  rfl

/-- `fracTotal a b h` equals the total-arrow composite `ι(a) ≫ ι(b)⁻¹`. -/
theorem fracTotal_eq_leftFracInclusionTotal_comp_inv (a b : Quiver.Total C)
    (h : a.right = b.right) :
    LeftFracGroupoid.fracTotal a b h =
      (leftFracInclusionTotal C a).comp (leftFracInclusionInvTotal C b)
        (congrArg LeftFracGroupoid.ofObj h) := by
  rcases a with ⟨X, M, x⟩
  rcases b with ⟨Y, M', y⟩
  dsimp only at h
  subst h
  have hcomp := Quiver.Total.comp_def
    (leftFracInclusionTotal C ⟨X, M, x⟩) (leftFracInclusionInvTotal C ⟨Y, M, y⟩)
    (congrArg LeftFracGroupoid.ofObj (rfl : M = M))
  rw [LeftFracGroupoid.fracTotal_def, hcomp]
  simp only [eqToHom_refl, Category.comp_id,
    leftFracInclusionTotal_left, leftFracInclusionInvTotal_right,
    leftFracInclusionTotal_hom, leftFracInclusionInvTotal_hom]
  change (⟨LeftFracGroupoid.ofObj X, LeftFracGroupoid.ofObj Y,
      LeftFracGroupoid.frac x y⟩ : Quiver.Total (LeftFracGroupoid C)) =
    ⟨(leftFracInclusion C).obj X, (leftFracInclusion C).obj Y,
      (leftFracInclusion C).map x ≫
        eqToHom (rfl : (leftFracInclusion C).obj M = (leftFracInclusion C).obj M) ≫
        inv ((leftFracInclusion C).map y)⟩
  simp only [eqToHom_refl, Category.id_comp]
  exact congrArg (Quiver.Total.mk ((leftFracInclusion C).obj X) ((leftFracInclusion C).obj Y))
    (frac_eq_leftFracInclusion_comp_inv x y)

end InclusionInvTotalAPI

/-- Total-arrow form of `ι(C) ι(C)⁻¹ = G`: every total arrow of `LeftFracGroupoid C` is a
composite `ι(a) ≫ ι(b)⁻¹` for total arrows `a, b` of `C` with common target. -/
theorem total_univ_eq_leftFracInclusion_mul_inv (C : Type u) [Category.{v} C]
    [IsLeftReversibleCategory C] [IsCancellativeCategory C] :
    (Set.univ : Set (Quiver.Total (LeftFracGroupoid C))) =
      {g | ∃ (a b : Quiver.Total C) (h : a.right = b.right),
        g = (leftFracInclusionTotal C a).comp (leftFracInclusionInvTotal C b)
          (congrArg LeftFracGroupoid.ofObj h)} := by
  ext g
  refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
  obtain ⟨a, b, h, rfl⟩ := LeftFracGroupoid.exists_fracTotal g
  exact ⟨a, b, h, fracTotal_eq_leftFracInclusionTotal_comp_inv a b h⟩

/-- A functor `θ : C ⥤ H` into a groupoid exhibits `H` as a groupoid of fractions of `C` when
`θ` is faithful, bijective on objects (`θ(C)` is a wide subcategory of `H`), and every morphism in
`H` has the form `θ(x) ≫ θ(y)⁻¹`. -/
def IsGroupoidOfFractions {C : Type u} [Category.{v} C]
    {H : Type u₂} [Category.{v₂} H] [IsGroupoid H] (θ : C ⥤ H) : Prop :=
  θ.Faithful ∧ θ.obj.Bijective ∧
    ∀ {X Y : C} (h : θ.obj X ⟶ θ.obj Y),
      ∃ (M : C) (x : X ⟶ M) (y : Y ⟶ M), h = θ.map x ≫ inv (θ.map y)

/-- Definitional unfolding of `IsGroupoidOfFractions`. -/
theorem isGroupoidOfFractions_def {C : Type u} [Category.{v} C]
    {H : Type u₂} [Category.{v₂} H] [IsGroupoid H] (θ : C ⥤ H) :
    IsGroupoidOfFractions θ =
      (θ.Faithful ∧ θ.obj.Bijective ∧
        ∀ {X Y : C} (h : θ.obj X ⟶ θ.obj Y),
          ∃ (M : C) (x : X ⟶ M) (y : Y ⟶ M), h = θ.map x ≫ inv (θ.map y)) :=
  rfl

@[simp, grind =]
theorem isGroupoidOfFractions_iff {C : Type u} [Category.{v} C]
    {H : Type u₂} [Category.{v₂} H] [IsGroupoid H] (θ : C ⥤ H) :
    IsGroupoidOfFractions θ ↔
      θ.Faithful ∧ θ.obj.Bijective ∧
        ∀ {X Y : C} (h : θ.obj X ⟶ θ.obj Y),
          ∃ (M : C) (x : X ⟶ M) (y : Y ⟶ M), h = θ.map x ≫ inv (θ.map y) :=
  Iff.rfl

/-- `leftFracInclusion C` exhibits `LeftFracGroupoid C` as a groupoid of fractions of `C`. -/
theorem isGroupoidOfFractions_leftFracInclusion (C : Type u) [Category.{v} C]
    [IsLeftReversibleCategory C] [IsCancellativeCategory C] :
    IsGroupoidOfFractions (leftFracInclusion C) :=
  ⟨leftFracInclusion_faithful, leftFracInclusion_obj_bijective,
    fun h ↦ exists_leftFracInclusion_comp_inv h⟩

section UniversalExtension

variable {C : Type u} [Category.{v} C] [IsLeftReversibleCategory C] [IsCancellativeCategory C]
variable {H : Type u₂} [Category.{v₂} H] [IsGroupoid H] (θ : C ⥤ H)

/-- Canonical extension functor `LeftFracGroupoid C ⥤ H` induced by a functor `θ : C ⥤ H` into
a groupoid, sending `frac x y` to `θ.map x ≫ inv (θ.map y)`. -/
noncomputable def fracFunctor : LeftFracGroupoid C ⥤ H where
  obj x := θ.obj x.toObj
  map {x y} g :=
    Quotient.liftOn g (fun p ↦ θ.map p.num ≫ inv (θ.map p.den)) (by
      rintro ⟨M₁, x₁, y₁⟩ ⟨M₂, x₂, y₂⟩ ⟨W, a, b, hnum, hden⟩
      have hnum' : θ.map x₁ ≫ θ.map a = θ.map x₂ ≫ θ.map b := by
        simpa only [← θ.map_comp] using congrArg θ.map hnum
      have hden' : θ.map y₁ ≫ θ.map a = θ.map y₂ ≫ θ.map b := by
        simpa only [← θ.map_comp] using congrArg θ.map hden
      have hinv : inv (θ.map y₁ ≫ θ.map a) = inv (θ.map y₂ ≫ θ.map b) := by
        simp only [hden']
      calc θ.map x₁ ≫ inv (θ.map y₁)
          = (θ.map x₁ ≫ θ.map a) ≫ inv (θ.map a) ≫ inv (θ.map y₁) := by simp
        _ = (θ.map x₂ ≫ θ.map b) ≫ inv (θ.map y₁ ≫ θ.map a) := by
            rw [hnum', IsIso.inv_comp]
        _ = (θ.map x₂ ≫ θ.map b) ≫ inv (θ.map y₂ ≫ θ.map b) := by rw [hinv]
        _ = θ.map x₂ ≫ θ.map b ≫ inv (θ.map b) ≫ inv (θ.map y₂) := by
            rw [IsIso.inv_comp, Category.assoc]
        _ = θ.map x₂ ≫ inv (θ.map y₂) := by simp)
  map_id X := by
    change θ.map (𝟙 X.toObj) ≫ inv (θ.map (𝟙 X.toObj)) = 𝟙 (θ.obj X.toObj)
    simp
  map_comp {x y z} f g := by
    obtain ⟨M₁, x₁, y₁, rfl⟩ := LeftFracGroupoid.exists_eq_frac f
    obtain ⟨M₂, x₂, y₂, rfl⟩ := LeftFracGroupoid.exists_eq_frac g
    obtain ⟨W, a, b, hab⟩ := IsLeftReversibleCategory.exists_common_right_multiple y₁ x₂
    rw [LeftFracGroupoid.frac_comp_eq x₁ y₁ x₂ y₂ a b hab]
    change θ.map (x₁ ≫ a) ≫ inv (θ.map (y₂ ≫ b)) =
      (θ.map x₁ ≫ inv (θ.map y₁)) ≫ (θ.map x₂ ≫ inv (θ.map y₂))
    have hab' : θ.map y₁ ≫ θ.map a = θ.map x₂ ≫ θ.map b := by
      simpa only [← θ.map_comp] using congrArg θ.map hab
    have hswap : inv (θ.map y₁) ≫ θ.map x₂ = θ.map a ≫ inv (θ.map b) := by
      rw [IsIso.inv_comp_eq, ← Category.assoc]
      calc θ.map x₂ = (θ.map x₂ ≫ θ.map b) ≫ inv (θ.map b) := by simp
        _ = (θ.map y₁ ≫ θ.map a) ≫ inv (θ.map b) := by rw [hab']
    calc θ.map (x₁ ≫ a) ≫ inv (θ.map (y₂ ≫ b))
        = (θ.map x₁ ≫ θ.map a) ≫ inv (θ.map b) ≫ inv (θ.map y₂) := by
            rw [θ.map_comp, θ.map_comp, IsIso.inv_comp]
      _ = θ.map x₁ ≫ (θ.map a ≫ inv (θ.map b)) ≫ inv (θ.map y₂) := by
            simp only [Category.assoc]
      _ = θ.map x₁ ≫ (inv (θ.map y₁) ≫ θ.map x₂) ≫ inv (θ.map y₂) := by
            rw [hswap]
      _ = (θ.map x₁ ≫ inv (θ.map y₁)) ≫ (θ.map x₂ ≫ inv (θ.map y₂)) := by
            simp only [Category.assoc]

@[simp, grind =]
theorem fracFunctor_obj (x : LeftFracGroupoid C) : (fracFunctor θ).obj x = θ.obj x.toObj :=
  rfl

@[simp, grind =]
theorem fracFunctor_map_frac {X Y M : C} (x : X ⟶ M) (y : Y ⟶ M) :
    (fracFunctor θ).map (LeftFracGroupoid.frac x y) = θ.map x ≫ inv (θ.map y) :=
  rfl

/-- `fracFunctor θ` restricts along `leftFracInclusion C` to `θ`. -/
@[simp, grind =]
theorem leftFracInclusion_comp_fracFunctor : leftFracInclusion C ⋙ fracFunctor θ = θ :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ f ↦ heq_of_eq (by
    change (fracFunctor θ).map (LeftFracGroupoid.frac f (𝟙 _)) = θ.map f
    rw [fracFunctor_map_frac]
    simp))

/-- Uniqueness of the extension functor: any functor `F : LeftFracGroupoid C ⥤ H` satisfying
`leftFracInclusion C ⋙ F = θ` equals `fracFunctor θ`. -/
theorem functor_eq_fracFunctor_of_comp_eq (F : LeftFracGroupoid C ⥤ H)
    (hF : leftFracInclusion C ⋙ F = θ) : F = fracFunctor θ := by
  refine CategoryTheory.Functor.hext (fun x ↦ CategoryTheory.Functor.congr_obj hF x.toObj) ?_
  rintro ⟨X⟩ ⟨Y⟩ g
  obtain ⟨M, x, y, rfl⟩ := LeftFracGroupoid.exists_eq_frac g
  have hX : ∀ Z : C, F.obj (LeftFracGroupoid.ofObj Z) = θ.obj Z :=
    fun Z ↦ CategoryTheory.Functor.congr_obj hF Z
  have hx : F.map (LeftFracGroupoid.frac x (𝟙 M)) =
      eqToHom (hX X) ≫ θ.map x ≫ eqToHom (hX M).symm := by
    simpa [CategoryTheory.Functor.comp_map] using CategoryTheory.Functor.congr_hom hF x
  have hy : F.map (LeftFracGroupoid.frac y (𝟙 M)) =
      eqToHom (hX Y) ≫ θ.map y ≫ eqToHom (hX M).symm := by
    simpa [CategoryTheory.Functor.comp_map] using CategoryTheory.Functor.congr_hom hF y
  have hy_inv : inv (F.map (LeftFracGroupoid.frac y (𝟙 M))) =
      eqToHom (hX M) ≫ inv (θ.map y) ≫ eqToHom (hX Y).symm := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [hy]
    simp
  have hg : F.map (LeftFracGroupoid.frac x y) =
      F.map (LeftFracGroupoid.frac x (𝟙 M) ≫ inv (LeftFracGroupoid.frac y (𝟙 M))) :=
    congrArg F.map (LeftFracGroupoid.frac_eq_frac_id_comp_inv x y)
  rw [hg, F.map_comp, F.map_inv, hx, hy_inv, fracFunctor_map_frac]
  simp only [Category.assoc]
  exact (conj_eqToHom_iff_heq _ _ (hX X) (hX Y)).mp (by simp)

/-- Existence and uniqueness of a functor `LeftFracGroupoid C ⥤ H` extending `θ : C ⥤ H` along
`leftFracInclusion C`. -/
theorem existsUnique_functor_of_comp_eq :
    ∃! F : LeftFracGroupoid C ⥤ H, leftFracInclusion C ⋙ F = θ :=
  ⟨fracFunctor θ, leftFracInclusion_comp_fracFunctor θ,
    fun F hF ↦ functor_eq_fracFunctor_of_comp_eq θ F hF⟩

/-- If `θ : C ⥤ H` is faithful, bijective on objects, and satisfies `θ(C)θ(C)⁻¹ = H`, then
`fracFunctor θ` is an isomorphism of categories (`Functor.IsIso`). -/
theorem isIso_fracFunctor [θ.Faithful] (hobj : θ.obj.Bijective)
    (hmul : ∀ {X Y : C} (h : θ.obj X ⟶ θ.obj Y),
      ∃ (M : C) (x : X ⟶ M) (y : Y ⟶ M), h = θ.map x ≫ inv (θ.map y)) :
    (fracFunctor θ).IsIso := by
  have hfaithful : (fracFunctor θ).Faithful :=
    { map_injective := by
        rintro ⟨X⟩ ⟨Y⟩ g₁ g₂ hg
        obtain ⟨M₁, x₁, y₁, rfl⟩ := LeftFracGroupoid.exists_eq_frac g₁
        obtain ⟨M₂, x₂, y₂, rfl⟩ := LeftFracGroupoid.exists_eq_frac g₂
        simp only [fracFunctor_map_frac] at hg
        obtain ⟨W, a, b, hab⟩ := IsLeftReversibleCategory.exists_common_right_multiple x₁ x₂
        have hxa : θ.map x₁ ≫ θ.map a = θ.map x₂ ≫ θ.map b := by
          simpa only [← θ.map_comp] using congrArg θ.map hab
        have hstep1 : θ.map x₁ = θ.map x₂ ≫ inv (θ.map y₂) ≫ θ.map y₁ := by
          have h := congrArg (· ≫ θ.map y₁) hg
          simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using h
        have hstep2 : θ.map x₂ ≫ inv (θ.map y₂) ≫ θ.map y₁ ≫ θ.map a = θ.map x₂ ≫ θ.map b := by
          calc θ.map x₂ ≫ inv (θ.map y₂) ≫ θ.map y₁ ≫ θ.map a
              = (θ.map x₂ ≫ inv (θ.map y₂) ≫ θ.map y₁) ≫ θ.map a := by
                  simp only [Category.assoc]
            _ = θ.map x₁ ≫ θ.map a := by rw [← hstep1]
            _ = θ.map x₂ ≫ θ.map b := hxa
        have hstep3 : inv (θ.map y₂) ≫ θ.map y₁ ≫ θ.map a = θ.map b :=
          (cancel_epi (θ.map x₂)).mp hstep2
        have hyab' : θ.map (y₁ ≫ a) = θ.map (y₂ ≫ b) := by
          rw [θ.map_comp, θ.map_comp]
          exact (IsIso.inv_comp_eq _).mp hstep3
        have hyab : y₁ ≫ a = y₂ ≫ b := θ.map_injective hyab'
        rw [LeftFracGroupoid.frac_eq_iff]
        exact ⟨W, a, b, hab, hyab⟩ }
  have hfull : (fracFunctor θ).Full :=
    { map_surjective := by
        rintro ⟨X⟩ ⟨Y⟩ h
        obtain ⟨M, x, y, rfl⟩ := hmul h
        exact ⟨LeftFracGroupoid.frac x y, fracFunctor_map_frac θ x y⟩ }
  have hbij : (fracFunctor θ).obj.Bijective :=
    hobj.comp (LeftFracGroupoid.equivC C).bijective
  exact { faithful := hfaithful, full := hfull, bijective_obj := hbij }

/-- Explicit isomorphism of categories `LeftFracGroupoid C ≅ H` whenever `θ : C ⥤ H` exhibits `H`
as a groupoid of fractions of `C`. -/
noncomputable def isoCatOfGroupoidOfFractions [θ.Faithful] (hobj : θ.obj.Bijective)
    (hmul : ∀ {X Y : C} (h : θ.obj X ⟶ θ.obj Y),
      ∃ (M : C) (x : X ⟶ M) (y : Y ⟶ M), h = θ.map x ≫ inv (θ.map y)) :
    IsoCat (LeftFracGroupoid C) H :=
  let _ : (fracFunctor θ).IsIso := isIso_fracFunctor θ hobj hmul
  (fracFunctor θ).asIsomorphism

@[simp, grind =]
theorem isoCatOfGroupoidOfFractions_functor [θ.Faithful] (hobj : θ.obj.Bijective)
    (hmul : ∀ {X Y : C} (h : θ.obj X ⟶ θ.obj Y),
      ∃ (M : C) (x : X ⟶ M) (y : Y ⟶ M), h = θ.map x ≫ inv (θ.map y)) :
    (isoCatOfGroupoidOfFractions θ hobj hmul).functor = fracFunctor θ :=
  rfl

/-- `isoCatOfGroupoidOfFractions` commutes with `leftFracInclusion C` and `θ`. -/
theorem leftFracInclusion_comp_isoCatOfGroupoidOfFractions_functor [θ.Faithful]
    (hobj : θ.obj.Bijective)
    (hmul : ∀ {X Y : C} (h : θ.obj X ⟶ θ.obj Y),
      ∃ (M : C) (x : X ⟶ M) (y : Y ⟶ M), h = θ.map x ≫ inv (θ.map y)) :
    leftFracInclusion C ⋙ (isoCatOfGroupoidOfFractions θ hobj hmul).functor = θ :=
  leftFracInclusion_comp_fracFunctor θ

/-- Bundled `IsGroupoidOfFractions` form of `isoCatOfGroupoidOfFractions`. -/
noncomputable def IsGroupoidOfFractions.isoCat (hθ : IsGroupoidOfFractions θ) :
    IsoCat (LeftFracGroupoid C) H :=
  let _ : θ.Faithful := hθ.1
  isoCatOfGroupoidOfFractions θ hθ.2.1 hθ.2.2

/-- Uniqueness of the commuting isomorphism of categories: any `e : IsoCat (LeftFracGroupoid C) H`
with `leftFracInclusion C ⋙ e.functor = θ` equals `isoCatOfGroupoidOfFractions θ hobj hmul`. -/
theorem existsUnique_isoCat_of_comp_eq [θ.Faithful] (hobj : θ.obj.Bijective)
    (hmul : ∀ {X Y : C} (h : θ.obj X ⟶ θ.obj Y),
      ∃ (M : C) (x : X ⟶ M) (y : Y ⟶ M), h = θ.map x ≫ inv (θ.map y)) :
    ∃! e : IsoCat (LeftFracGroupoid C) H, leftFracInclusion C ⋙ e.functor = θ := by
  refine ⟨isoCatOfGroupoidOfFractions θ hobj hmul,
    leftFracInclusion_comp_isoCatOfGroupoidOfFractions_functor θ hobj hmul, ?_⟩
  intro e he
  let iso₀ := isoCatOfGroupoidOfFractions θ hobj hmul
  have hfun : e.functor = iso₀.functor :=
    functor_eq_fracFunctor_of_comp_eq θ e.functor he
  have hinv : e.inverse = iso₀.inverse := by
    calc e.inverse
        = e.inverse ⋙ 𝟭 (LeftFracGroupoid C) := (CategoryTheory.Functor.comp_id _).symm
      _ = e.inverse ⋙ (iso₀.functor ⋙ iso₀.inverse) := by rw [iso₀.unit_eq]
      _ = (e.inverse ⋙ e.functor) ⋙ iso₀.inverse := by rw [hfun]; rfl
      _ = 𝟭 H ⋙ iso₀.inverse := by rw [e.counit_eq]
      _ = iso₀.inverse := CategoryTheory.Functor.id_comp _
  rcases e with ⟨f, g, u, c⟩
  change IsoCat.mk f g u c = iso₀
  rcases iso₀ with ⟨f', g', u', c'⟩
  dsimp only at hfun hinv
  subst hfun hinv
  rfl

end UniversalExtension

end InclusionAndUniqueness

/-! ### 3. The Groupoid `X × N × X`, `RWGroupoid`, and Characterization of $G(X, M)$ -/

section TripleAndRWGroupoids

/-- The trivial pair groupoid `X × G × X` for a set `X` and group `G`, with objects `X`,
morphisms `x ⟶ y` given by `G`, multiplication `(x, g, y)(y, h, z) = (x, gh, z)`, and inversion
`(x, g, y)⁻¹ = (y, g⁻¹, x)`. -/
@[ext]
structure TripleGroupoid (X : Type v) (G : Type w) : Type v where
  /-- Wrap a point of `X` as an object of `X × G × X`. -/
  ofX ::
  /-- Underlying point of `X`. -/
  toX : X

namespace TripleGroupoid

section Equiv

variable (X : Type v) (G : Type w)

/-- Canonical bijection between objects of `TripleGroupoid X G` and `X`. -/
def equivX : TripleGroupoid X G ≃ X where
  toFun := toX
  invFun := ofX
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `TripleGroupoid.equivX`. -/
theorem equivX_def : equivX X G = ⟨toX, ofX, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem equivX_apply (x : TripleGroupoid X G) : equivX X G x = x.toX := rfl

@[simp, grind =]
theorem equivX_symm_apply (x : X) : (equivX X G).symm x = ofX x := rfl

end Equiv

/-- Morphisms in `TripleGroupoid X G` from `x` to `y` are elements of `G`. -/
@[ext]
structure Hom {X : Type v} {G : Type w} (x y : TripleGroupoid X G) : Type w where
  /-- Group element labelling the triple `(x, g, y)`. -/
  g : G

/-- Groupoid structure on `TripleGroupoid X G` modeling `X × G × X`. -/
instance instGroupoid (X : Type v) (G : Type w) [Group G] : Groupoid.{w} (TripleGroupoid X G) where
  Hom x y := Hom x y
  id _ := ⟨1⟩
  comp f h := ⟨f.g * h.g⟩
  inv f := ⟨f.g⁻¹⟩
  id_comp f := Hom.ext (one_mul f.g)
  comp_id f := Hom.ext (mul_one f.g)
  assoc f h k := Hom.ext (mul_assoc f.g h.g k.g)
  inv_comp f := Hom.ext (inv_mul_cancel f.g)
  comp_inv f := Hom.ext (mul_inv_cancel f.g)

@[simp, grind =]
theorem id_g {X : Type v} {G : Type w} [Group G] (x : TripleGroupoid X G) :
    (𝟙 x : x ⟶ x).g = 1 := rfl

@[simp, grind =]
theorem comp_g {X : Type v} {G : Type w} [Group G] {x y z : TripleGroupoid X G}
    (f : x ⟶ y) (h : y ⟶ z) : (f ≫ h).g = f.g * h.g := rfl

@[simp, grind =]
theorem inv_g {X : Type v} {G : Type w} [Group G] {x y : TripleGroupoid X G}
    (f : x ⟶ y) : (inv f).g = f.g⁻¹ :=
  (congrArg Hom.g (Groupoid.inv_eq_inv f)).symm

/-- Canonical bijection between total arrows of `TripleGroupoid X G` and `X × G × X`. -/
def totalEquiv (X : Type v) (G : Type w) [Group G] :
    Quiver.Total (TripleGroupoid X G) ≃ X × G × X where
  toFun a := (a.left.toX, a.hom.g, a.right.toX)
  invFun t := ⟨ofX t.1, ofX t.2.2, ⟨t.2.1⟩⟩
  left_inv a := by cases a; rfl
  right_inv _ := rfl

@[simp, grind =]
theorem totalEquiv_apply {X : Type v} {G : Type w} [Group G]
    (a : Quiver.Total (TripleGroupoid X G)) :
    totalEquiv X G a = (a.left.toX, a.hom.g, a.right.toX) := rfl

@[simp, grind =]
theorem totalEquiv_symm_apply {X : Type v} {G : Type w} [Group G] (t : X × G × X) :
    (totalEquiv X G).symm t = ⟨ofX t.1, ofX t.2.2, ⟨t.2.1⟩⟩ := rfl

end TripleGroupoid

/-- The subset of triples `(x, q, y) ∈ X × N × X` such that `q = φ m * (φ n)⁻¹` for some
`m, n : M` with `x · m` and `y · n` defined and equal. -/
def rwTotalSet {X : Type v} {M : Type u} [Monoid M] (P : PartialOp X M)
    {N : Type w} [Group N] (φ : M →* N) : Set (X × N × X) :=
  {t | ∃ m n : M, φ m * (φ n)⁻¹ = t.2.1 ∧
    ∃ hm : P.dom t.1 m, ∃ hn : P.dom t.2.2 n, P.act t.1 m hm = P.act t.2.2 n hn}

/-- Definitional unfolding of `rwTotalSet`. -/
theorem rwTotalSet_def {X : Type v} {M : Type u} [Monoid M] (P : PartialOp X M)
    {N : Type w} [Group N] (φ : M →* N) :
    rwTotalSet P φ =
      {t | ∃ m n : M, φ m * (φ n)⁻¹ = t.2.1 ∧
        ∃ hm : P.dom t.1 m, ∃ hn : P.dom t.2.2 n, P.act t.1 m hm = P.act t.2.2 n hn} := rfl

@[simp, grind =]
theorem mem_rwTotalSet {X : Type v} {M : Type u} [Monoid M] (P : PartialOp X M)
    {N : Type w} [Group N] (φ : M →* N) (t : X × N × X) :
    t ∈ rwTotalSet P φ ↔
      ∃ m n : M, φ m * (φ n)⁻¹ = t.2.1 ∧
        ∃ hm : P.dom t.1 m, ∃ hn : P.dom t.2.2 n, P.act t.1 m hm = P.act t.2.2 n hn := Iff.rfl

/-- Object wrapper for the Renault–Williams subgroupoid `RWGroupoid P φ ⊆ X × N × X` attached to
a partial operation `P : PartialOp X M` and monoid homomorphism `φ : M →* N` into a group `N`. -/
@[ext]
structure RWGroupoid {X : Type v} {M : Type u} [Monoid M] (P : PartialOp X M)
    {N : Type w} [Group N] (φ : M →* N) : Type v where
  /-- Wrap a point of `X` as an object of `RWGroupoid P φ`. -/
  ofX ::
  /-- Underlying point of `X`. -/
  toX : X

namespace RWGroupoid

section Basic

variable {X : Type v} {M : Type u} [Monoid M] (P : PartialOp X M)
  {N : Type w} [Group N] (φ : M →* N)

/-- Canonical bijection between objects of `RWGroupoid P φ` and `X`. -/
def equivX : RWGroupoid P φ ≃ X where
  toFun := toX
  invFun := ofX
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `RWGroupoid.equivX`. -/
theorem equivX_def : equivX P φ = ⟨toX, ofX, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem equivX_apply (x : RWGroupoid P φ) : equivX P φ x = x.toX := rfl

@[simp, grind =]
theorem equivX_symm_apply (x : X) : (equivX P φ).symm x = ofX x := rfl

/-- Quiver structure on `RWGroupoid P φ`, with morphisms `x ⟶ y` given by group elements
`q : N` of the form `φ m * (φ n)⁻¹` such that `x · m = y · n`. -/
instance instQuiver : Quiver (RWGroupoid P φ) where
  Hom x y := {q : N // ∃ m n : M, φ m * (φ n)⁻¹ = q ∧
    ∃ hm : P.dom x.toX m, ∃ hn : P.dom y.toX n, P.act x.toX m hm = P.act y.toX n hn}

end Basic

section HomConstructors

variable {X : Type v} {M : Type u} [Monoid M] {P : PartialOp X M}
  {N : Type w} [Group N] {φ : M →* N}

/-- Extensionality for morphisms in `RWGroupoid P φ`. -/
@[ext]
theorem hom_ext {x y : RWGroupoid P φ} {f g : x ⟶ y} (h : f.1 = g.1) : f = g := Subtype.ext h

/-- Construct a morphism in `RWGroupoid P φ` from `m, n : M` with `x · m = y · n`. -/
def homMk {x y : RWGroupoid P φ} (m n : M)
    (hm : P.dom x.toX m) (hn : P.dom y.toX n)
    (hact : P.act x.toX m hm = P.act y.toX n hn) : x ⟶ y :=
  ⟨φ m * (φ n)⁻¹, m, n, rfl, hm, hn, hact⟩

@[simp, grind =]
theorem homMk_val {x y : RWGroupoid P φ} (m n : M)
    (hm : P.dom x.toX m) (hn : P.dom y.toX n)
    (hact : P.act x.toX m hm = P.act y.toX n hn) :
    (homMk (φ := φ) m n hm hn hact).1 = φ m * (φ n)⁻¹ := rfl

end HomConstructors

section GroupoidStructure

variable {X : Type v} {M : Type u} [Monoid M] (P : PartialOp X M)
  [P.IsStronglyPartialAction] [P.IsDirectedPartialAction]
  {N : Type w} [Group N] (φ : M →* N)

private theorem comp_mem_aux {x y z : X} (f g : N)
    (hf : ∃ m n : M, φ m * (φ n)⁻¹ = f ∧
      ∃ hm : P.dom x m, ∃ hn : P.dom y n, P.act x m hm = P.act y n hn)
    (hg : ∃ p q : M, φ p * (φ q)⁻¹ = g ∧
      ∃ hp : P.dom y p, ∃ hq : P.dom z q, P.act y p hp = P.act z q hq) :
    ∃ m' q' : M, φ m' * (φ q')⁻¹ = f * g ∧
      ∃ hm' : P.dom x m', ∃ hq' : P.dom z q', P.act x m' hm' = P.act z q' hq' := by
  obtain ⟨m, n, hmn, hm, hn, hxy⟩ := hf
  obtain ⟨p, q, hpq, hp, hq, hyz⟩ := hg
  obtain ⟨a, b, hnab, hdom⟩ :=
    PartialOp.IsDirectedPartialAction.exists_directed (P := P) n p ⟨y, hn, hp⟩
  have hna : P.dom y (n * a) := by rw [← P.mem_domSet, ← hdom]; exact ⟨hn, hp⟩
  have hpb : P.dom y (p * b) := hnab ▸ hna
  have ha : P.dom (P.act y n hn) a := P.dom_right_of_dom_mul hna
  have hb : P.dom (P.act y p hp) b := P.dom_right_of_dom_mul hpb
  have ha' : P.dom (P.act x m hm) a := hxy ▸ ha
  have hb' : P.dom (P.act z q hq) b := hyz ▸ hb
  refine ⟨m * a, q * b, ?_, PartialOp.IsPartialAction.dom_mul hm ha',
    PartialOp.IsPartialAction.dom_mul hq hb', ?_⟩
  · have hφ : (φ n)⁻¹ * φ p = φ a * (φ b)⁻¹ := by
      have hφnp : φ n * φ a = φ p * φ b := by simpa only [map_mul] using congrArg φ hnab
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hφnp, mul_assoc, mul_inv_cancel, mul_one]
    calc φ (m * a) * (φ (q * b))⁻¹
        = φ m * (φ a * (φ b)⁻¹) * (φ q)⁻¹ := by rw [map_mul, map_mul, mul_inv_rev]; simp [mul_assoc]
      _ = (φ m * (φ n)⁻¹) * (φ p * (φ q)⁻¹) := by rw [← hφ]; simp only [mul_assoc]
      _ = f * g := by rw [hmn, hpq]
  · calc P.act x (m * a) (PartialOp.IsPartialAction.dom_mul hm ha')
        = P.act (P.act x m hm) a ha' := PartialOp.IsPartialAction.act_mul hm ha'
      _ = P.act (P.act y n hn) a ha := PartialOp.act_congr hxy rfl ha' ha
      _ = P.act y (n * a) hna := (PartialOp.IsPartialAction.act_mul hn ha).symm
      _ = P.act y (p * b) hpb := PartialOp.act_congr rfl hnab hna hpb
      _ = P.act (P.act y p hp) b hb := PartialOp.IsPartialAction.act_mul hp hb
      _ = P.act (P.act z q hq) b hb' := PartialOp.act_congr hyz rfl hb hb'
      _ = P.act z (q * b) (PartialOp.IsPartialAction.dom_mul hq hb') :=
          (PartialOp.IsPartialAction.act_mul hq hb').symm

/-- `RWGroupoid P φ` is a groupoid whenever `P` is a directed strongly partial action. -/
instance instGroupoid : Groupoid.{w} (RWGroupoid P φ) where
  id x := ⟨1, 1, 1, by simp, P.dom_one x.toX, P.dom_one x.toX, by simp⟩
  comp {x y z} f g := ⟨f.1 * g.1, by exact comp_mem_aux P φ f.1 g.1 f.2 g.2⟩
  inv {x y} f := by
    refine ⟨f.1⁻¹, ?_⟩
    obtain ⟨m, n, hmn, hm, hn, hact⟩ := f.2
    exact ⟨n, m, by rw [← hmn, mul_inv_rev, inv_inv], hn, hm, hact.symm⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)
  inv_comp f := Subtype.ext (inv_mul_cancel f.1)
  comp_inv f := Subtype.ext (mul_inv_cancel f.1)

@[simp, grind =]
theorem id_val (x : RWGroupoid P φ) : (𝟙 x : x ⟶ x).1 = 1 := rfl

@[simp, grind =]
theorem comp_val {x y z : RWGroupoid P φ} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).1 = f.1 * g.1 := rfl

@[simp, grind =]
theorem inv_val {x y : RWGroupoid P φ} (f : x ⟶ y) :
    (inv f).1 = f.1⁻¹ :=
  (congrArg Subtype.val (Groupoid.inv_eq_inv f)).symm

end GroupoidStructure

section Subgroupoid

variable {X : Type v} {M : Type u} [Monoid M] (P : PartialOp X M)
  {N : Type w} [Group N] (φ : M →* N)

/-- Canonical bijection between total arrows of `RWGroupoid P φ` and `rwTotalSet P φ`. -/
def totalEquiv : Quiver.Total (RWGroupoid P φ) ≃ rwTotalSet P φ where
  toFun a := ⟨(a.left.toX, a.hom.1, a.right.toX), a.hom.2⟩
  invFun t := ⟨ofX t.1.1, ofX t.1.2.2, ⟨t.1.2.1, t.2⟩⟩
  left_inv a := by cases a; rfl
  right_inv t := by rcases t with ⟨⟨x, q, y⟩, ht⟩; rfl

@[simp, grind =]
theorem totalEquiv_apply (a : Quiver.Total (RWGroupoid P φ)) :
    (totalEquiv P φ a).1 = (a.left.toX, a.hom.1, a.right.toX) := rfl

/-- Inclusion functor exhibiting `RWGroupoid P φ` as a wide subgroupoid of `TripleGroupoid X N`
(`X × N × X`). -/
def rwGroupoidToTripleGroupoid [P.IsStronglyPartialAction] [P.IsDirectedPartialAction] :
    RWGroupoid P φ ⥤ TripleGroupoid X N where
  obj x := TripleGroupoid.ofX x.toX
  map f := ⟨f.1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp, grind =]
theorem rwGroupoidToTripleGroupoid_obj [P.IsStronglyPartialAction] [P.IsDirectedPartialAction]
    (x : RWGroupoid P φ) :
    (rwGroupoidToTripleGroupoid P φ).obj x = TripleGroupoid.ofX x.toX := rfl

@[simp, grind =]
theorem rwGroupoidToTripleGroupoid_map_g [P.IsStronglyPartialAction] [P.IsDirectedPartialAction]
    {x y : RWGroupoid P φ} (f : x ⟶ y) :
    ((rwGroupoidToTripleGroupoid P φ).map f).g = f.1 := rfl

/-- `rwGroupoidToTripleGroupoid P φ` is faithful. -/
instance instFaithfulRwGroupoidToTripleGroupoid
    [P.IsStronglyPartialAction] [P.IsDirectedPartialAction] :
    (rwGroupoidToTripleGroupoid P φ).Faithful where
  map_injective h := Subtype.ext (congrArg TripleGroupoid.Hom.g h)

/-- `rwGroupoidToTripleGroupoid P φ` is bijective on objects. -/
theorem rwGroupoidToTripleGroupoid_obj_bijective
    [P.IsStronglyPartialAction] [P.IsDirectedPartialAction] :
    (rwGroupoidToTripleGroupoid P φ).obj.Bijective :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun x ↦ RWGroupoid.ofX x.toX, fun _ ↦ rfl, fun _ ↦ rfl⟩

end Subgroupoid

end RWGroupoid

end TripleAndRWGroupoids

/-! ### 4. Isomorphism of the Groupoid of Fractions with $\mathscr{G}$ -/

section RWGroupoidIsomorphism

/-- If `M` embeds into a group `N` via an injective monoid homomorphism `φ : M →* N`, then `M`
is a cancellative monoid. -/
theorem isCancelMul_of_injective_monoidHom {M : Type u} {N : Type w} [Monoid M] [Group N]
    (φ : M →* N) (hφ : Function.Injective φ) : IsCancelMul M where
  mul_left_cancel _ _ _ h := hφ (mul_left_cancel (by simpa only [map_mul] using congrArg φ h))
  mul_right_cancel _ _ _ h := hφ (mul_right_cancel (by simpa only [map_mul] using congrArg φ h))

/-- When `M` embeds into a group `N` and acts partially on `X`, the category `PartialActionCat P`
is cancellative. -/
theorem isCancellativeCategory_of_injective_monoidHom {X : Type v} {M : Type u} {N : Type w}
    [Monoid M] [Group N] (P : PartialOp X M) [P.IsPartialAction]
    (φ : M →* N) (hφ : Function.Injective φ) :
    IsCancellativeCategory (PartialActionCat P) :=
  @isCancellativeCategory_of_isCancelMul _ _ _ _ _ (isCancelMul_of_injective_monoidHom φ hφ)

variable {X : Type v} {M : Type u} [Monoid M] (P : PartialOp X M)
  [P.IsStronglyPartialAction] [P.IsDirectedPartialAction]
  {N : Type w} [Group N] (φ : M →* N)

/-- The canonical functor `θ : PartialActionCat P ⥤ RWGroupoid P φ` sending an object `x` to
`RWGroupoid.ofX x.toX` and a triple `(x, m, y)` to `(x, φ m, y)`. -/
def partialActionToRWGroupoid : PartialActionCat P ⥤ RWGroupoid P φ where
  obj x := RWGroupoid.ofX x.toX
  map {x y} f :=
    ⟨φ f.m, f.m, 1, by simp, f.act_eq.1, P.dom_one y.toX,
      f.act_eq.2.trans (P.act_one y.toX).symm⟩
  map_id _ := Subtype.ext (map_one φ)
  map_comp f g := Subtype.ext (map_mul φ f.m g.m)

@[simp, grind =]
theorem partialActionToRWGroupoid_obj (x : PartialActionCat P) :
    (partialActionToRWGroupoid P φ).obj x = RWGroupoid.ofX x.toX :=
  rfl

@[simp, grind =]
theorem partialActionToRWGroupoid_map_val {x y : PartialActionCat P} (f : x ⟶ y) :
    ((partialActionToRWGroupoid P φ).map f).1 = φ f.m :=
  rfl

/-- When `φ : M →* N` is injective, `partialActionToRWGroupoid P φ` is faithful. -/
theorem partialActionToRWGroupoid_faithful (hφ : Function.Injective φ) :
    (partialActionToRWGroupoid P φ).Faithful :=
  ⟨fun h ↦ PartialActionCat.hom_ext (hφ (congrArg Subtype.val h))⟩

/-- `partialActionToRWGroupoid P φ` is bijective on objects, making `C(X, M)` a wide
subcategory of `RWGroupoid P φ`. -/
theorem partialActionToRWGroupoid_obj_bijective :
    (partialActionToRWGroupoid P φ).obj.Bijective :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun x ↦ PartialActionCat.ofX x.toX, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Every morphism in `RWGroupoid P φ` factors as `θ(x) ≫ θ(y)⁻¹` for morphisms `x, y` in
`PartialActionCat P`. -/
theorem exists_partialActionToRWGroupoid_comp_inv {X₁ X₂ : PartialActionCat P}
    (h : (partialActionToRWGroupoid P φ).obj X₁ ⟶ (partialActionToRWGroupoid P φ).obj X₂) :
    ∃ (Z : PartialActionCat P) (x : X₁ ⟶ Z) (y : X₂ ⟶ Z),
      h = (partialActionToRWGroupoid P φ).map x ≫
        inv ((partialActionToRWGroupoid P φ).map y) := by
  obtain ⟨q, m, n, hq, hm, hn, hact⟩ := h
  change P.dom X₁.toX m at hm
  change P.dom X₂.toX n at hn
  change P.act X₁.toX m hm = P.act X₂.toX n hn at hact
  refine ⟨PartialActionCat.ofX (P.act X₁.toX m hm),
    PartialActionCat.homOf X₁ m hm,
    PartialActionCat.homMk n hn hact.symm, Subtype.ext ?_⟩
  rw [RWGroupoid.comp_val, RWGroupoid.inv_val, partialActionToRWGroupoid_map_val,
    partialActionToRWGroupoid_map_val, PartialActionCat.homOf_m, PartialActionCat.homMk_m]
  exact hq.symm

/-- When `φ : M →* N` is injective, `partialActionToRWGroupoid P φ` exhibits `RWGroupoid P φ` as
a groupoid of fractions of `PartialActionCat P`. -/
theorem isGroupoidOfFractions_partialActionToRWGroupoid (hφ : Function.Injective φ) :
    IsGroupoidOfFractions (partialActionToRWGroupoid P φ) :=
  ⟨partialActionToRWGroupoid_faithful P φ hφ,
    partialActionToRWGroupoid_obj_bijective P φ,
    fun h ↦ exists_partialActionToRWGroupoid_comp_inv P φ h⟩

/-- Explicit isomorphism of categories between the groupoid of fractions
`LeftFracGroupoid (PartialActionCat P)` and `RWGroupoid P φ` when `P` is a directed strongly
partial action and `φ : M →* N` is an injective monoid homomorphism into a group `N`. -/
noncomputable def rwGroupoidIsoCat (hφ : Function.Injective φ) :
    @IsoCat (LeftFracGroupoid (PartialActionCat P)) (RWGroupoid P φ)
      (@Groupoid.toCategory _
        (@LeftFracGroupoid.instGroupoid (PartialActionCat P) _ _
          (isCancellativeCategory_of_injective_monoidHom P φ hφ)))
      _ :=
  let _ : IsCancellativeCategory (PartialActionCat P) :=
    isCancellativeCategory_of_injective_monoidHom P φ hφ
  let _ : (partialActionToRWGroupoid P φ).Faithful :=
    partialActionToRWGroupoid_faithful P φ hφ
  isoCatOfGroupoidOfFractions (partialActionToRWGroupoid P φ)
    (partialActionToRWGroupoid_obj_bijective P φ)
    (exists_partialActionToRWGroupoid_comp_inv P φ)

/-- `rwGroupoidIsoCat` commutes with `leftFracInclusion (PartialActionCat P)` and
`partialActionToRWGroupoid P φ`. -/
theorem leftFracInclusion_comp_rwGroupoidIsoCat_functor (hφ : Function.Injective φ) :
    @CategoryTheory.Functor.comp (PartialActionCat P) _
        (LeftFracGroupoid (PartialActionCat P))
        (@Groupoid.toCategory _
          (@LeftFracGroupoid.instGroupoid (PartialActionCat P) _ _
            (isCancellativeCategory_of_injective_monoidHom P φ hφ)))
        (RWGroupoid P φ) _
        (@leftFracInclusion (PartialActionCat P) _ _
          (isCancellativeCategory_of_injective_monoidHom P φ hφ))
        (@IsoCat.functor (LeftFracGroupoid (PartialActionCat P)) (RWGroupoid P φ)
          (@Groupoid.toCategory _
            (@LeftFracGroupoid.instGroupoid (PartialActionCat P) _ _
              (isCancellativeCategory_of_injective_monoidHom P φ hφ)))
          _ (rwGroupoidIsoCat P φ hφ)) =
      partialActionToRWGroupoid P φ :=
  let _ : IsCancellativeCategory (PartialActionCat P) :=
    isCancellativeCategory_of_injective_monoidHom P φ hφ
  let _ : (partialActionToRWGroupoid P φ).Faithful :=
    partialActionToRWGroupoid_faithful P φ hφ
  leftFracInclusion_comp_isoCatOfGroupoidOfFractions_functor
    (partialActionToRWGroupoid P φ)
    (partialActionToRWGroupoid_obj_bijective P φ)
    (exists_partialActionToRWGroupoid_comp_inv P φ)

end RWGroupoidIsomorphism

/-! ### 5. Non-Degenerate Concrete Instantiations -/

section Witnesses

/-- Canonical embedding of `Multiplicative ℕ` into `Multiplicative ℤ`. -/
def natToIntMultHom : Multiplicative ℕ →* Multiplicative ℤ where
  toFun n := Multiplicative.ofAdd ((Multiplicative.toAdd n : ℕ) : ℤ)
  map_one' := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_mul, Int.natCast_add]

/-- Definitional unfolding of `natToIntMultHom`. -/
theorem natToIntMultHom_def (n : Multiplicative ℕ) :
    natToIntMultHom n = Multiplicative.ofAdd ((Multiplicative.toAdd n : ℕ) : ℤ) :=
  rfl

@[simp, grind =]
theorem natToIntMultHom_apply (n : Multiplicative ℕ) :
    natToIntMultHom n = Multiplicative.ofAdd ((Multiplicative.toAdd n : ℕ) : ℤ) :=
  rfl

/-- `natToIntMultHom : Multiplicative ℕ →* Multiplicative ℤ` is injective. -/
theorem natToIntMultHom_injective : Function.Injective natToIntMultHom := by
  intro a b h
  apply Multiplicative.toAdd.injective
  have h' : ((Multiplicative.toAdd a : ℕ) : ℤ) = ((Multiplicative.toAdd b : ℕ) : ℤ) := by
    simpa only [natToIntMultHom_apply, toAdd_ofAdd] using congrArg Multiplicative.toAdd h
  exact Nat.cast_injective h'

/-- Concrete groupoid-of-fractions isomorphism for the global binary shift action
`shiftPartialOp` (`C(ℕ → Bool, Multiplicative ℕ) ≅ RWGroupoid` inside `(ℕ → Bool) × ℤ ×
(ℕ → Bool)`), together with a nontrivial arrow witness shifting the parity sequence by `-1`. -/
theorem shiftPartialOp_rwGroupoid_witness :
    Nonempty (IsoCat (LeftFracGroupoid (PartialActionCat shiftPartialOp))
      (RWGroupoid shiftPartialOp natToIntMultHom)) ∧
    let x : ℕ → Bool := fun k ↦ decide (k % 2 = 0)
    let y : ℕ → Bool := fun k ↦ decide ((k + 1) % 2 = 0)
    ∃ f : RWGroupoid.ofX x ⟶ (RWGroupoid.ofX y : RWGroupoid shiftPartialOp natToIntMultHom),
      f.1 = Multiplicative.ofAdd (-1 : ℤ) := by
  refine ⟨⟨rwGroupoidIsoCat shiftPartialOp natToIntMultHom natToIntMultHom_injective⟩, ?_⟩
  let x : ℕ → Bool := fun k ↦ decide (k % 2 = 0)
  let y : ℕ → Bool := fun k ↦ decide ((k + 1) % 2 = 0)
  let f : RWGroupoid.ofX x ⟶ (RWGroupoid.ofX y : RWGroupoid shiftPartialOp natToIntMultHom) :=
    RWGroupoid.homMk (φ := natToIntMultHom) 1 (Multiplicative.ofAdd 1) trivial trivial (by
      ext k
      change x (Multiplicative.toAdd (1 : Multiplicative ℕ) + k) =
        y (Multiplicative.toAdd (Multiplicative.ofAdd 1) + k)
      dsimp only [x, y]
      simp only [toAdd_one, zero_add, toAdd_ofAdd, decide_eq_decide]
      exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩)
  refine ⟨f, ?_⟩
  apply Multiplicative.toAdd.injective
  change Multiplicative.toAdd
    (natToIntMultHom 1 * (natToIntMultHom (Multiplicative.ofAdd 1))⁻¹) = -1
  simp

/-- Concrete groupoid-of-fractions isomorphism for the non-global directed strongly partial
subtraction action `subPartialOp` on `ℕ`, together with a nontrivial non-identity arrow
`3 ⟶ 5` labelled by `0 - 2 = -2` (`3 - 0 = 5 - 2`). -/
theorem subPartialOp_rwGroupoid_witness :
    Nonempty (IsoCat (LeftFracGroupoid (PartialActionCat subPartialOp))
      (RWGroupoid subPartialOp natToIntMultHom)) ∧
    ∃ f : RWGroupoid.ofX 3 ⟶ (RWGroupoid.ofX 5 : RWGroupoid subPartialOp natToIntMultHom),
      f.1 = Multiplicative.ofAdd (-2 : ℤ) ∧
      f.1 ≠ (𝟙 (RWGroupoid.ofX 3 : RWGroupoid subPartialOp natToIntMultHom) :
        RWGroupoid.ofX 3 ⟶ RWGroupoid.ofX 3).1 := by
  refine ⟨⟨rwGroupoidIsoCat subPartialOp natToIntMultHom natToIntMultHom_injective⟩, ?_⟩
  let f : RWGroupoid.ofX 3 ⟶ (RWGroupoid.ofX 5 : RWGroupoid subPartialOp natToIntMultHom) :=
    RWGroupoid.homMk (φ := natToIntMultHom) 1 (Multiplicative.ofAdd 2)
      (by simp) (by simp) (by simp)
  refine ⟨f, ?_, ?_⟩
  · apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd
      (natToIntMultHom 1 * (natToIntMultHom (Multiplicative.ofAdd 2))⁻¹) = -2
    simp
  · intro h
    have h' := congrArg Multiplicative.toAdd h
    change Multiplicative.toAdd
      (natToIntMultHom 1 * (natToIntMultHom (Multiplicative.ofAdd 2))⁻¹) =
      Multiplicative.toAdd (1 : Multiplicative ℤ) at h'
    simp at h'

end Witnesses

end Papers.arxiv_2609_34813
