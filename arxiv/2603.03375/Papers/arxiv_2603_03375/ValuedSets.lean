module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Wegmann, "The Theory behind UMAP?",
   arXiv:2603.03375 (v1), https://arxiv.org/abs/2603.03375v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Papers.arxiv_2603_03375.LocalesAndSheaves

/-!
# Valued Sets (Sections 3.1–3.2)

Formalizes Sections 3.1–3.2 of David Wegmann, *"The Theory behind UMAP?"* (`arXiv:2603.03375v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `CValCat`, `CFuzCat`, `CNSetCat`, `cvalFunctorOfLocaleIso`, `classicalFuzzyNormIso`: classical
  `L`-valued, fuzzy, and normed sets and isomorphism under `-log`.
* `IsValuedSet`, `ValCat`, `FuzCat`, `NSetCat`, `valEquivValNoBot`, `mValFunctor`, `exactLevel`,
  `trueLevel`, `liftToTrueLevel`, `cValFunctor`, `equivCValVal`, `fuzzyNormIso`: sheaf-valued sets,
  Barr's functor `M`, exact-level converse functor `C`, and categorical equivalence `CVal ≌ Val`.

## Source correspondence

* `Def:ClassicalValSets`, `Def:ClassicalValSetsSpecialCases`, `Def:IsoCVal`,
  `Cor:ClassicalFuzzyNormIso` (`sections/ValuedSets.tex:18–98`)
* `Def:M`, `Example:MActsOnFuzzy`, `Def:SheafValuedSets`, `Cor:M`, `Rem:SheafValuedSets`,
  `Def:^=`, `Def:mu`, `Def:C`, `Thm:EquivCM`, `Def:SheafValSetsSpecialCases`, `Cor:FuzzyNormIso`
  (`sections/ValuedSets.tex:99–445`)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03375

open CategoryTheory Opposite Order
open scoped NNReal ENNReal

universe u v w

noncomputable section

/-- Local instance witnessing `0 ≤ (1 : ℝ)` for `Set.Icc` complete-lattice instances on
`unitInterval`. -/
local instance instFactZeroLeOneValuedSets : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-! ### Section 3.1: Classical Valued Sets -/

/-- A classical `(L, ≤)`-valued set `(X, μ_X)` consists of an underlying type `X` equipped with
a non-bottom membership map `μ_X : X → L_{≠ ⊥}` (`Def:ClassicalValSets`). -/
@[ext]
structure CValCat (L : Type u) [PartialOrder L] [OrderBot L] : Type (max u (v + 1)) where
  /-- Underlying carrier type `X`. -/
  carrier : Type v
  /-- Non-bottom value map `μ_X : X → L_{≠ ⊥}`. -/
  val : carrier → NonBot L

/-- A morphism `f : (X, μ_X) → (Y, μ_Y)` of classical `L`-valued sets is a map `f : X → Y`
satisfying `μ_X(x) ≤ μ_Y(f(x))` for all `x : X` (`Def:ClassicalValSets`). -/
@[ext]
structure CValHom {L : Type u} [PartialOrder L] [OrderBot L]
    (X Y : CValCat.{u, v} L) : Type v where
  /-- Underlying function `X → Y`. -/
  toFun : X.carrier → Y.carrier
  /-- Compatibility with values: `μ_X(x) ≤ μ_Y(f(x))`. -/
  val_le' : ∀ x : X.carrier, X.val x ≤ Y.val (toFun x)

/-- Function-coercion instance for `CValHom`. -/
instance instFunLikeCValHom {L : Type u} [PartialOrder L] [OrderBot L]
    (X Y : CValCat.{u, v} L) : FunLike (CValHom X Y) X.carrier Y.carrier where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; simp_all

/-- Category structure on `CValCat L` (`Def:ClassicalValSets`). -/
instance instCategoryCValCat {L : Type u} [PartialOrder L] [OrderBot L] :
    Category.{v} (CValCat.{u, v} L) where
  Hom X Y := CValHom X Y
  id X := ⟨id, fun _ ↦ le_rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun x ↦ (f.val_le' x).trans (g.val_le' (f.toFun x))⟩

/-- Concrete category structure on `CValCat L` over `CValCat.carrier`. -/
instance instConcreteCategoryCValCat {L : Type u} [PartialOrder L] [OrderBot L] :
    ConcreteCategory (CValCat.{u, v} L) CValHom where
  hom f := f
  ofHom f := f

/-- Any morphism `f : X ⟶ Y` in `CValCat L` satisfies `X.val x ≤ Y.val (f x)`. -/
theorem CValHom.val_le {L : Type u} [PartialOrder L] [OrderBot L]
    {X Y : CValCat.{u, v} L} (f : X ⟶ Y) (x : X.carrier) : X.val x ≤ Y.val (f x) := f.val_le' x

/-- Construct an isomorphism `X ≅ Y` in `CValCat L` from a value-preserving bijection. -/
def CValCat.isoMk {L : Type u} [PartialOrder L] [OrderBot L] {X Y : CValCat.{u, v} L}
    (e : X.carrier ≃ Y.carrier) (hval : ∀ x : X.carrier, Y.val (e x) = X.val x) : X ≅ Y where
  hom := ⟨e, fun x ↦ (hval x).symm.le⟩
  inv := ⟨e.symm, fun y ↦
    ((congrArg Y.val (e.apply_symm_apply y)).symm.trans (hval (e.symm y))).le⟩
  hom_inv_id := ConcreteCategory.hom_ext _ _ fun x ↦ e.symm_apply_apply x
  inv_hom_id := ConcreteCategory.hom_ext _ _ fun y ↦ e.apply_symm_apply y

/-- Equivalence between `NonBot unitInterval` and the half-open interval `(0, 1] ⊆ ℝ`. -/
def nonBotUnitIntervalEquivIoc : NonBot unitInterval ≃ Set.Ioc (0 : ℝ) 1 where
  toFun a := ⟨(a.1 : ℝ), lt_of_le_of_ne a.1.2.1 (unitInterval.coe_ne_zero.mpr a.2).symm, a.1.2.2⟩
  invFun x := ⟨⟨x.1, x.2.1.le, x.2.2⟩, fun h ↦ x.2.1.ne' (congrArg Subtype.val h)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

@[simp] theorem nonBotUnitIntervalEquivIoc_apply_coe (a : NonBot unitInterval) :
    ((nonBotUnitIntervalEquivIoc a : Set.Ioc (0 : ℝ) 1) : ℝ) = (a.1 : ℝ) := rfl
@[simp] theorem nonBotUnitIntervalEquivIoc_symm_apply_coe (x : Set.Ioc (0 : ℝ) 1) :
    ((nonBotUnitIntervalEquivIoc.symm x).1 : ℝ) = (x : ℝ) := rfl
theorem nonBotUnitIntervalEquivIoc_le_iff {a b : NonBot unitInterval} :
    a ≤ b ↔ nonBotUnitIntervalEquivIoc a ≤ nonBotUnitIntervalEquivIoc b := Iff.rfl

/-- Equivalence between `NonBot ENNRealᵒᵈ` and `ℝ≥0` (identifying `(0, ∞]ᵒᵈ` with `[0, ∞)`). -/
def nonBotENNRealDualEquivNNReal : NonBot ENNRealᵒᵈ ≃ ℝ≥0 where
  toFun a := (OrderDual.ofDual a.1).toNNReal
  invFun r := ⟨OrderDual.toDual (r : ENNReal), fun h ↦
    ENNReal.coe_ne_top (congrArg OrderDual.ofDual h)⟩
  left_inv a := Subtype.ext (OrderDual.ofDual_inj.mp
    (ENNReal.coe_toNNReal fun h ↦ a.2 (OrderDual.toDual_inj.mp h)))
  right_inv _ := by simp

@[simp] theorem nonBotENNRealDualEquivNNReal_coe (r : ℝ≥0) :
    nonBotENNRealDualEquivNNReal ⟨OrderDual.toDual (r : ENNReal),
      fun h ↦ ENNReal.coe_ne_top (congrArg OrderDual.ofDual h)⟩ = r := ENNReal.toNNReal_coe r
@[simp] theorem coe_nonBotENNRealDualEquivNNReal (a : NonBot ENNRealᵒᵈ) :
    ((nonBotENNRealDualEquivNNReal a : ℝ≥0) : ENNReal) = OrderDual.ofDual a.1 :=
  ENNReal.coe_toNNReal fun h ↦ a.2 (OrderDual.toDual_inj.mp h)
theorem nonBotENNRealDualEquivNNReal_le_iff {a b : NonBot ENNRealᵒᵈ} :
    a ≤ b ↔ nonBotENNRealDualEquivNNReal b ≤ nonBotENNRealDualEquivNNReal a := by
  have h : a ≤ b ↔ OrderDual.ofDual b.1 ≤ OrderDual.ofDual a.1 := Iff.rfl
  rw [h, ← coe_nonBotENNRealDualEquivNNReal a, ← coe_nonBotENNRealDualEquivNNReal b,
    ENNReal.coe_le_coe]

/-- Category of classical fuzzy sets `CFuz := CVal([0, 1], ≤)`
(`Def:ClassicalValSetsSpecialCases`). -/
abbrev CFuzCat : Type (v + 1) := CValCat.{0, v} unitInterval
/-- Category of classical normed sets `CNSet := CVal([0, ∞], ≥)`
(`Def:ClassicalValSetsSpecialCases`). -/
abbrev CNSetCat : Type (v + 1) := CValCat.{0, v} ENNRealᵒᵈ

/-- Construct a classical fuzzy set from a carrier `X` and a `(0, 1]`-valued membership map. -/
def CFuzCat.of (X : Type v) (μ : X → Set.Ioc (0 : ℝ) 1) : CFuzCat.{v} :=
  ⟨X, fun x ↦ nonBotUnitIntervalEquivIoc.symm (μ x)⟩
/-- Real membership strength `μ_X(x) ∈ (0, 1]` of an element `x` in a classical fuzzy set. -/
def CFuzCat.strength {X : CFuzCat.{v}} (x : X.carrier) : Set.Ioc (0 : ℝ) 1 :=
  nonBotUnitIntervalEquivIoc (X.val x)
/-- Construct a classical normed set from a carrier `X` and a `[0, ∞)`-valued norm map. -/
def CNSetCat.of (X : Type v) (norm : X → ℝ≥0) : CNSetCat.{v} :=
  ⟨X, fun x ↦ nonBotENNRealDualEquivNNReal.symm (norm x)⟩
/-- Norm `‖x‖_X ∈ ℝ≥0` of an element `x` in a classical normed set. -/
def CNSetCat.norm {X : CNSetCat.{v}} (x : X.carrier) : ℝ≥0 :=
  nonBotENNRealDualEquivNNReal (X.val x)

@[simp] theorem CFuzCat.strength_of (X : Type v) (μ : X → Set.Ioc (0 : ℝ) 1) (x : X) :
    CFuzCat.strength (X := CFuzCat.of X μ) x = μ x :=
  nonBotUnitIntervalEquivIoc.apply_symm_apply (μ x)
theorem CFuzCat.strength_def {X : CFuzCat.{v}} (x : X.carrier) :
    CFuzCat.strength x = nonBotUnitIntervalEquivIoc (X.val x) := rfl
@[simp] theorem CNSetCat.norm_of (X : Type v) (norm : X → ℝ≥0) (x : X) :
    CNSetCat.norm (X := CNSetCat.of X norm) x = norm x :=
  nonBotENNRealDualEquivNNReal.apply_symm_apply (norm x)
theorem CNSetCat.norm_def {X : CNSetCat.{v}} (x : X.carrier) :
    CNSetCat.norm x = nonBotENNRealDualEquivNNReal (X.val x) := rfl

/-- Morphism condition in `CFuzCat`: `μ_X(x) ≤ μ_Y(f(x))` in `(0, 1]`. -/
theorem cfuzHom_val_le_iff {X Y : CFuzCat.{v}} (f : X.carrier → Y.carrier) :
    (∀ x, X.val x ≤ Y.val (f x)) ↔
      ∀ x, (CFuzCat.strength x : ℝ) ≤ (CFuzCat.strength (X := Y) (f x) : ℝ) := by
  simp only [CFuzCat.strength, nonBotUnitIntervalEquivIoc_le_iff]; rfl

/-- Morphism condition in `CNSetCat`: `‖f(x)‖_Y ≤ ‖x‖_X` in `ℝ≥0`. -/
theorem cnsetHom_val_le_iff {X Y : CNSetCat.{v}} (f : X.carrier → Y.carrier) :
    (∀ x, X.val x ≤ Y.val (f x)) ↔
      ∀ x, CNSetCat.norm (X := Y) (f x) ≤ CNSetCat.norm x := by
  simp only [CNSetCat.norm, nonBotENNRealDualEquivNNReal_le_iff]

private theorem cvalHom_eq_of_rfl {L : Type u} [PartialOrder L] [OrderBot L]
    {X₁ X₂ Y₁ Y₂ : CValCat.{u, v} L} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (hcar : X₁.carrier = X₂.carrier)
    (hcarY : Y₁.carrier = Y₂.carrier)
    (hf : ∀ x : X₁.carrier, cast hcarY (f₁ x) = f₂ (cast hcar x)) :
    f₁ = eqToHom hX ≫ f₂ ≫ eqToHom hY.symm := by
  subst hX hY; apply ConcreteCategory.hom_ext; intro x; simpa using hf x

theorem localeIsoMapNonBot_mono {L L' : Locale.{u}} (φ : L ≅ L') :
    Monotone (localeIsoMapNonBot φ) := fun _ _ h ↦ localeHomFun_mono φ.hom h
@[simp] theorem localeIsoMapNonBot_id (L : Locale.{u}) (a : NonBot L) :
    localeIsoMapNonBot (Iso.refl L) a = a := rfl
@[simp] theorem localeIsoMapNonBot_comp {L₁ L₂ L₃ : Locale.{u}} (φ : L₁ ≅ L₂) (ψ : L₂ ≅ L₃)
    (a : NonBot L₃) :
    localeIsoMapNonBot (φ ≪≫ ψ) a = localeIsoMapNonBot φ (localeIsoMapNonBot ψ a) := rfl
@[simp] theorem localeIsoMapNonBot_symm_apply {L L' : Locale.{u}} (φ : L ≅ L') (a : NonBot L') :
    localeIsoMapNonBot φ.symm (localeIsoMapNonBot φ a) = a := by
  apply Subtype.ext; change localeHomFun φ.inv (localeHomFun φ.hom a.1) = a.1
  have h : localeHomFun (φ.inv ≫ φ.hom) a.1 = a.1 := by rw [φ.inv_hom_id]; rfl
  simpa only [localeHomFun_comp, FrameHom.comp_apply] using h
@[simp] theorem localeIsoMapNonBot_apply_symm {L L' : Locale.{u}} (φ : L ≅ L') (a : NonBot L) :
    localeIsoMapNonBot φ (localeIsoMapNonBot φ.symm a) = a :=
  localeIsoMapNonBot_symm_apply φ.symm a

/-- Functor `CVal(φ) : CVal(L') ⥤ CVal(L)` induced by a locale isomorphism `φ : L ≅ L'`
(`Def:IsoCVal`). -/
def cvalFunctorOfLocaleIso {L L' : Locale.{u}} (φ : L ≅ L') :
    CValCat.{u, v} L' ⥤ CValCat.{u, v} L where
  obj X := ⟨X.carrier, localeIsoMapNonBot φ ∘ X.val⟩
  map f := ⟨f.toFun, fun x ↦ localeIsoMapNonBot_mono φ (f.val_le' x)⟩

@[simp] theorem cvalFunctorOfLocaleIso_obj_carrier {L L' : Locale.{u}} (φ : L ≅ L')
    (X : CValCat.{u, v} L') : ((cvalFunctorOfLocaleIso φ).obj X).carrier = X.carrier := rfl
@[simp] theorem cvalFunctorOfLocaleIso_obj_val {L L' : Locale.{u}} (φ : L ≅ L')
    (X : CValCat.{u, v} L') (x : X.carrier) :
    ((cvalFunctorOfLocaleIso φ).obj X).val x = localeIsoMapNonBot φ (X.val x) := rfl
theorem cvalFunctorOfLocaleIso_map_apply {L L' : Locale.{u}} (φ : L ≅ L')
    {X Y : CValCat.{u, v} L'} (f : X ⟶ Y) (x : X.carrier) :
    ((cvalFunctorOfLocaleIso φ).map f) x = f x := rfl

theorem cvalFunctorOfLocaleIso_comp_symm {L L' : Locale.{u}} (φ : L ≅ L') :
    cvalFunctorOfLocaleIso.{u, v} φ ⋙ cvalFunctorOfLocaleIso.{u, v} φ.symm =
      𝟭 (CValCat.{u, v} L') := by
  have hobj (X : CValCat.{u, v} L') :
      ((cvalFunctorOfLocaleIso φ ⋙ cvalFunctorOfLocaleIso φ.symm).obj X) = X := by
    cases X with | mk carrier val =>
      exact congrArg (CValCat.mk carrier) (funext fun x ↦ localeIsoMapNonBot_symm_apply φ (val x))
  refine CategoryTheory.Functor.ext hobj fun {X Y} f ↦
    cvalHom_eq_of_rfl (hobj X) (hobj Y) _ f rfl rfl fun _ ↦ rfl

/-- Isomorphism `Cat.of (CVal(L')) ≅ Cat.of (CVal(L))` induced by `φ : L ≅ L'` (`Def:IsoCVal`). -/
def cvalCatIsoOfLocaleIso {L L' : Locale.{u}} (φ : L ≅ L') :
    Cat.of (CValCat.{u, v} L') ≅ Cat.of (CValCat.{u, v} L) where
  hom := (cvalFunctorOfLocaleIso.{u, v} φ).toCatHom
  inv := (cvalFunctorOfLocaleIso.{u, v} φ.symm).toCatHom
  hom_inv_id := congrArg Functor.toCatHom (cvalFunctorOfLocaleIso_comp_symm φ)
  inv_hom_id := congrArg Functor.toCatHom (cvalFunctorOfLocaleIso_comp_symm φ.symm)

/-- Equivalence `CVal(L') ≌ CVal(L)` induced by a locale isomorphism `φ : L ≅ L'`
(`Def:IsoCVal`). -/
def cvalEquivOfLocaleIso {L L' : Locale.{u}} (φ : L ≅ L') :
    CValCat.{u, v} L' ≌ CValCat.{u, v} L := Cat.equivOfIso (cvalCatIsoOfLocaleIso φ)

/-- Isomorphism `Cat.of CFuzCat ≅ Cat.of CNSetCat` between classical fuzzy sets and classical
normed sets induced by `negLogDualLocaleIso` (`Cor:ClassicalFuzzyNormIso`). -/
def classicalFuzzyNormIso : Cat.of CFuzCat.{v} ≅ Cat.of CNSetCat.{v} :=
  cvalCatIsoOfLocaleIso.{0, v} negLogDualLocaleIso
/-- Equivalence `CFuzCat ≌ CNSetCat` induced by `classicalFuzzyNormIso`
(`Cor:ClassicalFuzzyNormIso`). -/
def classicalFuzzyNormEquiv : CFuzCat.{v} ≌ CNSetCat.{v} := Cat.equivOfIso classicalFuzzyNormIso

/-- Under `classicalFuzzyNormIso`, a classical fuzzy set `(X, μ)` maps to the classical normed set
with norm `‖x‖ = -log(μ(x))` (`Cor:ClassicalFuzzyNormIso`). -/
theorem classicalFuzzyNormIso_hom_norm (X : CFuzCat.{v}) (x : X.carrier) :
    (CNSetCat.norm (X := classicalFuzzyNormIso.hom.toFunctor.obj X) x : ℝ) =
      -Real.log (CFuzCat.strength x : ℝ) := by
  have hx : 0 < (X.val x).1 := unitInterval.coe_pos.mp
    (lt_of_le_of_ne (X.val x).1.2.1 (unitInterval.coe_ne_zero.mpr (X.val x).2).symm)
  have hlog : 0 ≤ -Real.log ((X.val x).1 : ℝ) :=
    neg_nonneg.mpr (Real.log_nonpos (X.val x).1.2.1 (X.val x).1.2.2)
  change ((OrderDual.ofDual (negLogDualOrderIso (X.val x).1)).toNNReal : ℝ) =
    -Real.log ((X.val x).1 : ℝ)
  rw [negLogDualOrderIso_apply_of_pos hx, OrderDual.ofDual_toDual]
  have h := congrArg ENNReal.toReal
    (ENNReal.coe_toNNReal (ENNReal.ofReal_ne_top (r := -Real.log (X.val x).1)))
  rwa [ENNReal.toReal_ofReal hlog] at h

/-- Under `classicalFuzzyNormIso.inv`, a classical normed set `(X, ‖·‖)` maps to the classical
fuzzy set with membership strength `exp(-‖x‖)` (`Cor:ClassicalFuzzyNormIso`). -/
theorem classicalFuzzyNormIso_inv_strength (X : CNSetCat.{v}) (x : X.carrier) :
    (CFuzCat.strength (X := classicalFuzzyNormIso.inv.toFunctor.obj X) x : ℝ) =
      Real.exp (-((CNSetCat.norm x : ℝ≥0) : ℝ)) := by
  change (negLogDualOrderIso.symm (X.val x).1 : ℝ) =
    Real.exp (-(((nonBotENNRealDualEquivNNReal (X.val x) : ℝ≥0) : ENNReal).toReal))
  rw [negLogDualOrderIso_symm_apply_coe_of_ne_bot (X.val x).2, coe_nonBotENNRealDualEquivNNReal]

/-! ### Section 3.2: Valued Sets as Sheaves -/

/-- A sheaf `S` on `L` is a valued set if all restriction maps `S_{a ≥ b}` with `b ≠ ⊥` are
injective (`Def:SheafValuedSets`). -/
def IsValuedSet {L : Type u} [Order.Frame L] (S : SheafCat.{u, v} L) : Prop :=
  ∀ ⦃a b : L⦄ (h : b ≤ a), b ≠ ⊥ → Function.Injective (res S.obj h)
/-- The `ObjectProperty` carving out `L`-valued sets inside `SheafCat L`. -/
def isValuedSetProp (L : Type u) [Order.Frame L] : ObjectProperty (SheafCat.{u, v} L) :=
  IsValuedSet
/-- Category `Val(L)` of `L`-valued sets (`Def:SheafValuedSets`). -/
abbrev ValCat (L : Type u) [Order.Frame L] : Type (max u (v + 1)) :=
  (isValuedSetProp.{u, v} L).FullSubcategory

theorem ValCat.res_injective {L : Type u} [Order.Frame L] (S : ValCat.{u, v} L)
    {a b : L} (h : b ≤ a) (hb : b ≠ ⊥) : Function.Injective (res S.obj.obj h) := S.property h hb

/-- A bottomless sheaf on `L_{≠ ⊥}` is a bottomless valued set if all its restrictions are
injective (`Rem:SheafValuedSets`). -/
def IsNoBotValuedSet {L : Type u} [Order.Frame L] (F : SheafNoBotCat.{u, v} L) : Prop :=
  ∀ ⦃a b : NonBot L⦄ (h : b ≤ a), Function.Injective (res F.obj h)
/-- The `ObjectProperty` carving out bottomless valued sets inside `SheafNoBotCat L`. -/
def isNoBotValuedSetProp (L : Type u) [Order.Frame L] :
    ObjectProperty (SheafNoBotCat.{u, v} L) := IsNoBotValuedSet
/-- Category of bottomless sheaves with all restriction maps injective (`Rem:SheafValuedSets`). -/
abbrev ValNoBotCat (L : Type u) [Order.Frame L] : Type (max u (v + 1)) :=
  (isNoBotValuedSetProp.{u, v} L).FullSubcategory

/-- Equivalence between `ValCat L` and bottomless sheaves whose restrictions are all injective
(`Rem:SheafValuedSets`). -/
noncomputable def valEquivValNoBot (L : Type u) [Order.Frame L] :
    ValCat.{u, v} L ≌ ValNoBotCat.{u, v} L where
  functor :=
    { obj S := ⟨(restrictNoBotFunctor L).obj S.obj, fun _ b h _ _ hxy ↦ S.property h b.2 hxy⟩
      map α := ObjectProperty.homMk ((restrictNoBotFunctor L).map α.hom) }
  inverse :=
    { obj F := ⟨(extendBotSheafFunctor L).obj F.obj, fun a b h hb x y hxy ↦ by
        have ha : a ≠ ⊥ := fun ha' ↦ hb (le_bot_iff.mp (h.trans_eq ha'))
        change res (extendBotObj F.obj.obj) h x = res (extendBotObj F.obj.obj) h y at hxy
        rw [← val_liftBotValGet ha x, ← val_liftBotValGet ha y,
          extendBotObj_res_val (hb := hb), extendBotObj_res_val (hb := hb)] at hxy
        rw [← val_liftBotValGet ha x, ← val_liftBotValGet ha y]
        exact congrArg (LiftBotVal.val ha) (F.property (show (⟨b, hb⟩ : NonBot L) ≤ ⟨a, ha⟩
          from h) (liftBotVal_val_inj hxy))⟩
      map α := ObjectProperty.homMk ((extendBotSheafFunctor L).map α.hom)
      map_id _ := ObjectProperty.hom_ext _ ((extendBotSheafFunctor L).map_id _)
      map_comp _ _ := ObjectProperty.hom_ext _ ((extendBotSheafFunctor L).map_comp _ _) }
  unitIso := NatIso.ofComponents
    (fun S ↦ ⟨ObjectProperty.homMk ((sheafEquivSheafNoBot L).unitIso.hom.app S.obj),
      ObjectProperty.homMk ((sheafEquivSheafNoBot L).unitIso.inv.app S.obj),
      ObjectProperty.hom_ext _ ((sheafEquivSheafNoBot L).unitIso.hom_inv_id_app S.obj),
      ObjectProperty.hom_ext _ ((sheafEquivSheafNoBot L).unitIso.inv_hom_id_app S.obj)⟩)
    fun α ↦ ObjectProperty.hom_ext _ ((sheafEquivSheafNoBot L).unitIso.hom.naturality α.hom)
  counitIso := NatIso.ofComponents
    (fun F ↦ ⟨ObjectProperty.homMk ((sheafEquivSheafNoBot L).counitIso.hom.app F.obj),
      ObjectProperty.homMk ((sheafEquivSheafNoBot L).counitIso.inv.app F.obj),
      ObjectProperty.hom_ext _ ((sheafEquivSheafNoBot L).counitIso.hom_inv_id_app F.obj),
      ObjectProperty.hom_ext _ ((sheafEquivSheafNoBot L).counitIso.inv_hom_id_app F.obj)⟩)
    fun α ↦ ObjectProperty.hom_ext _ ((sheafEquivSheafNoBot L).counitIso.hom.naturality α.hom)
  functor_unitIso_comp S := ObjectProperty.hom_ext _
    ((sheafEquivSheafNoBot L).functor_unitIso_comp S.obj)

/-! #### Barr's Functor `M : CValCat L ⥤ ValCat L` -/

/-- Carrier type `M(X, μ_X)(a)` of Barr's sheaf associated to a classical valued set: `{*}` when
`a = ⊥`, and `{ x : X | a ≤ μ_X(x) }` when `a ≠ ⊥` (`Def:M`). -/
inductive MSection {L : Type u} [PartialOrder L] [OrderBot L]
    (X : CValCat.{u, v} L) (a : L) : Type v
  | bot (ha : a = ⊥) : MSection X a
  | elem (ha : a ≠ ⊥) (val : X.carrier) (le : a ≤ (X.val val).1) : MSection X a

/-- Extract the underlying element in `X` from `MSection X a` when `a ≠ ⊥`. -/
def mSectionGet {L : Type u} [PartialOrder L] [OrderBot L] {X : CValCat.{u, v} L} {a : L}
    (ha : a ≠ ⊥) : MSection X a → X.carrier
  | .bot h => False.elim (ha h)
  | .elem _ v _ => v

@[simp] theorem mSectionGet_elem {L : Type u} [PartialOrder L] [OrderBot L] {X : CValCat.{u, v} L}
    {a : L} (ha ha' : a ≠ ⊥) (v : X.carrier) (hv : a ≤ (X.val v).1) :
    mSectionGet ha (.elem ha' v hv) = v := rfl
theorem mSectionGet_le {L : Type u} [PartialOrder L] [OrderBot L] {X : CValCat.{u, v} L} {a : L}
    (ha : a ≠ ⊥) (s : MSection X a) : a ≤ (X.val (mSectionGet ha s)).1 := by
  cases s with | bot h => exact False.elim (ha h) | elem _ _ hv => exact hv
@[simp] theorem mSection_elem_get {L : Type u} [PartialOrder L] [OrderBot L]
    {X : CValCat.{u, v} L} {a : L} (ha : a ≠ ⊥) (s : MSection X a) :
    MSection.elem ha (mSectionGet ha s) (mSectionGet_le ha s) = s := by
  cases s with | bot h => exact False.elim (ha h) | elem _ _ _ => rfl
theorem mSection_elem_inj {L : Type u} [PartialOrder L] [OrderBot L] {X : CValCat.{u, v} L}
    {a : L} {ha₁ ha₂ : a ≠ ⊥} {v₁ v₂ : X.carrier} {hv₁ : a ≤ (X.val v₁).1}
    {hv₂ : a ≤ (X.val v₂).1} (h : MSection.elem ha₁ v₁ hv₁ = MSection.elem ha₂ v₂ hv₂) :
    v₁ = v₂ := congrArg (mSectionGet ha₁) h
theorem mSection_subsingleton_of_eq_bot {L : Type u} [PartialOrder L] [OrderBot L]
    {X : CValCat.{u, v} L} {a : L} (ha : a = ⊥) (s t : MSection X a) : s = t := by
  cases s with
  | bot _ => cases t with | bot _ => rfl | elem hb _ _ => exact False.elim (hb ha)
  | elem ha' _ _ => exact False.elim (ha' ha)

/-- Restriction map `M(X, μ_X)_{a ≥ b} : MSection X a → MSection X b` (`Def:M`). -/
def mSectionRes {L : Type u} [PartialOrder L] [OrderBot L] (X : CValCat.{u, v} L)
    {a b : L} (h : b ≤ a) : MSection X a → MSection X b
  | .bot ha => .bot (le_bot_iff.mp (h.trans_eq ha))
  | .elem _ v hv => @dite _ (b = ⊥) (Classical.propDecidable _) (fun hb ↦ .bot hb)
      (fun hb ↦ .elem hb v (h.trans hv))

theorem mSectionRes_bot {L : Type u} [PartialOrder L] [OrderBot L] (X : CValCat.{u, v} L)
    {a b : L} (h : b ≤ a) (ha : a = ⊥) (s : MSection X a) :
    mSectionRes X h s = .bot (le_bot_iff.mp (h.trans_eq ha)) :=
  mSection_subsingleton_of_eq_bot (le_bot_iff.mp (h.trans_eq ha)) _ _
theorem mSectionRes_elem_of_ne_bot {L : Type u} [PartialOrder L] [OrderBot L]
    (X : CValCat.{u, v} L) {a b : L} (h : b ≤ a) (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (v : X.carrier) (hv : a ≤ (X.val v).1) :
    mSectionRes X h (.elem ha v hv) = .elem hb v (h.trans hv) := by simp [mSectionRes, hb]

/-- Presheaf `M(X, μ_X) : Lᵒᵖ ⥤ Type v` (`Def:M`). -/
@[reducible]
def mPresheafObj {L : Type u} [PartialOrder L] [OrderBot L] (X : CValCat.{u, v} L) :
    Lᵒᵖ ⥤ Type v where
  obj a := MSection X a.unop
  map f := ↾(mSectionRes X (leOfHom f.unop))
  map_id a := by ext s; cases s with | bot _ => rfl | elem ha _ _ => simp [mSectionRes, ha]
  map_comp {a b c} f g := by
    ext s; cases s with
    | bot _ => rfl
    | elem ha v hv =>
      by_cases hc : c.unop = ⊥
      · exact mSection_subsingleton_of_eq_bot hc _ _
      · have hb : b.unop ≠ ⊥ := fun h ↦ hc (le_bot_iff.mp ((leOfHom g.unop).trans_eq h))
        simp [mSectionRes, hb, hc]

theorem mPresheafObj_res_elem {L : Type u} [PartialOrder L] [OrderBot L]
    (X : CValCat.{u, v} L) {a b : L} (h : b ≤ a) (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (v : X.carrier) (hv : a ≤ (X.val v).1) :
    res (mPresheafObj X) h (.elem ha v hv) = .elem hb v (h.trans hv) :=
  mSectionRes_elem_of_ne_bot X h ha hb v hv

/-- When `L` is totally connected, `mPresheafObj X` satisfies Barr's sheaf condition (`Def:M`). -/
theorem isLocaleSheaf_mPresheaf {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
    (X : CValCat.{u, v} L) : IsLocaleSheaf (mPresheafObj X) := by
  intro ι a c hc s hs
  by_cases ha : a = ⊥
  · refine ⟨.bot ha, fun i ↦ mSection_subsingleton_of_eq_bot
      (le_bot_iff.mp ((le_iSup c i).trans_eq (hc.symm.trans ha))) _ _,
      fun _ _ ↦ mSection_subsingleton_of_eq_bot ha _ _⟩
  · have hne : ∃ i₀ : ι, c i₀ ≠ ⊥ := by
      classical
      by_contra hbot; push Not at hbot; exact ha (hc ▸ iSup_eq_bot.mpr hbot)
    obtain ⟨i₀, hi₀⟩ := hne
    let v₀ : X.carrier := mSectionGet hi₀ (s i₀)
    have hagree {i : ι} (hi : c i ≠ ⊥) : mSectionGet hi (s i) = v₀ := by
      have hinf : c i ⊓ c i₀ ≠ ⊥ := htc hi hi₀
      have hcomp := hs i i₀
      rw [← mSection_elem_get hi (s i), ← mSection_elem_get hi₀ (s i₀),
        mPresheafObj_res_elem (hb := hinf), mPresheafObj_res_elem (hb := hinf)] at hcomp
      exact mSection_elem_inj hcomp
    have hv₀_le : a ≤ (X.val v₀).1 := by
      rw [hc]; refine iSup_le fun i ↦ ?_
      by_cases hi : c i = ⊥
      · exact hi.symm ▸ bot_le
      · rw [← hagree hi]; exact mSectionGet_le hi (s i)
    refine ⟨.elem ha v₀ hv₀_le, fun i ↦ ?_, fun g hg ↦ ?_⟩
    · by_cases hi : c i = ⊥
      · exact mSection_subsingleton_of_eq_bot hi _ _
      · rw [mPresheafObj_res_elem (hb := hi), ← mSection_elem_get hi (s i)]
        congr 1; exact (hagree hi).symm
    · have h0 := hg i₀
      rw [← mSection_elem_get ha g, mPresheafObj_res_elem (hb := hi₀),
        ← mSection_elem_get hi₀ (s i₀)] at h0
      rw [← mSection_elem_get ha g]; congr 1; exact mSection_elem_inj h0

/-- Component map `M(f)_a : MSection X a → MSection Y a` induced by `f : X ⟶ Y` (`Def:M`). -/
def mSectionMap {L : Type u} [PartialOrder L] [OrderBot L] {X Y : CValCat.{u, v} L}
    (f : X ⟶ Y) (a : L) : MSection X a → MSection Y a
  | .bot ha => .bot ha
  | .elem ha v hv => .elem ha (f v) (hv.trans (f.val_le' v))

/-- Barr's functor `M : CValCat L ⥤ SheafCat L` (`Def:M`). -/
def mSheafFunctor {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L) :
    CValCat.{u, v} L ⥤ SheafCat.{u, v} L where
  obj X := ⟨mPresheafObj X, isLocaleSheaf_mPresheaf htc X⟩
  map f := ObjectProperty.homMk
    { app := fun a ↦ ↾(mSectionMap f a.unop)
      naturality := fun {a b} h ↦ ConcreteCategory.hom_ext _ _ fun s ↦ by
        simp only [types_comp_apply]
        cases s with
        | bot _ => rfl
        | elem ha v hv =>
          by_cases hb : b.unop = ⊥
          · exact mSection_subsingleton_of_eq_bot hb _ _
          · change mSectionMap f b.unop (mSectionRes _ (leOfHom h.unop) (.elem ha v hv)) =
              mSectionRes _ (leOfHom h.unop) (mSectionMap f a.unop (.elem ha v hv))
            rw [mSectionRes_elem_of_ne_bot _ _ ha hb]
            change MSection.elem hb (f v) _ = mSectionRes _ _ (.elem ha (f v) _)
            rw [mSectionRes_elem_of_ne_bot _ _ ha hb] }
  map_id _ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦
    ConcreteCategory.hom_ext _ _ fun s ↦ by cases s <;> rfl))
  map_comp _ _ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦
    ConcreteCategory.hom_ext _ _ fun s ↦ by cases s <;> rfl))

/-- `M(X, μ_X)` has injective restrictions for non-bottom targets, hence lands in `ValCat L`
(`Cor:M`). -/
theorem isValuedSet_mSheaf {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
    (X : CValCat.{u, v} L) : IsValuedSet ((mSheafFunctor htc).obj X) := by
  intro a b h hb s₁ s₂ hres
  have ha : a ≠ ⊥ := fun ha' ↦ hb (le_bot_iff.mp (h.trans_eq ha'))
  rw [← mSection_elem_get ha s₁, ← mSection_elem_get ha s₂] at hres ⊢
  change res (mPresheafObj X) h (MSection.elem ha _ _) =
    res (mPresheafObj X) h (MSection.elem ha _ _) at hres
  rw [mPresheafObj_res_elem (hb := hb), mPresheafObj_res_elem (hb := hb)] at hres
  congr 1; exact mSection_elem_inj hres

/-- Barr's functor `M : CValCat L ⥤ ValCat L` landing in `L`-valued sets (`Cor:M`). -/
def mValFunctor {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L) :
    CValCat.{u, v} L ⥤ ValCat.{u, v} L :=
  (isValuedSetProp L).lift (mSheafFunctor htc) (isValuedSet_mSheaf htc)

@[simp] theorem mValFunctor_obj_obj {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
    (X : CValCat.{u, v} L) (a : Lᵒᵖ) :
    ((mValFunctor htc).obj X).obj.obj.obj a = MSection X a.unop := rfl
theorem mValFunctor_map_elem {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
    {X Y : CValCat.{u, v} L} (f : X ⟶ Y) {a : L} (ha : a ≠ ⊥) (v : X.carrier)
    (hv : a ≤ (X.val v).1) :
    ((mValFunctor htc).map f).hom.hom.app (op a) (.elem ha v hv) =
      .elem ha (f v) (hv.trans (f.val_le' v)) := rfl

/-! #### Exact Levels, True Levels, and the Converse Functor `C` -/

/-- Exact-level subset `S^{= a} ⊆ S(a)` of sections at `a ≠ ⊥` that do not come from any
strictly larger level `b > a` (`Def:^=`). -/
def exactLevel {L : Type u} [Order.Frame L] (S : ValCat.{u, v} L) (a : NonBot L) :
    Set (S.obj.obj.obj (op a.1)) :=
  { x | ∀ ⦃b : L⦄ (h : a.1 < b) (y : S.obj.obj.obj (op b)), res S.obj.obj h.le y ≠ x }

/-- Set of levels `b ≥ a` at which a section `x ∈ S(a)` extends. -/
def liftLevelSet {L : Type u} [Order.Frame L] (S : ValCat.{u, v} L) (a : NonBot L)
    (x : S.obj.obj.obj (op a.1)) : Set L :=
  { b | ∃ (h : a.1 ≤ b) (y : S.obj.obj.obj (op b)), res S.obj.obj h y = x }

theorem self_mem_liftLevelSet {L : Type u} [Order.Frame L] (S : ValCat.{u, v} L)
    (a : NonBot L) (x : S.obj.obj.obj (op a.1)) : a.1 ∈ liftLevelSet S a x :=
  ⟨le_rfl, x, res_refl _ _ _⟩

/-- True level `μ^a_S(x) ∈ L_{≠ ⊥}` of a section `x ∈ S(a)` (`Def:mu`). -/
def trueLevel {L : Type u} [Order.Frame L] (S : ValCat.{u, v} L) (a : NonBot L)
    (x : S.obj.obj.obj (op a.1)) : NonBot L :=
  ⟨sSup (liftLevelSet S a x), fun hbot ↦
    a.2 (le_bot_iff.mp ((le_sSup (self_mem_liftLevelSet S a x)).trans_eq hbot))⟩

theorem le_trueLevel {L : Type u} [Order.Frame L] (S : ValCat.{u, v} L) (a : NonBot L)
    (x : S.obj.obj.obj (op a.1)) : a.1 ≤ (trueLevel S a x).1 :=
  le_sSup (self_mem_liftLevelSet S a x)

/-- Existence and uniqueness of the exact-level lift `y ∈ S^{= μ^a_S(x)}` restricting to `x`
along `a ≤ μ^a_S(x)`. -/
theorem existsUnique_exactLevel_at_trueLevel {L : Type u} [Order.Frame L] (S : ValCat.{u, v} L)
    (a : NonBot L) (x : S.obj.obj.obj (op a.1)) :
    ∃! y : exactLevel S (trueLevel S a x), res S.obj.obj (le_trueLevel S a x) y.1 = x := by
  classical
  let B : Type u := liftLevelSet S a x; let c : B → L := Subtype.val
  have hc : IsLocaleCover (trueLevel S a x).1 c := sSup_eq_iSup' (liftLevelSet S a x)
  let sec : ∀ b : B, S.obj.obj.obj (op (c b)) := fun b ↦ Classical.choose b.2.2
  have hsec (b : B) : res S.obj.obj b.2.1 (sec b) = x := Classical.choose_spec b.2.2
  have hcomp : IsCompatibleFamily S.obj.obj c sec := fun b₁ b₂ ↦ S.property
    (le_inf b₁.2.1 b₂.2.1) a.2 (by rw [res_comp, res_comp, hsec b₁, hsec b₂])
  obtain ⟨g, hg, _⟩ := IsLocaleSheaf.gluing S.obj.property (trueLevel S a x).1 c hc sec hcomp
  let b₀ : B := ⟨a.1, self_mem_liftLevelSet S a x⟩
  have hres_g : res S.obj.obj (le_trueLevel S a x) g = x := by
    rw [← res_comp S.obj.obj b₀.2.1 ((le_iSup c b₀).trans_eq hc.symm) g, hg b₀, hsec b₀]
  have hg_exact : g ∈ exactLevel S (trueLevel S a x) := fun b hlt y hy ↦
    hlt.not_ge (le_sSup ⟨(le_trueLevel S a x).trans hlt.le, y, by
      rw [← res_comp S.obj.obj (le_trueLevel S a x) hlt.le y, hy, hres_g]⟩)
  exact ⟨⟨g, hg_exact⟩, hres_g, fun ⟨y, _⟩ hy ↦ Subtype.ext
    (S.property (le_trueLevel S a x) a.2 (hy.trans hres_g.symm))⟩

/-- Lifting map `↑^a_S : S(a) → Σ b : L_{≠ ⊥}, S^{= b}` sending `x` to its true level and
unique exact-level preimage (`↑^a_S`). -/
def liftToTrueLevel {L : Type u} [Order.Frame L] (S : ValCat.{u, v} L) (a : NonBot L)
    (x : S.obj.obj.obj (op a.1)) : Σ b : NonBot L, exactLevel S b :=
  ⟨trueLevel S a x, Classical.choose (existsUnique_exactLevel_at_trueLevel S a x)⟩

@[simp] theorem liftToTrueLevel_fst {L : Type u} [Order.Frame L] (S : ValCat.{u, v} L)
    (a : NonBot L) (x : S.obj.obj.obj (op a.1)) :
    (liftToTrueLevel S a x).1 = trueLevel S a x := rfl
theorem liftToTrueLevel_res_eq {L : Type u} [Order.Frame L] (S : ValCat.{u, v} L)
    (a : NonBot L) (x : S.obj.obj.obj (op a.1)) :
    res S.obj.obj (le_trueLevel S a x) (liftToTrueLevel S a x).2.1 = x :=
  (Classical.choose_spec (existsUnique_exactLevel_at_trueLevel S a x)).1

/-- Uniqueness of exact-level lifts: any `y ∈ S^{= b}` with `a ≤ b` and `S_{b ≥ a}(y) = x`
coincides with `liftToTrueLevel S a x`. -/
theorem eq_liftToTrueLevel_of_exactLevel {L : Type u} [Order.Frame L] (S : ValCat.{u, v} L)
    {a b : NonBot L} (hab : a.1 ≤ b.1) (x : S.obj.obj.obj (op a.1))
    (y : S.obj.obj.obj (op b.1)) (hy : y ∈ exactLevel S b) (hres : res S.obj.obj hab y = x) :
    (⟨b, ⟨y, hy⟩⟩ : Σ c : NonBot L, exactLevel S c) = liftToTrueLevel S a x := by
  have hb_le : b.1 ≤ (trueLevel S a x).1 := le_sSup ⟨hab, y, hres⟩
  let ystar : S.obj.obj.obj (op (trueLevel S a x).1) := (liftToTrueLevel S a x).2.1
  have hres_star : res S.obj.obj hb_le ystar = y :=
    S.property hab a.2 (by rw [res_comp]; exact (liftToTrueLevel_res_eq S a x).trans hres.symm)
  have hbeq : b = trueLevel S a x := Subtype.ext (le_antisymm hb_le (by
    by_contra hlt; exact hy (lt_of_le_of_ne hb_le fun h ↦ hlt (le_of_eq h.symm)) ystar hres_star))
  subst hbeq
  exact congrArg (Sigma.mk (trueLevel S a x))
    ((Classical.choose_spec (existsUnique_exactLevel_at_trueLevel S a x)).2 ⟨y, hy⟩ hres)

theorem trueLevel_eq_of_exactLevel {L : Type u} [Order.Frame L] (S : ValCat.{u, v} L)
    {a b : NonBot L} (hab : a.1 ≤ b.1) (x : S.obj.obj.obj (op a.1))
    (y : S.obj.obj.obj (op b.1)) (hy : y ∈ exactLevel S b) (hres : res S.obj.obj hab y = x) :
    b = trueLevel S a x := congrArg Sigma.fst (eq_liftToTrueLevel_of_exactLevel S hab x y hy hres)

/-- Underlying classical valued set `C(S)` of a valued set `S` (`Def:C`). -/
@[reducible]
def cValObj {L : Type u} [Order.Frame L] (S : ValCat.{u, v} L) : CValCat.{u, max u v} L :=
  ⟨Σ a : NonBot L, exactLevel S a, Sigma.fst⟩

/-- Converse functor `C : ValCat L ⥤ CValCat L` taking `S` to `∐_{a ∈ L_{≠ ⊥}} S^{= a}` (`Def:C`).
-/
def cValFunctor (L : Type u) [Order.Frame L] : ValCat.{u, v} L ⥤ CValCat.{u, max u v} L where
  obj := cValObj
  map {S T} α :=
    { toFun := fun p ↦ liftToTrueLevel T p.1 (α.hom.hom.app (op p.1.1) p.2.1)
      val_le' := fun p ↦ le_trueLevel T p.1 (α.hom.hom.app (op p.1.1) p.2.1) }
  map_id S := by
    apply CValHom.ext; funext ⟨a, ⟨x, hx⟩⟩
    exact (eq_liftToTrueLevel_of_exactLevel S le_rfl x x hx (res_refl _ _ _)).symm
  map_comp {S T U} α β := by
    apply CValHom.ext; funext ⟨a, ⟨x, hx⟩⟩
    dsimp only [CategoryTheory.comp_apply]
    let pT := liftToTrueLevel T a (α.hom.hom.app (op a.1) x)
    let pU := liftToTrueLevel U pT.1 (β.hom.hom.app (op pT.1.1) pT.2.1)
    let h_at : a.1 ≤ pT.1.1 := le_trueLevel T a (α.hom.hom.app (op a.1) x)
    let h_tu : pT.1.1 ≤ pU.1.1 := le_trueLevel U pT.1 (β.hom.hom.app (op pT.1.1) pT.2.1)
    have hres : res U.obj.obj (h_at.trans h_tu) pU.2.1 =
        β.hom.hom.app (op a.1) (α.hom.hom.app (op a.1) x) := by
      have h1 : res U.obj.obj h_tu pU.2.1 = β.hom.hom.app (op pT.1.1) pT.2.1 :=
        liftToTrueLevel_res_eq U pT.1 _
      have h2 : res T.obj.obj h_at pT.2.1 = α.hom.hom.app (op a.1) x :=
        liftToTrueLevel_res_eq T a _
      rw [← res_comp U.obj.obj h_at h_tu pU.2.1, h1, ← res_naturality β.hom.hom h_at pT.2.1, h2]
    exact (eq_liftToTrueLevel_of_exactLevel U (h_at.trans h_tu) _ pU.2.1 pU.2.2 hres).symm

/-! #### Equivalence `CValCat L ≌ ValCat L` (`Thm:EquivCM`) -/

theorem exactLevel_mVal_iff {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
    (X : CValCat.{u, v} L) (a : NonBot L) (s : MSection X a.1) :
    s ∈ exactLevel ((mValFunctor htc).obj X) a ↔ X.val (mSectionGet a.2 s) = a := by
  constructor
  · intro hs; apply Subtype.ext; apply le_antisymm _ (mSectionGet_le a.2 s)
    by_contra hne
    have hlt : a.1 < (X.val (mSectionGet a.2 s)).1 :=
      lt_of_le_of_ne (mSectionGet_le a.2 s) (Ne.symm fun h ↦ hne (le_of_eq h))
    let y : MSection X (X.val (mSectionGet a.2 s)).1 :=
      MSection.elem (X.val (mSectionGet a.2 s)).2 (mSectionGet a.2 s) le_rfl
    apply hs hlt y
    change mSectionRes X hlt.le y = s
    dsimp only [y]
    rw [mSectionRes_elem_of_ne_bot X hlt.le (X.val (mSectionGet a.2 s)).2 a.2, mSection_elem_get]
  · intro heq b hlt y hy; change mSectionRes X hlt.le y = s at hy
    have hb : b ≠ ⊥ := fun hbot ↦ (hlt.trans_eq hbot).not_ge bot_le
    rw [← mSection_elem_get hb y, mSectionRes_elem_of_ne_bot _ _ hb a.2] at hy
    have hget : mSectionGet hb y = mSectionGet a.2 s := by rw [← hy]; rfl
    exact hlt.not_ge (by rw [← heq, ← hget]; exact mSectionGet_le hb y)

/-- Exact levels of `M(X, μ_X)` consist precisely of the elements of `X` with `μ_X(x) = a`. -/
theorem image_mSectionGet_exactLevel {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
    (X : CValCat.{u, v} L) (a : NonBot L) :
    mSectionGet a.2 '' exactLevel ((mValFunctor htc).obj X) a =
      { x : X.carrier | X.val x = a } := by
  ext x; constructor
  · rintro ⟨s, hs, rfl⟩; exact (exactLevel_mVal_iff htc X a s).mp hs
  · intro hx; exact ⟨MSection.elem a.2 x hx.symm.le, (exactLevel_mVal_iff htc X a _).mpr hx, rfl⟩

/-- Unit isomorphism component `η_X : X ≅ C(M(X))` (`Thm:EquivCM`). -/
def equivCValValUnitIso {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
    (X : CValCat.{u, max u v} L) : X ≅ ((mValFunctor htc ⋙ cValFunctor L).obj X) where
  hom :=
    { toFun := fun x ↦ ⟨X.val x, ⟨.elem (X.val x).2 x le_rfl,
        (exactLevel_mVal_iff htc X (X.val x) _).mpr rfl⟩⟩
      val_le' := fun _ ↦ le_rfl }
  inv :=
    { toFun := fun p ↦ mSectionGet p.1.2 p.2.1
      val_le' := fun p ↦ ((exactLevel_mVal_iff htc X p.1 p.2.1).mp p.2.2).symm.le }
  hom_inv_id := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  inv_hom_id := by
    apply CValHom.ext; funext ⟨a, ⟨s, hs⟩⟩
    have heq : X.val (mSectionGet a.2 s) = a := (exactLevel_mVal_iff htc X a s).mp hs
    rcases s with hbot | ⟨ha, x, hx⟩
    · exact False.elim (a.2 hbot)
    · change X.val x = a at heq; subst heq; rfl

theorem equivCValVal_unitIso_naturality {L : Type u} [Order.Frame L]
    (htc : IsTotallyConnected L) {X Y : CValCat.{u, max u v} L} (f : X ⟶ Y) :
    f ≫ (equivCValValUnitIso htc Y).hom =
      (equivCValValUnitIso htc X).hom ≫ (mValFunctor htc ⋙ cValFunctor L).map f := by
  apply CValHom.ext; funext x
  have hy : MSection.elem (Y.val (f x)).2 (f x) le_rfl ∈
      exactLevel ((mValFunctor htc).obj Y) (Y.val (f x)) :=
    (exactLevel_mVal_iff htc Y (Y.val (f x)) (.elem (Y.val (f x)).2 (f x) le_rfl)).mpr rfl
  change (⟨Y.val (f x), ⟨.elem (Y.val (f x)).2 (f x) le_rfl, hy⟩⟩ :
      Σ b : NonBot L, exactLevel ((mValFunctor htc).obj Y) b) =
    liftToTrueLevel ((mValFunctor htc).obj Y) (X.val x)
      (MSection.elem (X.val x).2 (f x) (le_rfl.trans (f.val_le' x)))
  refine eq_liftToTrueLevel_of_exactLevel ((mValFunctor htc).obj Y) (f.val_le' x)
    (MSection.elem (X.val x).2 (f x) (le_rfl.trans (f.val_le' x)))
    (MSection.elem (Y.val (f x)).2 (f x) le_rfl) hy ?_
  change mSectionRes Y (f.val_le' x) (.elem (Y.val (f x)).2 (f x) le_rfl) = _
  rw [mSectionRes_elem_of_ne_bot _ _ _ (X.val x).2]

/-- Counit map `(ε_S)_b : M(C(S))(b) → S(b)` (`Thm:EquivCM`). -/
def equivCValValCounitApp {L : Type u} [Order.Frame L] (S : ValCat.{u, max u v} L) (b : L) :
    MSection (cValObj S) b → S.obj.obj.obj (op b)
  | .bot hb => Eq.rec (motive := fun c _ ↦ S.obj.obj.obj (op c))
      (isLocaleSheaf_bot_unique S.obj.property).default hb.symm
  | .elem _ p hp => res S.obj.obj hp p.2.1

/-- The true level of `x ∈ S(b)` is at least `b` in the underlying `cValObj S` carrier. -/
theorem le_cValObj_liftToTrueLevel {L : Type u} [Order.Frame L] (S : ValCat.{u, v} L)
    {b : L} (hb : b ≠ ⊥) (x : S.obj.obj.obj (op b)) :
    b ≤ ((cValObj S).val (liftToTrueLevel S ⟨b, hb⟩ x)).1 := le_trueLevel S ⟨b, hb⟩ x

/-- Inverse counit map `(ε_S⁻¹)_b : S(b) → M(C(S))(b)` (`Thm:EquivCM`). -/
def equivCValValCounitInvApp {L : Type u} [Order.Frame L] (S : ValCat.{u, max u v} L) (b : L)
    (x : S.obj.obj.obj (op b)) : MSection (cValObj S) b :=
  @dite _ (b = ⊥) (Classical.propDecidable _) (fun hb ↦ .bot hb)
    (fun hb ↦ .elem hb (liftToTrueLevel S ⟨b, hb⟩ x) (le_cValObj_liftToTrueLevel S hb x))

theorem equivCValValCounitInvApp_of_ne_bot {L : Type u} [Order.Frame L]
    (S : ValCat.{u, max u v} L) {b : L} (hb : b ≠ ⊥) (x : S.obj.obj.obj (op b)) :
    equivCValValCounitInvApp S b x =
      .elem hb (liftToTrueLevel S ⟨b, hb⟩ x) (le_cValObj_liftToTrueLevel S hb x) := by
  simp [equivCValValCounitInvApp, hb]

/-- Underlying presheaf natural isomorphism `M(C(S)) ≅ S` (`Thm:EquivCM`). -/
def equivCValValCounitPresheafIso {L : Type u} [Order.Frame L] (S : ValCat.{u, max u v} L) :
    mPresheafObj (cValObj S) ≅ S.obj.obj where
  hom :=
    { app := fun b ↦ ↾(equivCValValCounitApp S b.unop)
      naturality := fun {b c} h ↦ ConcreteCategory.hom_ext _ _ fun s ↦ by
        simp only [types_comp_apply]
        cases s with
        | bot hb =>
          exact isLocaleSheaf_subsingleton_of_eq_bot S.obj.property
            (le_bot_iff.mp ((leOfHom h.unop).trans_eq hb)) _ _
        | elem hb p hp =>
          by_cases hc : c.unop = ⊥
          · exact isLocaleSheaf_subsingleton_of_eq_bot S.obj.property hc _ _
          · change equivCValValCounitApp S c.unop
                (mSectionRes _ (leOfHom h.unop) (.elem hb p hp)) =
              res S.obj.obj (leOfHom h.unop) (equivCValValCounitApp S b.unop (.elem hb p hp))
            rw [mSectionRes_elem_of_ne_bot _ _ hb hc]
            simp only [equivCValValCounitApp, res_comp] }
  inv :=
    { app := fun b ↦ ↾(equivCValValCounitInvApp S b.unop)
      naturality := fun {b c} h ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        simp only [types_comp_apply]
        by_cases hc : c.unop = ⊥
        · exact mSection_subsingleton_of_eq_bot hc _ _
        · have hb : b.unop ≠ ⊥ := fun h' ↦ hc (le_bot_iff.mp ((leOfHom h.unop).trans_eq h'))
          change equivCValValCounitInvApp S c.unop (res S.obj.obj (leOfHom h.unop) x) =
            mSectionRes _ (leOfHom h.unop) (equivCValValCounitInvApp S b.unop x)
          rw [equivCValValCounitInvApp_of_ne_bot S hc,
            equivCValValCounitInvApp_of_ne_bot S hb, mSectionRes_elem_of_ne_bot _ _ hb hc]
          congr 1
          let pB : Σ d : NonBot L, exactLevel S d := liftToTrueLevel S ⟨b.unop, hb⟩ x
          have hcb : c.unop ≤ pB.1.1 := (leOfHom h.unop).trans (le_trueLevel S ⟨b.unop, hb⟩ x)
          have hres : res S.obj.obj hcb pB.2.1 = res S.obj.obj (leOfHom h.unop) x := by
            have h1 : res S.obj.obj (le_trueLevel S ⟨b.unop, hb⟩ x) pB.2.1 = x :=
              liftToTrueLevel_res_eq S ⟨b.unop, hb⟩ x
            exact (res_comp S.obj.obj (leOfHom h.unop) (le_trueLevel S ⟨b.unop, hb⟩ x)
              pB.2.1).symm.trans (congrArg (res S.obj.obj (leOfHom h.unop)) h1)
          exact (eq_liftToTrueLevel_of_exactLevel S (a := ⟨c.unop, hc⟩) (b := pB.1) hcb
            (res S.obj.obj (leOfHom h.unop) x) pB.2.1 pB.2.2 hres).symm }
  hom_inv_id := NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun s ↦ by
    change equivCValValCounitInvApp S b.unop (equivCValValCounitApp S b.unop s) = s
    cases s with
    | bot hb => exact mSection_subsingleton_of_eq_bot hb _ _
    | elem hb p hp =>
      simp only [equivCValValCounitApp, equivCValValCounitInvApp, hb, ↓reduceDIte]
      congr 1; exact (eq_liftToTrueLevel_of_exactLevel S hp (res S.obj.obj hp p.2.1)
        p.2.1 p.2.2 rfl).symm)
  inv_hom_id := NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    change equivCValValCounitApp S b.unop (equivCValValCounitInvApp S b.unop x) = x
    by_cases hb : b.unop = ⊥
    · exact isLocaleSheaf_subsingleton_of_eq_bot S.obj.property hb _ _
    · simp only [equivCValValCounitInvApp, hb, ↓reduceDIte, equivCValValCounitApp]
      exact liftToTrueLevel_res_eq S ⟨b.unop, hb⟩ x)

/-- Counit isomorphism component `ε_S : M(C(S)) ≅ S` (`Thm:EquivCM`). -/
def equivCValValCounitIso {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
    (S : ValCat.{u, max u v} L) : ((cValFunctor L ⋙ mValFunctor htc).obj S) ≅ S where
  hom := ObjectProperty.homMk (ObjectProperty.homMk (equivCValValCounitPresheafIso S).hom)
  inv := ObjectProperty.homMk (ObjectProperty.homMk (equivCValValCounitPresheafIso S).inv)
  hom_inv_id := ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (equivCValValCounitPresheafIso S).hom_inv_id)
  inv_hom_id := ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (equivCValValCounitPresheafIso S).inv_hom_id)

theorem equivCValVal_counitIso_naturality {L : Type u} [Order.Frame L]
    (htc : IsTotallyConnected L) {S T : ValCat.{u, max u v} L} (α : S ⟶ T) :
    (cValFunctor L ⋙ mValFunctor htc).map α ≫ (equivCValValCounitIso htc T).hom =
      (equivCValValCounitIso htc S).hom ≫ α := by
  apply ObjectProperty.hom_ext; apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ ?_)
  intro (s : MSection (cValObj S) b.unop)
  cases s with
  | bot hb => exact isLocaleSheaf_subsingleton_of_eq_bot T.obj.property hb _ _
  | elem hb p hp =>
    let q := liftToTrueLevel T p.1 (α.hom.hom.app (op p.1.1) p.2.1)
    let h_pq : p.1.1 ≤ q.1.1 := le_trueLevel T p.1 (α.hom.hom.app (op p.1.1) p.2.1)
    have hq_res : res T.obj.obj h_pq q.2.1 = α.hom.hom.app (op p.1.1) p.2.1 :=
      liftToTrueLevel_res_eq T p.1 _
    change equivCValValCounitApp T b.unop (.elem hb q (hp.trans h_pq)) =
      α.hom.hom.app b (res S.obj.obj hp p.2.1)
    simp only [equivCValValCounitApp]
    rw [← res_comp T.obj.obj hp h_pq q.2.1, hq_res, ← res_naturality α.hom.hom hp p.2.1]

/-- Equivalence of categories `CValCat L ≌ ValCat L` for any totally connected locale `L`
(`Thm:EquivCM`). -/
def equivCValVal {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L) :
    CValCat.{u, max u v} L ≌ ValCat.{u, max u v} L where
  functor := mValFunctor htc
  inverse := cValFunctor L
  unitIso := NatIso.ofComponents (equivCValValUnitIso htc) (equivCValVal_unitIso_naturality htc)
  counitIso := NatIso.ofComponents (equivCValValCounitIso htc)
    (equivCValVal_counitIso_naturality htc)
  functor_unitIso_comp X := by
    apply ObjectProperty.hom_ext; apply ObjectProperty.hom_ext
    refine NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ ?_)
    intro (s : MSection X b.unop)
    cases s with
    | bot hb => exact mSection_subsingleton_of_eq_bot hb _ _
    | elem hb x hx =>
      have hx_exact : MSection.elem (X.val x).2 x le_rfl ∈
          exactLevel ((mValFunctor htc).obj X) (X.val x) :=
        (exactLevel_mVal_iff htc X (X.val x) (.elem (X.val x).2 x le_rfl)).mpr rfl
      change equivCValValCounitApp ((mValFunctor htc).obj X) b.unop
          (.elem hb ⟨X.val x, ⟨.elem (X.val x).2 x le_rfl, hx_exact⟩⟩ hx) =
        MSection.elem hb x hx
      simp only [equivCValValCounitApp]
      change mSectionRes X hx (.elem (X.val x).2 x le_rfl) = .elem hb x hx
      rw [mSectionRes_elem_of_ne_bot _ _ _ hb]

/-! #### Special Cases and Isomorphisms of Valued Sets -/

/-- Category of fuzzy sets `Fuz := Val([0, 1], ≤)` (`Def:SheafValSetsSpecialCases`). -/
abbrev FuzCat : Type (v + 1) := ValCat.{0, v} unitInterval
/-- Category of normed sets `NSet := Val([0, ∞], ≥)` (`Def:SheafValSetsSpecialCases`). -/
abbrev NSetCat : Type (v + 1) := ValCat.{0, v} ENNRealᵒᵈ

/-- Equivalence `CFuzCat ≌ FuzCat` between classical and sheaf-theoretic fuzzy sets
(`Def:SheafValSetsSpecialCases`). -/
def equivCFuzFuz : CFuzCat.{v} ≌ FuzCat.{v} := equivCValVal isTotallyConnected_unitInterval
/-- Equivalence `CNSetCat ≌ NSetCat` between classical and sheaf-theoretic normed sets
(`Def:SheafValSetsSpecialCases`). -/
def equivCNSetNSet : CNSetCat.{v} ≌ NSetCat.{v} := equivCValVal isTotallyConnected_ennreal_dual

/-- Pushforward functor `ValCat L ⥤ ValCat L'` induced by a locale isomorphism `φ : L ≅ L'`
(`ValuedSets.tex` line 429). -/
def valFunctorOfLocaleIso {L L' : Locale.{u}} (φ : L ≅ L') :
    ValCat.{u, v} L ⥤ ValCat.{u, v} L' where
  obj S := ⟨(sheafPushforward φ.hom).obj S.obj, fun _ _ h hb' ↦
    S.property (localeHomFun_mono φ.hom h) (localeIso_map_ne_bot φ hb')⟩
  map α := ObjectProperty.homMk ((sheafPushforward φ.hom).map α.hom)

private theorem valHom_eq_of_rfl {L : Type u} [Order.Frame L]
    {S₁ S₂ T₁ T₂ : ValCat.{u, v} L} (hS : S₁ = S₂) (hT : T₁ = T₂) (α₁ : S₁ ⟶ T₁) (α₂ : S₂ ⟶ T₂)
    (h : ∀ a : Lᵒᵖ, ∃ (hf : S₁.obj.obj.obj a = S₂.obj.obj.obj a)
      (hg : T₁.obj.obj.obj a = T₂.obj.obj.obj a),
      α₁.hom.hom.app a = eqToHom hf ≫ α₂.hom.hom.app a ≫ eqToHom hg.symm) :
    α₁ = eqToHom hS ≫ α₂ ≫ eqToHom hT.symm := by
  subst hS hT; apply ObjectProperty.hom_ext; apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun a ↦ ?_); obtain ⟨hf, hg, ha⟩ := h a; simpa using ha

private theorem valNatTrans_app_eq_of_eq {L : Type u} [Order.Frame L]
    {S T : ValCat.{u, v} L} (α : S ⟶ T) {a b : L} (hab : b = a) :
    ∃ (hf : S.obj.obj.obj (op b) = S.obj.obj.obj (op a))
      (hg : T.obj.obj.obj (op b) = T.obj.obj.obj (op a)),
      α.hom.hom.app (op b) = eqToHom hf ≫ α.hom.hom.app (op a) ≫ eqToHom hg.symm := by
  subst hab; exact ⟨rfl, rfl, by simp⟩

theorem valFunctorOfLocaleIso_comp_symm {L L' : Locale.{u}} (φ : L ≅ L') :
    valFunctorOfLocaleIso.{u, v} φ ⋙ valFunctorOfLocaleIso.{u, v} φ.symm =
      𝟭 (ValCat.{u, v} L) := by
  have hobj (S : ValCat.{u, v} L) :
      (valFunctorOfLocaleIso φ ⋙ valFunctorOfLocaleIso φ.symm).obj S = S := by
    apply ObjectProperty.FullSubcategory.ext; apply ObjectProperty.FullSubcategory.ext
    change ((sheafPushforward φ.hom ⋙ sheafPushforward φ.inv).obj S.obj).obj = S.obj.obj
    rw [← sheafPushforward_comp, φ.hom_inv_id, sheafPushforward_id]; rfl
  refine CategoryTheory.Functor.ext hobj fun {S T} α ↦ valHom_eq_of_rfl (hobj S) (hobj T) _ α ?_
  intro a; have hcomp : localeHomFun φ.hom (localeHomFun φ.inv a.unop) = a.unop := by
    change localeHomFun (φ.hom ≫ φ.inv) a.unop = a.unop; rw [φ.hom_inv_id]; rfl
  exact valNatTrans_app_eq_of_eq α hcomp

/-- Isomorphism `Cat.of (ValCat L) ≅ Cat.of (ValCat L')` induced by `φ : L ≅ L'`
(`ValuedSets.tex` line 429). -/
def valCatIsoOfLocaleIso {L L' : Locale.{u}} (φ : L ≅ L') :
    Cat.of (ValCat.{u, v} L) ≅ Cat.of (ValCat.{u, v} L') where
  hom := (valFunctorOfLocaleIso.{u, v} φ).toCatHom
  inv := (valFunctorOfLocaleIso.{u, v} φ.symm).toCatHom
  hom_inv_id := congrArg Functor.toCatHom (valFunctorOfLocaleIso_comp_symm φ)
  inv_hom_id := congrArg Functor.toCatHom (valFunctorOfLocaleIso_comp_symm φ.symm)

/-- Equivalence `ValCat L ≌ ValCat L'` induced by a locale isomorphism `φ : L ≅ L'`. -/
def valEquivOfLocaleIso {L L' : Locale.{u}} (φ : L ≅ L') : ValCat.{u, v} L ≌ ValCat.{u, v} L' :=
  Cat.equivOfIso (valCatIsoOfLocaleIso φ)

/-- Isomorphism `Cat.of FuzCat ≅ Cat.of NSetCat` between fuzzy sets and normed sets
(`Cor:FuzzyNormIso`). -/
def fuzzyNormIso : Cat.of FuzCat.{v} ≅ Cat.of NSetCat.{v} :=
  valCatIsoOfLocaleIso.{0, v} negLogDualLocaleIso.symm

/-- Equivalence `FuzCat ≌ NSetCat` induced by `fuzzyNormIso` (`Cor:FuzzyNormIso`). -/
def fuzzyNormEquiv : FuzCat.{v} ≌ NSetCat.{v} := Cat.equivOfIso fuzzyNormIso

/-- Object action of `fuzzyNormIso.hom`: evaluates a fuzzy set at `exp(-t)`. -/
theorem fuzzyNormIso_hom_obj_obj (S : FuzCat.{v}) (t : ENNRealᵒᵈ) :
    (fuzzyNormIso.hom.toFunctor.obj S).obj.obj.obj (op t) =
      S.obj.obj.obj (op (negLogDualOrderIso.symm t)) := rfl

/-- Object action of `fuzzyNormIso.inv`: evaluates a normed set at `-log x`. -/
theorem fuzzyNormIso_inv_obj_obj (T : NSetCat.{v}) (x : unitInterval) :
    (fuzzyNormIso.inv.toFunctor.obj T).obj.obj.obj (op x) =
      T.obj.obj.obj (op (negLogDualOrderIso x)) := rfl

/-! #### Concrete Checks (`Example:MActsOnFuzzy`, `Example:ExactLevel`) -/

/-- Auxiliary weight table `{1/3, 1/3, 1/2, 1}` for the 4-point classical fuzzy set. -/
def fourPointVal : Fin 4 → Set.Ioc (0 : ℝ) 1
  | 0 => ⟨1 / 3, by norm_num, by norm_num⟩
  | 1 => ⟨1 / 3, by norm_num, by norm_num⟩
  | 2 => ⟨1 / 2, by norm_num, by norm_num⟩
  | 3 => ⟨1, by norm_num, by norm_num⟩

/-- Four-point classical fuzzy set `{x, y, z, w}` with weights `1/3, 1/3, 1/2, 1`
(`Example:MActsOnFuzzy`). -/
def fourPointFuzzy : CFuzCat.{0} := CFuzCat.of (Fin 4) fourPointVal

/-- Infinite classical fuzzy set `(ℕ, n ↦ 1 / (n + 1))` (`Example:MActsOnFuzzy`). -/
def invNatFuzzy : CFuzCat.{0} :=
  CFuzCat.of ℕ fun n ↦ ⟨(1 : ℝ) / (n + 1 : ℕ), by positivity,
    div_le_one_of_le₀ (by norm_cast; omega) (by positivity)⟩

/-- Check `Example:MActsOnFuzzy` (four-point fuzzy set): `M(X)(0)` is a singleton
(`Nonempty ∧ Subsingleton`), and the elements visible at `a ∈ (0, 1/3]`, `(1/3, 1/2]`, `(1/2, 1]`
are `{0, 1, 2, 3}`, `{2, 3}`, `{3}`. -/
theorem fourPointFuzzy_mSheaf_checks :
    (Nonempty (MSection fourPointFuzzy (0 : unitInterval)) ∧
      Subsingleton (MSection fourPointFuzzy (0 : unitInterval))) ∧
    (∀ a : unitInterval, (0 : ℝ) < a → (a : ℝ) ≤ 1 / 3 →
      { i : Fin 4 | a ≤ (fourPointFuzzy.val i).1 } = Set.univ) ∧
    (∀ a : unitInterval, (1 / 3 : ℝ) < a → (a : ℝ) ≤ 1 / 2 →
      { i : Fin 4 | a ≤ (fourPointFuzzy.val i).1 } = {2, 3}) ∧
    (∀ a : unitInterval, (1 / 2 : ℝ) < a → (a : ℝ) ≤ 1 →
      { i : Fin 4 | a ≤ (fourPointFuzzy.val i).1 } = {3}) := by
  refine ⟨⟨⟨MSection.bot rfl⟩, ⟨fun s t ↦ mSection_subsingleton_of_eq_bot rfl s t⟩⟩,
    ?_, ?_, ?_⟩
  · intro a _ ha; ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, fourPointFuzzy, CFuzCat.of,
      ← Subtype.coe_le_coe, nonBotUnitIntervalEquivIoc_symm_apply_coe]
    fin_cases i <;> simp only [fourPointVal] <;> linarith
  · intro a ha1 ha2; ext i
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, fourPointFuzzy,
      CFuzCat.of, ← Subtype.coe_le_coe, nonBotUnitIntervalEquivIoc_symm_apply_coe]
    fin_cases i <;> simp only [fourPointVal] <;> constructor <;> intro h <;>
      first | decide | (exfalso; revert h; decide) | linarith
  · intro a ha1 ha2; ext i
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, fourPointFuzzy, CFuzCat.of,
      ← Subtype.coe_le_coe, nonBotUnitIntervalEquivIoc_symm_apply_coe]
    fin_cases i <;> simp only [fourPointVal] <;> constructor <;> intro h <;>
      first | decide | (exfalso; revert h; decide) | linarith

private lemma invNatFuzzy_level_eq (k : ℕ) (a : unitInterval)
    (ha1 : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) < a) (ha2 : (a : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ)) :
    { n : ℕ | a ≤ (invNatFuzzy.val n).1 } = { n : ℕ | n ≤ k } := by
  ext n
  simp only [Set.mem_ofPred_eq, invNatFuzzy, CFuzCat.of,
    nonBotUnitIntervalEquivIoc_symm_apply_coe, ← Subtype.coe_le_coe]
  constructor
  · intro hn
    by_contra hgt
    have hle : ((k + 2 : ℕ) : ℝ) ≤ (n + 1 : ℕ) := by norm_cast; omega
    have hdiv : (1 : ℝ) / (n + 1 : ℕ) ≤ 1 / ((k + 2 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) hle
    linarith
  · intro hn
    have hle : ((n + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hdiv : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / (n + 1 : ℕ) :=
      one_div_le_one_div_of_le (by positivity) hle
    exact ha2.trans hdiv

/-- Check `Example:MActsOnFuzzy` (infinite fuzzy set `n ↦ 1/(n+1)`): `M(Y)(0)` is a singleton
(`Nonempty ∧ Subsingleton`), the visible indices at `a ∈ (1/5, 1/4]`, `(1/4, 1/3]`, `(1/3, 1/2]`,
`(1/2, 1]` are `{0, 1, 2, 3}`, `{0, 1, 2}`, `{0, 1}`, `{0}`, and at every `a ≠ 0` the visible
set is a proper subset of `ℕ`. -/
theorem invNatFuzzy_mSheaf_checks :
    (Nonempty (MSection invNatFuzzy (0 : unitInterval)) ∧
      Subsingleton (MSection invNatFuzzy (0 : unitInterval))) ∧
    (∀ a : unitInterval, (1 / 5 : ℝ) < a → (a : ℝ) ≤ 1 / 4 →
      { n : ℕ | a ≤ (invNatFuzzy.val n).1 } = {0, 1, 2, 3}) ∧
    (∀ a : unitInterval, (1 / 4 : ℝ) < a → (a : ℝ) ≤ 1 / 3 →
      { n : ℕ | a ≤ (invNatFuzzy.val n).1 } = {0, 1, 2}) ∧
    (∀ a : unitInterval, (1 / 3 : ℝ) < a → (a : ℝ) ≤ 1 / 2 →
      { n : ℕ | a ≤ (invNatFuzzy.val n).1 } = {0, 1}) ∧
    (∀ a : unitInterval, (1 / 2 : ℝ) < a → (a : ℝ) ≤ 1 →
      { n : ℕ | a ≤ (invNatFuzzy.val n).1 } = {0}) ∧
    (∀ a : unitInterval, a ≠ 0 → ∃ n : ℕ, ¬ a ≤ (invNatFuzzy.val n).1) := by
  refine ⟨⟨⟨MSection.bot rfl⟩, ⟨fun s t ↦ mSection_subsingleton_of_eq_bot rfl s t⟩⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha1 ha2
    rw [invNatFuzzy_level_eq 3 a (by norm_num; exact ha1) (by norm_num; exact ha2)]
    ext n; simp; omega
  · intro a ha1 ha2
    rw [invNatFuzzy_level_eq 2 a (by norm_num; exact ha1) (by norm_num; exact ha2)]
    ext n; simp; omega
  · intro a ha1 ha2
    rw [invNatFuzzy_level_eq 1 a (by norm_num; exact ha1) (by norm_num; exact ha2)]
    ext n; simp; omega
  · intro a ha1 ha2
    rw [invNatFuzzy_level_eq 0 a (by norm_num; exact ha1) (by norm_num; exact ha2)]
    ext n; simp
  · intro a ha
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt
      (lt_of_le_of_ne a.2.1 (unitInterval.coe_ne_zero.mpr ha).symm)
    refine ⟨n, ?_⟩
    simp only [invNatFuzzy, CFuzCat.of, ← Subtype.coe_le_coe,
      nonBotUnitIntervalEquivIoc_symm_apply_coe, not_le]
    simpa using hn

/-- Check `Example:ExactLevel`: exact levels of `M(fourPointFuzzy)` and `M(invNatFuzzy)`,
including empty exact levels outside the membership values. -/
theorem exactLevel_examples :
    (∀ a : NonBot unitInterval, (a.1 : ℝ) = 1 / 3 →
      mSectionGet a.2 '' exactLevel ((mValFunctor isTotallyConnected_unitInterval).obj
        fourPointFuzzy) a = ({(0 : Fin 4), 1} : Set (Fin 4))) ∧
    (∀ a : NonBot unitInterval, (a.1 : ℝ) = 1 / 2 →
      mSectionGet a.2 '' exactLevel ((mValFunctor isTotallyConnected_unitInterval).obj
        fourPointFuzzy) a = ({(2 : Fin 4)} : Set (Fin 4))) ∧
    (∀ a : NonBot unitInterval, (a.1 : ℝ) = 1 →
      mSectionGet a.2 '' exactLevel ((mValFunctor isTotallyConnected_unitInterval).obj
        fourPointFuzzy) a = ({(3 : Fin 4)} : Set (Fin 4))) ∧
    (∀ a : NonBot unitInterval, (a.1 : ℝ) ∉ ({1 / 3, 1 / 2, 1} : Set ℝ) →
      IsEmpty (exactLevel ((mValFunctor isTotallyConnected_unitInterval).obj
        fourPointFuzzy) a)) ∧
    (∀ (n : ℕ) (a : NonBot unitInterval), (a.1 : ℝ) = (1 : ℝ) / (n + 1 : ℕ) →
      mSectionGet a.2 '' exactLevel ((mValFunctor isTotallyConnected_unitInterval).obj
        invNatFuzzy) a = ({n} : Set ℕ)) ∧
    (∀ a : NonBot unitInterval, (∀ n : ℕ, (a.1 : ℝ) ≠ (1 : ℝ) / (n + 1 : ℕ)) →
      IsEmpty (exactLevel ((mValFunctor isTotallyConnected_unitInterval).obj
        invNatFuzzy) a)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; rw [image_mSectionGet_exactLevel]; dsimp only [fourPointFuzzy, CFuzCat.of]; ext i
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Subtype.ext_iff, nonBotUnitIntervalEquivIoc_symm_apply_coe, ha]
    fin_cases i <;> simp only [fourPointVal] <;> norm_num
  · intro a ha; rw [image_mSectionGet_exactLevel]; dsimp only [fourPointFuzzy, CFuzCat.of]; ext i
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff,
      nonBotUnitIntervalEquivIoc_symm_apply_coe, ha]
    fin_cases i <;> simp only [fourPointVal] <;> norm_num
  · intro a ha; rw [image_mSectionGet_exactLevel]; dsimp only [fourPointFuzzy, CFuzCat.of]; ext i
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff,
      nonBotUnitIntervalEquivIoc_symm_apply_coe, ha]
    fin_cases i <;> simp only [fourPointVal] <;> norm_num
  · intro a ha
    refine ⟨fun ⟨s, hs⟩ ↦ ?_⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin 4, mSectionGet a.2 s = i := ⟨mSectionGet a.2 s, rfl⟩
    have hval := (exactLevel_mVal_iff isTotallyConnected_unitInterval fourPointFuzzy a s).mp hs
    rw [hi] at hval
    have hcoe := congrArg (fun x : NonBot unitInterval ↦ (x.1 : ℝ)) hval
    dsimp only [fourPointFuzzy, CFuzCat.of] at hcoe
    rw [nonBotUnitIntervalEquivIoc_symm_apply_coe] at hcoe
    fin_cases i <;> simp only [fourPointVal] at hcoe <;> exact ha (by simp [← hcoe])
  · intro n a ha; rw [image_mSectionGet_exactLevel]; dsimp only [invNatFuzzy, CFuzCat.of]; ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff,
      nonBotUnitIntervalEquivIoc_symm_apply_coe, ha, one_div]
    refine ⟨fun hm ↦ Nat.cast_injective (add_right_cancel
      (by simpa using congrArg Inv.inv hm : (m : ℝ) + 1 = (n : ℝ) + 1)),
      by rintro rfl; push_cast; rfl⟩
  · intro a ha
    refine ⟨fun ⟨s, hs⟩ ↦ ?_⟩
    have hval := (exactLevel_mVal_iff isTotallyConnected_unitInterval invNatFuzzy a s).mp hs
    have hcoe := congrArg (fun x : NonBot unitInterval ↦ (x.1 : ℝ)) hval
    dsimp only [invNatFuzzy, CFuzCat.of] at hcoe
    rw [nonBotUnitIntervalEquivIoc_symm_apply_coe] at hcoe
    exact ha (mSectionGet a.2 s) hcoe.symm

end

end Papers.arxiv_2603_03375
