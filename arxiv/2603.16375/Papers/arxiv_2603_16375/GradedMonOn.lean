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

public import «Papers».arxiv_2603_16375.ProfunctorComposition
public import «Papers».arxiv_2603_16375.GradedMonoidal
public import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Fixed-Object-Monoid Graded Monoidal Categories and Monoids in Profunctors

Formalization of the fixed-object-monoid carrier `GradedMonCatOn` and the forward half of
Theorem `\label{egradismon}` (`arxivmain.tex` L1569–1626) of Matthew Earnshaw, Chad Nester,
and Mario Román, *Monoidal categories graded by partial commutative monoids*
(`arXiv:2603.16375v1`), under standard Lean axioms.

## Main declarations

* `GradedMonCatOn`, `GradedMonCatOn.toGradedMonCat`, `GradedMonCatOn.gradedMonOnEquivSubtype`,
  `GradedMonCatOnHom`, `instCategoryGradedMonCatOn`: `E`-graded monoidal categories with fixed
  monoid of objects `(M, *, 1)` and their identity-on-objects fixed-grade morphisms.
* `monHomSet`, `monRegrade`, `monLaxTensor`, `monLaxUnit`, `monComp`, `monId`, and coherence
  lemmas `1(i)–(x)`, `2(i)–(iii)`, `3(i)–(iv)`, `4(i)–(ii)`: elementary unpacking of a monoid
  object `P : Mon (LaxConvProf E M)`.
* `monFiberCat`, `monToGradedMonOnFunctor`, `monToGradedMonOn`: the forward functor
  `Mon (LaxConvProf E M) ⥤ GradedMonCatOn E M`.

## Source correspondence

* `GradedMonCatOn`, `monHomSet`..`monComp_id`, `monToGradedMonOnFunctor`: Section 6,
  Theorem `\label{egradismon}` (`arxivmain.tex` L1569–1626).
-/

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory MonoidalCategory Opposite

universe w v u

/-! ### `E`-graded monoidal categories on a fixed monoid of objects `(M, *, 1)` -/

/-- An `E`-graded monoidal category whose strict monoid of objects is fixed to `(M, *, 1)`. -/
structure GradedMonCatOn (E : PartialCommMonoid.{w}) (M : Type u) [Monoid M] :
    Type (max w u v + 1) where
  /-- Fiber category `C_a` on `M` for each grade `a : E`. -/
  fiberCat (a : E) : Category.{max w u v} M
  /-- Identity-on-objects regrading action `(-)_a^b` on morphisms for `a ≤ b`. -/
  regrade {a b : E} (h : E.extLE a b) {X Y : M} : (fiberCat a).Hom X Y → (fiberCat b).Hom X Y
  /-- Preservation of identities by regrading functors. -/
  regrade_id {a b : E} (h : E.extLE a b) (X : M) :
    regrade h ((fiberCat a).id X) = (fiberCat b).id X
  /-- Preservation of sequential composition by regrading functors. -/
  regrade_comp {a b : E} (h : E.extLE a b) {X Y Z : M}
    (f : (fiberCat a).Hom X Y) (g : (fiberCat a).Hom Y Z) :
    regrade h ((fiberCat a).comp f g) = (fiberCat b).comp (regrade h f) (regrade h g)
  /-- Partial monoidal product `(⊗)_{a, b}` on morphisms for orthogonal grades `a ⊥ b`. -/
  tensorHom {a b : E} (hab : E.Orth a b) {X Y X' Y' : M} :
    (fiberCat a).Hom X Y → (fiberCat b).Hom X' Y' →
      (fiberCat (E.add hab)).Hom (X * X') (Y * Y')
  /-- `(Reg-Act)` reflexivity: `f_a^a = f`. -/
  regrade_refl {a : E} {X Y : M} (f : (fiberCat a).Hom X Y) :
    regrade (E.extLE_refl a) f = f
  /-- `(Reg-Act)` transitivity: `(f_a^b)_b^c = f_a^c`. -/
  regrade_regrade {a b c : E} (hab : E.extLE a b) (hbc : E.extLE b c) {X Y : M}
    (f : (fiberCat a).Hom X Y) :
    regrade hbc (regrade hab f) = regrade (E.extLE_trans hab hbc) f
  /-- `(Reg-⊗)`: `(f ⊗ g)_{a ⊕ b}^{c ⊕ d} = f_a^c ⊗ g_b^d`. -/
  regrade_tensorHom {a b c d : E} (hab : E.Orth a b) (hcd : E.Orth c d)
    (hac : E.extLE a c) (hbd : E.extLE b d) {X Y X' Y' : M}
    (f : (fiberCat a).Hom X Y) (g : (fiberCat b).Hom X' Y') :
    regrade (E.add_extLE_add hac hbd) (tensorHom hab f g) =
      tensorHom hcd (regrade hac f) (regrade hbd g)
  /-- `(⊗-U-A)` right unitality: `f ⊗ id_1 ≍ f`. -/
  tensorHom_unit_right {a : E} {X Y : M} (f : (fiberCat a).Hom X Y) :
    HEq (tensorHom (E.orth_zero a) f ((fiberCat E.zero).id 1)) f
  /-- `(⊗-U-A)` left unitality: `id_1 ⊗ f ≍ f`. -/
  tensorHom_unit_left {a : E} {X Y : M} (f : (fiberCat a).Hom X Y) :
    HEq (tensorHom (E.zero_orth a) ((fiberCat E.zero).id 1) f) f
  /-- `(⊗-U-A)` associativity: `(f ⊗ g) ⊗ h ≍ f ⊗ (g ⊗ h)`. -/
  tensorHom_assoc {a b c : E} (hab : E.Orth a b) (hab_c : E.Orth (E.add hab) c)
    {X₁ Y₁ X₂ Y₂ X₃ Y₃ : M}
    (f : (fiberCat a).Hom X₁ Y₁) (g : (fiberCat b).Hom X₂ Y₂) (h : (fiberCat c).Hom X₃ Y₃) :
    HEq (tensorHom hab_c (tensorHom hab f g) h)
      (tensorHom (E.orth_assoc_right_sum hab hab_c) f
        (tensorHom (E.orth_assoc_right hab hab_c) g h))
  /-- `(⊗-ID)`: `id_X ⊗ id_Y ≍ id_{X * Y}` at grade `0`. -/
  tensorHom_idZero (X Y : M) :
    HEq (tensorHom (E.orth_zero E.zero) ((fiberCat E.zero).id X) ((fiberCat E.zero).id Y))
      ((fiberCat E.zero).id (X * Y))
  /-- `(Inter)` interchange law: `(f ⨾ h) ⊗ (g ⨾ k) = (f ⊗ g) ⨾ (h ⊗ k)`. -/
  tensorHom_comp {a b : E} (hab : E.Orth a b) {X Y Z X' Y' Z' : M}
    (f : (fiberCat a).Hom X Y) (h : (fiberCat a).Hom Y Z)
    (g : (fiberCat b).Hom X' Y') (k : (fiberCat b).Hom Y' Z') :
    tensorHom hab ((fiberCat a).comp f h) ((fiberCat b).comp g k) =
      (fiberCat (E.add hab)).comp (tensorHom hab f g) (tensorHom hab h k)

namespace GradedMonCatOn

section Helpers

variable {E : PartialCommMonoid.{w}} {M : Type u} [Monoid M]

/-- Morphisms from `X` to `Y` at grade `a` in `C : GradedMonCatOn E M`. -/
abbrev Hom (C : GradedMonCatOn.{w, v, u} E M) (a : E) (X Y : M) : Type (max w u v) :=
  (C.fiberCat a).Hom X Y

/-- Embed a `GradedMonCatOn E M` as a `GradedMonCat E` with object monoid `(M, *, 1)`. -/
@[expose]
def toGradedMonCat (C : GradedMonCatOn.{w, v, u} E M) : GradedMonCat.{w, max w u v, u} E where
  Obj := M
  tensorObj := (· * ·)
  tensorUnit := 1
  tensor_assoc := mul_assoc
  unit_tensor := one_mul
  tensor_unit := mul_one
  fiberCat := C.fiberCat
  regrade := C.regrade
  regrade_id := C.regrade_id
  regrade_comp := C.regrade_comp
  tensorHom := C.tensorHom
  regrade_refl := C.regrade_refl
  regrade_regrade := C.regrade_regrade
  regrade_tensorHom := C.regrade_tensorHom
  tensorHom_unit_right := C.tensorHom_unit_right
  tensorHom_unit_left := C.tensorHom_unit_left
  tensorHom_assoc := C.tensorHom_assoc
  tensorHom_idZero := C.tensorHom_idZero
  tensorHom_comp := C.tensorHom_comp

@[simp]
theorem toGradedMonCat_Obj (C : GradedMonCatOn.{w, v, u} E M) :
    C.toGradedMonCat.Obj = M := rfl

@[simp]
theorem toGradedMonCat_tensorObj (C : GradedMonCatOn.{w, v, u} E M) :
    HEq C.toGradedMonCat.tensorObj ((· * ·) : M → M → M) := HEq.rfl

@[simp]
theorem toGradedMonCat_tensorUnit (C : GradedMonCatOn.{w, v, u} E M) :
    HEq C.toGradedMonCat.tensorUnit (1 : M) := HEq.rfl

@[simp]
theorem toGradedMonCat_fiberCat (C : GradedMonCatOn.{w, v, u} E M) :
    C.toGradedMonCat.fiberCat = C.fiberCat := rfl

/-- Heterogeneous extensionality for `GradedMonCatOn E M`. -/
theorem ext_of_heq {C D : GradedMonCatOn.{w, v, u} E M}
    (hfiber : C.fiberCat = D.fiberCat)
    (hregrade : HEq (@C.regrade) (@D.regrade))
    (htensorHom : HEq (@C.tensorHom) (@D.tensorHom)) : C = D := by
  cases C with
  | mk fC rC _ _ tC _ _ _ _ _ _ _ _ =>
    cases D with
    | mk fD rD _ _ tD _ _ _ _ _ _ _ _ =>
      dsimp only at hfiber hregrade htensorHom
      subst hfiber
      cases eq_of_heq hregrade
      cases eq_of_heq htensorHom
      rfl

/-- `toGradedMonCat` is injective on `GradedMonCatOn E M`. -/
theorem toGradedMonCat_injective :
    Function.Injective (toGradedMonCat (E := E) (M := M)) := by
  intro C D h
  refine ext_of_heq (eq_of_heq (by
    change HEq C.toGradedMonCat.fiberCat D.toGradedMonCat.fiberCat; rw [h])) ?_ ?_
  · change HEq (@C.toGradedMonCat.regrade) (@D.toGradedMonCat.regrade)
    rw [h]
  · change HEq (@C.toGradedMonCat.tensorHom) (@D.toGradedMonCat.tensorHom)
    rw [h]

/-- Congruence of `regrade` with respect to `HEq` across equal grades and objects. -/
theorem regrade_heq (C : GradedMonCatOn.{w, v, u} E M) {a₁ a₂ b₁ b₂ : E} {X₁ X₂ Y₁ Y₂ : M}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hx : X₁ = X₂) (hy : Y₁ = Y₂)
    (h₁ : E.extLE a₁ b₁) (h₂ : E.extLE a₂ b₂)
    {u : C.Hom a₁ X₁ Y₁} {v : C.Hom a₂ X₂ Y₂} (huv : HEq u v) :
    HEq (C.regrade h₁ u) (C.regrade h₂ v) := by
  subst ha; subst hb; subst hx; subst hy; cases eq_of_heq huv; rfl

end Helpers

/-- Bijection between `GradedMonCatOn E M` and the subtype of `GradedMonCat E` whose object
monoid `(Obj, tensorObj, tensorUnit)` agrees with `(M, *, 1)`. -/
def gradedMonOnEquivSubtype (E : PartialCommMonoid.{w}) (M : Type u) [Monoid M] :
    GradedMonCatOn.{w, v, u} E M ≃
      { C : GradedMonCat.{w, max w u v, u} E //
        C.Obj = M ∧ HEq C.tensorObj ((· * ·) : M → M → M) ∧ HEq C.tensorUnit (1 : M) } where
  toFun C := ⟨C.toGradedMonCat, rfl, HEq.rfl, HEq.rfl⟩
  invFun x := by
    rcases x with ⟨C, hObj, hmul, hone⟩
    cases C with
    | mk Obj tensorObj tensorUnit ta ut tu fiberCat regrade rid rcomp th rrefl rreg rth
        tur tul tassoc tid tcomp =>
      dsimp only at hObj
      subst hObj
      obtain rfl := eq_of_heq hmul
      obtain rfl := eq_of_heq hone
      exact
        { fiberCat := fiberCat
          regrade := regrade
          regrade_id := rid
          regrade_comp := rcomp
          tensorHom := th
          regrade_refl := rrefl
          regrade_regrade := rreg
          regrade_tensorHom := rth
          tensorHom_unit_right := tur
          tensorHom_unit_left := tul
          tensorHom_assoc := tassoc
          tensorHom_idZero := tid
          tensorHom_comp := tcomp }
  left_inv C := by cases C; rfl
  right_inv x := by
    rcases x with ⟨C, hObj, hmul, hone⟩
    cases C
    dsimp only at hObj
    subst hObj
    obtain rfl := eq_of_heq hmul
    obtain rfl := eq_of_heq hone
    rfl

end GradedMonCatOn

/-- Identity-on-objects fixed-grade morphisms between `GradedMonCatOn E M` objects. -/
structure GradedMonCatOnHom {E : PartialCommMonoid.{w}} {M : Type u} [Monoid M]
    (C D : GradedMonCatOn.{w, v, u} E M) : Type (max w u v) where
  /-- Action on morphisms at grade `e : E`. -/
  mapHom (e : E) {X Y : M} : (C.fiberCat e).Hom X Y → (D.fiberCat e).Hom X Y
  /-- Preservation of identities in each fiber `C_e`. -/
  map_id (e : E) (X : M) : mapHom e ((C.fiberCat e).id X) = (D.fiberCat e).id X
  /-- Preservation of sequential composition in each fiber `C_e`. -/
  map_comp (e : E) {X Y Z : M} (f : (C.fiberCat e).Hom X Y) (g : (C.fiberCat e).Hom Y Z) :
    mapHom e ((C.fiberCat e).comp f g) = (D.fiberCat e).comp (mapHom e f) (mapHom e g)
  /-- Strict preservation of orthogonal monoidal products. -/
  map_tensorHom {e e' : E} (h : E.Orth e e') {X Y X' Y' : M}
    (g : (C.fiberCat e).Hom X Y) (k : (C.fiberCat e').Hom X' Y') :
    mapHom (E.add h) (C.tensorHom h g k) = D.tensorHom h (mapHom e g) (mapHom e' k)
  /-- Preservation of regrading functors. -/
  map_regrade {e f : E} (h : E.extLE e f) {X Y : M} (g : (C.fiberCat e).Hom X Y) :
    mapHom f (C.regrade h g) = D.regrade h (mapHom e g)

namespace GradedMonCatOnHom

variable {E : PartialCommMonoid.{w}} {M : Type u} [Monoid M]
  {C D H : GradedMonCatOn.{w, v, u} E M}

@[ext]
theorem ext {F G : GradedMonCatOnHom C D}
    (h : ∀ (e : E) {X Y : M} (f : (C.fiberCat e).Hom X Y), F.mapHom e f = G.mapHom e f) :
    F = G := by
  cases F with
  | mk mF _ _ _ _ =>
    cases G with
    | mk mG _ _ _ _ =>
      have hm : @mF = @mG := funext fun e ↦ funext fun _ ↦ funext fun _ ↦ funext fun f ↦ h e f
      subst hm
      rfl

/-- Identity morphism in `GradedMonCatOn E M`. -/
@[expose]
def id (C : GradedMonCatOn.{w, v, u} E M) : GradedMonCatOnHom C C where
  mapHom _ {_ _} f := f
  map_id _ _ := rfl
  map_comp _ {_ _ _} _ _ := rfl
  map_tensorHom {_ _} _ {_ _ _ _} _ _ := rfl
  map_regrade {_ _} _ {_ _} _ := rfl

/-- Composition of morphisms in `GradedMonCatOn E M`. -/
@[expose]
def comp (F : GradedMonCatOnHom C D) (G : GradedMonCatOnHom D H) : GradedMonCatOnHom C H where
  mapHom e {_ _} f := G.mapHom e (F.mapHom e f)
  map_id e X := by rw [F.map_id, G.map_id]
  map_comp e {_ _ _} f g := by rw [F.map_comp, G.map_comp]
  map_tensorHom {_ _} h {_ _ _ _} g k := by rw [F.map_tensorHom, G.map_tensorHom]
  map_regrade {_ _} h {_ _} g := by rw [F.map_regrade, G.map_regrade]

end GradedMonCatOnHom

/-- Category structure on `GradedMonCatOn E M`. -/
@[implicit_reducible]
instance instCategoryGradedMonCatOn (E : PartialCommMonoid.{w}) (M : Type u) [Monoid M] :
    Category.{max w u v} (GradedMonCatOn.{w, v, u} E M) where
  Hom := GradedMonCatOnHom
  id := GradedMonCatOnHom.id
  comp := GradedMonCatOnHom.comp
  id_comp _ := GradedMonCatOnHom.ext fun _ _ _ _ ↦ rfl
  comp_id _ := GradedMonCatOnHom.ext fun _ _ _ _ ↦ rfl
  assoc _ _ _ := GradedMonCatOnHom.ext fun _ _ _ _ ↦ rfl

@[simp]
theorem GradedMonCatOn.id_mapHom {E : PartialCommMonoid.{w}} {M : Type u} [Monoid M]
    (C : GradedMonCatOn.{w, v, u} E M) (e : E) {X Y : M} (f : (C.fiberCat e).Hom X Y) :
    (𝟙 C : C ⟶ C).mapHom e f = f := rfl

@[simp]
theorem GradedMonCatOn.comp_mapHom {E : PartialCommMonoid.{w}} {M : Type u} [Monoid M]
    {C D H : GradedMonCatOn.{w, v, u} E M} (F : C ⟶ D) (G : D ⟶ H) (e : E) {X Y : M}
    (f : (C.fiberCat e).Hom X Y) :
    (F ≫ G).mapHom e f = G.mapHom e (F.mapHom e f) := rfl

/-! ### Elementary unpacking of `P : Mon (LaxConvProf E M)` -/

section UnpackMon

variable {E : PartialCommMonoid.{w}} {M : Type u} [Monoid M]

/-- Item `1(i)`: fiber hom-set `P_a(X; Y)` extracted from `P : Mon (LaxConvProf E M)`. -/
@[expose]
def monHomSet (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M)) (a : E) (X Y : M) :
    Type (max w u v) :=
  (P.X.objAt X Y).obj ⟨a⟩

/-- Item `1(ii)`: regrading map `(-)_a^b : P_a(X; Y) → P_b(X; Y)` for `a ≤ b`. -/
@[expose]
def monRegrade (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M)) {a b : E}
    (h : E.extLE a b) {X Y : M} : monHomSet P a X Y → monHomSet P b X Y :=
  (P.X.objAt X Y).map (homOfLE h)

/-- Transporting `objAt.map (homOfLE h)` across a grade equality `a = b`. -/
theorem objAt_map_homOfLE_heq (P : LaxConvProf.{v, w, u} E M) (X Y : M)
    {a b : ExtensionOrder E} (h : a ≤ b) (heq : a = b) (x : (P.objAt X Y).obj a) :
    HEq ((P.objAt X Y).map (homOfLE h) x) x := by
  subst heq
  rw [show homOfLE h = 𝟙 a from rfl, (P.objAt X Y).toFunctor.map_id]
  rfl

/-- Transporting `monRegrade P h f` across `a = b` yields `HEq` to `f`. -/
theorem monRegrade_heq_of_eq (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a b : E} (h : E.extLE a b) (heq : a = b) {X Y : M} (f : monHomSet P a X Y) :
    HEq (monRegrade P h f) f :=
  objAt_map_homOfLE_heq P.X X Y h (congrArg ExtensionOrder.mk heq) f

/-- Item `1(iii)` reflexivity: `f_a^a = f`. -/
theorem monRegrade_refl (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a : E} {X Y : M} (f : monHomSet P a X Y) :
    monRegrade P (E.extLE_refl a) f = f := by
  change (P.X.objAt X Y).map (𝟙 (⟨a⟩ : ExtensionOrder E)) f = f
  rw [(P.X.objAt X Y).toFunctor.map_id]
  rfl

/-- Item `1(iii)` transitivity: `(f_a^b)_b^c = f_a^c`. -/
theorem monRegrade_regrade (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a b c : E} (hab : E.extLE a b) (hbc : E.extLE b c) {X Y : M} (f : monHomSet P a X Y) :
    monRegrade P hbc (monRegrade P hab f) = monRegrade P (E.extLE_trans hab hbc) f := by
  change ((P.X.objAt X Y).map (homOfLE hab) ≫
    (P.X.objAt X Y).map (homOfLE hbc)) f = _
  rw [← (P.X.objAt X Y).toFunctor.map_comp]
  rfl

/-- Item `1(iv)`: lax monoidal product `f ⊗_{a, b; c} g` for `a ⊕ b ≤ c`. -/
@[expose]
noncomputable def monLaxTensor (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a b c : E} (habc : pcmAddExtLE E a b c) {X Y X' Y' : M}
    (f : monHomSet P a X Y) (g : monHomSet P b X' Y') :
    monHomSet P c (X * X') (Y * Y') :=
  (P.X.μ X Y X' Y').app ⟨c⟩ (convMk ⟨a⟩ ⟨b⟩ habc f g)

/-- Item `1(v)`: lax monoidal unit `η_a ∈ P_a(1; 1)`. -/
@[expose]
def monLaxUnit (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M)) (a : E) :
    monHomSet P a 1 1 :=
  P.X.ε.app ⟨a⟩ PUnit.unit

/-- Item `1(vi)`: quotient compatibility `(f_a^{a'}) ⊗_{a', b'; c} (g_b^{b'}) = f ⊗_{a, b; c} g`. -/
theorem monLaxTensor_compat (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a a' b b' c : E} (ha : E.extLE a a') (hb : E.extLE b b')
    (habc : pcmAddExtLE E a b c) (ha'b'c : pcmAddExtLE E a' b' c) {X Y X' Y' : M}
    (f : monHomSet P a X Y) (g : monHomSet P b X' Y') :
    monLaxTensor P ha'b'c (monRegrade P ha f) (monRegrade P hb g) =
      monLaxTensor P habc f g := by
  unfold monLaxTensor monRegrade
  rw [← convMk_eq_of_le (F := P.X.objAt X Y) (G := P.X.objAt X' Y') (c := ⟨c⟩)
    (a := ⟨a⟩) (a' := ⟨a'⟩) (b := ⟨b⟩) (b' := ⟨b'⟩) ha hb habc ha'b'c f g]

/-- Item `1(vii)`: naturality of the lax unit `(η_c)_c^{c'} = η_{c'}`. -/
theorem monLaxUnit_nat (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {c c' : E} (h : E.extLE c c') :
    monRegrade P h (monLaxUnit P c) = monLaxUnit P c' :=
  P.X.ε.naturality_le (c := ⟨c⟩) (c' := ⟨c'⟩) h PUnit.unit

/-- Item `1(viii)`: naturality of `monLaxTensor` in the target grade `c ≤ d`. -/
theorem monLaxTensor_nat (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a b c d : E} (habc : pcmAddExtLE E a b c) (hcd : E.extLE c d) {X Y X' Y' : M}
    (f : monHomSet P a X Y) (g : monHomSet P b X' Y') :
    monRegrade P hcd (monLaxTensor P habc f g) =
      monLaxTensor P (habc.trans_extLE hcd) f g :=
  (P.X.μ X Y X' Y').naturality_le (c := ⟨c⟩) (c' := ⟨d⟩) hcd (convMk ⟨a⟩ ⟨b⟩ habc f g)

/-- Item `1(ix)`: associativity of `monLaxTensor` up to `HEq` over `mul_assoc`. -/
theorem monLaxTensor_assoc_heq (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a b x c y d : E} (habx : pcmAddExtLE E a b x) (hxcd : pcmAddExtLE E x c d)
    (hbcy : pcmAddExtLE E b c y) (hayd : pcmAddExtLE E a y d)
    {X₁ Y₁ X₂ Y₂ X₃ Y₃ : M} (f : monHomSet P a X₁ Y₁) (g : monHomSet P b X₂ Y₂)
    (h : monHomSet P c X₃ Y₃) :
    HEq (monLaxTensor P hxcd (monLaxTensor P habx f g) h)
      (monLaxTensor P hayd f (monLaxTensor P hbcy g h)) :=
  P.X.μ_assoc_heq X₁ Y₁ X₂ Y₂ X₃ Y₃ (a := ⟨a⟩) (b := ⟨b⟩) (x := ⟨x⟩) (c := ⟨c⟩)
    (y := ⟨y⟩) (d := ⟨d⟩) habx hxcd hbcy hayd f g h

/-- Item `1(x)` left unit: `η_a ⊗_{a, b; c} f ≍ f_b^c`. -/
theorem monLaxTensor_left_unit (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a b c : E} (habc : pcmAddExtLE E a b c) {X Y : M} (f : monHomSet P b X Y) :
    HEq (monLaxTensor P habc (monLaxUnit P a) f) (monRegrade P habc.extLE_right f) :=
  (P.X.left_unitality_heq X Y (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) habc f).symm

/-- Item `1(x)` right unit: `f ⊗_{a, b; c} η_b ≍ f_a^c`. -/
theorem monLaxTensor_right_unit (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a b c : E} (habc : pcmAddExtLE E a b c) {X Y : M} (f : monHomSet P a X Y) :
    HEq (monLaxTensor P habc f (monLaxUnit P b)) (monRegrade P habc.extLE_left f) :=
  (P.X.right_unitality_heq X Y (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) habc f).symm

/-- Item `2(i)`: grade-`a` sequential composition extracted from `MonObj.mul`. -/
@[expose]
noncomputable def monComp (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a : E} {X Y Z : M} (f : monHomSet P a X Y) (g : monHomSet P a Y Z) :
    monHomSet P a X Z :=
  (LaxConvProf.appAt (MonObj.mul (X := P.X)) X Z).app ⟨a⟩ ⟨Y, f, g⟩

/-- Item `2(ii)`: naturality of `monComp` in the grade `a ≤ b`. -/
theorem monComp_nat (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a b : E} (h : E.extLE a b) {X Y Z : M}
    (f : monHomSet P a X Y) (g : monHomSet P a Y Z) :
    monRegrade P h (monComp P f g) = monComp P (monRegrade P h f) (monRegrade P h g) :=
  (LaxConvProf.appAt (MonObj.mul (X := P.X)) X Z).naturality_le
    (c := ⟨a⟩) (c' := ⟨b⟩) h ⟨Y, f, g⟩

/-- Item `2(iii)`: interchange of `monComp` and `monLaxTensor` from monoidality of `mul`. -/
theorem monComp_monoidal (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a b c : E} (habc : pcmAddExtLE E a b c) {X Y Z X' Y' Z' : M}
    (f : monHomSet P a X Y) (g : monHomSet P a Y Z)
    (h : monHomSet P b X' Y') (k : monHomSet P b Y' Z') :
    monLaxTensor P habc (monComp P f g) (monComp P h k) =
      monComp P (monLaxTensor P habc f h) (monLaxTensor P habc g k) := by
  let mulHom : LaxConvProf.compProf P.X P.X ⟶ P.X := MonObj.mul (X := P.X)
  have hten := mulHom.isMonoidal.tensor
    (op (Discrete.mk X), Discrete.mk Z) (op (Discrete.mk X'), Discrete.mk Z')
  have happ := congrArg
    (fun φ ↦ φ.app ⟨c⟩ (convMk ⟨a⟩ ⟨b⟩ habc
      (⟨Y, f, g⟩ : ((LaxConvProf.compProf P.X P.X).objAt X Z).obj ⟨a⟩)
      (⟨Y', h, k⟩ : ((LaxConvProf.compProf P.X P.X).objAt X' Z').obj ⟨b⟩))) hten
  exact happ.symm

/-- Item `3(i)`: grade-`a` identity morphisms extracted from `MonObj.one`. -/
@[expose]
noncomputable def monId (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    (a : E) (X : M) : monHomSet P a X X :=
  (LaxConvProf.appAt (MonObj.one (X := P.X)) X X).app ⟨a⟩ (ULift.up (PLift.up rfl))

/-- Item `3(ii)`: naturality of `monId` in the grade `a ≤ b`. -/
theorem monId_nat (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a b : E} (h : E.extLE a b) (X : M) :
    monRegrade P h (monId P a X) = monId P b X :=
  (LaxConvProf.appAt (MonObj.one (X := P.X)) X X).naturality_le
    (c := ⟨a⟩) (c' := ⟨b⟩) h (ULift.up (PLift.up rfl))

/-- Item `3(iii)`: monoidality `(id_X)_a ⊗_{a, b; c} (id_Y)_b = (id_{X * Y})_c`. -/
theorem monId_monoidal (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a b c : E} (habc : pcmAddExtLE E a b c) (X Y : M) :
    monLaxTensor P habc (monId P a X) (monId P b Y) = monId P c (X * Y) := by
  let oneHom : LaxConvProf.unitProf.{v, w, u} E M ⟶ P.X := MonObj.one (X := P.X)
  have hten := oneHom.isMonoidal.tensor
    (op (Discrete.mk X), Discrete.mk X) (op (Discrete.mk Y), Discrete.mk Y)
  have happ := congrArg
    (fun φ ↦ φ.app ⟨c⟩ (convMk ⟨a⟩ ⟨b⟩ habc
      (ULift.up (PLift.up rfl) : ((LaxConvProf.unitProf.{v, w, u} E M).objAt X X).obj ⟨a⟩)
      (ULift.up (PLift.up rfl) : ((LaxConvProf.unitProf.{v, w, u} E M).objAt Y Y).obj ⟨b⟩))) hten
  exact happ.symm

/-- Item `3(iv)`: compatibility of `monId` and `monLaxUnit`: `η_c = (id_1)_c`. -/
theorem monId_eq_laxUnit (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M)) (c : E) :
    monLaxUnit P c = monId P c 1 := by
  let oneHom : LaxConvProf.unitProf.{v, w, u} E M ⟶ P.X := MonObj.one (X := P.X)
  have hu := oneHom.isMonoidal.unit
  have happ := congrArg (fun φ ↦ φ.app ⟨c⟩ PUnit.unit) hu
  exact happ.symm

/-- Item `4(i)`: associativity of `monComp` from `MonObj.mul_assoc`. -/
theorem monComp_assoc (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a : E} {X Y Z W : M} (f : monHomSet P a X Y) (g : monHomSet P a Y Z)
    (h : monHomSet P a Z W) :
    monComp P (monComp P f g) h = monComp P f (monComp P g h) := by
  have hassoc := MonObj.mul_assoc P.X
  let x₀ : ((LaxConvProf.compProf (LaxConvProf.compProf P.X P.X) P.X).objAt X W).obj ⟨a⟩ :=
    ⟨Y, f, ⟨Z, g, h⟩⟩
  have happ := congrArg
    (fun (α : LaxConvProf.compProf (LaxConvProf.compProf P.X P.X) P.X ⟶ P.X) ↦
      (LaxConvProf.appAt α X W).app ⟨a⟩ x₀)
    hassoc
  exact happ.symm

/-- Item `4(ii)` left unit: `(id_X)_a ⨾ f = f` from `MonObj.mul_one`. -/
theorem monId_comp (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a : E} {X Y : M} (f : monHomSet P a X Y) :
    monComp P (monId P a X) f = f := by
  have hunit := MonObj.mul_one P.X
  let x₀ : ((LaxConvProf.compProf P.X (LaxConvProf.unitProf.{v, w, u} E M)).objAt X Y).obj ⟨a⟩ :=
    ⟨X, ULift.up (PLift.up rfl), f⟩
  have happ := congrArg
    (fun (α : LaxConvProf.compProf P.X (LaxConvProf.unitProf.{v, w, u} E M) ⟶ P.X) ↦
      (LaxConvProf.appAt α X Y).app ⟨a⟩ x₀)
    hunit
  exact happ

/-- Item `4(ii)` right unit: `f ⨾ (id_Y)_a = f` from `MonObj.one_mul`. -/
theorem monComp_id (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a : E} {X Y : M} (f : monHomSet P a X Y) :
    monComp P f (monId P a Y) = f := by
  have hunit := MonObj.one_mul P.X
  let x₀ : ((LaxConvProf.compProf (LaxConvProf.unitProf.{v, w, u} E M) P.X).objAt X Y).obj ⟨a⟩ :=
    ⟨Y, f, ULift.up (PLift.up rfl)⟩
  have happ := congrArg
    (fun (α : LaxConvProf.compProf (LaxConvProf.unitProf.{v, w, u} E M) P.X ⟶ P.X) ↦
      (LaxConvProf.appAt α X Y).app ⟨a⟩ x₀)
    hunit
  exact happ

end UnpackMon

/-! ### Forward functor `Mon (LaxConvProf E M) ⥤ GradedMonCatOn E M` -/

section ForwardFunctor

variable {E : PartialCommMonoid.{w}} {M : Type u} [Monoid M]

/-- Fiber category `C_a` on `M` induced by `P : Mon (LaxConvProf E M)` at grade `a : E`. -/
@[expose, instance_reducible]
noncomputable def monFiberCat (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M)) (a : E) :
    Category.{max w u v} M where
  Hom := monHomSet P a
  id := monId P a
  comp := monComp P
  id_comp := monId_comp P
  comp_id := monComp_id P
  assoc := monComp_assoc P

@[simp]
theorem monFiberCat_Hom (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M)) (a : E)
    (X Y : M) :
    (monFiberCat P a).Hom X Y = monHomSet P a X Y := rfl

@[simp]
theorem monFiberCat_id (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M)) (a : E) (X : M) :
    (monFiberCat P a).id X = monId P a X := rfl

@[simp]
theorem monFiberCat_comp (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M)) (a : E)
    {X Y Z : M} (f : monHomSet P a X Y) (g : monHomSet P a Y Z) :
    (monFiberCat P a).comp f g = monComp P f g := rfl

/-- Congruence of `monLaxTensor` up to `HEq` across equal target grades `c₁ = c₂`. -/
theorem monLaxTensor_heq_of_eq (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a b c₁ c₂ : E} (hc : c₁ = c₂) (h₁ : pcmAddExtLE E a b c₁) (h₂ : pcmAddExtLE E a b c₂)
    {X Y X' Y' : M} (f : monHomSet P a X Y) (g : monHomSet P b X' Y') :
    HEq (monLaxTensor P h₁ f g) (monLaxTensor P h₂ f g) := by
  subst hc; rfl

/-- Congruence of `monId` up to `HEq` across equal grades `a = b`. -/
theorem monId_heq_of_eq (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a b : E} (h : a = b) (X : M) :
    HEq (monId P a X) (monId P b X) := by
  subst h; rfl

/-- Construct a `GradedMonCatOn E M` from a monoid object `P : Mon (LaxConvProf E M)`. -/
@[expose]
noncomputable def monToGradedMonOn (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M)) :
    GradedMonCatOn.{w, v, u} E M where
  fiberCat := monFiberCat P
  regrade := monRegrade P
  regrade_id := fun h X ↦ monId_nat P h X
  regrade_comp := fun {_ _} h {_ _ _} f g ↦ monComp_nat P h f g
  tensorHom := fun {_ _} hab {_ _ _ _} f g ↦ monLaxTensor P (pcmAddExtLE.self hab) f g
  regrade_refl := fun f ↦ monRegrade_refl P f
  regrade_regrade := fun {_ _ _} hab hbc {_ _} f ↦ monRegrade_regrade P hab hbc f
  regrade_tensorHom := fun {_ _ _ _} hab hcd hac hbd {_ _ _ _} f g ↦ by
    change monRegrade P (E.add_extLE_add hac hbd)
        (monLaxTensor P (pcmAddExtLE.self hab) f g) =
      monLaxTensor P (pcmAddExtLE.self hcd) (monRegrade P hac f) (monRegrade P hbd g)
    rw [monLaxTensor_nat]
    exact (monLaxTensor_compat P hac hbd _ (pcmAddExtLE.self hcd) f g).symm
  tensorHom_unit_right := fun {a _ _} f ↦ by
    change HEq (monLaxTensor P (pcmAddExtLE.self (E.orth_zero a)) f (monId P E.zero 1)) f
    rw [← monId_eq_laxUnit P E.zero]
    refine (monLaxTensor_right_unit P (pcmAddExtLE.self (E.orth_zero a)) f).trans ?_
    exact monRegrade_heq_of_eq P _ (E.add_zero_eq a).symm f
  tensorHom_unit_left := fun {a _ _} f ↦ by
    change HEq (monLaxTensor P (pcmAddExtLE.self (E.zero_orth a)) (monId P E.zero 1) f) f
    rw [← monId_eq_laxUnit P E.zero]
    refine (monLaxTensor_left_unit P (pcmAddExtLE.self (E.zero_orth a)) f).trans ?_
    exact monRegrade_heq_of_eq P _ (E.zero_add_eq a).symm f
  tensorHom_assoc := fun {a b c} hab hab_c {_ _ _ _ _ _} f g h ↦ by
    let hbc := E.orth_assoc_right hab hab_c
    let ha_bc := E.orth_assoc_right_sum hab hab_c
    have hs : E.add hab_c = E.add ha_bc := E.add_assoc_eq hab hab_c hbc ha_bc
    have hayd : pcmAddExtLE E a (E.add hbc) (E.add hab_c) := hs ▸ pcmAddExtLE.self ha_bc
    refine (monLaxTensor_assoc_heq P (pcmAddExtLE.self hab) (pcmAddExtLE.self hab_c)
      (pcmAddExtLE.self hbc) hayd f g h).trans ?_
    exact monLaxTensor_heq_of_eq P hs hayd (pcmAddExtLE.self ha_bc) f
      (monLaxTensor P (pcmAddExtLE.self hbc) g h)
  tensorHom_idZero := fun X Y ↦ by
    change HEq (monLaxTensor P (pcmAddExtLE.self (E.orth_zero E.zero))
        (monId P E.zero X) (monId P E.zero Y)) (monId P E.zero (X * Y))
    exact (heq_of_eq (monId_monoidal P (pcmAddExtLE.self (E.orth_zero E.zero)) X Y)).trans
      (monId_heq_of_eq P (E.add_zero_eq E.zero) (X * Y))
  tensorHom_comp := fun {_ _} hab {_ _ _ _ _ _} f h g k ↦
    monComp_monoidal P (pcmAddExtLE.self hab) f h g k

/-- The forward functor `Mon (LaxConvProf E M) ⥤ GradedMonCatOn E M`
(Theorem `\label{egradismon}`, `arxivmain.tex` L1569–1626). -/
@[expose]
noncomputable def monToGradedMonOnFunctor :
    CategoryTheory.Mon (LaxConvProf.{v, w, u} E M) ⥤ GradedMonCatOn.{w, v, u} E M where
  obj := monToGradedMonOn
  map {P Q} α :=
    { mapHom := fun e {_ _} f ↦ (LaxConvProf.appAt α.hom _ _).app ⟨e⟩ f
      map_id := fun e X ↦ by
        have hone : (MonObj.one (X := P.X)) ≫ α.hom = MonObj.one (X := Q.X) :=
          IsMonHom.one_hom α.hom
        exact congrArg
          (fun (β : LaxConvProf.unitProf.{v, w, u} E M ⟶ Q.X) ↦
            (LaxConvProf.appAt β X X).app ⟨e⟩ (ULift.up (PLift.up rfl))) hone
      map_comp := fun e {X Y Z} f g ↦ by
        have hmul : (MonObj.mul (X := P.X)) ≫ α.hom =
            (α.hom ⊗ₘ α.hom) ≫ MonObj.mul (X := Q.X) :=
          IsMonHom.mul_hom α.hom
        let x₀ : ((LaxConvProf.compProf P.X P.X).objAt X Z).obj ⟨e⟩ := ⟨Y, f, g⟩
        exact congrArg
          (fun (β : LaxConvProf.compProf P.X P.X ⟶ Q.X) ↦
            (LaxConvProf.appAt β X Z).app ⟨e⟩ x₀) hmul
      map_tensorHom := fun {e e'} h {X Y X' Y'} g k ↦ by
        have hten := α.hom.isMonoidal.tensor
          (op (Discrete.mk X), Discrete.mk Y) (op (Discrete.mk X'), Discrete.mk Y')
        exact congrArg
          (fun (φ : P.X.objAt X Y ⊗ P.X.objAt X' Y' ⟶ Q.X.objAt (X * X') (Y * Y')) ↦
            φ.app ⟨E.add h⟩ (convMk ⟨e⟩ ⟨e'⟩ (pcmAddExtLE.self h) g k)) hten
      map_regrade := fun {e f} h {X Y} g ↦
        ((LaxConvProf.appAt α.hom X Y).naturality_le (c := ⟨e⟩) (c' := ⟨f⟩) h g).symm }
  map_id _ := GradedMonCatOnHom.ext fun _ _ _ _ ↦ rfl
  map_comp _ _ := GradedMonCatOnHom.ext fun _ _ _ _ ↦ rfl

@[simp]
theorem monToGradedMonOnFunctor_obj (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M)) :
    monToGradedMonOnFunctor.obj P = monToGradedMonOn P := rfl

@[simp]
theorem monToGradedMonOn_fiberCat (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M)) (a : E) :
    (monToGradedMonOn P).fiberCat a = monFiberCat P a := rfl

@[simp]
theorem monToGradedMonOn_regrade (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a b : E} (h : E.extLE a b) {X Y : M} (f : monHomSet P a X Y) :
    (monToGradedMonOn P).regrade h f = monRegrade P h f := rfl

@[simp]
theorem monToGradedMonOn_tensorHom (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M))
    {a b : E} (hab : E.Orth a b) {X Y X' Y' : M}
    (f : monHomSet P a X Y) (g : monHomSet P b X' Y') :
    (monToGradedMonOn P).tensorHom hab f g = monLaxTensor P (pcmAddExtLE.self hab) f g := rfl

@[simp]
theorem monToGradedMonOnFunctor_map_mapHom
    {P Q : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M)} (α : P ⟶ Q) (e : E) {X Y : M}
    (f : (monFiberCat P e).Hom X Y) :
    (monToGradedMonOnFunctor.map α).mapHom e f =
      (LaxConvProf.appAt α.hom X Y).app ⟨e⟩ f := rfl

end ForwardFunctor

end Papers.arxiv_2603_16375

end
