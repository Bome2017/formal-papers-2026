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

public import «Papers».arxiv_2603_16375.GradedMonoidal
public import PaperLib.CategoryTheory.FiberedCategory.IndexedBundle

/-!
# Morphisms and Split Fibration of PCM-Graded Monoidal Categories

Formalization of the second half of Section 3 (`arxivmain.tex` L1057–1192) of Matthew Earnshaw,
Chad Nester, and Mario Román, *Monoidal categories graded by partial commutative monoids*
(`arXiv:2603.16375v1`), under standard Lean axioms.

## Main declarations

* `GradedMonHom`, `EGradMonCat`, `EGradMonHom`: morphisms of PCM-graded monoidal categories
  and the category `E-GradMon` over a fixed partial commutative monoid `E`.
* `oneGradMonEquivStrictMonCat`: equivalence `1-GradMon ≌ StrictMonCat` over the terminal
  one-element PCM `pcmOne`.
* `pullbackGradedMonCat`, `gradMonIndexedFunctor`: reindexing `φ* : F-GradMon ⥤ E-GradMon` and
  the contravariant indexed functor `(-)-GradMon : PCMᵒᵖ ⥤ Cat`.
* `GradMon`, `GradMon.forget`, `GradMon.instIsFiberedForget`, `GradMonDirect`,
  `gradMonIsoDirect`: the total category `GradMon` and its split Grothendieck fibration over
  `PartialCommMonoid`.

## Source correspondence

* `oneGradMonEquivStrictMonCat`: Example 4 (`arxivmain.tex` L1057–1059).
* `GradedMonHom`, `EGradMonCat`: Definition 9 (`arxivmain.tex` L1157–1168).
* `pullbackGradedMonCat`, `gradMonIndexedFunctor`: Proposition 2 (`arxivmain.tex` L1173–1182).
* `GradMon`, `GradMon.instIsFiberedForget`, `gradMonIsoDirect`: Definition 10
  (`arxivmain.tex` L1182–1187).
-/

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory Opposite

universe w v u

/-! ### Morphisms of PCM-graded monoidal categories and fixed-grade categories `E-GradMon` -/

/-- A morphism `(M, φ) : (C, E) → (D, F)` of PCM-graded monoidal categories, comprising a
monoid homomorphism `objMap` on objects, a PCM homomorphism `gradeMap : E → F`, and functors
`M_e : C_e → D_{φ(e)}` acting as `objMap` on objects and preserving orthogonal monoidal products
and regradings. -/
structure GradedMonHom {E F : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) (D : GradedMonCat.{w, v, u} F) :
    Type (max w u v) where
  /-- Action `M` on objects. -/
  objMap : C.Obj → D.Obj
  /-- Strict preservation of the tensor unit `I`. -/
  map_tensorUnit : objMap C.tensorUnit = D.tensorUnit
  /-- Strict preservation of object tensor products. -/
  map_tensorObj (X Y : C.Obj) :
    objMap (C.tensorObj X Y) = D.tensorObj (objMap X) (objMap Y)
  /-- Underlying homomorphism `φ : E → F` of partial commutative monoids. -/
  gradeMap : PCMHom E F
  /-- Action `M_e : C_e(X; Y) → D_{φ(e)}(M X; M Y)` on morphisms at grade `e`. -/
  mapHom (e : E) {X Y : C.Obj} : C.Hom e X Y → D.Hom (gradeMap e) (objMap X) (objMap Y)
  /-- Preservation of identities in each fiber `C_e`. -/
  map_id (e : E) (X : C.Obj) :
    mapHom e ((C.fiberCat e).id X) = (D.fiberCat (gradeMap e)).id (objMap X)
  /-- Preservation of sequential composition in each fiber `C_e`. -/
  map_comp (e : E) {X Y Z : C.Obj} (f : C.Hom e X Y) (g : C.Hom e Y Z) :
    mapHom e ((C.fiberCat e).comp f g) =
      (D.fiberCat (gradeMap e)).comp (mapHom e f) (mapHom e g)
  /-- Preservation of orthogonal monoidal products: `M_{e ⊕ e'}(g ⊗ h) ≍ M_e(g) ⊗ M_{e'}(h)`. -/
  map_tensorHom {e e' : E} (h : E.Orth e e') {X Y X' Y' : C.Obj}
    (g : C.Hom e X Y) (k : C.Hom e' X' Y') :
    HEq (mapHom (E.add h) (C.tensorHom h g k))
      (D.tensorHom (gradeMap.map_orth h) (mapHom e g) (mapHom e' k))
  /-- Preservation of regradings: `M_f(g_e^f) = M_e(g)_{φ(e)}^{φ(f)}`. -/
  map_regrade {e f : E} (h : E.extLE e f) {X Y : C.Obj} (g : C.Hom e X Y) :
    mapHom f (C.regrade h g) = D.regrade (gradeMap.map_extLE h) (mapHom e g)

namespace GradedMonHom

variable {E F G : PartialCommMonoid.{w}}
  {C : GradedMonCat.{w, v, u} E} {D : GradedMonCat.{w, v, u} F}
  {H : GradedMonCat.{w, v, u} G}

@[ext]
theorem ext {M N : GradedMonHom C D}
    (hobj : ∀ X : C.Obj, M.objMap X = N.objMap X)
    (hgrade : ∀ e : E, M.gradeMap e = N.gradeMap e)
    (hmap : ∀ (e : E) {X Y : C.Obj} (f : C.Hom e X Y), HEq (M.mapHom e f) (N.mapHom e f)) :
    M = N := by
  have ho : M.objMap = N.objMap := funext hobj
  have hg : M.gradeMap = N.gradeMap := PCMHom.ext hgrade
  cases M with
  | mk oM _ _ gM mM _ _ _ _ =>
    cases N with
    | mk oN _ _ gN mN _ _ _ _ =>
      dsimp only at ho hg; subst ho; subst hg
      have hm : @mM = @mN := funext fun e ↦ funext fun _ ↦ funext fun _ ↦ funext fun f ↦
        eq_of_heq (hmap e f)
      subst hm; rfl

/-- The monoid homomorphism `(C_obj, ⊗_C, I_C) →* (D_obj, ⊗_D, I_D)` underlying `M`. -/
def toObjMonoidHom (M : GradedMonHom C D) :
    let _ := C.objMonoid
    let _ := D.objMonoid
    C.Obj →* D.Obj :=
  let _ := C.objMonoid
  let _ := D.objMonoid
  { toFun := M.objMap
    map_one' := M.map_tensorUnit
    map_mul' := M.map_tensorObj }

/-- The functor `M_e : C_e ⥤ D_{φ(e)}` at grade `e` packaged on `FiberObj`. -/
@[expose, simps]
def fiberFunctor (M : GradedMonHom C D) (e : E) :
    FiberObj C e ⥤ FiberObj D (M.gradeMap e) where
  obj X := ⟨M.objMap X.obj⟩
  map f := M.mapHom e f
  map_id X := M.map_id e X.obj
  map_comp f g := M.map_comp e f g

/-- Congruence of `mapHom` with respect to `HEq` across equal grades and objects. -/
theorem mapHom_heq (N : GradedMonHom D H) {a₁ a₂ : F} {X₁ X₂ Y₁ Y₂ : D.Obj}
    (ha : a₁ = a₂) (hx : X₁ = X₂) (hy : Y₁ = Y₂)
    {u : D.Hom a₁ X₁ Y₁} {v : D.Hom a₂ X₂ Y₂} (huv : HEq u v) :
    HEq (N.mapHom a₁ u) (N.mapHom a₂ v) := by
  let _ := N.mapHom a₁ u
  subst ha; subst hx; subst hy; cases eq_of_heq huv; rfl

/-- Identity morphism `(id_C, id_E)` of a PCM-graded monoidal category. -/
@[expose]
def id (C : GradedMonCat.{w, v, u} E) : GradedMonHom C C where
  objMap x := x
  map_tensorUnit := rfl
  map_tensorObj _ _ := rfl
  gradeMap := PCMHom.id E
  mapHom _ {_ _} f := f
  map_id _ _ := rfl
  map_comp _ {_ _ _} _ _ := rfl
  map_tensorHom {_ _} _ {_ _ _ _} _ _ := HEq.rfl
  map_regrade {_ _} _ {_ _} _ := rfl

/-- Composition of morphisms of PCM-graded monoidal categories. -/
@[expose]
def comp (M : GradedMonHom C D) (N : GradedMonHom D H) : GradedMonHom C H :=
  let mapHom' : ∀ (e : E) {X Y : C.Obj},
      C.Hom e X Y → H.Hom ((N.gradeMap.comp M.gradeMap) e) (N.objMap (M.objMap X))
        (N.objMap (M.objMap Y)) :=
    fun e {_ _} f ↦ N.mapHom (M.gradeMap e) (M.mapHom e f)
  { objMap := fun x ↦ N.objMap (M.objMap x)
    map_tensorUnit := by rw [M.map_tensorUnit, N.map_tensorUnit]
    map_tensorObj := fun X Y ↦ by rw [M.map_tensorObj, N.map_tensorObj]
    gradeMap := PCMHom.comp N.gradeMap M.gradeMap
    mapHom := mapHom'
    map_id := fun e X ↦ by dsimp [mapHom']; rw [M.map_id, N.map_id]; rfl
    map_comp := fun e {_ _ _} f g ↦ by dsimp [mapHom']; rw [M.map_comp, N.map_comp]; rfl
    map_tensorHom := fun {_ _} h {_ _ _ _} g k ↦
      (N.mapHom_heq (M.gradeMap.map_add h) (M.map_tensorObj _ _) (M.map_tensorObj _ _)
        (M.map_tensorHom h g k)).trans
        (N.map_tensorHom (M.gradeMap.map_orth h) (M.mapHom _ g) (M.mapHom _ k))
    map_regrade := fun {e f} h {_ _} g ↦
      (congrArg (N.mapHom (M.gradeMap f)) (M.map_regrade h g)).trans
        (N.map_regrade (M.gradeMap.map_extLE h) (M.mapHom e g)) }

end GradedMonHom

/-- Objects of the category `E-GradMon` of `E`-graded monoidal categories over a fixed PCM `E`. -/
@[ext]
structure EGradMonCat (E : PartialCommMonoid.{w}) : Type (max w u v + 1) where
  /-- Underlying `E`-graded monoidal category. -/
  toGradedMonCat : GradedMonCat.{w, v, u} E

/-- A morphism `(M, id_E)` in `E-GradMon` between two `E`-graded monoidal categories over the
same PCM `E`. -/
structure EGradMonHom {E : PartialCommMonoid.{w}}
    (C D : EGradMonCat.{w, v, u} E) : Type (max w u v) where
  /-- Action `M` on objects. -/
  objMap : C.toGradedMonCat.Obj → D.toGradedMonCat.Obj
  /-- Strict preservation of the tensor unit `I`. -/
  map_tensorUnit : objMap C.toGradedMonCat.tensorUnit = D.toGradedMonCat.tensorUnit
  /-- Strict preservation of object tensor products. -/
  map_tensorObj (X Y : C.toGradedMonCat.Obj) :
    objMap (C.toGradedMonCat.tensorObj X Y) = D.toGradedMonCat.tensorObj (objMap X) (objMap Y)
  /-- Action `M_e : C_e(X; Y) → D_e(M X; M Y)` on morphisms at grade `e`. -/
  mapHom (e : E) {X Y : C.toGradedMonCat.Obj} :
    C.toGradedMonCat.Hom e X Y → D.toGradedMonCat.Hom e (objMap X) (objMap Y)
  /-- Preservation of identities in each fiber `C_e`. -/
  map_id (e : E) (X : C.toGradedMonCat.Obj) :
    mapHom e ((C.toGradedMonCat.fiberCat e).id X) = (D.toGradedMonCat.fiberCat e).id (objMap X)
  /-- Preservation of sequential composition in each fiber `C_e`. -/
  map_comp (e : E) {X Y Z : C.toGradedMonCat.Obj}
    (f : C.toGradedMonCat.Hom e X Y) (g : C.toGradedMonCat.Hom e Y Z) :
    mapHom e ((C.toGradedMonCat.fiberCat e).comp f g) =
      (D.toGradedMonCat.fiberCat e).comp (mapHom e f) (mapHom e g)
  /-- Preservation of orthogonal monoidal products. -/
  map_tensorHom {e e' : E} (h : E.Orth e e') {X Y X' Y' : C.toGradedMonCat.Obj}
    (g : C.toGradedMonCat.Hom e X Y) (k : C.toGradedMonCat.Hom e' X' Y') :
    HEq (mapHom (E.add h) (C.toGradedMonCat.tensorHom h g k))
      (D.toGradedMonCat.tensorHom h (mapHom e g) (mapHom e' k))
  /-- Preservation of regradings. -/
  map_regrade {e f : E} (h : E.extLE e f) {X Y : C.toGradedMonCat.Obj}
    (g : C.toGradedMonCat.Hom e X Y) :
    mapHom f (C.toGradedMonCat.regrade h g) = D.toGradedMonCat.regrade h (mapHom e g)

namespace EGradMonHom

variable {E : PartialCommMonoid.{w}} {C D H : EGradMonCat.{w, v, u} E}

@[ext]
theorem ext {M N : EGradMonHom C D}
    (hobj : ∀ X : C.toGradedMonCat.Obj, M.objMap X = N.objMap X)
    (hmap : ∀ (e : E) {X Y : C.toGradedMonCat.Obj} (f : C.toGradedMonCat.Hom e X Y),
      HEq (M.mapHom e f) (N.mapHom e f)) :
    M = N := by
  have ho : M.objMap = N.objMap := funext hobj
  cases M with
  | mk oM _ _ mM _ _ _ _ =>
    cases N with
    | mk oN _ _ mN _ _ _ _ =>
      dsimp only at ho; subst ho
      have hm : @mM = @mN := funext fun e ↦ funext fun _ ↦ funext fun _ ↦ funext fun f ↦
        eq_of_heq (hmap e f)
      subst hm; rfl

/-- View a fixed-grade morphism `M : EGradMonHom C D` as
`(M, id_E) : GradedMonHom C.toGradedMonCat D.toGradedMonCat`. -/
@[expose]
def toGradedMonHom (M : EGradMonHom C D) :
    GradedMonHom C.toGradedMonCat D.toGradedMonCat where
  objMap := M.objMap
  map_tensorUnit := M.map_tensorUnit
  map_tensorObj := M.map_tensorObj
  gradeMap := PCMHom.id E
  mapHom := M.mapHom
  map_id := M.map_id
  map_comp := M.map_comp
  map_tensorHom := M.map_tensorHom
  map_regrade := M.map_regrade

/-- Identity morphism in `E-GradMon`. -/
@[expose]
def id (C : EGradMonCat.{w, v, u} E) : EGradMonHom C C where
  objMap x := x
  map_tensorUnit := rfl
  map_tensorObj _ _ := rfl
  mapHom _ {_ _} f := f
  map_id _ _ := rfl
  map_comp _ {_ _ _} _ _ := rfl
  map_tensorHom {_ _} _ {_ _ _ _} _ _ := HEq.rfl
  map_regrade {_ _} _ {_ _} _ := rfl

/-- Composition of morphisms in `E-GradMon`. -/
@[expose]
def comp (M : EGradMonHom C D) (N : EGradMonHom D H) : EGradMonHom C H where
  objMap x := N.objMap (M.objMap x)
  map_tensorUnit := by rw [M.map_tensorUnit, N.map_tensorUnit]
  map_tensorObj X Y := by rw [M.map_tensorObj, N.map_tensorObj]
  mapHom e {_ _} f := N.mapHom e (M.mapHom e f)
  map_id e X := by rw [M.map_id, N.map_id]
  map_comp e {_ _ _} f g := by rw [M.map_comp, N.map_comp]
  map_tensorHom {_ _} h {_ _ _ _} g k :=
    (N.toGradedMonHom.mapHom_heq rfl (M.map_tensorObj _ _) (M.map_tensorObj _ _)
      (M.map_tensorHom h g k)).trans
      (N.map_tensorHom h (M.mapHom _ g) (M.mapHom _ k))
  map_regrade {_ _} h {_ _} g := by rw [M.map_regrade h g, N.map_regrade h]

/-- Canonical bijection identifying `EGradMonHom C D` with morphisms
`(M, φ) : GradedMonHom C.toGradedMonCat D.toGradedMonCat` having `φ = id_E`. -/
@[expose] def equivGradedMonHomId :
    EGradMonHom C D ≃
      { M : GradedMonHom C.toGradedMonCat D.toGradedMonCat // M.gradeMap = PCMHom.id E } where
  toFun M := ⟨M.toGradedMonHom, rfl⟩
  invFun M :=
    let hg : ∀ e : E, M.1.gradeMap e = e := fun e ↦ DFunLike.congr_fun M.2 e
    { objMap := M.1.objMap
      map_tensorUnit := M.1.map_tensorUnit
      map_tensorObj := M.1.map_tensorObj
      mapHom := fun e {_ _} f ↦ D.toGradedMonCat.castGrade (hg e) (M.1.mapHom e f)
      map_id := fun e X ↦ by rw [M.1.map_id, D.toGradedMonCat.castGrade_id]
      map_comp := fun e {_ _ _} f g ↦ by rw [M.1.map_comp, D.toGradedMonCat.castGrade_comp]
      map_tensorHom := fun {e e'} h {_ _ _ _} g k ↦
        (D.toGradedMonCat.castGrade_heq (hg (E.add h)) _).trans
          ((M.1.map_tensorHom h g k).trans
            (D.toGradedMonCat.tensorHom_heq (hg e) (hg e') rfl rfl rfl rfl
              (M.1.gradeMap.map_orth h) h
              (D.toGradedMonCat.castGrade_heq (hg e) _).symm
              (D.toGradedMonCat.castGrade_heq (hg e') _).symm))
      map_regrade := fun {e f} h {_ _} g ↦ by
        rw [M.1.map_regrade]
        exact eq_of_heq ((D.toGradedMonCat.castGrade_heq (hg f) _).trans
          (D.toGradedMonCat.regrade_heq (hg e) (hg f) rfl rfl _ h
            (D.toGradedMonCat.castGrade_heq (hg e) _).symm)) }
  left_inv _ := EGradMonHom.ext (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl
  right_inv := fun ⟨M, hM⟩ ↦ Subtype.ext <| GradedMonHom.ext (fun _ ↦ rfl)
    (fun e ↦ (DFunLike.congr_fun hM e).symm)
    fun e {_ _} f ↦ D.toGradedMonCat.castGrade_heq (DFunLike.congr_fun hM e) (M.mapHom e f)

end EGradMonHom

/-- Category instance on `EGradMonCat E` (`E-GradMon`) with morphisms `EGradMonHom`. -/
instance instCategoryEGradMonCat (E : PartialCommMonoid.{w}) :
    Category.{max w u v} (EGradMonCat.{w, v, u} E) where
  Hom := EGradMonHom
  id := EGradMonHom.id
  comp := EGradMonHom.comp
  id_comp _ := EGradMonHom.ext (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl
  comp_id _ := EGradMonHom.ext (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl
  assoc _ _ _ := EGradMonHom.ext (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl

theorem eGradMonHom_eq_eqToHom_comp {E : PartialCommMonoid.{w}}
    {C' C D' D : EGradMonCat.{w, v, u} E} (hC : C' = C) (hD : D' = D)
    (M' : C' ⟶ D') (M : C ⟶ D)
    (hobj : ∀ (X' : C'.toGradedMonCat.Obj) (X : C.toGradedMonCat.Obj),
      HEq X' X → HEq (M'.objMap X') (M.objMap X))
    (hmap : ∀ (e : E) {X' Y' : C'.toGradedMonCat.Obj} {X Y : C.toGradedMonCat.Obj}
      (f' : C'.toGradedMonCat.Hom e X' Y') (f : C.toGradedMonCat.Hom e X Y),
      HEq X' X → HEq Y' Y → HEq f' f → HEq (M'.mapHom e f') (M.mapHom e f)) :
    M' = eqToHom hC ≫ M ≫ eqToHom hD.symm := by
  subst hC; subst hD
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact EGradMonHom.ext (fun X ↦ eq_of_heq (hobj X X HEq.rfl))
    fun e {_ _} f ↦ hmap e f f HEq.rfl HEq.rfl HEq.rfl

/-! ### Extensionality for `GradedMonCat` and equivalence of `1`-graded monoidal categories -/

/-- Extensionality for `GradedMonCat E` across heterogeneous equality of structure fields. -/
theorem GradedMonCat.ext_of_heq {E : PartialCommMonoid.{w}} {C D : GradedMonCat.{w, v, u} E}
    (hObj : C.Obj = D.Obj)
    (htensorObj : HEq C.tensorObj D.tensorObj)
    (htensorUnit : HEq C.tensorUnit D.tensorUnit)
    (hfiber : HEq C.fiberCat D.fiberCat)
    (hregrade : HEq (@C.regrade) (@D.regrade))
    (htensorHom : HEq (@C.tensorHom) (@D.tensorHom)) :
    C = D := by
  cases C; cases D
  dsimp only at hObj htensorObj htensorUnit hfiber hregrade htensorHom
  subst hObj
  cases eq_of_heq htensorObj; cases eq_of_heq htensorUnit
  cases eq_of_heq hfiber; cases eq_of_heq hregrade; cases eq_of_heq htensorHom
  rfl

/-- Functor extracting the underlying `StrictMonCat` at grade `0` from a `pcmOne`-graded monoidal
category. -/
@[expose]
def oneGradMonToStrictMonCat :
    EGradMonCat.{w, v, u} pcmOne.{w} ⥤ StrictMonCat.{v, u} where
  obj C := C.toGradedMonCat.zeroStrictMonCat
  map {C D} M :=
    { toFunctor :=
        let _ := C.toGradedMonCat.fiberCat pcmOne.zero
        let _ := D.toGradedMonCat.fiberCat pcmOne.zero
        { obj := M.objMap
          map := M.mapHom pcmOne.zero
          map_id := M.map_id pcmOne.zero
          map_comp := M.map_comp pcmOne.zero }
      map_tensorUnit := M.map_tensorUnit
      map_tensorObj := M.map_tensorObj
      map_tensorHom := fun f g ↦
        M.map_tensorHom (pcmOne.orth_zero pcmOne.zero) f g }
  map_id _ := by
    apply StrictMonFunctor.ext
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro X; rfl
    · intro X Y f
      exact eqToHom_comp_eq_of_heq'' rfl rfl HEq.rfl
  map_comp _ _ := by
    apply StrictMonFunctor.ext
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro X; rfl
    · intro X Y f
      exact eqToHom_comp_eq_of_heq'' rfl rfl HEq.rfl

/-- Inverse functor equipping any `StrictMonCat` with its unique `pcmOne`-grading. -/
@[expose]
def strictMonCatToOneGradMon :
    StrictMonCat.{v, u} ⥤ EGradMonCat.{w, v, u} pcmOne.{w} where
  obj V := ⟨GradedMonCat.ofStrictMonCat pcmOne.{w} V⟩
  map F :=
    { objMap := F.toFunctor.obj
      map_tensorUnit := F.map_tensorUnit
      map_tensorObj := F.map_tensorObj
      mapHom := fun _ {_ _} f ↦ F.toFunctor.map f
      map_id := fun _ X ↦ F.toFunctor.map_id X
      map_comp := fun _ {_ _ _} f g ↦ F.toFunctor.map_comp f g
      map_tensorHom := fun {_ _} _ {_ _ _ _} g k ↦ F.map_tensorHom g k
      map_regrade := fun {_ _} _ {_ _} _ ↦ rfl }
  map_id _ := EGradMonHom.ext (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl
  map_comp _ _ := EGradMonHom.ext (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl

private theorem oneGradMon_left_inv_raw (C : GradedMonCat.{w, v, u} pcmOne.{w}) :
    GradedMonCat.ofStrictMonCat pcmOne.{w} C.zeroStrictMonCat = C := by
  cases C with
  | mk oC tC uC taC utC tuC fC rC ridC rcompC thC rreflC rregC rthC turC tulC tassocC tidC tcompC =>
    have hf : (fun _ : pcmOne.{w} ↦ fC pcmOne.zero) = fC := funext fun a ↦ by cases a; rfl
    refine GradedMonCat.ext_of_heq rfl HEq.rfl HEq.rfl (heq_of_eq hf) ?_ ?_
    · dsimp only [GradedMonCat.ofStrictMonCat, GradedMonCat.zeroStrictMonCat,
        GradedMonCat.strictMonCatOfIdempotent]
      refine Function.hfunext rfl fun a a' ha ↦ ?_
      cases a; cases a'; cases eq_of_heq ha
      refine Function.hfunext rfl fun b b' hb ↦ ?_
      cases b; cases b'; cases eq_of_heq hb
      refine Function.hfunext rfl fun h₁ h₂ _ ↦
        Function.hfunext rfl fun X X' hX ↦
          Function.hfunext rfl fun Y Y' hY ↦
            Function.hfunext (by cases eq_of_heq hX; cases eq_of_heq hY; rfl) fun f g hfg ↦ ?_
      cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hfg
      exact heq_of_eq (rreflC f).symm
    · dsimp only [GradedMonCat.ofStrictMonCat, GradedMonCat.zeroStrictMonCat,
        GradedMonCat.strictMonCatOfIdempotent, GradedMonCat.castGrade]
      refine Function.hfunext rfl fun a a' ha ↦ ?_
      cases a; cases a'; cases eq_of_heq ha
      refine Function.hfunext rfl fun b b' hb ↦ ?_
      cases b; cases b'; cases eq_of_heq hb
      refine Function.hfunext rfl fun hab₁ hab₂ _ ↦
        Function.hfunext rfl fun X X' hX ↦
          Function.hfunext rfl fun Y Y' hY ↦
            Function.hfunext rfl fun Z Z' hZ ↦
              Function.hfunext rfl fun W W' hW ↦
                Function.hfunext (by cases eq_of_heq hX; cases eq_of_heq hY; rfl) fun f f' hf ↦
                  Function.hfunext (by cases eq_of_heq hZ; cases eq_of_heq hW; rfl) fun g g' hg ↦ ?_
      cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hZ; cases eq_of_heq hW
      cases eq_of_heq hf; cases eq_of_heq hg
      exact HEq.rfl

theorem oneGradMon_left_inv (C : EGradMonCat.{w, v, u} pcmOne.{w}) :
    strictMonCatToOneGradMon.{w, v, u}.obj (oneGradMonToStrictMonCat.{w, v, u}.obj C) = C :=
  EGradMonCat.ext (oneGradMon_left_inv_raw C.toGradedMonCat)

theorem oneGradMon_right_inv (V : StrictMonCat.{v, u}) :
    oneGradMonToStrictMonCat.{w, v, u}.obj (strictMonCatToOneGradMon.{w, v, u}.obj V) = V := by
  cases V
  rfl

theorem oneGradMon_map_comp_eq {C D : EGradMonCat.{w, v, u} pcmOne.{w}} (M : C ⟶ D) :
    (oneGradMonToStrictMonCat ⋙ strictMonCatToOneGradMon).map M =
      eqToHom (oneGradMon_left_inv C) ≫ M ≫ eqToHom (oneGradMon_left_inv D).symm :=
  eGradMonHom_eq_eqToHom_comp (oneGradMon_left_inv C) (oneGradMon_left_inv D) _ M
    (fun _ _ hX ↦ by cases eq_of_heq hX; rfl)
    fun e {_ _ _ _} f' f hX hY hf ↦ by
      cases e; cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl

theorem oneGradMon_right_map_comp_eq {V W : StrictMonCat.{v, u}} (F : V ⟶ W) :
    (strictMonCatToOneGradMon.{w, v, u} ⋙ oneGradMonToStrictMonCat.{w, v, u}).map F =
      eqToHom (oneGradMon_right_inv.{w, v, u} V) ≫ F ≫
        eqToHom (oneGradMon_right_inv.{w, v, u} W).symm := by
  have heq : ∀ {P Q : StrictMonCat.{v, u}} (hP : P = V) (hQ : Q = W) (G : P ⟶ Q),
      (∀ (X' : P.Obj) (X : V.Obj), HEq X' X → HEq (G.toFunctor.obj X') (F.toFunctor.obj X)) →
      (∀ {X' Y' : P.Obj} {X Y : V.Obj} (f' : X' ⟶ Y') (f : X ⟶ Y),
        HEq X' X → HEq Y' Y → HEq f' f → HEq (G.toFunctor.map f') (F.toFunctor.map f)) →
      G = eqToHom hP ≫ F ≫ eqToHom hQ.symm := by
    intro P Q hP hQ G ho hm
    subst hP; subst hQ
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply StrictMonFunctor.ext
    refine CategoryTheory.Functor.ext ?_ ?_
    · exact fun X ↦ eq_of_heq (ho X X HEq.rfl)
    · intro X Y f
      exact eqToHom_comp_eq_of_heq'' (eq_of_heq (ho X X HEq.rfl))
        (eq_of_heq (ho Y Y HEq.rfl)) (hm f f HEq.rfl HEq.rfl HEq.rfl)
  exact heq (oneGradMon_right_inv V) (oneGradMon_right_inv W) _
    (fun _ _ hX ↦ by cases eq_of_heq hX; rfl)
    fun _ _ hX hY hf ↦ by cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl

/-- Equivalence of categories between `pcmOne`-graded monoidal categories and strict monoidal
categories (`1-GradMon ≌ StrictMonCat`). -/
def oneGradMonEquivStrictMonCat :
    EGradMonCat.{w, v, u} pcmOne.{w} ≌ StrictMonCat.{v, u} where
  functor := oneGradMonToStrictMonCat
  inverse := strictMonCatToOneGradMon
  unitIso := NatIso.ofComponents (fun C ↦ eqToIso (oneGradMon_left_inv C).symm) fun {C D} M ↦ by
    change M ≫ eqToHom (oneGradMon_left_inv D).symm =
      eqToHom (oneGradMon_left_inv C).symm ≫
        (oneGradMonToStrictMonCat ⋙ strictMonCatToOneGradMon).map M
    rw [oneGradMon_map_comp_eq M, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  counitIso := NatIso.ofComponents (fun V ↦ eqToIso (oneGradMon_right_inv.{w, v, u} V))
    fun {V W} F ↦ by
      change (strictMonCatToOneGradMon.{w, v, u} ⋙ oneGradMonToStrictMonCat.{w, v, u}).map F ≫
          eqToHom (oneGradMon_right_inv.{w, v, u} W) =
        eqToHom (oneGradMon_right_inv.{w, v, u} V) ≫ F
      rw [oneGradMon_right_map_comp_eq.{w, v, u} F, Category.assoc, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
  functor_unitIso_comp C := by
    have ho1 : ∀ {P Q : EGradMonCat.{w, v, u} pcmOne.{w}} (h : P = Q)
        (A : P.toGradedMonCat.Obj), HEq ((eqToHom h : P ⟶ Q).objMap A) A := by
      intro P Q h _; subst h; rfl
    have ho2 : ∀ {P Q : StrictMonCat.{v, u}} (h : P = Q) (A : P.Obj),
        HEq ((eqToHom h : P ⟶ Q).toFunctor.obj A) A := by
      intro P Q h _; subst h; rfl
    have hm1 : ∀ {P Q : EGradMonCat.{w, v, u} pcmOne.{w}} (h : P = Q)
        {A B : P.toGradedMonCat.Obj} (u : P.toGradedMonCat.Hom pcmOne.zero A B),
        HEq ((eqToHom h : P ⟶ Q).mapHom pcmOne.zero u) u := by
      intro P Q h _ _ _; subst h; rfl
    have hm2 : ∀ {P Q : StrictMonCat.{v, u}} (h : P = Q)
        {A B : P.Obj} (u : A ⟶ B),
        HEq ((eqToHom h : P ⟶ Q).toFunctor.map u) u := by
      intro P Q h _ _ _; subst h; rfl
    change oneGradMonToStrictMonCat.map (eqToHom (oneGradMon_left_inv C).symm) ≫
        eqToHom (oneGradMon_right_inv.{w, v, u} (oneGradMonToStrictMonCat.obj C)) =
      𝟙 (oneGradMonToStrictMonCat.obj C)
    have hobj : ∀ A : (oneGradMonToStrictMonCat.obj C).Obj,
        (oneGradMonToStrictMonCat.map (eqToHom (oneGradMon_left_inv C).symm) ≫
          eqToHom (oneGradMon_right_inv.{w, v, u}
            (oneGradMonToStrictMonCat.obj C))).toFunctor.obj A = A := fun A ↦
      eq_of_heq ((ho2 (oneGradMon_right_inv.{w, v, u} (oneGradMonToStrictMonCat.obj C))
        ((eqToHom (oneGradMon_left_inv C).symm :
          C ⟶ strictMonCatToOneGradMon.obj (oneGradMonToStrictMonCat.obj C)).objMap A)).trans
        (ho1 (oneGradMon_left_inv C).symm A))
    apply StrictMonFunctor.ext
    refine CategoryTheory.Functor.ext hobj ?_
    intro X Y f
    exact eqToHom_comp_eq_of_heq'' (hobj X) (hobj Y)
      ((hm2 (oneGradMon_right_inv.{w, v, u} (oneGradMonToStrictMonCat.obj C))
        ((eqToHom (oneGradMon_left_inv C).symm :
          C ⟶ strictMonCatToOneGradMon.obj (oneGradMonToStrictMonCat.obj C)).mapHom
          pcmOne.zero f)).trans (hm1 (oneGradMon_left_inv C).symm f))

/-- Object-level bijection between `pcmOne`-graded monoidal categories and strict monoidal
categories. -/
def oneGradMonObjEquivStrictMonCat :
    EGradMonCat.{w, v, u} pcmOne.{w} ≃ StrictMonCat.{v, u} where
  toFun := oneGradMonToStrictMonCat.obj
  invFun := strictMonCatToOneGradMon.obj
  left_inv := oneGradMon_left_inv
  right_inv := oneGradMon_right_inv.{w, v, u}

/-- Strict isomorphism of categories in `Cat` between `pcmOne.{0}`-graded monoidal categories and
`StrictMonCat.{v, u}`. -/
def oneGradMonIsoStrictMonCat :
    Cat.of (EGradMonCat.{0, v, u} pcmOne.{0}) ≅ Cat.of StrictMonCat.{v, u} where
  hom := oneGradMonToStrictMonCat.{0, v, u}.toCatHom
  inv := strictMonCatToOneGradMon.{0, v, u}.toCatHom
  hom_inv_id := by
    ext : 1
    exact CategoryTheory.Functor.ext (fun C ↦ oneGradMon_left_inv C)
      fun _ _ M ↦ oneGradMon_map_comp_eq M
  inv_hom_id := by
    ext : 1
    exact CategoryTheory.Functor.ext (fun V ↦ oneGradMon_right_inv.{0, v, u} V)
      fun _ _ F ↦ oneGradMon_right_map_comp_eq.{0, v, u} F

/-! ### Pullback along PCM homomorphisms, indexed functor, and split fibration `GradMon` -/

private theorem localCastGrade_tensorHom_left {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) {a a' b s : E} (ha : a = a')
    (hab : E.Orth a b) (ha'b : E.Orth a' b) (hs : E.add ha'b = s)
    {X Y X' Y' : C.Obj} (f : C.Hom a X Y) (g : C.Hom b X' Y') :
    HEq (C.castGrade hs (C.tensorHom ha'b (C.castGrade ha f) g)) (C.tensorHom hab f g) :=
  (C.castGrade_heq hs _).trans
    (C.tensorHom_heq ha.symm rfl rfl rfl rfl rfl ha'b hab (C.castGrade_heq ha f) HEq.rfl)

private theorem localCastGrade_tensorHom_right {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) {a b b' s : E} (hb : b = b')
    (hab : E.Orth a b) (hab' : E.Orth a b') (hs : E.add hab' = s)
    {X Y X' Y' : C.Obj} (f : C.Hom a X Y) (g : C.Hom b X' Y') :
    HEq (C.castGrade hs (C.tensorHom hab' f (C.castGrade hb g))) (C.tensorHom hab f g) :=
  (C.castGrade_heq hs _).trans
    (C.tensorHom_heq rfl hb.symm rfl rfl rfl rfl hab' hab HEq.rfl (C.castGrade_heq hb g))

/-- Pullback `φ^* C` of an `F`-graded monoidal category `C` along a PCM homomorphism
`φ : E → F`, with fiber `(φ^* C)_e := C_{φ(e)}`. -/
@[expose]
def pullbackGradedMonCat {E F : PartialCommMonoid.{w}} (φ : PCMHom E F)
    (C : GradedMonCat.{w, v, u} F) : GradedMonCat.{w, v, u} E where
  Obj := C.Obj
  tensorObj := C.tensorObj
  tensorUnit := C.tensorUnit
  tensor_assoc := C.tensor_assoc
  unit_tensor := C.unit_tensor
  tensor_unit := C.tensor_unit
  fiberCat e := C.fiberCat (φ e)
  regrade := fun {_ _} h {_ _} f ↦ C.regrade (φ.map_extLE h) f
  regrade_id := fun {_ _} h X ↦ C.regrade_id (φ.map_extLE h) X
  regrade_comp := fun {_ _} h {_ _ _} f g ↦ C.regrade_comp (φ.map_extLE h) f g
  tensorHom := fun {_ _} hab {_ _ _ _} f g ↦
    C.castGrade (φ.map_add hab).symm (C.tensorHom (φ.map_orth hab) f g)
  regrade_refl := fun {_ _ _} f ↦ C.regrade_refl f
  regrade_regrade := fun {_ _ _} hab hbc {_ _} f ↦
    C.regrade_regrade (φ.map_extLE hab) (φ.map_extLE hbc) f
  regrade_tensorHom := fun {_ _ _ _} hab hcd hac hbd {_ _ _ _} f g ↦ by
    refine eq_of_heq ?_
    refine (C.regrade_heq (φ.map_add hab) (φ.map_add hcd) rfl rfl
      (φ.map_extLE (E.add_extLE_add hac hbd))
      (F.add_extLE_add (φ.map_extLE hac) (φ.map_extLE hbd))
      (C.castGrade_heq (φ.map_add hab).symm _)).trans ?_
    rw [C.regrade_tensorHom (φ.map_orth hab) (φ.map_orth hcd) (φ.map_extLE hac)
      (φ.map_extLE hbd) f g]
    exact (C.castGrade_heq (φ.map_add hcd).symm _).symm
  tensorHom_unit_right := fun {a _ _} f ↦
    (C.castGrade_heq (φ.map_add (E.orth_zero a)).symm _).trans
      ((C.tensorHom_heq rfl φ.map_zero rfl rfl rfl rfl (φ.map_orth (E.orth_zero a))
        (F.orth_zero (φ a)) HEq.rfl
        ((C.hom_heq_iff_castGrade φ.map_zero _ _).mpr
          (C.castGrade_id φ.map_zero C.tensorUnit))).trans
        (C.tensorHom_unit_right f))
  tensorHom_unit_left := fun {a _ _} f ↦
    (C.castGrade_heq (φ.map_add (E.zero_orth a)).symm _).trans
      ((C.tensorHom_heq φ.map_zero rfl rfl rfl rfl rfl (φ.map_orth (E.zero_orth a))
        (F.zero_orth (φ a))
        ((C.hom_heq_iff_castGrade φ.map_zero _ _).mpr
          (C.castGrade_id φ.map_zero C.tensorUnit)) HEq.rfl).trans
        (C.tensorHom_unit_left f))
  tensorHom_assoc := fun {a b c} hab hab_c {_ _ _ _ _ _} f g h ↦ by
    let hbc := E.orth_assoc_right hab hab_c
    let ha_bc := E.orth_assoc_right_sum hab hab_c
    have h1 : F.Orth (F.add (φ.map_orth hab)) (φ c) := (φ.map_add hab) ▸ φ.map_orth hab_c
    have h2 : F.Orth (φ a) (F.add (φ.map_orth hbc)) := (φ.map_add hbc) ▸ φ.map_orth ha_bc
    exact (localCastGrade_tensorHom_left C (φ.map_add hab).symm h1 (φ.map_orth hab_c)
      (φ.map_add hab_c).symm _ h).trans
      ((C.tensorHom_assoc' (φ.map_orth hab) (φ.map_orth hbc) h1 h2 f g h).trans
        (localCastGrade_tensorHom_right C (φ.map_add hbc).symm h2 (φ.map_orth ha_bc)
          (φ.map_add ha_bc).symm f _).symm)
  tensorHom_idZero X Y :=
    (C.castGrade_heq (φ.map_add (E.orth_zero E.zero)).symm _).trans
      ((C.tensorHom_heq φ.map_zero φ.map_zero rfl rfl rfl rfl
        (φ.map_orth (E.orth_zero E.zero)) (F.orth_zero F.zero)
        ((C.hom_heq_iff_castGrade φ.map_zero _ _).mpr (C.castGrade_id φ.map_zero X))
        ((C.hom_heq_iff_castGrade φ.map_zero _ _).mpr (C.castGrade_id φ.map_zero Y))).trans
        ((C.tensorHom_idZero X Y).trans
          ((C.hom_heq_iff_castGrade φ.map_zero _ _).mpr
            (C.castGrade_id φ.map_zero (C.tensorObj X Y))).symm))
  tensorHom_comp := fun {_ _} hab {_ _ _ _ _ _} f h g k ↦ by rw [C.tensorHom_comp, C.castGrade_comp]

/-- Change-of-base functor `φ^* : F-GradMon ⥤ E-GradMon` induced by a PCM homomorphism
`φ : E → F`. -/
@[expose, simps!]
def pullbackEGradMonFunctor {E F : PartialCommMonoid.{w}} (φ : PCMHom E F) :
    EGradMonCat.{w, v, u} F ⥤ EGradMonCat.{w, v, u} E where
  obj C := ⟨pullbackGradedMonCat φ C.toGradedMonCat⟩
  map {C D} P :=
    { objMap := P.objMap
      map_tensorUnit := P.map_tensorUnit
      map_tensorObj := P.map_tensorObj
      mapHom := fun e {_ _} f ↦ P.mapHom (φ e) f
      map_id := fun e X ↦ P.map_id (φ e) X
      map_comp := fun e {_ _ _} f g ↦ P.map_comp (φ e) f g
      map_tensorHom := fun {_ _} h {_ _ _ _} g k ↦
        (P.toGradedMonHom.mapHom_heq (φ.map_add h) rfl rfl
          (C.toGradedMonCat.castGrade_heq (φ.map_add h).symm _)).trans
          ((P.map_tensorHom (φ.map_orth h) g k).trans
            (D.toGradedMonCat.castGrade_heq (φ.map_add h).symm _).symm)
      map_regrade := fun {_ _} h {_ _} g ↦ P.map_regrade (φ.map_extLE h) g }
  map_id _ := EGradMonHom.ext (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl
  map_comp _ _ := EGradMonHom.ext (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl

/-- Pullback along the identity PCM homomorphism `id_E` is the identity on `GradedMonCat E`. -/
@[simp]
theorem pullbackGradedMonCat_id (E : PartialCommMonoid.{w}) (C : GradedMonCat.{w, v, u} E) :
    pullbackGradedMonCat (PCMHom.id E) C = C := by
  refine GradedMonCat.ext_of_heq rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq ?_)
  funext a b hab X Y X' Y' f g
  exact eq_of_heq (C.castGrade_heq ((PCMHom.id E).map_add hab).symm (C.tensorHom hab f g))

/-- Contravariant functoriality of `pullbackGradedMonCat` on PCM homomorphisms:
`(φ ≫ ψ)^* C = φ^* (ψ^* C)`. -/
@[simp]
theorem pullbackGradedMonCat_comp {E F G : PartialCommMonoid.{w}}
    (φ : E ⟶ F) (ψ : F ⟶ G) (C : GradedMonCat.{w, v, u} G) :
    pullbackGradedMonCat (φ ≫ ψ) C =
      pullbackGradedMonCat φ (pullbackGradedMonCat ψ C) := by
  refine GradedMonCat.ext_of_heq rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq ?_)
  funext a b hab X Y X' Y' f g
  dsimp only [pullbackGradedMonCat]
  have h1 := C.castGrade_heq ((φ ≫ ψ).map_add hab).symm
    (C.tensorHom ((φ ≫ ψ).map_orth hab) f g)
  have h2 := (pullbackGradedMonCat ψ C).castGrade_heq (PCMHom.map_add φ hab).symm
    (C.castGrade (PCMHom.map_add ψ (PCMHom.map_orth φ hab)).symm
      (C.tensorHom (PCMHom.map_orth ψ (PCMHom.map_orth φ hab)) f g))
  have h3 := C.castGrade_heq (PCMHom.map_add ψ (PCMHom.map_orth φ hab)).symm
    (C.tensorHom (PCMHom.map_orth ψ (PCMHom.map_orth φ hab)) f g)
  exact eq_of_heq (h1.trans (h2.trans h3).symm)

theorem eGradMon_eqToHom_objMap {E : PartialCommMonoid.{w}}
    {C D : EGradMonCat.{w, v, u} E} (h : C = D) (X : C.toGradedMonCat.Obj) :
    HEq ((eqToHom h : C ⟶ D).objMap X) X := by subst h; rfl

theorem eGradMon_eqToHom_mapHom {E : PartialCommMonoid.{w}}
    {C D : EGradMonCat.{w, v, u} E} (h : C = D) (e : E)
    {X Y : C.toGradedMonCat.Obj} (f : C.toGradedMonCat.Hom e X Y) :
    HEq ((eqToHom h : C ⟶ D).mapHom e f) f := by subst h; rfl

/-- `pullbackEGradMonFunctor` sends `𝟙 E` strictly to the identity functor `𝟭 (EGradMonCat E)`. -/
@[simp]
theorem pullbackEGradMonFunctor_id (E : PartialCommMonoid.{w}) :
    pullbackEGradMonFunctor (𝟙 E) = 𝟭 (EGradMonCat.{w, v, u} E) :=
  CategoryTheory.Functor.ext (fun C ↦ EGradMonCat.ext (pullbackGradedMonCat_id E C.toGradedMonCat))
    fun C D M ↦ eGradMonHom_eq_eqToHom_comp
      (EGradMonCat.ext (pullbackGradedMonCat_id E C.toGradedMonCat))
      (EGradMonCat.ext (pullbackGradedMonCat_id E D.toGradedMonCat)) _ M
      (fun _ _ hX ↦ by cases eq_of_heq hX; rfl)
      fun _ {_ _ _ _} _ _ hX hY hf ↦ M.toGradedMonHom.mapHom_heq rfl
        (eq_of_heq hX) (eq_of_heq hY) hf

/-- `pullbackEGradMonFunctor` sends `φ ≫ ψ` strictly to
`pullbackEGradMonFunctor ψ ⋙ pullbackEGradMonFunctor φ`. -/
@[simp]
theorem pullbackEGradMonFunctor_comp {E F G : PartialCommMonoid.{w}}
    (φ : E ⟶ F) (ψ : F ⟶ G) :
    pullbackEGradMonFunctor (φ ≫ ψ) =
      pullbackEGradMonFunctor.{w, v, u} ψ ⋙ pullbackEGradMonFunctor.{w, v, u} φ :=
  CategoryTheory.Functor.ext
    (fun C ↦ EGradMonCat.ext (pullbackGradedMonCat_comp φ ψ C.toGradedMonCat))
    fun C D M ↦ eGradMonHom_eq_eqToHom_comp
      (EGradMonCat.ext (pullbackGradedMonCat_comp φ ψ C.toGradedMonCat))
      (EGradMonCat.ext (pullbackGradedMonCat_comp φ ψ D.toGradedMonCat)) _ _
      (fun _ _ hX ↦ by cases eq_of_heq hX; rfl)
      fun _ {_ _ _ _} _ _ hX hY hf ↦ M.toGradedMonHom.mapHom_heq rfl
        (eq_of_heq hX) (eq_of_heq hY) hf

/-- Contravariant indexed functor `(-)-GradMon : PCMᵒᵖ ⥤ Cat` sending `op E` to `E-GradMon` and
`φ.op` to `φ^*`. -/
@[expose, simps]
def gradMonIndexedFunctor.{w', m'} :
    PartialCommMonoid.{w'}ᵒᵖ ⥤ Cat.{max w' m', max w' m' + 1} where
  obj E := Cat.of (EGradMonCat.{w', m', m'} (unop E))
  map φ := (pullbackEGradMonFunctor.{w', m', m'} φ.unop).toCatHom
  map_id E := by ext : 1; exact pullbackEGradMonFunctor_id (unop E)
  map_comp f g := by ext : 1; exact pullbackEGradMonFunctor_comp g.unop f.unop

/-- Base projection functor `IndexedBundle gradMonIndexedFunctor ⥤ PCM` of the split fibration
of PCM-graded monoidal categories. -/
@[expose]
def gradMonForget.{w', m'} :
    CategoryTheory.IndexedBundle gradMonIndexedFunctor.{w', m'} ⥤ PartialCommMonoid.{w'} :=
  CategoryTheory.IndexedBundle.forget gradMonIndexedFunctor.{w', m'}

/-- `gradMonForget` is a Grothendieck fibration (`Functor.IsFibered`) via
`CategoryTheory.IndexedBundle.instIsFiberedForget`. -/
instance instIsFiberedGradMonForget.{w', m'} : (gradMonForget.{w', m'}).IsFibered :=
  CategoryTheory.IndexedBundle.instIsFiberedForget

/-- Canonical fiber inclusion functor `E-GradMon ⥤ IndexedBundle gradMonIndexedFunctor` sending
`C` to `⟨E, C⟩` and `(M, id_E)` to its vertical bundle morphism over `𝟙 E`. -/
@[expose, simps!]
def fiberInclusion.{w', m'} (E : PartialCommMonoid.{w'}) :
    EGradMonCat.{w', m', m'} E ⥤
      CategoryTheory.IndexedBundle gradMonIndexedFunctor.{w', m'} where
  obj C := ⟨E, C⟩
  map M := CategoryTheory.IndexedBundle.verticalHom (Bun := gradMonIndexedFunctor.{w', m'}) M
  map_id C := CategoryTheory.IndexedBundle.verticalHom_id (Bun := gradMonIndexedFunctor.{w', m'}) C
  map_comp M N :=
    CategoryTheory.IndexedBundle.verticalHom_comp (Bun := gradMonIndexedFunctor.{w', m'}) M N

/-- The fiber inclusion functor `E-GradMon ⥤ IndexedBundle gradMonIndexedFunctor` is faithful,
exhibiting `E-GradMon` as a subcategory over `E`. -/
instance instFaithfulFiberInclusion.{w', m'} (E : PartialCommMonoid.{w'}) :
    (fiberInclusion.{w', m'} E).Faithful where
  map_injective {C D} {M N} h := by
    let C' : (gradMonIndexedFunctor.{w', m'}.obj (op E)) := C
    let D' : (gradMonIndexedFunctor.{w', m'}.obj (op E)) := D
    let M' : C' ⟶ D' := M
    let N' : C' ⟶ D' := N
    have hv : CategoryTheory.IndexedBundle.verticalHom (Bun := gradMonIndexedFunctor.{w', m'}) M' =
        CategoryTheory.IndexedBundle.verticalHom (Bun := gradMonIndexedFunctor.{w', m'}) N' := h
    rw [CategoryTheory.IndexedBundle.verticalHom_def,
      CategoryTheory.IndexedBundle.verticalHom_def] at hv
    have hfib := CategoryTheory.IndexedBundle.hom_fiber_eq_of_eq hv
    dsimp only at hfib
    simp only [eqToHom_refl, Category.comp_id] at hfib
    have hcancel := congrArg (fun k ↦ k ≫ eqToHom (Y := D') (by simp; rfl)) hfib
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hcancel
    exact hcancel

/-- Equivalence between morphisms `X ⟶ Y` in `IndexedBundle gradMonIndexedFunctor` and concrete
morphisms `GradedMonHom X.fiber.toGradedMonCat Y.fiber.toGradedMonCat`. -/
@[expose]
def gradMonHomEquiv.{w', m'}
    {X Y : CategoryTheory.IndexedBundle gradMonIndexedFunctor.{w', m'}} :
    (X ⟶ Y) ≃ GradedMonHom X.fiber.toGradedMonCat Y.fiber.toGradedMonCat where
  toFun f :=
    { objMap := f.fiber.objMap
      map_tensorUnit := f.fiber.map_tensorUnit
      map_tensorObj := f.fiber.map_tensorObj
      gradeMap := f.base
      mapHom := f.fiber.mapHom
      map_id := f.fiber.map_id
      map_comp := f.fiber.map_comp
      map_tensorHom := fun {_ _} h {_ _ _ _} g k ↦
        (f.fiber.map_tensorHom h g k).trans
          (Y.fiber.toGradedMonCat.castGrade_heq (f.base.map_add h).symm _)
      map_regrade := fun {_ _} h {_ _} g ↦ f.fiber.map_regrade h g }
  invFun M :=
    { base := M.gradeMap
      fiber :=
        { objMap := M.objMap
          map_tensorUnit := M.map_tensorUnit
          map_tensorObj := M.map_tensorObj
          mapHom := M.mapHom
          map_id := M.map_id
          map_comp := M.map_comp
          map_tensorHom := fun {_ _} h {_ _ _ _} g k ↦
            (M.map_tensorHom h g k).trans
              (Y.fiber.toGradedMonCat.castGrade_heq (M.gradeMap.map_add h).symm _).symm
          map_regrade := fun {_ _} h {_ _} g ↦ M.map_regrade h g } }
  left_inv f := CategoryTheory.IndexedBundle.hom_ext rfl (by
    rw [eqToHom_refl, Category.comp_id]
    exact EGradMonHom.ext (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl)
  right_inv _ := GradedMonHom.ext (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl

/-- Direct bundled object `(E, C)` of PCM-graded monoidal categories with `GradedMonHom` as
morphisms, used to witness the strict category isomorphism with
`IndexedBundle gradMonIndexedFunctor`. -/
@[ext]
structure GradMonDirect : Type (max w u v + 1) where
  /-- Grading partial commutative monoid `E`. -/
  base : PartialCommMonoid.{w}
  /-- `E`-graded monoidal category over `base`. -/
  fiber : GradedMonCat.{w, v, u} base

/-- Category structure on `GradMonDirect` given directly by `GradedMonHom`. -/
instance instCategoryGradMonDirect : Category.{max w u v} GradMonDirect.{w, v, u} where
  Hom X Y := GradedMonHom X.fiber Y.fiber
  id X := GradedMonHom.id X.fiber
  comp M N := GradedMonHom.comp M N
  id_comp _ := GradedMonHom.ext (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl
  comp_id _ := GradedMonHom.ext (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl
  assoc M N P := GradedMonHom.ext (fun _ ↦ rfl) (fun _ ↦ rfl)
    fun e {_ _} f ↦ by dsimp [GradedMonHom.comp]; rfl

/-- Forgetful projection `GradMonDirect ⥤ PartialCommMonoid`. -/
@[expose, simps]
def GradMonDirect.forget : GradMonDirect.{w, v, u} ⥤ PartialCommMonoid.{w} where
  obj X := X.base
  map M := (M : GradedMonHom _ _).gradeMap

/-- Comparison functor from `IndexedBundle gradMonIndexedFunctor` to `GradMonDirect`. -/
@[expose, simps]
def gradMonToDirect.{w', m'} :
    CategoryTheory.IndexedBundle gradMonIndexedFunctor.{w', m'} ⥤ GradMonDirect.{w', m', m'} where
  obj X := ⟨X.base, X.fiber.toGradedMonCat⟩
  map f := gradMonHomEquiv f
  map_id X := by
    have hC := pullbackGradedMonCat_id X.base X.fiber.toGradedMonCat
    exact GradedMonHom.ext (fun A ↦ eq_of_heq
        (eGradMon_eqToHom_objMap (EGradMonCat.ext hC.symm) A))
      (fun _ ↦ rfl) fun e {_ _} g ↦ eGradMon_eqToHom_mapHom (EGradMonCat.ext hC.symm) e g
  map_comp {X Y Z} f g := by
    have hZ := pullbackGradedMonCat_comp f.base g.base Z.fiber.toGradedMonCat
    exact GradedMonHom.ext (fun _ ↦ eq_of_heq
        (eGradMon_eqToHom_objMap (EGradMonCat.ext hZ.symm) _))
      (fun _ ↦ rfl) fun e {_ _} _ ↦ eGradMon_eqToHom_mapHom (EGradMonCat.ext hZ.symm) e _

/-- Inverse comparison functor from `GradMonDirect` to `IndexedBundle gradMonIndexedFunctor`. -/
@[expose, simps!]
def directToGradMon.{w', m'} :
    GradMonDirect.{w', m', m'} ⥤ CategoryTheory.IndexedBundle gradMonIndexedFunctor.{w', m'} where
  obj X := ⟨X.base, ⟨X.fiber⟩⟩
  map M := gradMonHomEquiv.symm M
  map_id X := by
    refine CategoryTheory.IndexedBundle.hom_ext ?_ ?_
    · rfl
    · dsimp
      have hC := pullbackGradedMonCat_id X.base X.fiber
      exact EGradMonHom.ext (fun A ↦ (eq_of_heq
          (eGradMon_eqToHom_objMap (EGradMonCat.ext hC.symm) A)).symm)
        fun e {_ _} g ↦ (eGradMon_eqToHom_mapHom (EGradMonCat.ext hC.symm) e g).symm
  map_comp {X Y Z} M N := by
    refine CategoryTheory.IndexedBundle.hom_ext ?_ ?_
    · rfl
    · dsimp
      have hZ := pullbackGradedMonCat_comp M.gradeMap N.gradeMap Z.fiber
      exact EGradMonHom.ext (fun _ ↦ (eq_of_heq
          (eGradMon_eqToHom_objMap (EGradMonCat.ext hZ.symm) _)).symm)
        fun e {_ _} _ ↦ (eGradMon_eqToHom_mapHom (EGradMonCat.ext hZ.symm) e _).symm

/-- Strict isomorphism of categories between `IndexedBundle gradMonIndexedFunctor` and the direct
category `GradMonDirect` of `(E, C)` pairs and `GradedMonHom`s. -/
noncomputable def gradMonIsoDirect.{w', m'} :
    Cat.of (CategoryTheory.IndexedBundle gradMonIndexedFunctor.{w', m'}) ≅
      Cat.of GradMonDirect.{w', m', m'} where
  hom := gradMonToDirect.{w', m'}.toCatHom
  inv := directToGradMon.{w', m'}.toCatHom
  hom_inv_id := by
    ext : 1
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro X; rfl
    · intro X Y f
      exact eqToHom_comp_eq_of_heq'' rfl rfl
        (heq_of_eq (Equiv.symm_apply_apply gradMonHomEquiv f))
  inv_hom_id := by
    ext : 1
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro X; rfl
    · intro X Y f
      exact eqToHom_comp_eq_of_heq'' rfl rfl
        (heq_of_eq (Equiv.apply_symm_apply (gradMonHomEquiv
          (X := directToGradMon.{w', m'}.obj X) (Y := directToGradMon.{w', m'}.obj Y)) f))

/-- `gradMonToDirect` commutes strictly with the base projections to `PartialCommMonoid`. -/
@[simp]
theorem gradMonToDirect_comp_forget.{w', m'} :
    gradMonToDirect.{w', m'} ⋙ GradMonDirect.forget.{w', m', m'} =
      gradMonForget.{w', m'} := by
  rw [gradMonForget, CategoryTheory.IndexedBundle.forget_def]
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro X; rfl
  · intro X Y f
    exact eqToHom_comp_eq_of_heq'' rfl rfl HEq.rfl

end Papers.arxiv_2603_16375

end
