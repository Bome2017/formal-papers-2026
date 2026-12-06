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

public import «Papers».arxiv_2603_16375.GradedFibration
public import Mathlib.CategoryTheory.Adjunction.Reflective

/-!
# Effectful Categories as 2-Graded Monoidal Categories and Coreflection

Formalization of Section 4 (before Section 4.1) and Appendix B.1 of Matthew Earnshaw, Chad
Nester, and Mario Román, *Monoidal categories graded by partial commutative monoids*
(`arXiv:2603.16375`, v1), under standard Lean axioms.

## Main declarations

* `GradedMonCat.interchange_zero_left`, `GradedMonCat.interchange_zero_right`,
  `GradedMonCat.interchange_right_zero_left`, `GradedMonCat.interchange_right_zero_right`,
  `GradedMonCat.regrade_zero_isCentral`, `GradedMonCat.toStrictEffectfulCat`: graded interchange
  laws for grade-`0` morphisms, centrality of `(-)_0^a`, and the induced strict effectful category
  at any grade `a : E`.
* `twoGradMonToEff`, `effToTwoGradMon`, `twoGradMonEquivEff`, `twoGradMonObjEquivEff`,
  `twoGradMonIsoEff`: equivalence and strict isomorphism of categories `2-GradMon ≅ Eff`.
* `HasTopGrade`, `pcmTwoToTop`, `GradMonTop`, `GradMonTopHom`, `instCategoryGradMonTop`:
  the subcategory `GradMonTop` of `GradMon` whose grading PCMs have a top element and whose
  morphisms preserve it.
* `twoGradMonInclusion`, `squashToTwoGradMon`, `twoGradMonCoreflection`,
  `instCoreflectiveTwoGradMonInclusion`, `effToGradMonTop`, `squashToEff`,
  `effToGradMonTopCoreflection`, `instCoreflectiveEffToGradMonTop`: full and faithful inclusion
  `2-GradMon ↪ GradMonTop` and its coreflector `R : GradMonTop ⥤ 2-GradMon` (and to `Eff`).
* `finBoolStateTwoGradMonCat`, `finBoolStateTwoGradMonCat_nondegenerate`: concrete non-degenerate
  `2`-graded monoidal category exhibiting non-central grade-`1` morphisms.

## Source correspondence

* `GradedMonCat.interchange_zero_left`..`GradedMonCat.regrade_zero_isCentral`: Lemma 4
  (`arxivmain.tex` L1197–1202) and Appendix B.1 (`L1838–1855`).
* `twoGradMonToEff`..`twoGradMonIsoEff`: Proposition 3 (`arxivmain.tex` L1204–1248).
* `HasTopGrade`, `GradMonTop`, `GradMonTopHom`: Definition 11 (`arxivmain.tex` L1250–1255).
* `twoGradMonInclusion`..`instCoreflectiveEffToGradMonTop`: Theorem 1 (`arxivmain.tex` L1258–1264).
-/

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory

universe w v u

/-! ### Graded interchange and centrality of grade-0 regradings (Lemma `lem:interchange`) -/

namespace GradedMonCat

variable {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)

private theorem whiskerRight_regrade_zero (a : E) {X Y : C.Obj}
    (f : C.Hom E.zero X Y) (A : C.Obj) :
    C.castGrade (E.add_zero_eq a)
        (C.tensorHom (E.orth_zero a) (C.regrade (E.zero_extLE a) f) (C.idZero A)) =
      C.castGrade (E.zero_add_eq a)
        (C.tensorHom (E.zero_orth a) f ((C.fiberCat a).id A)) := by
  refine eq_of_heq ?_
  have h1 : HEq (C.castGrade (E.add_zero_eq a)
        (C.tensorHom (E.orth_zero a) (C.regrade (E.zero_extLE a) f) (C.idZero A)))
      (C.regrade (E.add_extLE_add (hcd := E.orth_zero a) (E.zero_extLE a) (E.extLE_refl E.zero))
        (C.tensorHom (E.orth_zero E.zero) f (C.idZero A))) := by
    refine (C.castGrade_heq (E.add_zero_eq a) _).trans (heq_of_eq ?_)
    conv_lhs => rw [← C.regrade_refl (C.idZero A)]
    exact (C.regrade_tensorHom (E.orth_zero E.zero) (E.orth_zero a)
      (E.zero_extLE a) (E.extLE_refl E.zero) f (C.idZero A)).symm
  have h2 : HEq (C.castGrade (E.zero_add_eq a)
        (C.tensorHom (E.zero_orth a) f ((C.fiberCat a).id A)))
      (C.regrade (E.add_extLE_add (hcd := E.zero_orth a) (E.extLE_refl E.zero) (E.zero_extLE a))
        (C.tensorHom (E.orth_zero E.zero) f (C.idZero A))) := by
    refine (C.castGrade_heq (E.zero_add_eq a) _).trans (heq_of_eq ?_)
    rw [C.id_eq_regrade_idZero a A]
    conv_lhs => rw [← C.regrade_refl f]
    exact (C.regrade_tensorHom (E.orth_zero E.zero) (E.zero_orth a)
      (E.extLE_refl E.zero) (E.zero_extLE a) f (C.idZero A)).symm
  have h12 : HEq
      (C.regrade (E.add_extLE_add (hcd := E.orth_zero a) (E.zero_extLE a) (E.extLE_refl E.zero))
        (C.tensorHom (E.orth_zero E.zero) f (C.idZero A)))
      (C.regrade (E.add_extLE_add (hcd := E.zero_orth a) (E.extLE_refl E.zero) (E.zero_extLE a))
        (C.tensorHom (E.orth_zero E.zero) f (C.idZero A))) :=
    C.regrade_heq rfl ((E.add_zero_eq a).trans (E.zero_add_eq a).symm)
      rfl rfl _ _ HEq.rfl
  exact h1.trans (h12.trans h2.symm)

private theorem whiskerLeft_regrade_zero (a : E) (A : C.Obj)
    {X Y : C.Obj} (f : C.Hom E.zero X Y) :
    C.castGrade (E.zero_add_eq a)
        (C.tensorHom (E.zero_orth a) (C.idZero A) (C.regrade (E.zero_extLE a) f)) =
      C.castGrade (E.add_zero_eq a)
        (C.tensorHom (E.orth_zero a) ((C.fiberCat a).id A) f) := by
  refine eq_of_heq ?_
  have h1 : HEq (C.castGrade (E.zero_add_eq a)
        (C.tensorHom (E.zero_orth a) (C.idZero A) (C.regrade (E.zero_extLE a) f)))
      (C.regrade (E.add_extLE_add (hcd := E.zero_orth a) (E.extLE_refl E.zero) (E.zero_extLE a))
        (C.tensorHom (E.orth_zero E.zero) (C.idZero A) f)) := by
    refine (C.castGrade_heq (E.zero_add_eq a) _).trans (heq_of_eq ?_)
    conv_lhs => rw [← C.regrade_refl (C.idZero A)]
    exact (C.regrade_tensorHom (E.orth_zero E.zero) (E.zero_orth a)
      (E.extLE_refl E.zero) (E.zero_extLE a) (C.idZero A) f).symm
  have h2 : HEq (C.castGrade (E.add_zero_eq a)
        (C.tensorHom (E.orth_zero a) ((C.fiberCat a).id A) f))
      (C.regrade (E.add_extLE_add (hcd := E.orth_zero a) (E.zero_extLE a) (E.extLE_refl E.zero))
        (C.tensorHom (E.orth_zero E.zero) (C.idZero A) f)) := by
    refine (C.castGrade_heq (E.add_zero_eq a) _).trans (heq_of_eq ?_)
    rw [C.id_eq_regrade_idZero a A]
    conv_lhs => rw [← C.regrade_refl f]
    exact (C.regrade_tensorHom (E.orth_zero E.zero) (E.orth_zero a)
      (E.zero_extLE a) (E.extLE_refl E.zero) (C.idZero A) f).symm
  have h12 : HEq
      (C.regrade (E.add_extLE_add (hcd := E.zero_orth a) (E.extLE_refl E.zero) (E.zero_extLE a))
        (C.tensorHom (E.orth_zero E.zero) (C.idZero A) f))
      (C.regrade (E.add_extLE_add (hcd := E.orth_zero a) (E.zero_extLE a) (E.extLE_refl E.zero))
        (C.tensorHom (E.orth_zero E.zero) (C.idZero A) f)) :=
    C.regrade_heq rfl ((E.zero_add_eq a).trans (E.add_zero_eq a).symm)
      rfl rfl _ _ HEq.rfl
  exact h1.trans (h12.trans h2.symm)

/-- Graded interchange (Lemma `lem:interchange`, left-then-right):
`(f_0^a ⋊ X') ≫ (Y ⋉ g) = f ⊗_{0, a} g`. -/
theorem interchange_zero_left {a : E} {X Y X' Y' : C.Obj}
    (f : C.Hom E.zero X Y) (g : C.Hom a X' Y') :
    (C.fiberCat a).comp
        ((C.fiberStrictPremonCat a).whiskerRight (C.regrade (E.zero_extLE a) f) X')
        ((C.fiberStrictPremonCat a).whiskerLeft Y g) =
      C.castGrade (E.zero_add_eq a) (C.tensorHom (E.zero_orth a) f g) := by
  change (C.fiberCat a).comp
      (C.castGrade (E.add_zero_eq a)
        (C.tensorHom (E.orth_zero a) (C.regrade (E.zero_extLE a) f) (C.idZero X')))
      (C.castGrade (E.zero_add_eq a) (C.tensorHom (E.zero_orth a) (C.idZero Y) g)) = _
  rw [C.whiskerRight_regrade_zero, ← C.castGrade_comp, ← C.tensorHom_comp]
  let _ := C.fiberCat E.zero
  have hid : (C.fiberCat a).comp ((C.fiberCat a).id X') g = g := (C.fiberCat a).id_comp g
  rw [(C.fiberCat E.zero).comp_id f, hid]

/-- Graded interchange (Lemma `lem:interchange`, right-then-left):
`(X ⋉ g) ≫ (f_0^a ⋊ Y') = f ⊗_{0, a} g`. -/
theorem interchange_zero_right {a : E} {X Y X' Y' : C.Obj}
    (f : C.Hom E.zero X Y) (g : C.Hom a X' Y') :
    (C.fiberCat a).comp
        ((C.fiberStrictPremonCat a).whiskerLeft X g)
        ((C.fiberStrictPremonCat a).whiskerRight (C.regrade (E.zero_extLE a) f) Y') =
      C.castGrade (E.zero_add_eq a) (C.tensorHom (E.zero_orth a) f g) := by
  change (C.fiberCat a).comp
      (C.castGrade (E.zero_add_eq a) (C.tensorHom (E.zero_orth a) (C.idZero X) g))
      (C.castGrade (E.add_zero_eq a)
        (C.tensorHom (E.orth_zero a) (C.regrade (E.zero_extLE a) f) (C.idZero Y'))) = _
  rw [C.whiskerRight_regrade_zero, ← C.castGrade_comp, ← C.tensorHom_comp]
  have hid : (C.fiberCat a).comp g ((C.fiberCat a).id Y') = g := (C.fiberCat a).comp_id g
  rw [(C.fiberCat E.zero).id_comp f, hid]

/-- Graded interchange for `g ⊗_{a, 0} f` (right-then-left):
`(g ⋊ X) ≫ (Y' ⋉ f_0^a) = g ⊗_{a, 0} f`. -/
theorem interchange_right_zero_left {a : E} {X Y X' Y' : C.Obj}
    (g : C.Hom a X' Y') (f : C.Hom E.zero X Y) :
    (C.fiberCat a).comp
        ((C.fiberStrictPremonCat a).whiskerRight g X)
        ((C.fiberStrictPremonCat a).whiskerLeft Y' (C.regrade (E.zero_extLE a) f)) =
      C.castGrade (E.add_zero_eq a) (C.tensorHom (E.orth_zero a) g f) := by
  change (C.fiberCat a).comp
      (C.castGrade (E.add_zero_eq a) (C.tensorHom (E.orth_zero a) g (C.idZero X)))
      (C.castGrade (E.zero_add_eq a)
        (C.tensorHom (E.zero_orth a) (C.idZero Y') (C.regrade (E.zero_extLE a) f))) = _
  rw [C.whiskerLeft_regrade_zero, ← C.castGrade_comp, ← C.tensorHom_comp]
  have hid : (C.fiberCat a).comp g ((C.fiberCat a).id Y') = g := (C.fiberCat a).comp_id g
  rw [hid, (C.fiberCat E.zero).id_comp f]

/-- Graded interchange for `g ⊗_{a, 0} f` (left-then-right):
`(X' ⋉ f_0^a) ≫ (g ⋊ Y) = g ⊗_{a, 0} f`. -/
theorem interchange_right_zero_right {a : E} {X Y X' Y' : C.Obj}
    (g : C.Hom a X' Y') (f : C.Hom E.zero X Y) :
    (C.fiberCat a).comp
        ((C.fiberStrictPremonCat a).whiskerLeft X' (C.regrade (E.zero_extLE a) f))
        ((C.fiberStrictPremonCat a).whiskerRight g Y) =
      C.castGrade (E.add_zero_eq a) (C.tensorHom (E.orth_zero a) g f) := by
  change (C.fiberCat a).comp
      (C.castGrade (E.zero_add_eq a)
        (C.tensorHom (E.zero_orth a) (C.idZero X') (C.regrade (E.zero_extLE a) f)))
      (C.castGrade (E.add_zero_eq a) (C.tensorHom (E.orth_zero a) g (C.idZero Y))) = _
  rw [C.whiskerLeft_regrade_zero, ← C.castGrade_comp, ← C.tensorHom_comp]
  have hid : (C.fiberCat a).comp ((C.fiberCat a).id X') g = g := (C.fiberCat a).id_comp g
  rw [hid, (C.fiberCat E.zero).comp_id f]

/-- Corollary of Lemma `lem:interchange`: for any grade `a : E`, every regraded grade-`0`
morphism `f_0^a` is central in `C_a`. -/
theorem regrade_zero_isCentral (a : E) {X Y : C.Obj} (f : C.Hom E.zero X Y) :
    (C.fiberStrictPremonCat a).IsCentral (C.regrade (E.zero_extLE a) f) where
  central_left g :=
    (C.interchange_zero_right f g).trans (C.interchange_zero_left f g).symm
  central_right g :=
    (C.interchange_right_zero_left g f).trans (C.interchange_right_zero_right g f).symm

/-- For any grade `a : E`, the regrading functor `(-)_0^a : C_0 → C_a` exhibits
`(C_0, C_a, (-)_0^a)` as a strict effectful category. -/
@[expose] def toStrictEffectfulCat (a : E) : StrictEffectfulCat.{v, u} where
  Obj := C.Obj
  pureStr := C.fiberCat E.zero
  effStr := C.fiberCat a
  tensorObj := C.tensorObj
  tensorUnit := C.tensorUnit
  tensor_assoc := C.tensor_assoc
  unit_tensor := C.unit_tensor
  tensor_unit := C.tensor_unit
  pureTensorHom := C.zeroStrictMonCat.tensorHom
  pureTensorHom_id_id := C.zeroStrictMonCat.tensorHom_id_id
  pureTensorHom_comp := C.zeroStrictMonCat.tensorHom_comp
  pureTensorHom_unit_right := C.zeroStrictMonCat.tensorHom_unit_right
  pureTensorHom_unit_left := C.zeroStrictMonCat.tensorHom_unit_left
  pureTensorHom_assoc := C.zeroStrictMonCat.tensorHom_assoc
  effWhiskerLeft := (C.fiberStrictPremonCat a).whiskerLeft
  effWhiskerLeft_id := (C.fiberStrictPremonCat a).whiskerLeft_id
  effWhiskerLeft_comp := (C.fiberStrictPremonCat a).whiskerLeft_comp
  effWhiskerRight := (C.fiberStrictPremonCat a).whiskerRight
  effId_whiskerRight := (C.fiberStrictPremonCat a).id_whiskerRight
  effComp_whiskerRight := (C.fiberStrictPremonCat a).comp_whiskerRight
  effWhiskerLeft_whiskerRight := (C.fiberStrictPremonCat a).whiskerLeft_whiskerRight
  effTensor_whiskerLeft := (C.fiberStrictPremonCat a).tensor_whiskerLeft
  effWhiskerRight_tensor := (C.fiberStrictPremonCat a).whiskerRight_tensor
  effUnit_whiskerLeft := (C.fiberStrictPremonCat a).unit_whiskerLeft
  effWhiskerRight_unit := (C.fiberStrictPremonCat a).whiskerRight_unit
  eta := fun {_ _} f ↦ C.regrade (E.zero_extLE a) f
  eta_id X := C.regrade_id (E.zero_extLE a) X
  eta_comp := fun f g ↦ C.regrade_comp (E.zero_extLE a) f g
  eta_whiskerLeft A {_ _} f := by
    refine eq_of_heq ?_
    rw [C.zeroStrictMonCat_tensorHom, C.fiberStrictPremonCat_whiskerLeft, C.regrade_castGrade]
    refine (C.regrade_heq rfl (E.zero_add_eq a).symm rfl rfl _
      (E.add_extLE_add (hcd := E.zero_orth a) (E.extLE_refl E.zero) (E.zero_extLE a))
      HEq.rfl).trans ?_
    rw [C.regrade_tensorHom (E.orth_zero E.zero) (E.zero_orth a)
      (E.extLE_refl E.zero) (E.zero_extLE a) (C.idZero A) f, C.regrade_refl]
    exact (C.castGrade_heq (E.zero_add_eq a) _).symm
  eta_whiskerRight {_ _} f A := by
    refine eq_of_heq ?_
    rw [C.zeroStrictMonCat_tensorHom, C.fiberStrictPremonCat_whiskerRight, C.regrade_castGrade]
    refine (C.regrade_heq rfl (E.add_zero_eq a).symm rfl rfl _
      (E.add_extLE_add (hcd := E.orth_zero a) (E.zero_extLE a) (E.extLE_refl E.zero))
      HEq.rfl).trans ?_
    rw [C.regrade_tensorHom (E.orth_zero E.zero) (E.orth_zero a)
      (E.zero_extLE a) (E.extLE_refl E.zero) f (C.idZero A), C.regrade_refl]
    exact (C.castGrade_heq (E.add_zero_eq a) _).symm
  eta_central_left := fun f g ↦ (C.regrade_zero_isCentral a f).central_left g
  eta_central_right := fun f g ↦ (C.regrade_zero_isCentral a f).central_right g

@[simp]
theorem toStrictEffectfulCat_toPureStrictMonCat (a : E) :
    (C.toStrictEffectfulCat a).toPureStrictMonCat = C.zeroStrictMonCat := rfl

@[simp]
theorem toStrictEffectfulCat_toEffStrictPremonCat (a : E) :
    (C.toStrictEffectfulCat a).toEffStrictPremonCat = C.fiberStrictPremonCat a := rfl

@[simp]
theorem toStrictEffectfulCat_eta (a : E) {X Y : C.Obj} (f : C.Hom E.zero X Y) :
    (C.toStrictEffectfulCat a).eta f = C.regrade (E.zero_extLE a) f := rfl

end GradedMonCat

/-! ### Isomorphism `2-GradMon ≅ Eff` (Proposition `eff-2grad`) -/

private theorem pcmTwo_not_orth_one_one : ¬ pcmTwo.{w}.Orth pcmTwoOne.{w} pcmTwoOne.{w} := by
  simp

private theorem pcmTwoOne_ne_zero : pcmTwoOne.{w} ≠ pcmTwoZero.{w} := by
  intro h
  have := congrArg ULift.down h
  cases this

private theorem pcmTwo_not_extLE_one_zero :
    ¬ pcmTwo.{w}.extLE pcmTwoOne.{w} pcmTwoZero.{w} := by
  intro h
  rcases (pcmTwo_extLE_iff pcmTwoOne.{w} pcmTwoZero.{w}).mp h with h0 | h0
  · exact pcmTwoOne_ne_zero h0
  · exact pcmTwoOne_ne_zero h0

/-- Extensionality for `StrictEffectfulCat` across heterogeneous equality of data fields. -/
theorem StrictEffectfulCat.ext_of_heq {C D : StrictEffectfulCat.{v, u}}
    (hObj : C.Obj = D.Obj)
    (hpureStr : HEq C.pureStr D.pureStr)
    (heffStr : HEq C.effStr D.effStr)
    (htensorObj : HEq C.tensorObj D.tensorObj)
    (htensorUnit : HEq C.tensorUnit D.tensorUnit)
    (hpureTensorHom : HEq (@C.pureTensorHom) (@D.pureTensorHom))
    (heffWhiskerLeft : HEq (@C.effWhiskerLeft) (@D.effWhiskerLeft))
    (heffWhiskerRight : HEq (@C.effWhiskerRight) (@D.effWhiskerRight))
    (heta : HEq (@C.eta) (@D.eta)) : C = D := by
  cases C; cases D
  dsimp only at *
  subst hObj
  cases eq_of_heq hpureStr; cases eq_of_heq heffStr
  cases eq_of_heq htensorObj; cases eq_of_heq htensorUnit
  cases eq_of_heq hpureTensorHom; cases eq_of_heq heffWhiskerLeft
  cases eq_of_heq heffWhiskerRight; cases eq_of_heq heta
  rfl

private theorem strictEffectfulFunctor_eq_eqToHom_comp
    {C' C D' D : StrictEffectfulCat.{v, u}} (hC : C' = C) (hD : D' = D)
    (M' : C' ⟶ D') (M : C ⟶ D)
    (hobj : ∀ (X' : C'.Obj) (X : C.Obj), HEq X' X → HEq (M'.objMap X') (M.objMap X))
    (hpure : ∀ {X' Y' : C'.Obj} {X Y : C.Obj}
      (f' : C'.pureStr.Hom X' Y') (f : C.pureStr.Hom X Y),
      HEq X' X → HEq Y' Y → HEq f' f → HEq (M'.pureMap f') (M.pureMap f))
    (heff : ∀ {X' Y' : C'.Obj} {X Y : C.Obj}
      (f' : C'.effStr.Hom X' Y') (f : C.effStr.Hom X Y),
      HEq X' X → HEq Y' Y → HEq f' f → HEq (M'.effMap f') (M.effMap f)) :
    M' = eqToHom hC ≫ M ≫ eqToHom hD.symm := by
  subst hC; subst hD
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact StrictEffectfulFunctor.ext (fun X ↦ eq_of_heq (hobj X X HEq.rfl))
    (fun {_ _} f ↦ hpure f f HEq.rfl HEq.rfl HEq.rfl)
    fun {_ _} f ↦ heff f f HEq.rfl HEq.rfl HEq.rfl

/-- Functor `2-GradMon ⥤ Eff` sending a `2`-graded monoidal category `C` to
`(C_0, C_1, (-)_0^1)`. -/
@[expose] noncomputable def twoGradMonToEff.{w', v', u'} :
    EGradMonCat.{w', v', u'} pcmTwo.{w'} ⥤ StrictEffectfulCat.{v', u'} where
  obj C := C.toGradedMonCat.toStrictEffectfulCat pcmTwoOne.{w'}
  map {C D} M :=
    { objMap := M.objMap
      map_tensorUnit := M.map_tensorUnit
      map_tensorObj := M.map_tensorObj
      pureMap := M.mapHom pcmTwoZero.{w'}
      pureMap_id := M.map_id pcmTwoZero.{w'}
      pureMap_comp := M.map_comp pcmTwoZero.{w'}
      map_pureTensorHom := fun {_ _ _ _} f g ↦ by
        refine (M.toGradedMonHom.mapHom_heq (pcmTwo.add_zero_eq pcmTwoZero.{w'}) rfl rfl
          (C.toGradedMonCat.castGrade_heq (pcmTwo.add_zero_eq pcmTwoZero.{w'}) _)).trans ?_
        exact (M.map_tensorHom (pcmTwo.orth_zero pcmTwoZero.{w'}) f g).trans
          (D.toGradedMonCat.castGrade_heq (pcmTwo.add_zero_eq pcmTwoZero.{w'}) _).symm
      effMap := M.mapHom pcmTwoOne.{w'}
      effMap_id := M.map_id pcmTwoOne.{w'}
      effMap_comp := M.map_comp pcmTwoOne.{w'}
      map_effWhiskerLeft := fun A {_ _} f ↦ by
        refine (M.toGradedMonHom.mapHom_heq (pcmTwo.zero_add_eq pcmTwoOne.{w'}) rfl rfl
          (C.toGradedMonCat.castGrade_heq (pcmTwo.zero_add_eq pcmTwoOne.{w'}) _)).trans ?_
        refine (M.map_tensorHom (pcmTwo.zero_orth pcmTwoOne.{w'})
          (C.toGradedMonCat.idZero A) f).trans ?_
        exact (D.toGradedMonCat.tensorHom_heq rfl rfl rfl rfl rfl rfl
          (pcmTwo.zero_orth pcmTwoOne.{w'}) (pcmTwo.zero_orth pcmTwoOne.{w'})
          (heq_of_eq (M.map_id pcmTwo.zero A)) HEq.rfl).trans
          (D.toGradedMonCat.castGrade_heq (pcmTwo.zero_add_eq pcmTwoOne.{w'}) _).symm
      map_effWhiskerRight := fun {_ _} f A ↦ by
        refine (M.toGradedMonHom.mapHom_heq (pcmTwo.add_zero_eq pcmTwoOne.{w'}) rfl rfl
          (C.toGradedMonCat.castGrade_heq (pcmTwo.add_zero_eq pcmTwoOne.{w'}) _)).trans ?_
        refine (M.map_tensorHom (pcmTwo.orth_zero pcmTwoOne.{w'})
          f (C.toGradedMonCat.idZero A)).trans ?_
        exact (D.toGradedMonCat.tensorHom_heq rfl rfl rfl rfl rfl rfl
          (pcmTwo.orth_zero pcmTwoOne.{w'}) (pcmTwo.orth_zero pcmTwoOne.{w'})
          HEq.rfl (heq_of_eq (M.map_id pcmTwo.zero A))).trans
          (D.toGradedMonCat.castGrade_heq (pcmTwo.add_zero_eq pcmTwoOne.{w'}) _).symm
      comm_eta := fun f ↦ M.map_regrade (pcmTwo.zero_extLE pcmTwoOne.{w'}) f }
  map_id _ := StrictEffectfulFunctor.ext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  map_comp _ _ := StrictEffectfulFunctor.ext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

@[simp]
theorem twoGradMonToEff_obj (C : EGradMonCat.{w, v, u} pcmTwo.{w}) :
    twoGradMonToEff.{w, v, u}.obj C = C.toGradedMonCat.toStrictEffectfulCat pcmTwoOne.{w} := rfl

@[simp]
theorem twoGradMonToEff_map_objMap {C D : EGradMonCat.{w, v, u} pcmTwo.{w}}
    (M : C ⟶ D) (X : C.toGradedMonCat.Obj) :
    (twoGradMonToEff.{w, v, u}.map M).objMap X = M.objMap X := rfl

@[simp]
theorem twoGradMonToEff_map_pureMap {C D : EGradMonCat.{w, v, u} pcmTwo.{w}}
    (M : C ⟶ D) {X Y : C.toGradedMonCat.Obj} (f : C.toGradedMonCat.Hom pcmTwoZero.{w} X Y) :
    (twoGradMonToEff.{w, v, u}.map M).pureMap f = M.mapHom pcmTwoZero.{w} f := rfl

@[simp]
theorem twoGradMonToEff_map_effMap {C D : EGradMonCat.{w, v, u} pcmTwo.{w}}
    (M : C ⟶ D) {X Y : C.toGradedMonCat.Obj} (f : C.toGradedMonCat.Hom pcmTwoOne.{w} X Y) :
    (twoGradMonToEff.{w, v, u}.map M).effMap f = M.mapHom pcmTwoOne.{w} f := rfl

/-- The grade-indexed fiber category (`0 ↦ E.pureStr`, `1 ↦ E.effStr`) of a strict effectful
category `E`. -/
@[expose, instance_reducible]
def twoFiberCat.{w', v', u'} (E : StrictEffectfulCat.{v', u'}) :
    pcmTwo.{w'} → Category.{v'} E.Obj
  | ⟨false⟩ => E.pureStr
  | ⟨true⟩ => E.effStr

/-- Regrading map `(-)_a^b` for `effToTwoGradedMonCat E`, given by `E.eta` for `0 ≤ 1` and the
identity for `0 ≤ 0` and `1 ≤ 1`. -/
@[expose] def twoRegrade.{w', v', u'} (E : StrictEffectfulCat.{v', u'}) :
    ∀ {a b : pcmTwo.{w'}} (_ : pcmTwo.extLE a b) {X Y : E.Obj},
      (twoFiberCat.{w', v', u'} E a).Hom X Y → (twoFiberCat.{w', v', u'} E b).Hom X Y
  | ⟨false⟩, ⟨false⟩, _, _, _, f => f
  | ⟨false⟩, ⟨true⟩, _, _, _, f => E.eta f
  | ⟨true⟩, ⟨true⟩, _, _, _, f => f
  | ⟨true⟩, ⟨false⟩, h, _, _, _ => False.elim (by rcases h with ⟨⟨_ | _⟩, hx⟩ <;> cases hx)

/-- Partial graded monoidal product `⊗_{a, b}` on morphisms for `effToTwoGradedMonCat E`,
defined on `(0, 0)`, `(0, 1)`, and `(1, 0)`. -/
@[expose] def twoTensorHom.{w', v', u'} (E : StrictEffectfulCat.{v', u'}) :
    ∀ {a b : pcmTwo.{w'}} (hab : pcmTwo.{w'}.Orth a b) {X Y X' Y' : E.Obj},
      (twoFiberCat.{w', v', u'} E a).Hom X Y →
        (twoFiberCat.{w', v', u'} E b).Hom X' Y' →
        (twoFiberCat.{w', v', u'} E (pcmTwo.{w'}.add hab)).Hom
          (E.tensorObj X X') (E.tensorObj Y Y')
  | ⟨false⟩, ⟨false⟩, _, _, _, _, _, f, g => E.pureTensorHom f g
  | ⟨false⟩, ⟨true⟩, _, _, Y, X', _, f, g =>
    E.effStr.comp (E.effWhiskerRight (E.eta f) X') (E.effWhiskerLeft Y g)
  | ⟨true⟩, ⟨false⟩, _, X, _, _, Y', f, g =>
    E.effStr.comp (E.effWhiskerLeft X (E.eta g)) (E.effWhiskerRight f Y')
  | ⟨true⟩, ⟨true⟩, hab, _, _, _, _, _, _ =>
    False.elim ((pcmTwo_orth_iff pcmTwoOne pcmTwoOne).mp hab ⟨rfl, rfl⟩)

private theorem eta_pureTensorHom_eq_01 (E : StrictEffectfulCat.{v, u})
    {X Y X' Y' : E.Obj} (f : E.pureStr.Hom X Y) (g : E.pureStr.Hom X' Y') :
    E.eta (E.pureTensorHom f g) =
      E.effStr.comp (E.effWhiskerRight (E.eta f) X') (E.effWhiskerLeft Y (E.eta g)) := by
  let _ := E.pureStr
  have h1 : E.pureTensorHom f g =
      E.pureTensorHom f (𝟙 X') ≫ E.pureTensorHom (𝟙 Y) g := by
    rw [← E.pureTensorHom_comp, Category.comp_id, Category.id_comp]
  rw [h1, E.eta_comp, E.eta_whiskerRight, E.eta_whiskerLeft]

private theorem eta_pureTensorHom_eq_10 (E : StrictEffectfulCat.{v, u})
    {X Y X' Y' : E.Obj} (f : E.pureStr.Hom X Y) (g : E.pureStr.Hom X' Y') :
    E.eta (E.pureTensorHom f g) =
      E.effStr.comp (E.effWhiskerLeft X (E.eta g)) (E.effWhiskerRight (E.eta f) Y') := by
  let _ := E.pureStr
  have h1 : E.pureTensorHom f g =
      E.pureTensorHom (𝟙 X) g ≫ E.pureTensorHom f (𝟙 Y') := by
    rw [← E.pureTensorHom_comp, Category.id_comp, Category.comp_id]
  rw [h1, E.eta_comp, E.eta_whiskerLeft, E.eta_whiskerRight]

private theorem effPremon_heq_of_eqToHom {E : StrictEffectfulCat.{v, u}}
    {X₁ X₂ Y₁ Y₂ : E.Obj} (hx : X₁ = X₂) (hy : Y₁ = Y₂)
    {f : E.effStr.Hom X₁ Y₁} {g : E.effStr.Hom X₂ Y₂} :
    HEq f g ↔
      let _ := E.effStr
      eqToHom hx.symm ≫ f ≫ eqToHom hy = g := by
  let _ := E.effStr
  exact heq_iff_eqToHom_comp_eq hx hy f g

/-- Underlying `pcmTwo`-graded monoidal category constructed from a strict effectful category
`(V, C, η)`. -/
@[expose] noncomputable def effToTwoGradedMonCat.{w', v', u'} (E : StrictEffectfulCat.{v', u'}) :
    GradedMonCat.{w', v', u'} pcmTwo.{w'} where
  Obj := E.Obj
  tensorObj := E.tensorObj
  tensorUnit := E.tensorUnit
  tensor_assoc := E.tensor_assoc
  unit_tensor := E.unit_tensor
  tensor_unit := E.tensor_unit
  fiberCat := twoFiberCat.{w', v', u'} E
  regrade := twoRegrade.{w', v', u'} E
  regrade_id {a b} h X := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
    · rfl
    · exact E.eta_id X
    · exact False.elim (pcmTwo_not_extLE_one_zero h)
    · rfl
  regrade_comp {a b} h {X Y Z} f g := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
    · rfl
    · exact E.eta_comp f g
    · exact False.elim (pcmTwo_not_extLE_one_zero h)
    · rfl
  tensorHom := twoTensorHom.{w', v', u'} E
  regrade_refl {a} {_ _} _ := by rcases a with ⟨_ | _⟩ <;> rfl
  regrade_regrade {a b c} hab hbc {_ _} _ := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩
    all_goals first | rfl | exact False.elim (pcmTwo_not_extLE_one_zero ‹_›)
  regrade_tensorHom {a b c d} hab hcd hac hbd {X Y X' Y'} f g := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;>
      rcases c with ⟨_ | _⟩ <;> rcases d with ⟨_ | _⟩
    all_goals first
      | exact False.elim (pcmTwo_not_orth_one_one ‹_›)
      | exact False.elim (pcmTwo_not_extLE_one_zero ‹_›)
      | rfl
      | exact eta_pureTensorHom_eq_01 E f g
      | exact eta_pureTensorHom_eq_10 E f g
  tensorHom_unit_right {a X Y} f := by
    rcases a with ⟨_ | _⟩
    · exact E.pureTensorHom_unit_right f
    · let _ := E.effStr
      change HEq (E.effWhiskerLeft X (E.eta (E.pureStr.id E.tensorUnit)) ≫
        E.effWhiskerRight f E.tensorUnit) f
      rw [E.eta_id, E.effWhiskerLeft_id, Category.id_comp]
      exact E.effWhiskerRight_unit f
  tensorHom_unit_left {a X Y} f := by
    rcases a with ⟨_ | _⟩
    · exact E.pureTensorHom_unit_left f
    · let _ := E.effStr
      change HEq (E.effWhiskerRight (E.eta (E.pureStr.id E.tensorUnit)) X ≫
        E.effWhiskerLeft E.tensorUnit f) f
      rw [E.eta_id, E.effId_whiskerRight, Category.id_comp]
      exact E.effUnit_whiskerLeft f
  tensorHom_assoc {a b c} hab hab_c {X₁ Y₁ X₂ Y₂ X₃ Y₃} f g h := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩
    · exact E.pureTensorHom_assoc f g h
    · let _ := E.effStr
      have heq01 : E.eta (E.pureTensorHom f g) =
          E.effWhiskerRight (E.eta f) X₂ ≫ E.effWhiskerLeft Y₁ (E.eta g) :=
        eta_pureTensorHom_eq_01 E f g
      have h1 : E.effWhiskerRight (E.eta f) (E.tensorObj X₂ X₃) =
          eqToHom (E.tensor_assoc X₁ X₂ X₃).symm ≫
            E.effWhiskerRight (E.effWhiskerRight (E.eta f) X₂) X₃ ≫
            eqToHom (E.tensor_assoc Y₁ X₂ X₃) :=
        E.toEffStrictPremonCat.whiskerRight_tensor_eq (E.eta f) X₂ X₃
      have h2 : E.effWhiskerRight (E.effWhiskerLeft Y₁ (E.eta g)) X₃ =
          eqToHom (E.tensor_assoc Y₁ X₂ X₃) ≫
            E.effWhiskerLeft Y₁ (E.effWhiskerRight (E.eta g) X₃) ≫
            eqToHom (E.tensor_assoc Y₁ Y₂ X₃).symm :=
        E.toEffStrictPremonCat.whiskerLeft_whiskerRight_eq Y₁ (E.eta g) X₃
      have h3 : E.effWhiskerLeft (E.tensorObj Y₁ Y₂) h =
          eqToHom (E.tensor_assoc Y₁ Y₂ X₃) ≫
            E.effWhiskerLeft Y₁ (E.effWhiskerLeft Y₂ h) ≫
            eqToHom (E.tensor_assoc Y₁ Y₂ Y₃).symm :=
        E.toEffStrictPremonCat.tensor_whiskerLeft_eq Y₁ Y₂ h
      refine (effPremon_heq_of_eqToHom (E.tensor_assoc X₁ X₂ X₃)
        (E.tensor_assoc Y₁ Y₂ Y₃)).mpr ?_
      change eqToHom (E.tensor_assoc X₁ X₂ X₃).symm ≫
          (E.effWhiskerRight (E.eta (E.pureTensorHom f g)) X₃ ≫
            E.effWhiskerLeft (E.tensorObj Y₁ Y₂) h) ≫
          eqToHom (E.tensor_assoc Y₁ Y₂ Y₃) =
        E.effWhiskerRight (E.eta f) (E.tensorObj X₂ X₃) ≫
          E.effWhiskerLeft Y₁ (E.effWhiskerRight (E.eta g) X₃ ≫ E.effWhiskerLeft Y₂ h)
      rw [heq01, E.effComp_whiskerRight, h1, h2, h3, E.effWhiskerLeft_comp]
      simp [Category.assoc]
    · let _ := E.effStr
      have h1 : E.effWhiskerLeft (E.tensorObj X₁ X₂) (E.eta h) =
          eqToHom (E.tensor_assoc X₁ X₂ X₃) ≫
            E.effWhiskerLeft X₁ (E.effWhiskerLeft X₂ (E.eta h)) ≫
            eqToHom (E.tensor_assoc X₁ X₂ Y₃).symm :=
        E.toEffStrictPremonCat.tensor_whiskerLeft_eq X₁ X₂ (E.eta h)
      have h2 : E.effWhiskerRight (E.effWhiskerRight (E.eta f) X₂) Y₃ =
          eqToHom (E.tensor_assoc X₁ X₂ Y₃) ≫
            E.effWhiskerRight (E.eta f) (E.tensorObj X₂ Y₃) ≫
            eqToHom (E.tensor_assoc Y₁ X₂ Y₃).symm :=
        eqToHom_comp_eq_of_heq'' (E.tensor_assoc X₁ X₂ Y₃) (E.tensor_assoc Y₁ X₂ Y₃)
          (E.effWhiskerRight_tensor (E.eta f) X₂ Y₃).symm
      have h3 : E.effWhiskerRight (E.effWhiskerLeft Y₁ g) Y₃ =
          eqToHom (E.tensor_assoc Y₁ X₂ Y₃) ≫
            E.effWhiskerLeft Y₁ (E.effWhiskerRight g Y₃) ≫
            eqToHom (E.tensor_assoc Y₁ Y₂ Y₃).symm :=
        E.toEffStrictPremonCat.whiskerLeft_whiskerRight_eq Y₁ g Y₃
      have hcent := E.eta_central_left f (E.effWhiskerLeft X₂ (E.eta h))
      refine (effPremon_heq_of_eqToHom (E.tensor_assoc X₁ X₂ X₃)
        (E.tensor_assoc Y₁ Y₂ Y₃)).mpr ?_
      change eqToHom (E.tensor_assoc X₁ X₂ X₃).symm ≫
          (E.effWhiskerLeft (E.tensorObj X₁ X₂) (E.eta h) ≫
            E.effWhiskerRight (E.effWhiskerRight (E.eta f) X₂ ≫ E.effWhiskerLeft Y₁ g) Y₃) ≫
          eqToHom (E.tensor_assoc Y₁ Y₂ Y₃) =
        E.effWhiskerRight (E.eta f) (E.tensorObj X₂ X₃) ≫
          E.effWhiskerLeft Y₁ (E.effWhiskerLeft X₂ (E.eta h) ≫ E.effWhiskerRight g Y₃)
      rw [E.effComp_whiskerRight, h1, h2, h3, E.effWhiskerLeft_comp]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      rw [← Category.assoc (E.effWhiskerLeft X₁ (E.effWhiskerLeft X₂ (E.eta h))), hcent,
        Category.assoc]
    · exact False.elim (pcmTwo_not_orth_one_one hab_c)
    · let _ := E.effStr
      have heq10 : E.eta (E.pureTensorHom g h) =
          E.effWhiskerLeft X₂ (E.eta h) ≫ E.effWhiskerRight (E.eta g) Y₃ :=
        eta_pureTensorHom_eq_10 E g h
      have h1 : E.effWhiskerLeft (E.tensorObj X₁ X₂) (E.eta h) =
          eqToHom (E.tensor_assoc X₁ X₂ X₃) ≫
            E.effWhiskerLeft X₁ (E.effWhiskerLeft X₂ (E.eta h)) ≫
            eqToHom (E.tensor_assoc X₁ X₂ Y₃).symm :=
        E.toEffStrictPremonCat.tensor_whiskerLeft_eq X₁ X₂ (E.eta h)
      have h2 : E.effWhiskerRight (E.effWhiskerLeft X₁ (E.eta g)) Y₃ =
          eqToHom (E.tensor_assoc X₁ X₂ Y₃) ≫
            E.effWhiskerLeft X₁ (E.effWhiskerRight (E.eta g) Y₃) ≫
            eqToHom (E.tensor_assoc X₁ Y₂ Y₃).symm :=
        E.toEffStrictPremonCat.whiskerLeft_whiskerRight_eq X₁ (E.eta g) Y₃
      have h3 : E.effWhiskerRight f (E.tensorObj Y₂ Y₃) =
          eqToHom (E.tensor_assoc X₁ Y₂ Y₃).symm ≫
            E.effWhiskerRight (E.effWhiskerRight f Y₂) Y₃ ≫
            eqToHom (E.tensor_assoc Y₁ Y₂ Y₃) :=
        E.toEffStrictPremonCat.whiskerRight_tensor_eq f Y₂ Y₃
      refine (effPremon_heq_of_eqToHom (E.tensor_assoc X₁ X₂ X₃)
        (E.tensor_assoc Y₁ Y₂ Y₃)).mpr ?_
      change eqToHom (E.tensor_assoc X₁ X₂ X₃).symm ≫
          (E.effWhiskerLeft (E.tensorObj X₁ X₂) (E.eta h) ≫
            E.effWhiskerRight (E.effWhiskerLeft X₁ (E.eta g) ≫ E.effWhiskerRight f Y₂) Y₃) ≫
          eqToHom (E.tensor_assoc Y₁ Y₂ Y₃) =
        E.effWhiskerLeft X₁ (E.eta (E.pureTensorHom g h)) ≫
          E.effWhiskerRight f (E.tensorObj Y₂ Y₃)
      rw [heq10, E.effWhiskerLeft_comp, E.effComp_whiskerRight, h1, h2, h3]
      simp [Category.assoc]
    all_goals exact False.elim (pcmTwo_not_orth_one_one ‹_›)
  tensorHom_idZero X Y := heq_of_eq (E.pureTensorHom_id_id X Y)
  tensorHom_comp {a b} hab {X Y Z X' Y' Z'} f h g k := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
    · exact E.pureTensorHom_comp f h g k
    · let _ := E.effStr
      change E.effWhiskerRight (E.eta (E.pureStr.comp f h)) X' ≫
          E.effWhiskerLeft Z (g ≫ k) =
        (E.effWhiskerRight (E.eta f) X' ≫ E.effWhiskerLeft Y g) ≫
          (E.effWhiskerRight (E.eta h) Y' ≫ E.effWhiskerLeft Z k)
      rw [E.eta_comp, E.effComp_whiskerRight, E.effWhiskerLeft_comp, Category.assoc,
        ← Category.assoc (E.effWhiskerRight (E.eta h) X'), ← E.eta_central_left h g]
      simp [Category.assoc]
    · let _ := E.effStr
      change E.effWhiskerLeft X (E.eta (E.pureStr.comp g k)) ≫
          E.effWhiskerRight (f ≫ h) Z' =
        (E.effWhiskerLeft X (E.eta g) ≫ E.effWhiskerRight f Y') ≫
          (E.effWhiskerLeft Y (E.eta k) ≫ E.effWhiskerRight h Z')
      rw [E.eta_comp, E.effWhiskerLeft_comp, E.effComp_whiskerRight, Category.assoc,
        ← Category.assoc (E.effWhiskerLeft X (E.eta k)), ← E.eta_central_right k f]
      simp [Category.assoc]
    · exact False.elim (pcmTwo_not_orth_one_one hab)

/-- Inverse functor `Eff ⥤ 2-GradMon` constructing a `pcmTwo`-graded monoidal category from
a strict effectful category `(V, C, η)`. -/
@[expose] noncomputable def effToTwoGradMon.{w', v', u'} :
    StrictEffectfulCat.{v', u'} ⥤ EGradMonCat.{w', v', u'} pcmTwo.{w'} where
  obj E := ⟨effToTwoGradedMonCat.{w', v', u'} E⟩
  map {E E'} F :=
    { objMap := F.objMap
      map_tensorUnit := F.map_tensorUnit
      map_tensorObj := F.map_tensorObj
      mapHom := fun e ↦ match e with
        | ⟨false⟩ => F.pureMap
        | ⟨true⟩ => F.effMap
      map_id := fun e X ↦ by
        rcases e with ⟨_ | _⟩
        · exact F.pureMap_id X
        · exact F.effMap_id X
      map_comp := fun e {_ _ _} f g ↦ by
        rcases e with ⟨_ | _⟩
        · exact F.pureMap_comp f g
        · exact F.effMap_comp f g
      map_tensorHom := fun {a b} hab {X Y X' Y'} g k ↦ by
        rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
        · exact F.map_pureTensorHom g k
        · refine (effPremon_heq_of_eqToHom (F.map_tensorObj X X')
            (F.map_tensorObj Y Y')).mpr ?_
          have h1 := @eqToHom_comp_eq_of_heq E'.Obj E'.effStr _ _ _ _
            (F.map_tensorObj X X') (F.map_tensorObj Y X') _ _
            (F.map_effWhiskerRight (E.eta g) X')
          have h2 := @eqToHom_comp_eq_of_heq E'.Obj E'.effStr _ _ _ _
            (F.map_tensorObj Y X') (F.map_tensorObj Y Y') _ _
            (F.map_effWhiskerLeft Y k)
          let _ := E'.effStr
          change eqToHom (F.map_tensorObj X X').symm ≫
              F.effMap (E.effStr.comp (E.effWhiskerRight (E.eta g) X') (E.effWhiskerLeft Y k)) ≫
              eqToHom (F.map_tensorObj Y Y') =
            E'.effWhiskerRight (E'.eta (F.pureMap g)) (F.objMap X') ≫
              E'.effWhiskerLeft (F.objMap Y) (F.effMap k)
          rw [F.effMap_comp, ← F.comm_eta g, ← h1, ← h2]
          simp [Category.assoc]
        · refine (effPremon_heq_of_eqToHom (F.map_tensorObj X X')
            (F.map_tensorObj Y Y')).mpr ?_
          have h1 := @eqToHom_comp_eq_of_heq E'.Obj E'.effStr _ _ _ _
            (F.map_tensorObj X X') (F.map_tensorObj X Y') _ _
            (F.map_effWhiskerLeft X (E.eta k))
          have h2 := @eqToHom_comp_eq_of_heq E'.Obj E'.effStr _ _ _ _
            (F.map_tensorObj X Y') (F.map_tensorObj Y Y') _ _
            (F.map_effWhiskerRight g Y')
          let _ := E'.effStr
          change eqToHom (F.map_tensorObj X X').symm ≫
              F.effMap (E.effStr.comp (E.effWhiskerLeft X (E.eta k)) (E.effWhiskerRight g Y')) ≫
              eqToHom (F.map_tensorObj Y Y') =
            E'.effWhiskerLeft (F.objMap X) (E'.eta (F.pureMap k)) ≫
              E'.effWhiskerRight (F.effMap g) (F.objMap Y')
          rw [F.effMap_comp, ← F.comm_eta k, ← h1, ← h2]
          simp [Category.assoc]
        · exact False.elim (pcmTwo_not_orth_one_one hab)
      map_regrade := fun {a b} h {_ _} g ↦ by
        rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
        · rfl
        · exact F.comm_eta g
        · exact False.elim (pcmTwo_not_extLE_one_zero h)
        · rfl }
  map_id _ := EGradMonHom.ext (fun _ ↦ rfl) fun e {_ _} _ ↦ by rcases e with ⟨_ | _⟩ <;> rfl
  map_comp _ _ :=
    EGradMonHom.ext (fun _ ↦ rfl) fun e {_ _} _ ↦ by rcases e with ⟨_ | _⟩ <;> rfl

@[simp]
theorem effToTwoGradMon_obj_zero_hom (E : StrictEffectfulCat.{v, u}) (X Y : E.Obj) :
    (effToTwoGradMon.{w, v, u}.obj E).toGradedMonCat.Hom pcmTwoZero.{w} X Y =
      E.pureStr.Hom X Y := rfl

@[simp]
theorem effToTwoGradMon_obj_one_hom (E : StrictEffectfulCat.{v, u}) (X Y : E.Obj) :
    (effToTwoGradMon.{w, v, u}.obj E).toGradedMonCat.Hom pcmTwoOne.{w} X Y =
      E.effStr.Hom X Y := rfl

@[simp]
theorem effToTwoGradMon_map_objMap {E E' : StrictEffectfulCat.{v, u}}
    (F : E ⟶ E') (X : E.Obj) :
    (effToTwoGradMon.{w, v, u}.map F).objMap X = F.objMap X := rfl

@[simp]
theorem effToTwoGradMon_map_zero {E E' : StrictEffectfulCat.{v, u}}
    (F : E ⟶ E') {X Y : E.Obj} (f : E.pureStr.Hom X Y) :
    (effToTwoGradMon.{w, v, u}.map F).mapHom pcmTwoZero.{w} f = F.pureMap f := rfl

@[simp]
theorem effToTwoGradMon_map_one {E E' : StrictEffectfulCat.{v, u}}
    (F : E ⟶ E') {X Y : E.Obj} (f : E.effStr.Hom X Y) :
    (effToTwoGradMon.{w, v, u}.map F).mapHom pcmTwoOne.{w} f = F.effMap f := rfl

private theorem twoGradMon_left_inv_raw (C : GradedMonCat.{w, v, u} pcmTwo.{w}) :
    effToTwoGradedMonCat.{w, v, u} (C.toStrictEffectfulCat pcmTwoOne.{w}) = C := by
  have hfib : twoFiberCat.{w, v, u} (C.toStrictEffectfulCat pcmTwoOne.{w}) = C.fiberCat := by
    funext a
    rcases a with ⟨_ | _⟩ <;> rfl
  refine GradedMonCat.ext_of_heq rfl HEq.rfl HEq.rfl (heq_of_eq hfib) ?_ ?_
  · refine Function.hfunext rfl fun a a' ha ↦ ?_
    cases eq_of_heq ha
    refine Function.hfunext rfl fun b b' hb ↦ ?_
    cases eq_of_heq hb
    refine Function.hfunext rfl fun h₁ h₂ _ ↦
      Function.hfunext rfl fun X X' hX ↦
        Function.hfunext rfl fun Y Y' hY ↦ ?_
    cases eq_of_heq hX; cases eq_of_heq hY
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
    · refine Function.hfunext rfl fun f g hfg ↦ ?_
      cases eq_of_heq hfg; exact heq_of_eq (C.regrade_refl f).symm
    · refine Function.hfunext rfl fun f g hfg ↦ ?_
      cases eq_of_heq hfg; rfl
    · exact False.elim (pcmTwo_not_extLE_one_zero h₁)
    · refine Function.hfunext rfl fun f g hfg ↦ ?_
      cases eq_of_heq hfg; exact heq_of_eq (C.regrade_refl f).symm
  · refine Function.hfunext rfl fun a a' ha ↦ ?_
    cases eq_of_heq ha
    refine Function.hfunext rfl fun b b' hb ↦ ?_
    cases eq_of_heq hb
    refine Function.hfunext rfl fun hab₁ hab₂ _ ↦
      Function.hfunext rfl fun X X' hX ↦ Function.hfunext rfl fun Y Y' hY ↦
        Function.hfunext rfl fun X'' X''' hX' ↦ Function.hfunext rfl fun Y'' Y''' hY' ↦ ?_
    cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hX'; cases eq_of_heq hY'
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
    · refine Function.hfunext rfl fun f f' hf ↦ Function.hfunext rfl fun g g' hg ↦ ?_
      cases eq_of_heq hf; cases eq_of_heq hg
      exact HEq.rfl
    · refine Function.hfunext rfl fun f f' hf ↦ Function.hfunext rfl fun g g' hg ↦ ?_
      cases eq_of_heq hf; cases eq_of_heq hg
      exact heq_of_eq (C.interchange_zero_left f g)
    · refine Function.hfunext rfl fun f f' hf ↦ Function.hfunext rfl fun g g' hg ↦ ?_
      cases eq_of_heq hf; cases eq_of_heq hg
      exact heq_of_eq (C.interchange_right_zero_right f g)
    · exact False.elim (pcmTwo_not_orth_one_one hab₁)

/-- Left roundtrip object identity for `2-GradMon ≅ Eff`. -/
theorem twoGradMon_left_inv (C : EGradMonCat.{w, v, u} pcmTwo.{w}) :
    effToTwoGradMon.{w, v, u}.obj (twoGradMonToEff.{w, v, u}.obj C) = C :=
  EGradMonCat.ext (twoGradMon_left_inv_raw C.toGradedMonCat)

/-- Right roundtrip object identity for `2-GradMon ≅ Eff`. -/
theorem twoGradMon_right_inv (E : StrictEffectfulCat.{v, u}) :
    twoGradMonToEff.{w, v, u}.obj (effToTwoGradMon.{w, v, u}.obj E) = E := by
  let _ := E.effStr
  have hL : (fun A {X Y} (f : E.effStr.Hom X Y) ↦
      E.effWhiskerRight (E.eta (E.pureStr.id A)) X ≫ E.effWhiskerLeft A f) =
      @E.effWhiskerLeft := by
    funext A X Y f
    rw [E.eta_id, E.effId_whiskerRight, Category.id_comp]
  have hR : (fun {X Y} (f : E.effStr.Hom X Y) A ↦
      E.effWhiskerLeft X (E.eta (E.pureStr.id A)) ≫ E.effWhiskerRight f A) =
      @E.effWhiskerRight := by
    funext X Y f A
    rw [E.eta_id, E.effWhiskerLeft_id, Category.id_comp]
  exact StrictEffectfulCat.ext_of_heq rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (heq_of_eq hL) (heq_of_eq hR) HEq.rfl

/-- Left roundtrip morphism identity for `2-GradMon ≅ Eff`. -/
theorem twoGradMon_map_comp_eq {C D : EGradMonCat.{w, v, u} pcmTwo.{w}} (M : C ⟶ D) :
    (twoGradMonToEff.{w, v, u} ⋙ effToTwoGradMon.{w, v, u}).map M =
      eqToHom (twoGradMon_left_inv C) ≫ M ≫ eqToHom (twoGradMon_left_inv D).symm :=
  eGradMonHom_eq_eqToHom_comp (twoGradMon_left_inv C) (twoGradMon_left_inv D) _ M
    (fun _ _ hX ↦ by cases eq_of_heq hX; rfl)
    fun e {_ _ _ _} f' f hX hY hf ↦ by
      rcases e with ⟨_ | _⟩ <;>
        (cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl)

/-- Right roundtrip morphism identity for `2-GradMon ≅ Eff`. -/
theorem twoGradMon_right_map_comp_eq {E E' : StrictEffectfulCat.{v, u}} (F : E ⟶ E') :
    (effToTwoGradMon.{w, v, u} ⋙ twoGradMonToEff.{w, v, u}).map F =
      eqToHom (twoGradMon_right_inv.{w, v, u} E) ≫ F ≫
        eqToHom (twoGradMon_right_inv.{w, v, u} E').symm :=
  strictEffectfulFunctor_eq_eqToHom_comp
    (twoGradMon_right_inv.{w, v, u} E) (twoGradMon_right_inv.{w, v, u} E') _ F
    (fun _ _ hX ↦ by cases eq_of_heq hX; rfl)
    (fun _ _ hX hY hf ↦ by cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl)
    (fun _ _ hX hY hf ↦ by cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl)

/-- Equivalence of categories `2-GradMon ≌ Eff` (Proposition `eff-2grad`). -/
@[expose] noncomputable def twoGradMonEquivEff.{w', v', u'} :
    EGradMonCat.{w', v', u'} pcmTwo.{w'} ≌ StrictEffectfulCat.{v', u'} where
  functor := twoGradMonToEff.{w', v', u'}
  inverse := effToTwoGradMon.{w', v', u'}
  unitIso := NatIso.ofComponents (fun C ↦ eqToIso (twoGradMon_left_inv.{w', v', u'} C).symm)
    fun {C D} M ↦ by
      change M ≫ eqToHom (twoGradMon_left_inv.{w', v', u'} D).symm =
        eqToHom (twoGradMon_left_inv.{w', v', u'} C).symm ≫
          (twoGradMonToEff.{w', v', u'} ⋙ effToTwoGradMon.{w', v', u'}).map M
      rw [twoGradMon_map_comp_eq.{w', v', u'} M, ← Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.id_comp]
  counitIso := NatIso.ofComponents (fun E ↦ eqToIso (twoGradMon_right_inv.{w', v', u'} E))
    fun {E E'} F ↦ by
      change (effToTwoGradMon.{w', v', u'} ⋙ twoGradMonToEff.{w', v', u'}).map F ≫
          eqToHom (twoGradMon_right_inv.{w', v', u'} E') =
        eqToHom (twoGradMon_right_inv.{w', v', u'} E) ≫ F
      rw [twoGradMon_right_map_comp_eq.{w', v', u'} F, Category.assoc, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
  functor_unitIso_comp C := by
    have hobj : ∀ A : (twoGradMonToEff.{w', v', u'}.obj C).Obj,
        (twoGradMonToEff.{w', v', u'}.map (eqToHom (twoGradMon_left_inv C).symm) ≫
          eqToHom (twoGradMon_right_inv.{w', v', u'}
            (twoGradMonToEff.{w', v', u'}.obj C))).objMap A = A :=
      fun A ↦ by
        refine eq_of_heq ?_
        have h1 : ∀ {P Q : EGradMonCat.{w', v', u'} pcmTwo.{w'}} (h : P = Q)
            (X : P.toGradedMonCat.Obj), HEq ((eqToHom h : P ⟶ Q).objMap X) X := by
          intro P Q h _; subst h; rfl
        have h2 : ∀ {P Q : StrictEffectfulCat.{v', u'}} (h : P = Q) (X : P.Obj),
            HEq ((eqToHom h : P ⟶ Q).objMap X) X := by
          intro P Q h _; subst h; rfl
        exact (h2 _ _).trans (h1 _ A)
    have h1p : ∀ {P Q : EGradMonCat.{w', v', u'} pcmTwo.{w'}} (h : P = Q)
        {A B : P.toGradedMonCat.Obj} (u : P.toGradedMonCat.Hom pcmTwoZero A B),
        HEq ((eqToHom h : P ⟶ Q).mapHom pcmTwoZero u) u := by
      intro P Q h _ _ _; subst h; rfl
    have h2p : ∀ {P Q : StrictEffectfulCat.{v', u'}} (h : P = Q)
        {A B : P.Obj} (u : P.pureStr.Hom A B),
        HEq ((eqToHom h : P ⟶ Q).pureMap u) u := by
      intro P Q h _ _ _; subst h; rfl
    have h1e : ∀ {P Q : EGradMonCat.{w', v', u'} pcmTwo.{w'}} (h : P = Q)
        {A B : P.toGradedMonCat.Obj} (u : P.toGradedMonCat.Hom pcmTwoOne A B),
        HEq ((eqToHom h : P ⟶ Q).mapHom pcmTwoOne u) u := by
      intro P Q h _ _ _; subst h; rfl
    have h2e : ∀ {P Q : StrictEffectfulCat.{v', u'}} (h : P = Q)
        {A B : P.Obj} (u : P.effStr.Hom A B),
        HEq ((eqToHom h : P ⟶ Q).effMap u) u := by
      intro P Q h _ _ _; subst h; rfl
    refine StrictEffectfulFunctor.ext hobj ?_ ?_
    · intro X Y f
      exact (h2p _ _).trans (h1p _ f)
    · intro X Y f
      exact (h2e _ _).trans (h1e _ f)

/-- Object-level bijection `2-GradMon ≃ Eff`. -/
@[expose] noncomputable def twoGradMonObjEquivEff.{w', v', u'} :
    EGradMonCat.{w', v', u'} pcmTwo.{w'} ≃ StrictEffectfulCat.{v', u'} where
  toFun := twoGradMonToEff.{w', v', u'}.obj
  invFun := effToTwoGradMon.{w', v', u'}.obj
  left_inv := twoGradMon_left_inv.{w', v', u'}
  right_inv := twoGradMon_right_inv.{w', v', u'}

/-- Strict isomorphism of categories in `Cat` between `2-GradMon` and `Eff`
(Proposition `eff-2grad`). -/
@[expose] noncomputable def twoGradMonIsoEff :
    Cat.of (EGradMonCat.{0, v, u} pcmTwo.{0}) ≅ Cat.of StrictEffectfulCat.{v, u} where
  hom := twoGradMonToEff.{0, v, u}.toCatHom
  inv := effToTwoGradMon.{0, v, u}.toCatHom
  hom_inv_id := by
    ext : 1
    exact CategoryTheory.Functor.ext (fun C ↦ twoGradMon_left_inv C)
      fun _ _ M ↦ twoGradMon_map_comp_eq M
  inv_hom_id := by
    ext : 1
    exact CategoryTheory.Functor.ext (fun E ↦ twoGradMon_right_inv.{0, v, u} E)
      fun _ _ F ↦ twoGradMon_right_map_comp_eq.{0, v, u} F

/-! ### Top-graded monoidal categories `GradMonTop` -/

/-- A chosen top grade `top : E` in a partial commutative monoid `E` satisfying `a ≤ top` for
every `a : E` in the extension preorder. -/
@[ext]
structure HasTopGrade (E : PartialCommMonoid.{w}) : Type w where
  /-- The top grade element. -/
  top : E
  /-- Every grade is below `top` in the extension preorder. -/
  le_top : ∀ a : E, E.extLE a top

namespace HasTopGrade

/-- Construct `HasTopGrade E` from an `OrderTop (ExtensionOrder E)` instance. -/
@[expose] def ofOrderTop (E : PartialCommMonoid.{w}) [OrderTop (ExtensionOrder E)] :
    HasTopGrade E where
  top := (⊤ : ExtensionOrder E).val
  le_top a := (ExtensionOrder.le_iff ⟨a⟩ (⊤ : ExtensionOrder E)).mp _root_.le_top

/-- Uniqueness of `HasTopGrade E` whenever the extension preorder on `E` is antisymmetric. -/
theorem subsingleton_of_antisymm {E : PartialCommMonoid.{w}}
    (h : ∀ a b : E, E.extLE a b → E.extLE b a → a = b) : Subsingleton (HasTopGrade E) :=
  ⟨fun x y ↦ HasTopGrade.ext (h x.top y.top (y.le_top x.top) (x.le_top y.top))⟩

end HasTopGrade

/-- Every effect algebra `ea` on `E` supplies a canonical `HasTopGrade E` with `top := ea.top`. -/
@[expose] def EffectAlgebra.toHasTopGrade {E : PartialCommMonoid.{w}} (ea : EffectAlgebra E) :
    HasTopGrade E where
  top := ea.top
  le_top := ea.le_top

/-- Canonical top grade `pcmTwoOne` on `pcmTwo`. -/
@[expose] def pcmTwoHasTopGrade : HasTopGrade pcmTwo.{w} where
  top := pcmTwoOne
  le_top a := by
    rw [pcmTwo_extLE_iff]
    rcases a with ⟨_ | _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

@[simp]
theorem pcmTwoHasTopGrade_top : pcmTwoHasTopGrade.{w}.top = pcmTwoOne.{w} := rfl

/-- Any `HasTopGrade` on `pcmTwo` has `top = pcmTwoOne`. -/
theorem pcmTwo_top_unique (h : HasTopGrade pcmTwo.{w}) : h.top = pcmTwoOne.{w} := by
  have hle := (pcmTwo_extLE_iff pcmTwoOne h.top).mp (h.le_top pcmTwoOne)
  rcases hle with h0 | h1
  · exact False.elim (pcmTwoOne_ne_zero h0)
  · exact h1.symm

instance instSubsingletonHasTopGradePcmTwo : Subsingleton (HasTopGrade pcmTwo.{w}) :=
  ⟨fun x y ↦ HasTopGrade.ext ((pcmTwo_top_unique x).trans (pcmTwo_top_unique y).symm)⟩

/-- `OrderTop` instance on `ExtensionOrder pcmTwo`. -/
instance instOrderTopExtensionOrderPcmTwo : OrderTop (ExtensionOrder pcmTwo.{w}) where
  top := ⟨pcmTwoOne⟩
  le_top a := (ExtensionOrder.le_iff a ⟨pcmTwoOne⟩).mpr (pcmTwoHasTopGrade.le_top a.val)

/-- The canonical PCM homomorphism `pcmTwo → E` sending `0 ↦ 0_E` and `1 ↦ t`. -/
@[expose] def pcmTwoToTop (E : PartialCommMonoid.{w}) (t : E) : PCMHom pcmTwo.{w} E where
  toFun := fun a ↦ if a.down then t else E.zero
  map_zero' := rfl
  map_add?' {a b c} h := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
    · cases h; simp
    · cases h; simp
    · cases h; simp
    · cases h

@[simp]
theorem pcmTwoToTop_zero (E : PartialCommMonoid.{w}) (t : E) :
    pcmTwoToTop E t pcmTwoZero = E.zero := rfl

@[simp]
theorem pcmTwoToTop_one (E : PartialCommMonoid.{w}) (t : E) :
    pcmTwoToTop E t pcmTwoOne = t := rfl

/-- Any PCM homomorphism `pcmTwo → E` sending `1` to `t` equals `pcmTwoToTop E t`. -/
theorem pcmTwoToTop_unique {E : PartialCommMonoid.{w}} {t : E}
    (φ : PCMHom pcmTwo.{w} E) (ht : φ pcmTwoOne = t) : φ = pcmTwoToTop E t := by
  ext a
  rcases a with ⟨_ | _⟩
  · exact φ.map_zero
  · exact ht

@[simp]
theorem pcmTwoToTop_self : pcmTwoToTop pcmTwo.{w} pcmTwoOne.{w} = PCMHom.id pcmTwo.{w} :=
  (pcmTwoToTop_unique (PCMHom.id pcmTwo.{w}) rfl).symm

@[simp]
theorem pcmTwoToTop_comp {E F : PartialCommMonoid.{w}} (t : E) (φ : E ⟶ F) :
    (pcmTwoToTop E t : pcmTwo.{w} ⟶ E) ≫ φ =
      pcmTwoToTop F (DFunLike.coe (F := PCMHom E F) φ t) :=
  pcmTwoToTop_unique ((pcmTwoToTop E t : pcmTwo.{w} ⟶ E) ≫ φ) rfl

@[simp]
theorem pcmTwoToTop_comp_pcmHom {E F : PartialCommMonoid.{w}} (t : E) (φ : PCMHom E F) :
    PCMHom.comp φ (pcmTwoToTop E t) = pcmTwoToTop F (φ t) :=
  pcmTwoToTop_unique (PCMHom.comp φ (pcmTwoToTop E t)) rfl

/-- Objects of `GradMonTop`: PCM-graded monoidal categories whose base PCM carries a top grade. -/
@[ext]
structure GradMonTop : Type (max w u v + 1) where
  /-- Grading partial commutative monoid `E`. -/
  base : PartialCommMonoid.{w}
  /-- Chosen top grade on `base`. -/
  topGrade : HasTopGrade.{w} base
  /-- Underlying `base`-graded monoidal category. -/
  fiber : GradedMonCat.{w, v, u} base

/-- Morphisms of `GradMonTop`: `GradedMonHom`s whose PCM homomorphism preserves the top grade. -/
structure GradMonTopHom (X Y : GradMonTop.{w, v, u}) : Type (max w u v) where
  /-- Underlying morphism of graded monoidal categories. -/
  toGradedMonHom : GradedMonHom X.fiber Y.fiber
  /-- Preservation of the top grade: `φ(⊤_X) = ⊤_Y`. -/
  map_top : toGradedMonHom.gradeMap X.topGrade.top = Y.topGrade.top

namespace GradMonTopHom

@[ext]
theorem ext {X Y : GradMonTop.{w, v, u}} {M N : GradMonTopHom X Y}
    (h : M.toGradedMonHom = N.toGradedMonHom) : M = N := by
  cases M; cases N; dsimp only at h; subst h; rfl

/-- Componentwise extensionality for `GradMonTopHom`. -/
theorem ext_fields {X Y : GradMonTop.{w, v, u}} {M N : GradMonTopHom X Y}
    (hobj : ∀ A : X.fiber.Obj, M.toGradedMonHom.objMap A = N.toGradedMonHom.objMap A)
    (hgrade : ∀ e : X.base, M.toGradedMonHom.gradeMap e = N.toGradedMonHom.gradeMap e)
    (hmap : ∀ (e : X.base) {A B : X.fiber.Obj} (f : X.fiber.Hom e A B),
      HEq (M.toGradedMonHom.mapHom e f) (N.toGradedMonHom.mapHom e f)) : M = N :=
  ext (GradedMonHom.ext hobj hgrade hmap)

/-- Identity morphism in `GradMonTop`. -/
@[expose] def id (X : GradMonTop.{w, v, u}) : GradMonTopHom X X where
  toGradedMonHom := GradedMonHom.id X.fiber
  map_top := rfl

/-- Composition of morphisms in `GradMonTop`. -/
@[expose] def comp {X Y Z : GradMonTop.{w, v, u}}
    (M : GradMonTopHom X Y) (N : GradMonTopHom Y Z) : GradMonTopHom X Z where
  toGradedMonHom := GradedMonHom.comp M.toGradedMonHom N.toGradedMonHom
  map_top := by
    change N.toGradedMonHom.gradeMap (M.toGradedMonHom.gradeMap X.topGrade.top) = Z.topGrade.top
    rw [M.map_top, N.map_top]

end GradMonTopHom

/-- Category instance on `GradMonTop`. -/
instance instCategoryGradMonTop : Category.{max w u v} GradMonTop.{w, v, u} where
  Hom := GradMonTopHom
  id := GradMonTopHom.id
  comp := GradMonTopHom.comp
  id_comp _ := GradMonTopHom.ext (GradedMonHom.ext (fun _ ↦ rfl) (fun _ ↦ rfl)
    fun _ {_ _} _ ↦ HEq.rfl)
  comp_id _ := GradMonTopHom.ext (GradedMonHom.ext (fun _ ↦ rfl) (fun _ ↦ rfl)
    fun _ {_ _} _ ↦ HEq.rfl)
  assoc _ _ _ := GradMonTopHom.ext (GradedMonHom.ext (fun _ ↦ rfl) (fun _ ↦ rfl)
    fun _ {_ _} _ ↦ HEq.rfl)

@[simp]
theorem gradMonTopHom_id_toGradedMonHom (X : GradMonTop.{w, v, u}) :
    (𝟙 X : GradMonTopHom X X).toGradedMonHom = GradedMonHom.id X.fiber := rfl

@[simp]
theorem gradMonTopHom_comp_toGradedMonHom {X Y Z : GradMonTop.{w, v, u}}
    (M : X ⟶ Y) (N : Y ⟶ Z) :
    (M ≫ N).toGradedMonHom = GradedMonHom.comp M.toGradedMonHom N.toGradedMonHom := rfl

/-- Forgetful inclusion `GradMonTop ⥤ GradMonDirect` exhibiting `GradMonTop` as a
subcategory of `GradMon`. -/
@[expose, simps]
def gradMonTopForget : GradMonTop.{w, v, u} ⥤ GradMonDirect.{w, v, u} where
  obj X := ⟨X.base, X.fiber⟩
  map M := M.toGradedMonHom

instance instFaithfulGradMonTopForget : gradMonTopForget.{w, v, u}.Faithful where
  map_injective h := GradMonTopHom.ext h

/-- Embedding of `GradMonTop` into the split Grothendieck bundle `IndexedBundle
gradMonIndexedFunctor` when hom and object universes coincide. -/
@[expose] def gradMonTopToBundle.{w', m'} :
    GradMonTop.{w', m', m'} ⥤ CategoryTheory.IndexedBundle gradMonIndexedFunctor.{w', m'} :=
  gradMonTopForget.{w', m', m'} ⋙ directToGradMon.{w', m'}

instance instFaithfulGradMonTopToBundle.{w', m'} :
    gradMonTopToBundle.{w', m'}.Faithful where
  map_injective {X Y _ _} h :=
    GradMonTopHom.ext ((gradMonHomEquiv (X := ⟨X.base, ⟨X.fiber⟩⟩)
      (Y := ⟨Y.base, ⟨Y.fiber⟩⟩)).symm.injective h)

/-! ### Coreflection `2-GradMon ↪ GradMonTop` (Theorem `coreflective`) -/

/-- Full subcategory inclusion `i : 2-GradMon ⥤ GradMonTop`. -/
@[expose, simps]
def twoGradMonInclusion : EGradMonCat.{w, v, u} pcmTwo.{w} ⥤ GradMonTop.{w, v, u} where
  obj C := ⟨pcmTwo.{w}, pcmTwoHasTopGrade.{w}, C.toGradedMonCat⟩
  map M := ⟨M.toGradedMonHom, rfl⟩

/-- Every morphism in `GradMonTop` out of `twoGradMonInclusion.obj D` has PCM map uniquely
equal to `pcmTwoToTop X.base X.topGrade.top`. -/
theorem gradMonTop_pcmTwo_gradeMap_eq {D : EGradMonCat.{w, v, u} pcmTwo.{w}}
    {X : GradMonTop.{w, v, u}} (M : twoGradMonInclusion.obj D ⟶ X) :
    M.toGradedMonHom.gradeMap = pcmTwoToTop X.base X.topGrade.top :=
  pcmTwoToTop_unique M.toGradedMonHom.gradeMap M.map_top

instance instFaithfulTwoGradMonInclusion : twoGradMonInclusion.{w, v, u}.Faithful where
  map_injective {C D M N} h := by
    have hm : M.toGradedMonHom = N.toGradedMonHom :=
      congrArg GradMonTopHom.toGradedMonHom h
    exact EGradMonHom.ext (fun X ↦ congrFun (congrArg GradedMonHom.objMap hm) X)
      fun e {_ _} f ↦ by
        change HEq (M.toGradedMonHom.mapHom e f) (N.toGradedMonHom.mapHom e f)
        rw [hm]

instance instFullTwoGradMonInclusion : twoGradMonInclusion.{w, v, u}.Full where
  map_surjective {C D} P := by
    have hgrade : P.toGradedMonHom.gradeMap = PCMHom.id pcmTwo.{w} :=
      (gradMonTop_pcmTwo_gradeMap_eq P).trans pcmTwoToTop_self
    refine ⟨EGradMonHom.equivGradedMonHomId.symm ⟨P.toGradedMonHom, hgrade⟩, ?_⟩
    apply GradMonTopHom.ext
    have hright := EGradMonHom.equivGradedMonHomId.right_inv ⟨P.toGradedMonHom, hgrade⟩
    exact congrArg Subtype.val hright

/-- Compatibility of `F : X ⟶ Y` in `GradMonTop` with the canonical maps `pcmTwo → X.base` and
`pcmTwo → Y.base` picking out `0` and the top grade. -/
theorem gradeMap_pcmTwoToTop_apply {X Y : GradMonTop.{w, v, u}}
    (F : X ⟶ Y) (e : pcmTwo.{w}) :
    F.toGradedMonHom.gradeMap (pcmTwoToTop X.base X.topGrade.top e) =
      pcmTwoToTop Y.base Y.topGrade.top e :=
  DFunLike.congr_fun (pcmTwoToTop_unique
    (PCMHom.comp F.toGradedMonHom.gradeMap (pcmTwoToTop X.base X.topGrade.top)) F.map_top) e

/-- Squashing functor (coreflector) `R : GradMonTop ⥤ 2-GradMon` sending `(E, ⊤, C)` to
the pullback along `pcmTwoToTop E ⊤ : 2 → E`, with `(RC)_0 = C_0` and `(RC)_1 = C_⊤`. -/
@[expose] noncomputable def squashToTwoGradMon.{w', v', u'} :
    GradMonTop.{w', v', u'} ⥤ EGradMonCat.{w', v', u'} pcmTwo.{w'} where
  obj X := ⟨pullbackGradedMonCat (pcmTwoToTop X.base X.topGrade.top) X.fiber⟩
  map {X Y} F :=
    let φX := pcmTwoToTop X.base X.topGrade.top
    let φY := pcmTwoToTop Y.base Y.topGrade.top
    { objMap := F.toGradedMonHom.objMap
      map_tensorUnit := F.toGradedMonHom.map_tensorUnit
      map_tensorObj := F.toGradedMonHom.map_tensorObj
      mapHom := fun e {_ _} f ↦
        Y.fiber.castGrade (gradeMap_pcmTwoToTop_apply F e) (F.toGradedMonHom.mapHom (φX e) f)
      map_id := fun e A ↦
        (congrArg (Y.fiber.castGrade (gradeMap_pcmTwoToTop_apply F e))
          (F.toGradedMonHom.map_id (φX e) A)).trans
          (Y.fiber.castGrade_id (gradeMap_pcmTwoToTop_apply F e) (F.toGradedMonHom.objMap A))
      map_comp := fun e {_ _ _} f g ↦
        (congrArg (Y.fiber.castGrade (gradeMap_pcmTwoToTop_apply F e))
          (F.toGradedMonHom.map_comp (φX e) f g)).trans
          (Y.fiber.castGrade_comp (gradeMap_pcmTwoToTop_apply F e) _ _)
      map_tensorHom := fun {a b} hab {_ _ _ _} g k ↦ by
        refine (Y.fiber.castGrade_heq (gradeMap_pcmTwoToTop_apply F (pcmTwo.add hab)) _).trans ?_
        refine (F.toGradedMonHom.mapHom_heq (φX.map_add hab) rfl rfl
          (X.fiber.castGrade_heq (φX.map_add hab).symm _)).trans ?_
        refine (F.toGradedMonHom.map_tensorHom (φX.map_orth hab) g k).trans ?_
        refine (Y.fiber.tensorHom_heq (gradeMap_pcmTwoToTop_apply F a)
          (gradeMap_pcmTwoToTop_apply F b) rfl rfl rfl rfl
          (F.toGradedMonHom.gradeMap.map_orth (φX.map_orth hab)) (φY.map_orth hab)
          (Y.fiber.castGrade_heq (gradeMap_pcmTwoToTop_apply F a) _).symm
          (Y.fiber.castGrade_heq (gradeMap_pcmTwoToTop_apply F b) _).symm).trans ?_
        exact (Y.fiber.castGrade_heq (φY.map_add hab).symm _).symm
      map_regrade := fun {a b} h {_ _} g ↦ by
        refine eq_of_heq ?_
        refine (Y.fiber.castGrade_heq (gradeMap_pcmTwoToTop_apply F b) _).trans ?_
        refine (heq_of_eq (F.toGradedMonHom.map_regrade (φX.map_extLE h) g)).trans ?_
        exact Y.fiber.regrade_heq (gradeMap_pcmTwoToTop_apply F a)
          (gradeMap_pcmTwoToTop_apply F b) rfl rfl
          (F.toGradedMonHom.gradeMap.map_extLE (φX.map_extLE h))
          (φY.map_extLE h)
          (Y.fiber.castGrade_heq (gradeMap_pcmTwoToTop_apply F a) _).symm }
  map_id X := EGradMonHom.ext (fun _ ↦ rfl) fun e {_ _} f ↦
    X.fiber.castGrade_heq (gradeMap_pcmTwoToTop_apply (𝟙 X) e) f
  map_comp {X Y Z} F G := EGradMonHom.ext (fun _ ↦ rfl) fun e {_ _} f ↦ by
    refine (Z.fiber.castGrade_heq (gradeMap_pcmTwoToTop_apply (F ≫ G) e) _).trans ?_
    refine (G.toGradedMonHom.mapHom_heq (gradeMap_pcmTwoToTop_apply F e) rfl rfl
      (Y.fiber.castGrade_heq (gradeMap_pcmTwoToTop_apply F e) _).symm).trans ?_
    exact (Z.fiber.castGrade_heq (gradeMap_pcmTwoToTop_apply G e) _).symm

@[simp]
theorem squashToTwoGradMon_obj_zero_hom (X : GradMonTop.{w, v, u}) (A B : X.fiber.Obj) :
    (squashToTwoGradMon.{w, v, u}.obj X).toGradedMonCat.Hom pcmTwoZero.{w} A B =
      X.fiber.Hom X.base.zero A B := rfl

@[simp]
theorem squashToTwoGradMon_obj_one_hom (X : GradMonTop.{w, v, u}) (A B : X.fiber.Obj) :
    (squashToTwoGradMon.{w, v, u}.obj X).toGradedMonCat.Hom pcmTwoOne.{w} A B =
      X.fiber.Hom X.topGrade.top A B := rfl

/-- Component `ε_X : i(R X) ⟶ X` of the counit of `twoGradMonInclusion ⊣ squashToTwoGradMon`. -/
@[expose] noncomputable def squashCounitApp (X : GradMonTop.{w, v, u}) :
    twoGradMonInclusion.obj (squashToTwoGradMon.obj X) ⟶ X where
  toGradedMonHom :=
    { objMap := id
      map_tensorUnit := rfl
      map_tensorObj := fun _ _ ↦ rfl
      gradeMap := pcmTwoToTop X.base X.topGrade.top
      mapHom := fun _ {_ _} f ↦ f
      map_id := fun _ _ ↦ rfl
      map_comp := fun _ {_ _ _} _ _ ↦ rfl
      map_tensorHom := fun {_ _} hab {_ _ _ _} _ _ ↦
        X.fiber.castGrade_heq ((pcmTwoToTop X.base X.topGrade.top).map_add hab).symm _
      map_regrade := fun {_ _} _ {_ _} _ ↦ rfl }
  map_top := rfl

/-- Pointwise identity `pcmTwoToTop pcmTwo pcmTwoOne e = e` for every `e : pcmTwo`. -/
theorem pcmTwoToTop_pcmTwoOne_apply (e : pcmTwo.{w}) :
    pcmTwoToTop pcmTwo.{w} pcmTwoOne.{w} e = e :=
  DFunLike.congr_fun pcmTwoToTop_self e

/-- Component `η_D : D ⟶ R(i D)` of the unit of `twoGradMonInclusion ⊣ squashToTwoGradMon`. -/
@[expose] noncomputable def squashUnitApp (D : EGradMonCat.{w, v, u} pcmTwo.{w}) :
    D ⟶ squashToTwoGradMon.obj (twoGradMonInclusion.obj D) where
  objMap := id
  map_tensorUnit := rfl
  map_tensorObj _ _ := rfl
  mapHom := fun e {_ _} f ↦
    D.toGradedMonCat.castGrade (pcmTwoToTop_pcmTwoOne_apply e).symm f
  map_id := fun e A ↦ D.toGradedMonCat.castGrade_id (pcmTwoToTop_pcmTwoOne_apply e).symm A
  map_comp := fun e {_ _ _} f g ↦
    D.toGradedMonCat.castGrade_comp (pcmTwoToTop_pcmTwoOne_apply e).symm f g
  map_tensorHom := fun {a b} hab {_ _ _ _} g k ↦ by
    refine (D.toGradedMonCat.castGrade_heq
      (pcmTwoToTop_pcmTwoOne_apply (pcmTwo.add hab)).symm _).trans ?_
    refine (D.toGradedMonCat.tensorHom_heq (pcmTwoToTop_pcmTwoOne_apply a).symm
      (pcmTwoToTop_pcmTwoOne_apply b).symm rfl rfl rfl rfl hab
      ((pcmTwoToTop pcmTwo.{w} pcmTwoOne.{w}).map_orth hab)
      (D.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply a).symm _).symm
      (D.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply b).symm _).symm).trans ?_
    exact (D.toGradedMonCat.castGrade_heq
      ((pcmTwoToTop pcmTwo.{w} pcmTwoOne.{w}).map_add hab).symm _).symm
  map_regrade := fun {a b} h {_ _} g ↦ by
    refine eq_of_heq ?_
    refine (D.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply b).symm _).trans ?_
    exact (D.toGradedMonCat.regrade_heq (pcmTwoToTop_pcmTwoOne_apply a).symm
      (pcmTwoToTop_pcmTwoOne_apply b).symm rfl rfl h
      ((pcmTwoToTop pcmTwo.{w} pcmTwoOne.{w}).map_extLE h)
      (D.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply a).symm g).symm)

/-- Inverse morphism `R(i D) ⟶ D` witnessing that `squashUnitApp D` is an isomorphism. -/
@[expose] noncomputable def squashUnitInvApp (D : EGradMonCat.{w, v, u} pcmTwo.{w}) :
    squashToTwoGradMon.obj (twoGradMonInclusion.obj D) ⟶ D where
  objMap := id
  map_tensorUnit := rfl
  map_tensorObj _ _ := rfl
  mapHom := fun e {_ _} f ↦
    D.toGradedMonCat.castGrade (pcmTwoToTop_pcmTwoOne_apply e) f
  map_id := fun e A ↦ D.toGradedMonCat.castGrade_id (pcmTwoToTop_pcmTwoOne_apply e) A
  map_comp := fun e {_ _ _} f g ↦
    D.toGradedMonCat.castGrade_comp (pcmTwoToTop_pcmTwoOne_apply e) f g
  map_tensorHom := fun {a b} hab {_ _ _ _} g k ↦ by
    refine (D.toGradedMonCat.castGrade_heq
      (pcmTwoToTop_pcmTwoOne_apply (pcmTwo.add hab)) _).trans ?_
    refine (D.toGradedMonCat.castGrade_heq
      ((pcmTwoToTop pcmTwo.{w} pcmTwoOne.{w}).map_add hab).symm _).trans ?_
    exact D.toGradedMonCat.tensorHom_heq (pcmTwoToTop_pcmTwoOne_apply a)
      (pcmTwoToTop_pcmTwoOne_apply b) rfl rfl rfl rfl
      ((pcmTwoToTop pcmTwo.{w} pcmTwoOne.{w}).map_orth hab) hab
      (D.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply a) _).symm
      (D.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply b) _).symm
  map_regrade := fun {a b} h {_ _} g ↦ by
    refine eq_of_heq ?_
    refine (D.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply b) _).trans ?_
    exact D.toGradedMonCat.regrade_heq (pcmTwoToTop_pcmTwoOne_apply a)
      (pcmTwoToTop_pcmTwoOne_apply b) rfl rfl
      ((pcmTwoToTop pcmTwo.{w} pcmTwoOne.{w}).map_extLE h) h
      (D.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply a) g).symm

instance instIsIsoSquashUnitApp (D : EGradMonCat.{w, v, u} pcmTwo.{w}) :
    IsIso (squashUnitApp D) :=
  ⟨⟨squashUnitInvApp D,
    EGradMonHom.ext (fun _ ↦ rfl) fun e {_ _} f ↦ by
      refine (D.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply e) _).trans ?_
      exact D.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply e).symm f,
    EGradMonHom.ext (fun _ ↦ rfl) fun e {_ _} f ↦ by
      refine (D.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply e).symm _).trans ?_
      exact D.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply e) f⟩⟩

/-- Canonical lift `M̂ : D ⟶ R X` of a morphism `M : i D ⟶ X` in `GradMonTop`. -/
@[expose]
noncomputable def squashLift {D : EGradMonCat.{w, v, u} pcmTwo.{w}} {X : GradMonTop.{w, v, u}}
    (M : twoGradMonInclusion.obj D ⟶ X) : D ⟶ squashToTwoGradMon.obj X where
  objMap := M.toGradedMonHom.objMap
  map_tensorUnit := M.toGradedMonHom.map_tensorUnit
  map_tensorObj := M.toGradedMonHom.map_tensorObj
  mapHom := fun e {_ _} f ↦
    X.fiber.castGrade (DFunLike.congr_fun (gradMonTop_pcmTwo_gradeMap_eq M) e)
      (M.toGradedMonHom.mapHom e f)
  map_id := fun e A ↦
    (congrArg (X.fiber.castGrade (DFunLike.congr_fun (gradMonTop_pcmTwo_gradeMap_eq M) e))
      (M.toGradedMonHom.map_id e A)).trans
      (X.fiber.castGrade_id (DFunLike.congr_fun (gradMonTop_pcmTwo_gradeMap_eq M) e)
        (M.toGradedMonHom.objMap A))
  map_comp := fun e {_ _ _} f g ↦
    (congrArg (X.fiber.castGrade (DFunLike.congr_fun (gradMonTop_pcmTwo_gradeMap_eq M) e))
      (M.toGradedMonHom.map_comp e f g)).trans
      (X.fiber.castGrade_comp (DFunLike.congr_fun (gradMonTop_pcmTwo_gradeMap_eq M) e) _ _)
  map_tensorHom := fun {a b} hab {_ _ _ _} g k ↦ by
    refine (X.fiber.castGrade_heq
      (DFunLike.congr_fun (gradMonTop_pcmTwo_gradeMap_eq M) (pcmTwo.add hab)) _).trans ?_
    refine (M.toGradedMonHom.map_tensorHom hab g k).trans ?_
    refine (X.fiber.tensorHom_heq
      (DFunLike.congr_fun (gradMonTop_pcmTwo_gradeMap_eq M) a)
      (DFunLike.congr_fun (gradMonTop_pcmTwo_gradeMap_eq M) b) rfl rfl rfl rfl
      (M.toGradedMonHom.gradeMap.map_orth hab)
      ((pcmTwoToTop X.base X.topGrade.top).map_orth hab)
      (X.fiber.castGrade_heq
        (DFunLike.congr_fun (gradMonTop_pcmTwo_gradeMap_eq M) a) _).symm
      (X.fiber.castGrade_heq
        (DFunLike.congr_fun (gradMonTop_pcmTwo_gradeMap_eq M) b) _).symm).trans ?_
    exact (X.fiber.castGrade_heq
      ((pcmTwoToTop X.base X.topGrade.top).map_add hab).symm _).symm
  map_regrade := fun {a b} h {_ _} g ↦ by
    refine eq_of_heq ?_
    refine (X.fiber.castGrade_heq
      (DFunLike.congr_fun (gradMonTop_pcmTwo_gradeMap_eq M) b) _).trans ?_
    refine (heq_of_eq (M.toGradedMonHom.map_regrade h g)).trans ?_
    exact X.fiber.regrade_heq
      (DFunLike.congr_fun (gradMonTop_pcmTwo_gradeMap_eq M) a)
      (DFunLike.congr_fun (gradMonTop_pcmTwo_gradeMap_eq M) b) rfl rfl
      (M.toGradedMonHom.gradeMap.map_extLE h)
      ((pcmTwoToTop X.base X.topGrade.top).map_extLE h)
      (X.fiber.castGrade_heq
        (DFunLike.congr_fun (gradMonTop_pcmTwo_gradeMap_eq M) a) _).symm

/-- Factorization `i(M̂) ≫ ε_X = M` for the counit `ε_X : i(R X) ⟶ X`. -/
theorem squashLift_fac {D : EGradMonCat.{w, v, u} pcmTwo.{w}} {X : GradMonTop.{w, v, u}}
    (M : twoGradMonInclusion.obj D ⟶ X) :
    twoGradMonInclusion.map (squashLift M) ≫ squashCounitApp X = M := by
  refine GradMonTopHom.ext_fields (fun _ ↦ rfl)
    (fun e ↦ (DFunLike.congr_fun (gradMonTop_pcmTwo_gradeMap_eq M) e).symm)
    fun e {_ _} f ↦ ?_
  exact X.fiber.castGrade_heq (DFunLike.congr_fun (gradMonTop_pcmTwo_gradeMap_eq M) e)
    (M.toGradedMonHom.mapHom e f)

/-- Uniqueness of the lift `M̂ : D ⟶ R X` satisfying `i(N) ≫ ε_X = M`. -/
theorem squashLift_unique {D : EGradMonCat.{w, v, u} pcmTwo.{w}} {X : GradMonTop.{w, v, u}}
    (M : twoGradMonInclusion.obj D ⟶ X) (N : D ⟶ squashToTwoGradMon.obj X)
    (hN : twoGradMonInclusion.map N ≫ squashCounitApp X = M) : N = squashLift M := by
  have hhom := congrArg GradMonTopHom.toGradedMonHom hN
  refine EGradMonHom.ext (fun A ↦ congrFun (congrArg GradedMonHom.objMap hhom) A)
    fun e {A B} f ↦ ?_
  have hf : HEq ((twoGradMonInclusion.map N ≫ squashCounitApp X).toGradedMonHom.mapHom e f)
      (M.toGradedMonHom.mapHom e f) := by
    rw [hN]
  have hNmap : (twoGradMonInclusion.map N ≫ squashCounitApp X).toGradedMonHom.mapHom e f =
      N.mapHom e f := rfl
  rw [hNmap] at hf
  exact hf.trans (X.fiber.castGrade_heq
    (DFunLike.congr_fun (gradMonTop_pcmTwo_gradeMap_eq M) e) _).symm

/-- Explicit universal property of the counit `ε_X : i(R X) ⟶ X` (Theorem `coreflective`,
`arxivmain.tex` L1261–1264). -/
theorem counit_universal {D : EGradMonCat.{w, v, u} pcmTwo.{w}} {X : GradMonTop.{w, v, u}}
    (M : twoGradMonInclusion.obj D ⟶ X) :
    ∃! N : D ⟶ squashToTwoGradMon.obj X,
      twoGradMonInclusion.map N ≫ squashCounitApp X = M :=
  ⟨squashLift M, squashLift_fac M, fun N hN ↦ squashLift_unique M N hN⟩

/-- Coreflection adjunction `twoGradMonInclusion ⊣ squashToTwoGradMon` (Theorem
`coreflective`). -/
@[expose] noncomputable def twoGradMonCoreflection.{w', v', u'} :
    twoGradMonInclusion.{w', v', u'} ⊣ squashToTwoGradMon.{w', v', u'} where
  unit :=
    { app := squashUnitApp
      naturality := fun {C D} M ↦ EGradMonHom.ext (fun _ ↦ rfl) fun e {_ _} f ↦ by
        refine (D.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply e).symm _).trans ?_
        refine (M.toGradedMonHom.mapHom_heq (pcmTwoToTop_pcmTwoOne_apply e).symm rfl rfl
          (C.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply e).symm f).symm).trans ?_
        exact (D.toGradedMonCat.castGrade_heq
          (gradeMap_pcmTwoToTop_apply (twoGradMonInclusion.map M) e) _).symm }
  counit :=
    { app := squashCounitApp
      naturality := fun {_ Y} F ↦ GradMonTopHom.ext_fields (fun _ ↦ rfl)
        (fun e ↦ (gradeMap_pcmTwoToTop_apply F e).symm)
        fun e {_ _} _ ↦ Y.fiber.castGrade_heq (gradeMap_pcmTwoToTop_apply F e) _ }
  left_triangle_components D := GradMonTopHom.ext_fields (fun _ ↦ rfl)
    (fun e ↦ pcmTwoToTop_pcmTwoOne_apply e)
    fun e {_ _} f ↦ D.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply e).symm f
  right_triangle_components X := EGradMonHom.ext (fun _ ↦ rfl) fun e {_ _} f ↦ by
    refine (X.fiber.castGrade_heq (gradeMap_pcmTwoToTop_apply (squashCounitApp X) e) _).trans ?_
    exact ((squashToTwoGradMon.obj X).toGradedMonCat.castGrade_heq
      (pcmTwoToTop_pcmTwoOne_apply e).symm f)

/-- `twoGradMonInclusion : 2-GradMon ⥤ GradMonTop` is a coreflective subcategory inclusion. -/
noncomputable instance instCoreflectiveTwoGradMonInclusion.{w', v', u'} :
    Coreflective twoGradMonInclusion.{w', v', u'} where
  R := squashToTwoGradMon.{w', v', u'}
  adj := twoGradMonCoreflection.{w', v', u'}

/-- Full and faithful inclusion `Eff ⥤ GradMonTop` via `Eff ≌ 2-GradMon ↪ GradMonTop`. -/
@[expose] noncomputable def effToGradMonTop.{w', v', u'} :
    StrictEffectfulCat.{v', u'} ⥤ GradMonTop.{w', v', u'} :=
  effToTwoGradMon.{w', v', u'} ⋙ twoGradMonInclusion.{w', v', u'}

/-- Coreflector `GradMonTop ⥤ Eff` squashing any top-graded monoidal category `(E, ⊤, C)` to
the strict effectful category `(C_0, C_⊤, (-)_0^⊤)`. -/
@[expose] noncomputable def squashToEff.{w', v', u'} :
    GradMonTop.{w', v', u'} ⥤ StrictEffectfulCat.{v', u'} :=
  squashToTwoGradMon.{w', v', u'} ⋙ twoGradMonToEff.{w', v', u'}

/-- Composite coreflection adjunction `effToGradMonTop ⊣ squashToEff` (Theorem
`coreflective`). -/
@[expose] noncomputable def effToGradMonTopCoreflection.{w', v', u'} :
    effToGradMonTop.{w', v', u'} ⊣ squashToEff.{w', v', u'} :=
  (twoGradMonEquivEff.{w', v', u'}.symm.toAdjunction).comp twoGradMonCoreflection.{w', v', u'}

instance instFaithfulEffToGradMonTop.{w', v', u'} :
    effToGradMonTop.{w', v', u'}.Faithful where
  map_injective h :=
    twoGradMonEquivEff.{w', v', u'}.symm.fullyFaithfulFunctor.map_injective
      (twoGradMonInclusion.{w', v', u'}.map_injective h)

instance instFullEffToGradMonTop.{w', v', u'} :
    effToGradMonTop.{w', v', u'}.Full where
  map_surjective g := by
    rcases twoGradMonInclusion.{w', v', u'}.map_surjective g with ⟨h₁, hh₁⟩
    rcases twoGradMonEquivEff.{w', v', u'}.symm.fullyFaithfulFunctor.map_surjective h₁ with
      ⟨h₀, hh₀⟩
    refine ⟨h₀, ?_⟩
    have hh₀' : effToTwoGradMon.{w', v', u'}.map h₀ = h₁ := hh₀
    exact (congrArg twoGradMonInclusion.{w', v', u'}.map hh₀').trans hh₁

/-- `effToGradMonTop : Eff ⥤ GradMonTop` is a coreflective inclusion. -/
noncomputable instance instCoreflectiveEffToGradMonTop.{w', v', u'} :
    Coreflective effToGradMonTop.{w', v', u'} where
  R := squashToEff.{w', v', u'}
  adj := effToGradMonTopCoreflection.{w', v', u'}

end Papers.arxiv_2603_16375

end

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory

/-! ### Non-degenerate instantiations -/

/-- The non-degenerate `2`-graded monoidal category induced by the `Bool`-stateful Freyd
category `finBoolStateFreydCat`. -/
noncomputable def finBoolStateTwoGradMonCat : EGradMonCat.{0, 0, 0} pcmTwo.{0} :=
  effToTwoGradMon.{0, 0, 0}.obj finBoolStateFreydCat.toStrictEffectfulCat

/-- Verification that `finBoolStateTwoGradMonCat` has a genuinely non-central grade-`1` morphism
and a non-surjective regrading `(-)_0^1`. -/
theorem finBoolStateTwoGradMonCat_nondegenerate :
    (∃ f : finBoolStateTwoGradMonCat.toGradedMonCat.Hom pcmTwoOne
        finBoolStateTwoGradMonCat.toGradedMonCat.tensorUnit
        finBoolStateTwoGradMonCat.toGradedMonCat.tensorUnit,
      ¬ (finBoolStateTwoGradMonCat.toGradedMonCat.fiberStrictPremonCat pcmTwoOne).IsCentral f) ∧
      (∃ f : finBoolStateTwoGradMonCat.toGradedMonCat.Hom pcmTwoOne
          finBoolStateTwoGradMonCat.toGradedMonCat.tensorUnit
          finBoolStateTwoGradMonCat.toGradedMonCat.tensorUnit,
        ∀ g : finBoolStateTwoGradMonCat.toGradedMonCat.Hom pcmTwoZero
            finBoolStateTwoGradMonCat.toGradedMonCat.tensorUnit
            finBoolStateTwoGradMonCat.toGradedMonCat.tensorUnit,
          finBoolStateTwoGradMonCat.toGradedMonCat.regrade
            (pcmTwo.zero_extLE pcmTwoOne) g ≠ f) := by
  have hr := twoGradMon_right_inv.{0, 0, 0} finBoolStateFreydCat.toStrictEffectfulCat
  have hsp : finBoolStateTwoGradMonCat.toGradedMonCat.fiberStrictPremonCat pcmTwoOne =
      finBoolStateFreydCat.toEffStrictPremonCat :=
    congrArg StrictEffectfulCat.toEffStrictPremonCat hr
  have hc_congr : ∀ {P Q : StrictPremonCat.{0, 0}} (hPQ : P = Q) {X Y : P.Obj}
      (u : P.str.Hom X Y) {X' Y' : Q.Obj} (u' : Q.str.Hom X' Y'),
      HEq X X' → HEq Y Y' → HEq u u' → P.IsCentral u → Q.IsCentral u' := by
    intro P Q hPQ X Y u X' Y' u' hX hY hu hc
    subst hPQ; cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hu; exact hc
  rcases finBoolState_not_isCentral with ⟨f, hf⟩
  have hf' : ∃ f' : finBoolStateTwoGradMonCat.toGradedMonCat.Hom pcmTwoOne
        finBoolStateTwoGradMonCat.toGradedMonCat.tensorUnit
        finBoolStateTwoGradMonCat.toGradedMonCat.tensorUnit,
      ¬ (finBoolStateTwoGradMonCat.toGradedMonCat.fiberStrictPremonCat pcmTwoOne).IsCentral f' :=
    ⟨f, fun hc ↦ hf (hc_congr hsp f f HEq.rfl HEq.rfl HEq.rfl hc)⟩
  rcases hf' with ⟨f', hf'⟩
  refine ⟨⟨f', hf'⟩, ⟨f', fun g hg ↦ hf' ?_⟩⟩
  rw [← hg]
  exact finBoolStateTwoGradMonCat.toGradedMonCat.regrade_zero_isCentral pcmTwoOne g

/-- Top grade `Set.univ` on the powerset PCM `powersetPCM D`. -/
noncomputable def powersetHasTopGrade (D : Type*) : HasTopGrade (powersetPCM D) where
  top := Set.univ
  le_top S := (powersetPCM_extLE_iff D S Set.univ).mpr (Set.subset_univ S)

/-- Non-degenerate object of `GradMonTop` built from the `powersetPCM Bool`-graded category
`natSubsetGradedMonCat` with top grade `Set.univ`. -/
noncomputable def natSubsetGradMonTop : GradMonTop.{0, 0, 0} where
  base := powersetPCM Bool
  topGrade := powersetHasTopGrade Bool
  fiber := natSubsetGradedMonCat

/-- Squashing `natSubsetGradMonTop` to `Eff` preserves infinitely many distinct objects from
`natSubsetGradedMonCat`. -/
theorem squashToEff_natSubsetGradMonTop_nontrivial :
    ∃ X Y : (squashToEff.{0, 0, 0}.obj natSubsetGradMonTop).Obj, X ≠ Y :=
  natSubsetGradedMonCat_nondegenerate.1

end Papers.arxiv_2603_16375

end
