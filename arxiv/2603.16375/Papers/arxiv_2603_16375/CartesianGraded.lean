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

public import «Papers».arxiv_2603_16375.SymmetricCoreflection

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Cartesian PCM-Graded Monoidal Categories

Formalization of the cartesian subsection of Section 4.1 (`arxivmain.tex` L1330–1363) of Matthew
Earnshaw, Chad Nester, and Mario Román, *Monoidal categories graded by partial commutative monoids*
(`arXiv:2603.16375`, v1), under standard Lean axioms.

## Main declarations

* `CartGradedMonCat`, `CartGradedMonCat.ofZeroCart`, `CartGradedMonCat.toZeroCartStrictMonCat`,
  `CartGradedMonCat.braiding_eq_lift`, `CartGradedMonCat.toFreydCat`: cartesian `E`-graded
  monoidal categories and the induced Freyd categories `(-)_0^a : C_0 → C_a` (Proposition
  `\label{cart-freyd}`).
* `CartGradedMonHom`, `CartEGradMonCat`, `CartEGradMonHom`, `instCategoryCartEGradMonCat`,
  `pullbackCartGradedMonCat`, `pullbackCartEGradMonFunctor`, `CartGradMonTop`,
  `CartGradMonTopHom`, `instCategoryCartGradMonTop`: cartesian morphisms, fixed-base category
  `E-CartGradMon`, pullbacks, and `CartGradMonTop`.
* `cartTwoGradMonToFreyd`, `freydToCartTwoGradedMonCat`, `freydToCartTwoGradMon`,
  `cartTwoGradMonEquivFreyd`, `cartTwoGradMonObjEquivFreyd`, `cartTwoGradMonIsoFreyd`:
  equivalence and strict isomorphism of categories `2-CartGradMon ≅ Freyd`.
* `cartTwoGradMonInclusion`, `cartSquashToTwoGradMon`, `cartTwoGradMonCoreflection`,
  `instCoreflectiveCartTwoGradMonInclusion`, `freydToGradMonTop`, `squashToFreyd`,
  `freydToGradMonTopCoreflection`, `instCoreflectiveFreydToGradMonTop`: coreflection of
  `2-CartGradMon ≅ Freyd` inside `CartGradMonTop` (Proposition `\label{twocartgradmonco}`).
* `finBoolStateCartTwoGradMonCat`, `finBoolStateCartTwoGradMonCat_nondegenerate`: concrete
  non-degenerate cartesian `2`-graded monoidal category induced by `finBoolStateFreydCat`.

## Source correspondence

* `CartGradedMonCat`, `CartGradedMonCat.ofZeroCart`: Definition (`arxivmain.tex` L1330–1332).
* `CartGradedMonCat.toFreydCat`: Proposition `\label{cart-freyd}` (`arxivmain.tex` L1334–1339).
* `CartGradedMonHom`, `CartEGradMonCat`, `CartEGradMonHom`: Definition (`arxivmain.tex`
  L1341–1343).
* `cartTwoGradMonToFreyd`..`cartTwoGradMonIsoFreyd`: Theorem (`arxivmain.tex` L1345–1356).
* `cartTwoGradMonInclusion`..`instCoreflectiveFreydToGradMonTop`: Proposition
  `\label{twocartgradmonco}` (`arxivmain.tex` L1358–1363).
-/

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory

universe w v u

/-! ### Cartesian PCM-graded monoidal categories and induced Freyd categories -/

/-- A cartesian `E`-graded monoidal category: a symmetric `E`-graded monoidal category whose
grade-`0` fiber `C_0` carries chosen finite-product cartesian monoidal structure
(`arxivmain.tex` L1330–1332). -/
structure CartGradedMonCat (E : PartialCommMonoid.{w}) : Type (max w u v + 1) extends
    SymGradedMonCat.{w, v, u} E where
  /-- The tensor unit `I` is terminal in `C_0`. -/
  isTerminalUnit : let _ := fiberCat E.zero; Limits.IsTerminal tensorUnit
  /-- First projection `X ⊗ Y ⟶ X` in `C_0`. -/
  fst (X Y : Obj) : (fiberCat E.zero).Hom (tensorObj X Y) X
  /-- Second projection `X ⊗ Y ⟶ Y` in `C_0`. -/
  snd (X Y : Obj) : (fiberCat E.zero).Hom (tensorObj X Y) Y
  /-- Compatibility of `fst` with discarding the right factor via the terminal unit. -/
  fst_def (X Y : Obj) :
    let _ := fiberCat E.zero
    fst X Y = toGradedMonCat.zeroStrictMonCat.tensorHom (𝟙 X) (isTerminalUnit.from Y) ≫
      eqToHom (tensor_unit X)
  /-- Compatibility of `snd` with discarding the left factor via the terminal unit. -/
  snd_def (X Y : Obj) :
    let _ := fiberCat E.zero
    snd X Y = toGradedMonCat.zeroStrictMonCat.tensorHom (isTerminalUnit.from X) (𝟙 Y) ≫
      eqToHom (unit_tensor Y)
  /-- Chosen binary product limit witness for `(X ⊗ Y, fst X Y, snd X Y)` in `C_0`. -/
  isBinaryProduct (X Y : Obj) :
    let _ := fiberCat E.zero; Limits.IsLimit (Limits.BinaryFan.mk (fst X Y) (snd X Y))

/-- Extensionality for `FreydCat` from equality of underlying `SymStrictEffectfulCat`s and
heterogeneous equality of cartesian terminal/product data. -/
theorem FreydCat.ext_of_heq {C D : FreydCat.{v, u}}
    (hto : C.toSymStrictEffectfulCat = D.toSymStrictEffectfulCat)
    (hterm : HEq C.isTerminalUnit D.isTerminalUnit)
    (hfst : HEq C.fst D.fst)
    (hsnd : HEq C.snd D.snd)
    (hprod : HEq C.isBinaryProduct D.isBinaryProduct) : C = D := by
  cases C; cases D; dsimp only at hto; subst hto
  cases eq_of_heq hterm; cases eq_of_heq hfst; cases eq_of_heq hsnd
  cases eq_of_heq hprod; rfl

namespace CartGradedMonCat

variable {E : PartialCommMonoid.{w}}

/-- Extensionality for `CartGradedMonCat E` from equality of underlying `SymGradedMonCat`s
and heterogeneous equality of cartesian terminal/product data. -/
theorem ext_of_heq {C D : CartGradedMonCat.{w, v, u} E}
    (hto : C.toSymGradedMonCat = D.toSymGradedMonCat)
    (hterm : HEq C.isTerminalUnit D.isTerminalUnit)
    (hfst : HEq C.fst D.fst)
    (hsnd : HEq C.snd D.snd)
    (hprod : HEq C.isBinaryProduct D.isBinaryProduct) : C = D := by
  cases C; cases D; dsimp only at hto; subst hto
  cases eq_of_heq hterm; cases eq_of_heq hfst; cases eq_of_heq hsnd
  cases eq_of_heq hprod; rfl

/-- The grade-`0` fiber `C_0` of a cartesian `E`-graded monoidal category as a
`CartStrictMonCat`. -/
@[expose]
def toZeroCartStrictMonCat (C : CartGradedMonCat.{w, v, u} E) : CartStrictMonCat.{v, u} where
  toStrictMonCat := C.toGradedMonCat.zeroStrictMonCat
  isTerminalUnit := C.isTerminalUnit
  fst := C.fst
  snd := C.snd
  fst_def := C.fst_def
  snd_def := C.snd_def
  isBinaryProduct := C.isBinaryProduct

@[simp]
theorem toZeroCartStrictMonCat_toStrictMonCat (C : CartGradedMonCat.{w, v, u} E) :
    C.toZeroCartStrictMonCat.toStrictMonCat = C.toGradedMonCat.zeroStrictMonCat := rfl

@[simp]
theorem toZeroCartStrictMonCat_fst (C : CartGradedMonCat.{w, v, u} E) (X Y : C.Obj) :
    C.toZeroCartStrictMonCat.fst X Y = C.fst X Y := rfl

@[simp]
theorem toZeroCartStrictMonCat_snd (C : CartGradedMonCat.{w, v, u} E) (X Y : C.Obj) :
    C.toZeroCartStrictMonCat.snd X Y = C.snd X Y := rfl

/-- Proposition `cart-freyd` (`arxivmain.tex` L1334–1339): for any cartesian `E`-graded monoidal
category `C` and grade `a : E`, `(-)_0^a : C_0 → C_a` exhibits `(C_0, C_a, (-)_0^a)` as a
Freyd category. -/
@[expose]
def toFreydCat (C : CartGradedMonCat.{w, v, u} E) (a : E) : FreydCat.{v, u} where
  toSymStrictEffectfulCat := C.toSymGradedMonCat.toSymStrictEffectfulCat a
  isTerminalUnit := C.isTerminalUnit
  fst := C.fst
  snd := C.snd
  fst_def := C.fst_def
  snd_def := C.snd_def
  isBinaryProduct := C.isBinaryProduct

@[simp]
theorem toFreydCat_toSymStrictEffectfulCat (C : CartGradedMonCat.{w, v, u} E) (a : E) :
    (C.toFreydCat a).toSymStrictEffectfulCat = C.toSymGradedMonCat.toSymStrictEffectfulCat a :=
  rfl

@[simp]
theorem toFreydCat_toPureCartStrictMonCat (C : CartGradedMonCat.{w, v, u} E) (a : E) :
    (C.toFreydCat a).toPureCartStrictMonCat = C.toZeroCartStrictMonCat := rfl

/-- In any cartesian `E`-graded monoidal category, the grade-`0` braiding automatically agrees
with the canonical cartesian swap `⟨π₂, π₁⟩`. -/
theorem braiding_eq_lift (C : CartGradedMonCat.{w, v, u} E) (X Y : C.Obj) :
    C.braiding X Y = C.toZeroCartStrictMonCat.lift (C.snd X Y) (C.fst X Y) :=
  (C.toFreydCat E.zero).braiding_eq_lift X Y

/-- Construct a `CartGradedMonCat E` directly from a `GradedMonCat E`, cartesian structure on
`C_0`, and the braiding-interchange law for the canonical product swap `⟨π₂, π₁⟩`
(`arxivmain.tex` L1330–1332). -/
@[expose]
def ofZeroCart (G : GradedMonCat.{w, v, u} E)
    (isTerminalUnit : let _ := G.fiberCat E.zero; Limits.IsTerminal G.tensorUnit)
    (fst : ∀ X Y : G.Obj, (G.fiberCat E.zero).Hom (G.tensorObj X Y) X)
    (snd : ∀ X Y : G.Obj, (G.fiberCat E.zero).Hom (G.tensorObj X Y) Y)
    (fst_def : ∀ X Y : G.Obj,
      let _ := G.fiberCat E.zero
      fst X Y = G.zeroStrictMonCat.tensorHom (𝟙 X) (isTerminalUnit.from Y) ≫
        eqToHom (G.tensor_unit X))
    (snd_def : ∀ X Y : G.Obj,
      let _ := G.fiberCat E.zero
      snd X Y = G.zeroStrictMonCat.tensorHom (isTerminalUnit.from X) (𝟙 Y) ≫
        eqToHom (G.unit_tensor Y))
    (isBinaryProduct : ∀ X Y : G.Obj,
      let _ := G.fiberCat E.zero; Limits.IsLimit (Limits.BinaryFan.mk (fst X Y) (snd X Y)))
    (braiding_interchange : ∀ {a b : E} (hab : E.Orth a b) {X Y X' Y' : G.Obj}
      (f : (G.fiberCat a).Hom X Y) (g : (G.fiberCat b).Hom X' Y'),
      let C0 : CartStrictMonCat.{v, u} :=
        ⟨G.zeroStrictMonCat, isTerminalUnit, fst, snd, fst_def, snd_def, isBinaryProduct⟩
      (G.fiberCat (E.add hab)).comp (G.tensorHom hab f g)
        (G.regrade (E.zero_extLE (E.add hab)) (C0.lift (snd Y Y') (fst Y Y'))) =
      (G.fiberCat (E.add hab)).comp
        (G.regrade (E.zero_extLE (E.add hab)) (C0.lift (snd X X') (fst X X')))
        (G.castGrade (E.add_comm_eq hab).symm (G.tensorHom (E.orth_comm hab) g f))) :
    CartGradedMonCat.{w, v, u} E :=
  let C0 : CartStrictMonCat.{v, u} :=
    ⟨G.zeroStrictMonCat, isTerminalUnit, fst, snd, fst_def, snd_def, isBinaryProduct⟩
  let S0 : SymStrictMonCat.{v, u} := C0.toSymStrictMonCat
  { toSymGradedMonCat :=
      { toGradedMonCat := G
        braiding := S0.braiding
        braiding_naturality := S0.braiding_naturality
        braiding_symm := S0.braiding_symm
        braiding_assoc := S0.braiding_assoc
        braiding_unit := S0.braiding_unit
        braiding_interchange := braiding_interchange }
    isTerminalUnit := isTerminalUnit
    fst := fst
    snd := snd
    fst_def := fst_def
    snd_def := snd_def
    isBinaryProduct := isBinaryProduct }

/-- Constant cartesian `E`-graded monoidal category induced by a cartesian strict monoidal
category `V`. -/
@[expose]
def ofCartStrictMonCat (E : PartialCommMonoid.{w}) (V : CartStrictMonCat.{v, u}) :
    CartGradedMonCat.{w, v, u} E where
  toSymGradedMonCat := SymGradedMonCat.ofSymStrictMonCat E V.toSymStrictMonCat
  isTerminalUnit := V.isTerminalUnit
  fst := V.fst
  snd := V.snd
  fst_def := fun X Y ↦ by
    have hc : ∀ {a a' : E} (ha : a = a') {A B : V.Obj} (u : V.str.Hom A B),
        (GradedMonCat.ofStrictMonCat E V.toStrictMonCat).castGrade ha u = u := by
      intro _ _ ha _ _ _; subst ha; rfl
    change V.fst X Y = V.str.comp
        ((GradedMonCat.ofStrictMonCat E V.toStrictMonCat).castGrade (E.add_zero_eq E.zero)
          (V.tensorHom (V.str.id X) (V.isTerminalUnit.from Y)))
        (@eqToHom V.Obj V.str.toCategoryStruct _ _ (V.tensor_unit X))
    rw [hc]
    exact V.fst_def X Y
  snd_def := fun X Y ↦ by
    have hc : ∀ {a a' : E} (ha : a = a') {A B : V.Obj} (u : V.str.Hom A B),
        (GradedMonCat.ofStrictMonCat E V.toStrictMonCat).castGrade ha u = u := by
      intro _ _ ha _ _ _; subst ha; rfl
    change V.snd X Y = V.str.comp
        ((GradedMonCat.ofStrictMonCat E V.toStrictMonCat).castGrade (E.add_zero_eq E.zero)
          (V.tensorHom (V.isTerminalUnit.from X) (V.str.id Y)))
        (@eqToHom V.Obj V.str.toCategoryStruct _ _ (V.unit_tensor Y))
    rw [hc]
    exact V.snd_def X Y
  isBinaryProduct := V.isBinaryProduct

@[simp]
theorem ofCartStrictMonCat_toSymGradedMonCat (E : PartialCommMonoid.{w})
    (V : CartStrictMonCat.{v, u}) :
    (ofCartStrictMonCat E V).toSymGradedMonCat =
      SymGradedMonCat.ofSymStrictMonCat E V.toSymStrictMonCat := rfl

end CartGradedMonCat

/-! ### Morphisms, fixed-base category `E-CartGradMon`, pullbacks, and `CartGradMonTop` -/

/-- A morphism of cartesian PCM-graded monoidal categories (`arxivmain.tex` L1341–1343): a
`GradedMonHom` whose grade-`0` component is cartesian strict monoidal (and therefore
automatically preserves the canonical product braiding). -/
abbrev CartGradedMonHom {E F : PartialCommMonoid.{w}}
    (C : CartGradedMonCat.{w, v, u} E) (D : CartGradedMonCat.{w, v, u} F) :=
  SymGradedMonHom C.toSymGradedMonCat D.toSymGradedMonCat

namespace CartGradedMonHom

variable {E F : PartialCommMonoid.{w}}
  {C : CartGradedMonCat.{w, v, u} E} {D : CartGradedMonCat.{w, v, u} F}

/-- Construct a `CartGradedMonHom` directly from a `GradedMonHom`, using automatic product
preservation to witness preservation of the grade-`0` braiding. -/
@[expose]
def ofGradedMonHom (M : GradedMonHom C.toGradedMonCat D.toGradedMonCat) :
    CartGradedMonHom C D where
  toGradedMonHom := M
  map_braiding X Y := by
    let M0 : StrictMonFunctor C.toZeroCartStrictMonCat.toStrictMonCat
        D.toZeroCartStrictMonCat.toStrictMonCat :=
      { toFunctor :=
          let _ := C.fiberCat E.zero
          let _ := D.fiberCat F.zero
          { obj := M.objMap
            map := fun f ↦ D.toGradedMonCat.castGrade M.gradeMap.map_zero (M.mapHom E.zero f)
            map_id := fun A ↦ by
              change D.toGradedMonCat.castGrade M.gradeMap.map_zero
                  (M.mapHom E.zero ((C.fiberCat E.zero).id A)) =
                (D.fiberCat F.zero).id (M.objMap A)
              rw [M.map_id E.zero A, GradedMonCat.castGrade_id]
            map_comp := fun f g ↦ by
              change D.toGradedMonCat.castGrade M.gradeMap.map_zero
                  (M.mapHom E.zero ((C.fiberCat E.zero).comp f g)) =
                (D.fiberCat F.zero).comp
                  (D.toGradedMonCat.castGrade M.gradeMap.map_zero (M.mapHom E.zero f))
                  (D.toGradedMonCat.castGrade M.gradeMap.map_zero (M.mapHom E.zero g))
              rw [M.map_comp E.zero f g, GradedMonCat.castGrade_comp] }
        map_tensorUnit := M.map_tensorUnit
        map_tensorObj := M.map_tensorObj
        map_tensorHom := fun f g ↦ by
          refine (D.toGradedMonCat.castGrade_heq M.gradeMap.map_zero _).trans ?_
          have hmt := M.map_tensorHom (E.orth_zero E.zero) f g
          refine (M.mapHom_heq (E.add_zero_eq E.zero).symm rfl rfl
            (C.toGradedMonCat.castGrade_heq (E.add_zero_eq E.zero)
              (C.tensorHom (E.orth_zero E.zero) f g))).trans ?_
          refine hmt.trans ?_
          refine (D.toGradedMonCat.tensorHom_heq M.gradeMap.map_zero M.gradeMap.map_zero rfl rfl
            rfl rfl (M.gradeMap.map_orth (E.orth_zero E.zero)) (F.orth_zero F.zero)
            (D.toGradedMonCat.castGrade_heq M.gradeMap.map_zero _).symm
            (D.toGradedMonCat.castGrade_heq M.gradeMap.map_zero _).symm).trans ?_
          exact (D.toGradedMonCat.castGrade_heq (F.add_zero_eq F.zero) _).symm }
    have hbr := CartStrictMonCat.map_lift_snd_fst M0 X Y
    have hL : M0.toFunctor.map (C.toZeroCartStrictMonCat.lift (C.snd X Y) (C.fst X Y)) =
        D.toGradedMonCat.castGrade M.gradeMap.map_zero (M.mapHom E.zero (C.braiding X Y)) :=
      congrArg M0.toFunctor.map (C.braiding_eq_lift X Y).symm
    have hR : D.toZeroCartStrictMonCat.lift
          (D.snd (M0.toFunctor.obj X) (M0.toFunctor.obj Y))
          (D.fst (M0.toFunctor.obj X) (M0.toFunctor.obj Y)) =
        D.braiding (M.objMap X) (M.objMap Y) :=
      (D.braiding_eq_lift (M.objMap X) (M.objMap Y)).symm
    exact (D.toGradedMonCat.castGrade_heq M.gradeMap.map_zero _).symm.trans
      ((heq_of_eq hL.symm).trans (hbr.trans (heq_of_eq hR)))

/-- A morphism of cartesian graded monoidal categories preserves binary product projections at
grade `0`. -/
theorem map_fst_snd (M : CartGradedMonHom C D) (X Y : C.Obj) :
    HEq (M.mapHom E.zero (C.fst X Y)) (D.fst (M.objMap X) (M.objMap Y)) ∧
      HEq (M.mapHom E.zero (C.snd X Y)) (D.snd (M.objMap X) (M.objMap Y)) := by
  let _ := C.toZeroCartStrictMonCat.toCartesianMonoidalCategory
  let _ := D.toZeroCartStrictMonCat.toCartesianMonoidalCategory
  let M0 : StrictMonFunctor C.toZeroCartStrictMonCat.toStrictMonCat
      D.toZeroCartStrictMonCat.toStrictMonCat :=
    { toFunctor :=
        let _ := C.fiberCat E.zero
        let _ := D.fiberCat F.zero
        { obj := M.objMap
          map := fun f ↦ D.toGradedMonCat.castGrade M.gradeMap.map_zero (M.mapHom E.zero f)
          map_id := fun A ↦ by
            change D.toGradedMonCat.castGrade M.gradeMap.map_zero
                (M.mapHom E.zero ((C.fiberCat E.zero).id A)) =
              (D.fiberCat F.zero).id (M.objMap A)
            rw [M.map_id E.zero A, GradedMonCat.castGrade_id]
          map_comp := fun f g ↦ by
            change D.toGradedMonCat.castGrade M.gradeMap.map_zero
                (M.mapHom E.zero ((C.fiberCat E.zero).comp f g)) =
              (D.fiberCat F.zero).comp
                (D.toGradedMonCat.castGrade M.gradeMap.map_zero (M.mapHom E.zero f))
                (D.toGradedMonCat.castGrade M.gradeMap.map_zero (M.mapHom E.zero g))
            rw [M.map_comp E.zero f g, GradedMonCat.castGrade_comp] }
      map_tensorUnit := M.map_tensorUnit
      map_tensorObj := M.map_tensorObj
      map_tensorHom := fun f g ↦ by
        refine (D.toGradedMonCat.castGrade_heq M.gradeMap.map_zero _).trans ?_
        have hmt := M.map_tensorHom (E.orth_zero E.zero) f g
        refine (M.mapHom_heq (E.add_zero_eq E.zero).symm rfl rfl
          (C.toGradedMonCat.castGrade_heq (E.add_zero_eq E.zero)
            (C.tensorHom (E.orth_zero E.zero) f g))).trans ?_
        refine hmt.trans ?_
        refine (D.toGradedMonCat.tensorHom_heq M.gradeMap.map_zero M.gradeMap.map_zero rfl rfl
          rfl rfl (M.gradeMap.map_orth (E.orth_zero E.zero)) (F.orth_zero F.zero)
          (D.toGradedMonCat.castGrade_heq M.gradeMap.map_zero _).symm
          (D.toGradedMonCat.castGrade_heq M.gradeMap.map_zero _).symm).trans ?_
        exact (D.toGradedMonCat.castGrade_heq (F.add_zero_eq F.zero) _).symm }
  let _ := M0.toFunctorMonoidal
  let _ := D.fiberCat F.zero
  have hfst : eqToHom (M.map_tensorObj X Y).symm ≫ M0.toFunctor.map (C.fst X Y) =
      D.fst (M.objMap X) (M.objMap Y) := Functor.Monoidal.μ_fst M0.toFunctor X Y
  have hsnd : eqToHom (M.map_tensorObj X Y).symm ≫ M0.toFunctor.map (C.snd X Y) =
      D.snd (M.objMap X) (M.objMap Y) := Functor.Monoidal.μ_snd M0.toFunctor X Y
  constructor
  · refine (D.toGradedMonCat.castGrade_heq M.gradeMap.map_zero _).symm.trans ?_
    exact heq_of_eqToHom_comp_eq (M.map_tensorObj X Y) rfl (by simpa using hfst)
  · refine (D.toGradedMonCat.castGrade_heq M.gradeMap.map_zero _).symm.trans ?_
    exact heq_of_eqToHom_comp_eq (M.map_tensorObj X Y) rfl (by simpa using hsnd)

end CartGradedMonHom

/-- Objects of the fixed-base category `E-CartGradMon` of cartesian `E`-graded monoidal
categories. -/
@[ext]
structure CartEGradMonCat (E : PartialCommMonoid.{w}) : Type (max w u v + 1) where
  /-- Underlying cartesian `E`-graded monoidal category. -/
  toCartGradedMonCat : CartGradedMonCat.{w, v, u} E

namespace CartEGradMonCat

/-- View a cartesian `E`-graded monoidal category as an object of `E-SymGradMon`. -/
@[expose]
def toSymEGradMonCat {E : PartialCommMonoid.{w}} (C : CartEGradMonCat.{w, v, u} E) :
    SymEGradMonCat.{w, v, u} E :=
  ⟨C.toCartGradedMonCat.toSymGradedMonCat⟩

@[simp]
theorem toSymEGradMonCat_toSymGradedMonCat {E : PartialCommMonoid.{w}}
    (C : CartEGradMonCat.{w, v, u} E) :
    C.toSymEGradMonCat.toSymGradedMonCat = C.toCartGradedMonCat.toSymGradedMonCat := rfl

end CartEGradMonCat

/-- Morphisms in `E-CartGradMon`: morphisms in `E-SymGradMon` between cartesian `E`-graded
monoidal categories (automatically preserving the grade-`0` cartesian structure). -/
abbrev CartEGradMonHom {E : PartialCommMonoid.{w}}
    (C D : CartEGradMonCat.{w, v, u} E) :=
  SymEGradMonHom C.toSymEGradMonCat D.toSymEGradMonCat

/-- Construct a `CartEGradMonHom` directly from a fixed-base `EGradMonHom`. -/
@[expose]
def CartEGradMonHom.ofEGradMonHom {E : PartialCommMonoid.{w}}
    {C D : CartEGradMonCat.{w, v, u} E}
    (M : EGradMonHom C.toSymEGradMonCat.toEGradMonCat D.toSymEGradMonCat.toEGradMonCat) :
    CartEGradMonHom C D where
  toEGradMonHom := M
  map_braiding X Y := (CartGradedMonHom.ofGradedMonHom M.toGradedMonHom).map_braiding X Y

/-- Category instance on `CartEGradMonCat E` (`E-CartGradMon`). -/
@[implicit_reducible]
instance instCategoryCartEGradMonCat (E : PartialCommMonoid.{w}) :
    Category.{max w u v} (CartEGradMonCat.{w, v, u} E) where
  Hom C D := CartEGradMonHom C D
  id C := SymEGradMonHom.id C.toSymEGradMonCat
  comp M N := SymEGradMonHom.comp M N
  id_comp _ := SymEGradMonHom.ext (EGradMonHom.ext (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl)
  comp_id _ := SymEGradMonHom.ext (EGradMonHom.ext (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl)
  assoc _ _ _ := SymEGradMonHom.ext (EGradMonHom.ext (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl)

@[simp]
theorem cartEGradMonHom_id_toEGradMonHom {E : PartialCommMonoid.{w}}
    (C : CartEGradMonCat.{w, v, u} E) :
    (𝟙 C : CartEGradMonHom C C).toEGradMonHom =
      EGradMonHom.id C.toSymEGradMonCat.toEGradMonCat := rfl

@[simp]
theorem cartEGradMonHom_comp_toEGradMonHom {E : PartialCommMonoid.{w}}
    {C D H : CartEGradMonCat.{w, v, u} E} (M : C ⟶ D) (N : D ⟶ H) :
    (M ≫ N).toEGradMonHom = EGradMonHom.comp M.toEGradMonHom N.toEGradMonHom := rfl

/-- Heterogeneous equality transport along object equalities in `CartEGradMonCat E`. -/
theorem cartEGradMonHom_eq_eqToHom_comp {E : PartialCommMonoid.{w}}
    {C' C D' D : CartEGradMonCat.{w, v, u} E} (hC : C' = C) (hD : D' = D)
    (M' : C' ⟶ D') (M : C ⟶ D)
    (hobj : ∀ (X' : C'.toCartGradedMonCat.Obj) (X : C.toCartGradedMonCat.Obj),
      HEq X' X → HEq (M'.objMap X') (M.objMap X))
    (hmap : ∀ (e : E) {X' Y' : C'.toCartGradedMonCat.Obj}
      {X Y : C.toCartGradedMonCat.Obj}
      (f' : C'.toCartGradedMonCat.Hom e X' Y') (f : C.toCartGradedMonCat.Hom e X Y),
      HEq X' X → HEq Y' Y → HEq f' f → HEq (M'.mapHom e f') (M.mapHom e f)) :
    M' = eqToHom hC ≫ M ≫ eqToHom hD.symm := by
  subst hC; subst hD
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact SymEGradMonHom.ext_fields (fun X ↦ eq_of_heq (hobj X X HEq.rfl))
    fun e {_ _} f ↦ hmap e f f HEq.rfl HEq.rfl HEq.rfl

private theorem castGrade_heq_eqToHom {E : PartialCommMonoid.{w}}
    {C : CartGradedMonCat.{w, v, u} E} {a b : E} (h : a = b) {X Y : C.Obj} (hXY : X = Y) :
    HEq (C.toGradedMonCat.castGrade h (@eqToHom _ (C.fiberCat a).toCategoryStruct X Y hXY))
      (@eqToHom _ (C.fiberCat b).toCategoryStruct X Y hXY) := by
  subst h; subst hXY; rfl

/-- Terminal unit witness for the pullback `φ^* C` of a cartesian graded monoidal category. -/
@[expose]
noncomputable def pullbackIsTerminalUnit {E F : PartialCommMonoid.{w}} (φ : PCMHom E F)
    (C : CartGradedMonCat.{w, v, u} F) :
    let _ := C.fiberCat (φ E.zero)
    Limits.IsTerminal C.tensorUnit :=
  let _ := C.fiberCat (φ E.zero)
  @Limits.IsTerminal.ofUniqueHom C.Obj (C.fiberCat (φ E.zero)) C.tensorUnit
    (fun X ↦ C.toGradedMonCat.castGrade φ.map_zero.symm
      (@Limits.IsTerminal.from C.Obj (C.fiberCat F.zero) C.tensorUnit C.isTerminalUnit X))
    (fun X f ↦ by
      have h : C.toGradedMonCat.castGrade φ.map_zero f =
          @Limits.IsTerminal.from C.Obj (C.fiberCat F.zero) C.tensorUnit C.isTerminalUnit X := by
        let _ := C.fiberCat F.zero
        exact C.isTerminalUnit.hom_ext
          (C.toGradedMonCat.castGrade φ.map_zero f) (C.isTerminalUnit.from X)
      refine eq_of_heq ?_
      exact (C.toGradedMonCat.castGrade_heq φ.map_zero f).symm.trans
        ((heq_of_eq h).trans (C.toGradedMonCat.castGrade_heq φ.map_zero.symm _).symm))

/-- Compatibility of `fst` with the terminal unit in the pullback `φ^* C`. -/
theorem pullback_fst_def {E F : PartialCommMonoid.{w}} (φ : PCMHom E F)
    (C : CartGradedMonCat.{w, v, u} F) (X Y : C.Obj) :
    let _ := C.fiberCat (φ E.zero)
    C.toGradedMonCat.castGrade φ.map_zero.symm (C.fst X Y) =
      (pullbackGradedMonCat φ C.toGradedMonCat).zeroStrictMonCat.tensorHom
          ((C.fiberCat (φ E.zero)).id X) ((pullbackIsTerminalUnit φ C).from Y) ≫
        eqToHom (C.tensor_unit X) := by
  let _ := C.fiberCat (φ E.zero)
  let G := pullbackGradedMonCat φ C.toGradedMonCat
  have hid : ∀ {a b : F} (h : a = b) (A : C.Obj),
      HEq ((C.fiberCat a).id A) ((C.fiberCat b).id A) := fun h _ ↦ by subst h; rfl
  let tY : C.Hom F.zero Y C.tensorUnit :=
    @Limits.IsTerminal.from C.Obj (C.fiberCat F.zero) C.tensorUnit C.isTerminalUnit Y
  have hfrom : (pullbackIsTerminalUnit φ C).from Y =
      C.toGradedMonCat.castGrade φ.map_zero.symm tY := rfl
  have htensor :
      G.zeroStrictMonCat.tensorHom ((C.fiberCat (φ E.zero)).id X)
          ((pullbackIsTerminalUnit φ C).from Y) =
        C.toGradedMonCat.castGrade φ.map_zero.symm
          (C.toGradedMonCat.zeroStrictMonCat.tensorHom ((C.fiberCat F.zero).id X) tY) := by
    rw [hfrom]
    refine eq_of_heq ?_
    change HEq (G.castGrade (E.add_zero_eq E.zero)
        (C.toGradedMonCat.castGrade (φ.map_add (E.orth_zero E.zero)).symm
          (C.tensorHom (φ.map_orth (E.orth_zero E.zero))
            ((C.fiberCat (φ E.zero)).id X)
            (C.toGradedMonCat.castGrade φ.map_zero.symm tY)))) _
    refine (G.castGrade_heq (E.add_zero_eq E.zero) _).trans ?_
    refine (C.toGradedMonCat.castGrade_heq (φ.map_add (E.orth_zero E.zero)).symm _).trans ?_
    refine (C.toGradedMonCat.tensorHom_heq φ.map_zero φ.map_zero rfl rfl rfl rfl
      (φ.map_orth (E.orth_zero E.zero)) (F.orth_zero F.zero)
      (hid φ.map_zero X) (C.toGradedMonCat.castGrade_heq φ.map_zero.symm tY)).trans ?_
    refine (C.toGradedMonCat.castGrade_heq (F.add_zero_eq F.zero) _).symm.trans ?_
    exact (C.toGradedMonCat.castGrade_heq φ.map_zero.symm _).symm
  have heq0 : @eqToHom C.Obj (C.fiberCat (φ E.zero)).toCategoryStruct _ _ (C.tensor_unit X) =
      C.toGradedMonCat.castGrade φ.map_zero.symm
        (@eqToHom C.Obj (C.fiberCat F.zero).toCategoryStruct _ _ (C.tensor_unit X)) :=
    eq_of_heq (castGrade_heq_eqToHom φ.map_zero.symm (C.tensor_unit X)).symm
  have hcomp : (C.fiberCat (φ E.zero)).comp
        (C.toGradedMonCat.castGrade φ.map_zero.symm
          (C.toGradedMonCat.zeroStrictMonCat.tensorHom ((C.fiberCat F.zero).id X) tY))
        (C.toGradedMonCat.castGrade φ.map_zero.symm
          (@eqToHom C.Obj (C.fiberCat F.zero).toCategoryStruct _ _ (C.tensor_unit X))) =
      C.toGradedMonCat.castGrade φ.map_zero.symm
        ((C.fiberCat F.zero).comp
          (C.toGradedMonCat.zeroStrictMonCat.tensorHom ((C.fiberCat F.zero).id X) tY)
          (@eqToHom C.Obj (C.fiberCat F.zero).toCategoryStruct _ _ (C.tensor_unit X))) :=
    (GradedMonCat.castGrade_comp C.toGradedMonCat φ.map_zero.symm _ _).symm
  have horig : C.toGradedMonCat.castGrade φ.map_zero.symm (C.fst X Y) =
      C.toGradedMonCat.castGrade φ.map_zero.symm
        ((C.fiberCat F.zero).comp
          (C.toGradedMonCat.zeroStrictMonCat.tensorHom ((C.fiberCat F.zero).id X) tY)
          (@eqToHom C.Obj (C.fiberCat F.zero).toCategoryStruct _ _ (C.tensor_unit X))) :=
    congrArg (C.toGradedMonCat.castGrade φ.map_zero.symm) (C.fst_def X Y)
  refine horig.trans (hcomp.symm.trans ?_)
  change (C.fiberCat (φ E.zero)).comp
      (C.toGradedMonCat.castGrade φ.map_zero.symm
        (C.toGradedMonCat.zeroStrictMonCat.tensorHom ((C.fiberCat F.zero).id X) tY))
      (C.toGradedMonCat.castGrade φ.map_zero.symm
        (@eqToHom C.Obj (C.fiberCat F.zero).toCategoryStruct _ _ (C.tensor_unit X))) =
    (C.fiberCat (φ E.zero)).comp
      (G.zeroStrictMonCat.tensorHom ((C.fiberCat (φ E.zero)).id X)
        ((pullbackIsTerminalUnit φ C).from Y))
      (@eqToHom C.Obj (C.fiberCat (φ E.zero)).toCategoryStruct _ _ (C.tensor_unit X))
  exact congrArg₂ (C.fiberCat (φ E.zero)).comp htensor.symm heq0.symm

/-- Compatibility of `snd` with the terminal unit in the pullback `φ^* C`. -/
theorem pullback_snd_def {E F : PartialCommMonoid.{w}} (φ : PCMHom E F)
    (C : CartGradedMonCat.{w, v, u} F) (X Y : C.Obj) :
    let _ := C.fiberCat (φ E.zero)
    C.toGradedMonCat.castGrade φ.map_zero.symm (C.snd X Y) =
      (pullbackGradedMonCat φ C.toGradedMonCat).zeroStrictMonCat.tensorHom
          ((pullbackIsTerminalUnit φ C).from X) ((C.fiberCat (φ E.zero)).id Y) ≫
        eqToHom (C.unit_tensor Y) := by
  let _ := C.fiberCat (φ E.zero)
  let G := pullbackGradedMonCat φ C.toGradedMonCat
  have hid : ∀ {a b : F} (h : a = b) (A : C.Obj),
      HEq ((C.fiberCat a).id A) ((C.fiberCat b).id A) := fun h _ ↦ by subst h; rfl
  let tX : C.Hom F.zero X C.tensorUnit :=
    @Limits.IsTerminal.from C.Obj (C.fiberCat F.zero) C.tensorUnit C.isTerminalUnit X
  have hfrom : (pullbackIsTerminalUnit φ C).from X =
      C.toGradedMonCat.castGrade φ.map_zero.symm tX := rfl
  have htensor :
      G.zeroStrictMonCat.tensorHom
          ((pullbackIsTerminalUnit φ C).from X) ((C.fiberCat (φ E.zero)).id Y) =
        C.toGradedMonCat.castGrade φ.map_zero.symm
          (C.toGradedMonCat.zeroStrictMonCat.tensorHom tX ((C.fiberCat F.zero).id Y)) := by
    rw [hfrom]
    refine eq_of_heq ?_
    change HEq (G.castGrade (E.add_zero_eq E.zero)
        (C.toGradedMonCat.castGrade (φ.map_add (E.orth_zero E.zero)).symm
          (C.tensorHom (φ.map_orth (E.orth_zero E.zero))
            (C.toGradedMonCat.castGrade φ.map_zero.symm tX)
            ((C.fiberCat (φ E.zero)).id Y)))) _
    refine (G.castGrade_heq (E.add_zero_eq E.zero) _).trans ?_
    refine (C.toGradedMonCat.castGrade_heq (φ.map_add (E.orth_zero E.zero)).symm _).trans ?_
    refine (C.toGradedMonCat.tensorHom_heq φ.map_zero φ.map_zero rfl rfl rfl rfl
      (φ.map_orth (E.orth_zero E.zero)) (F.orth_zero F.zero)
      (C.toGradedMonCat.castGrade_heq φ.map_zero.symm tX) (hid φ.map_zero Y)).trans ?_
    refine (C.toGradedMonCat.castGrade_heq (F.add_zero_eq F.zero) _).symm.trans ?_
    exact (C.toGradedMonCat.castGrade_heq φ.map_zero.symm _).symm
  have heq0 : @eqToHom C.Obj (C.fiberCat (φ E.zero)).toCategoryStruct _ _ (C.unit_tensor Y) =
      C.toGradedMonCat.castGrade φ.map_zero.symm
        (@eqToHom C.Obj (C.fiberCat F.zero).toCategoryStruct _ _ (C.unit_tensor Y)) :=
    eq_of_heq (castGrade_heq_eqToHom φ.map_zero.symm (C.unit_tensor Y)).symm
  have hcomp : (C.fiberCat (φ E.zero)).comp
        (C.toGradedMonCat.castGrade φ.map_zero.symm
          (C.toGradedMonCat.zeroStrictMonCat.tensorHom tX ((C.fiberCat F.zero).id Y)))
        (C.toGradedMonCat.castGrade φ.map_zero.symm
          (@eqToHom C.Obj (C.fiberCat F.zero).toCategoryStruct _ _ (C.unit_tensor Y))) =
      C.toGradedMonCat.castGrade φ.map_zero.symm
        ((C.fiberCat F.zero).comp
          (C.toGradedMonCat.zeroStrictMonCat.tensorHom tX ((C.fiberCat F.zero).id Y))
          (@eqToHom C.Obj (C.fiberCat F.zero).toCategoryStruct _ _ (C.unit_tensor Y))) :=
    (GradedMonCat.castGrade_comp C.toGradedMonCat φ.map_zero.symm _ _).symm
  have horig : C.toGradedMonCat.castGrade φ.map_zero.symm (C.snd X Y) =
      C.toGradedMonCat.castGrade φ.map_zero.symm
        ((C.fiberCat F.zero).comp
          (C.toGradedMonCat.zeroStrictMonCat.tensorHom tX ((C.fiberCat F.zero).id Y))
          (@eqToHom C.Obj (C.fiberCat F.zero).toCategoryStruct _ _ (C.unit_tensor Y))) :=
    congrArg (C.toGradedMonCat.castGrade φ.map_zero.symm) (C.snd_def X Y)
  refine horig.trans (hcomp.symm.trans ?_)
  change (C.fiberCat (φ E.zero)).comp
      (C.toGradedMonCat.castGrade φ.map_zero.symm
        (C.toGradedMonCat.zeroStrictMonCat.tensorHom tX ((C.fiberCat F.zero).id Y)))
      (C.toGradedMonCat.castGrade φ.map_zero.symm
        (@eqToHom C.Obj (C.fiberCat F.zero).toCategoryStruct _ _ (C.unit_tensor Y))) =
    (C.fiberCat (φ E.zero)).comp
      (G.zeroStrictMonCat.tensorHom
        ((pullbackIsTerminalUnit φ C).from X) ((C.fiberCat (φ E.zero)).id Y))
      (@eqToHom C.Obj (C.fiberCat (φ E.zero)).toCategoryStruct _ _ (C.unit_tensor Y))
  exact congrArg₂ (C.fiberCat (φ E.zero)).comp htensor.symm heq0.symm

/-- Binary product limit witness for the pullback `φ^* C` of a cartesian graded monoidal
category. -/
@[expose]
noncomputable def pullbackIsBinaryProduct {E F : PartialCommMonoid.{w}} (φ : PCMHom E F)
    (C : CartGradedMonCat.{w, v, u} F) (X Y : C.Obj) :
    let _ := C.fiberCat (φ E.zero)
    Limits.IsLimit (Limits.BinaryFan.mk
      (C.toGradedMonCat.castGrade φ.map_zero.symm (C.fst X Y))
      (C.toGradedMonCat.castGrade φ.map_zero.symm (C.snd X Y))) :=
  let _ := C.fiberCat (φ E.zero)
  @Limits.BinaryFan.IsLimit.mk C.Obj (C.fiberCat (φ E.zero)) X Y
    (Limits.BinaryFan.mk (C.toGradedMonCat.castGrade φ.map_zero.symm (C.fst X Y))
      (C.toGradedMonCat.castGrade φ.map_zero.symm (C.snd X Y)))
    (fun {T} l r ↦ C.toGradedMonCat.castGrade φ.map_zero.symm
      (C.toZeroCartStrictMonCat.lift (C.toGradedMonCat.castGrade φ.map_zero l)
        (C.toGradedMonCat.castGrade φ.map_zero r)))
    (fun {T} l r ↦ by
      have hfac : (C.fiberCat F.zero).comp
            (C.toZeroCartStrictMonCat.lift (C.toGradedMonCat.castGrade φ.map_zero l)
              (C.toGradedMonCat.castGrade φ.map_zero r))
            (C.fst X Y) =
          C.toGradedMonCat.castGrade φ.map_zero l :=
        C.toZeroCartStrictMonCat.lift_fst
          (C.toGradedMonCat.castGrade φ.map_zero l) (C.toGradedMonCat.castGrade φ.map_zero r)
      change (C.fiberCat (φ E.zero)).comp
          (C.toGradedMonCat.castGrade φ.map_zero.symm
            (C.toZeroCartStrictMonCat.lift (C.toGradedMonCat.castGrade φ.map_zero l)
              (C.toGradedMonCat.castGrade φ.map_zero r)))
          (C.toGradedMonCat.castGrade φ.map_zero.symm (C.fst X Y)) = l
      refine (GradedMonCat.castGrade_comp C.toGradedMonCat φ.map_zero.symm _ _).symm.trans ?_
      exact (congrArg (C.toGradedMonCat.castGrade φ.map_zero.symm) hfac).trans
        (by rw [GradedMonCat.castGrade_castGrade, GradedMonCat.castGrade_rfl]))
    (fun {T} l r ↦ by
      have hfac : (C.fiberCat F.zero).comp
            (C.toZeroCartStrictMonCat.lift (C.toGradedMonCat.castGrade φ.map_zero l)
              (C.toGradedMonCat.castGrade φ.map_zero r))
            (C.snd X Y) =
          C.toGradedMonCat.castGrade φ.map_zero r :=
        C.toZeroCartStrictMonCat.lift_snd
          (C.toGradedMonCat.castGrade φ.map_zero l) (C.toGradedMonCat.castGrade φ.map_zero r)
      change (C.fiberCat (φ E.zero)).comp
          (C.toGradedMonCat.castGrade φ.map_zero.symm
            (C.toZeroCartStrictMonCat.lift (C.toGradedMonCat.castGrade φ.map_zero l)
              (C.toGradedMonCat.castGrade φ.map_zero r)))
          (C.toGradedMonCat.castGrade φ.map_zero.symm (C.snd X Y)) = r
      refine (GradedMonCat.castGrade_comp C.toGradedMonCat φ.map_zero.symm _ _).symm.trans ?_
      exact (congrArg (C.toGradedMonCat.castGrade φ.map_zero.symm) hfac).trans
        (by rw [GradedMonCat.castGrade_castGrade, GradedMonCat.castGrade_rfl]))
    (fun {T} l r m hm1 hm2 ↦ by
      have hm1'' : (C.fiberCat (φ E.zero)).comp m
          (C.toGradedMonCat.castGrade φ.map_zero.symm (C.fst X Y)) = l := hm1
      have hm2'' : (C.fiberCat (φ E.zero)).comp m
          (C.toGradedMonCat.castGrade φ.map_zero.symm (C.snd X Y)) = r := hm2
      have hm1' : (C.fiberCat F.zero).comp (C.toGradedMonCat.castGrade φ.map_zero m)
          (C.fst X Y) = C.toGradedMonCat.castGrade φ.map_zero l := by
        have hc := congrArg (C.toGradedMonCat.castGrade φ.map_zero) hm1''
        rw [GradedMonCat.castGrade_comp, GradedMonCat.castGrade_castGrade,
          GradedMonCat.castGrade_rfl] at hc
        exact hc
      have hm2' : (C.fiberCat F.zero).comp (C.toGradedMonCat.castGrade φ.map_zero m)
          (C.snd X Y) = C.toGradedMonCat.castGrade φ.map_zero r := by
        have hc := congrArg (C.toGradedMonCat.castGrade φ.map_zero) hm2''
        rw [GradedMonCat.castGrade_comp, GradedMonCat.castGrade_castGrade,
          GradedMonCat.castGrade_rfl] at hc
        exact hc
      have huniq : C.toGradedMonCat.castGrade φ.map_zero m =
          C.toZeroCartStrictMonCat.lift (C.toGradedMonCat.castGrade φ.map_zero l)
            (C.toGradedMonCat.castGrade φ.map_zero r) :=
        C.toZeroCartStrictMonCat.hom_ext
          (hm1'.trans (C.toZeroCartStrictMonCat.lift_fst _ _).symm)
          (hm2'.trans (C.toZeroCartStrictMonCat.lift_snd _ _).symm)
      have hu := congrArg (C.toGradedMonCat.castGrade φ.map_zero.symm) huniq
      rw [GradedMonCat.castGrade_castGrade, GradedMonCat.castGrade_rfl] at hu
      exact hu)

/-- Pullback `φ^* C` of a cartesian `F`-graded monoidal category `C` along a PCM homomorphism
`φ : E → F`. -/
@[expose]
noncomputable def pullbackCartGradedMonCat {E F : PartialCommMonoid.{w}} (φ : PCMHom E F)
    (C : CartGradedMonCat.{w, v, u} F) : CartGradedMonCat.{w, v, u} E where
  toSymGradedMonCat := pullbackSymGradedMonCat φ C.toSymGradedMonCat
  isTerminalUnit := pullbackIsTerminalUnit φ C
  fst X Y := C.toGradedMonCat.castGrade φ.map_zero.symm (C.fst X Y)
  snd X Y := C.toGradedMonCat.castGrade φ.map_zero.symm (C.snd X Y)
  fst_def X Y := pullback_fst_def φ C X Y
  snd_def X Y := pullback_snd_def φ C X Y
  isBinaryProduct X Y := pullbackIsBinaryProduct φ C X Y

@[simp]
theorem pullbackCartGradedMonCat_toSymGradedMonCat {E F : PartialCommMonoid.{w}} (φ : PCMHom E F)
    (C : CartGradedMonCat.{w, v, u} F) :
    (pullbackCartGradedMonCat φ C).toSymGradedMonCat =
      pullbackSymGradedMonCat φ C.toSymGradedMonCat := rfl

/-- Change-of-base functor `φ^* : F-CartGradMon ⥤ E-CartGradMon` along `φ : E → F`. -/
@[expose]
noncomputable def pullbackCartEGradMonFunctor {E F : PartialCommMonoid.{w}} (φ : PCMHom E F) :
    CartEGradMonCat.{w, v, u} F ⥤ CartEGradMonCat.{w, v, u} E where
  obj C := ⟨pullbackCartGradedMonCat φ C.toCartGradedMonCat⟩
  map {_ _} P := (pullbackSymEGradMonFunctor φ).map P
  map_id _ := SymEGradMonHom.ext ((pullbackEGradMonFunctor φ).map_id _)
  map_comp _ _ := SymEGradMonHom.ext ((pullbackEGradMonFunctor φ).map_comp _ _)

/-- Objects of `CartGradMonTop`: cartesian PCM-graded monoidal categories whose base PCM carries
a top grade. -/
@[ext]
structure CartGradMonTop : Type (max w u v + 1) where
  /-- Grading partial commutative monoid `E`. -/
  base : PartialCommMonoid.{w}
  /-- Chosen top grade on `base`. -/
  topGrade : HasTopGrade.{w} base
  /-- Underlying cartesian `base`-graded monoidal category. -/
  fiber : CartGradedMonCat.{w, v, u} base

namespace CartGradMonTop

/-- Forget cartesian structure to obtain an object of `SymGradMonTop`. -/
@[expose]
def toSymGradMonTop (X : CartGradMonTop.{w, v, u}) : SymGradMonTop.{w, v, u} :=
  ⟨X.base, X.topGrade, X.fiber.toSymGradedMonCat⟩

@[simp]
theorem toSymGradMonTop_base (X : CartGradMonTop.{w, v, u}) : X.toSymGradMonTop.base = X.base := rfl

@[simp]
theorem toSymGradMonTop_topGrade (X : CartGradMonTop.{w, v, u}) :
    X.toSymGradMonTop.topGrade = X.topGrade := rfl

@[simp]
theorem toSymGradMonTop_fiber (X : CartGradMonTop.{w, v, u}) :
    X.toSymGradMonTop.fiber = X.fiber.toSymGradedMonCat := rfl

end CartGradMonTop

/-- Morphisms in `CartGradMonTop`: top-grade-preserving morphisms whose grade-`0` functor is
cartesian strict monoidal (equivalently `SymGradMonTopHom`). -/
abbrev CartGradMonTopHom (X Y : CartGradMonTop.{w, v, u}) :=
  SymGradMonTopHom X.toSymGradMonTop Y.toSymGradMonTop

/-- Construct a `CartGradMonTopHom` directly from a `GradMonTopHom`. -/
@[expose]
def CartGradMonTopHom.ofGradMonTopHom {X Y : CartGradMonTop.{w, v, u}}
    (M : GradMonTopHom X.toSymGradMonTop.toGradMonTop Y.toSymGradMonTop.toGradMonTop) :
    CartGradMonTopHom X Y where
  toGradMonTopHom := M
  map_braiding A B := (CartGradedMonHom.ofGradedMonHom M.toGradedMonHom).map_braiding A B

/-- Category instance on `CartGradMonTop`. -/
@[implicit_reducible]
instance instCategoryCartGradMonTop : Category.{max w u v} CartGradMonTop.{w, v, u} where
  Hom X Y := CartGradMonTopHom X Y
  id X := SymGradMonTopHom.id X.toSymGradMonTop
  comp M N := SymGradMonTopHom.comp M N
  id_comp _ := SymGradMonTopHom.ext (GradMonTopHom.ext (GradedMonHom.ext (fun _ ↦ rfl)
    (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl))
  comp_id _ := SymGradMonTopHom.ext (GradMonTopHom.ext (GradedMonHom.ext (fun _ ↦ rfl)
    (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl))
  assoc _ _ _ := SymGradMonTopHom.ext (GradMonTopHom.ext (GradedMonHom.ext (fun _ ↦ rfl)
    (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl))

@[simp]
theorem cartGradMonTopHom_id_toGradMonTopHom (X : CartGradMonTop.{w, v, u}) :
    (𝟙 X : CartGradMonTopHom X X).toGradMonTopHom =
      GradMonTopHom.id X.toSymGradMonTop.toGradMonTop := rfl

@[simp]
theorem cartGradMonTopHom_comp_toGradMonTopHom {X Y Z : CartGradMonTop.{w, v, u}}
    (M : X ⟶ Y) (N : Y ⟶ Z) :
    (M ≫ N).toGradMonTopHom = GradMonTopHom.comp M.toGradMonTopHom N.toGradMonTopHom := rfl

/-! ### Isomorphism `2-CartGradMon ≅ Freyd` (Section 4.1) -/

/-- Functor `2-CartGradMon ⥤ Freyd` sending a cartesian `2`-graded monoidal category `C` to
the Freyd category `(C_0, C_1, (-)_0^1)`. -/
@[expose]
noncomputable def cartTwoGradMonToFreyd.{w', v', u'} :
    CartEGradMonCat.{w', v', u'} pcmTwo.{w'} ⥤ FreydCat.{v', u'} where
  obj C := C.toCartGradedMonCat.toFreydCat pcmTwoOne.{w'}
  map {_ _} M := symTwoGradMonToSymEff.{w', v', u'}.map M
  map_id C := symTwoGradMonToSymEff.map_id C.toSymEGradMonCat
  map_comp M N := symTwoGradMonToSymEff.map_comp M N

@[simp]
theorem cartTwoGradMonToFreyd_obj (C : CartEGradMonCat.{w, v, u} pcmTwo.{w}) :
    cartTwoGradMonToFreyd.{w, v, u}.obj C = C.toCartGradedMonCat.toFreydCat pcmTwoOne.{w} := rfl

@[simp]
theorem cartTwoGradMonToFreyd_map {C D : CartEGradMonCat.{w, v, u} pcmTwo.{w}} (M : C ⟶ D) :
    cartTwoGradMonToFreyd.{w, v, u}.map M = symTwoGradMonToSymEff.{w, v, u}.map M := rfl

/-- Underlying cartesian `pcmTwo`-graded monoidal category constructed from a Freyd category
`(V, C, J)`. -/
@[expose]
noncomputable def freydToCartTwoGradedMonCat.{w', v', u'} (F : FreydCat.{v', u'}) :
    CartGradedMonCat.{w', v', u'} pcmTwo.{w'} where
  toSymGradedMonCat := symEffToSymTwoGradedMonCat.{w', v', u'} F.toSymStrictEffectfulCat
  isTerminalUnit := F.isTerminalUnit
  fst := F.fst
  snd := F.snd
  fst_def X Y := by
    let _ := F.pureStr
    let G := effToTwoGradedMonCat.{w', v', u'} F.toStrictEffectfulCat
    have hcast :
        G.castGrade (pcmTwo.add_zero_eq pcmTwo.zero)
          (F.pureTensorHom (F.pureStr.id X) (F.isTerminalUnit.from Y)) =
        F.pureTensorHom (F.pureStr.id X) (F.isTerminalUnit.from Y) :=
      eq_of_heq (G.castGrade_heq (pcmTwo.add_zero_eq pcmTwo.zero) _)
    change F.fst X Y = F.pureStr.comp
        (G.castGrade (pcmTwo.add_zero_eq pcmTwo.zero)
          (F.pureTensorHom (F.pureStr.id X) (F.isTerminalUnit.from Y)))
        (@eqToHom F.Obj F.pureStr.toCategoryStruct _ _ (F.tensor_unit X))
    rw [hcast]
    exact F.fst_def X Y
  snd_def X Y := by
    let _ := F.pureStr
    let G := effToTwoGradedMonCat.{w', v', u'} F.toStrictEffectfulCat
    have hcast :
        G.castGrade (pcmTwo.add_zero_eq pcmTwo.zero)
          (F.pureTensorHom (F.isTerminalUnit.from X) (F.pureStr.id Y)) =
        F.pureTensorHom (F.isTerminalUnit.from X) (F.pureStr.id Y) :=
      eq_of_heq (G.castGrade_heq (pcmTwo.add_zero_eq pcmTwo.zero) _)
    change F.snd X Y = F.pureStr.comp
        (G.castGrade (pcmTwo.add_zero_eq pcmTwo.zero)
          (F.pureTensorHom (F.isTerminalUnit.from X) (F.pureStr.id Y)))
        (@eqToHom F.Obj F.pureStr.toCategoryStruct _ _ (F.unit_tensor Y))
    rw [hcast]
    exact F.snd_def X Y
  isBinaryProduct := F.isBinaryProduct

@[simp]
theorem freydToCartTwoGradedMonCat_toSymGradedMonCat (F : FreydCat.{v, u}) :
    (freydToCartTwoGradedMonCat.{w, v, u} F).toSymGradedMonCat =
      symEffToSymTwoGradedMonCat.{w, v, u} F.toSymStrictEffectfulCat := rfl

/-- Inverse functor `Freyd ⥤ 2-CartGradMon` constructing a cartesian `pcmTwo`-graded monoidal
category from a Freyd category. -/
@[expose]
noncomputable def freydToCartTwoGradMon.{w', v', u'} :
    FreydCat.{v', u'} ⥤ CartEGradMonCat.{w', v', u'} pcmTwo.{w'} where
  obj F := ⟨freydToCartTwoGradedMonCat.{w', v', u'} F⟩
  map {_ _} M := symEffToSymTwoGradMon.{w', v', u'}.map M
  map_id _ := SymEGradMonHom.ext (effToTwoGradMon.map_id _)
  map_comp _ _ := SymEGradMonHom.ext (effToTwoGradMon.map_comp _ _)

@[simp]
theorem freydToCartTwoGradMon_obj_toSymEGradMonCat (F : FreydCat.{v, u}) :
    (freydToCartTwoGradMon.{w, v, u}.obj F).toSymEGradMonCat =
      symEffToSymTwoGradMon.{w, v, u}.obj F.toSymStrictEffectfulCat := rfl

@[simp]
theorem freydToCartTwoGradMon_map {F F' : FreydCat.{v, u}} (M : F ⟶ F') :
    freydToCartTwoGradMon.{w, v, u}.map M = symEffToSymTwoGradMon.{w, v, u}.map M := rfl

/-- Left roundtrip object identity for `2-CartGradMon ≅ Freyd`. -/
theorem cartTwoGradMon_left_inv (C : CartEGradMonCat.{w, v, u} pcmTwo.{w}) :
    freydToCartTwoGradMon.{w, v, u}.obj (cartTwoGradMonToFreyd.{w, v, u}.obj C) = C := by
  apply CartEGradMonCat.ext
  exact CartGradedMonCat.ext_of_heq
    (congrArg SymEGradMonCat.toSymGradedMonCat (symTwoGradMon_left_inv C.toSymEGradMonCat))
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl

/-- Right roundtrip object identity for `2-CartGradMon ≅ Freyd`. -/
theorem cartTwoGradMon_right_inv (F : FreydCat.{v, u}) :
    cartTwoGradMonToFreyd.{w, v, u}.obj (freydToCartTwoGradMon.{w, v, u}.obj F) = F :=
  FreydCat.ext_of_heq (symTwoGradMon_right_inv.{w, v, u} F.toSymStrictEffectfulCat)
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl

/-- Left roundtrip morphism identity for `2-CartGradMon ≅ Freyd`. -/
theorem cartTwoGradMon_map_comp_eq {C D : CartEGradMonCat.{w, v, u} pcmTwo.{w}} (M : C ⟶ D) :
    (cartTwoGradMonToFreyd.{w, v, u} ⋙ freydToCartTwoGradMon.{w, v, u}).map M =
      eqToHom (cartTwoGradMon_left_inv C) ≫ M ≫ eqToHom (cartTwoGradMon_left_inv D).symm :=
  cartEGradMonHom_eq_eqToHom_comp (cartTwoGradMon_left_inv C) (cartTwoGradMon_left_inv D) _ M
    (fun _ _ hX ↦ by cases eq_of_heq hX; rfl)
    fun e {_ _ _ _} _ _ hX hY hf ↦ by
      rcases e with ⟨_ | _⟩ <;>
        (cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl)

/-- Right roundtrip morphism identity for `2-CartGradMon ≅ Freyd`. -/
theorem cartTwoGradMon_right_map_comp_eq {F F' : FreydCat.{v, u}} (M : F ⟶ F') :
    (freydToCartTwoGradMon.{w, v, u} ⋙ cartTwoGradMonToFreyd.{w, v, u}).map M =
      eqToHom (cartTwoGradMon_right_inv.{w, v, u} F) ≫ M ≫
        eqToHom (cartTwoGradMon_right_inv.{w, v, u} F').symm := by
  have heq : ∀ {P Q : FreydCat.{v, u}} (hP : P = F) (hQ : Q = F') (G : P ⟶ Q),
      (∀ (X' : P.Obj) (X : F.Obj), HEq X' X → HEq (G.objMap X') (M.objMap X)) →
      (∀ {X' Y' : P.Obj} {X Y : F.Obj} (f' : P.pureStr.Hom X' Y') (f : F.pureStr.Hom X Y),
        HEq X' X → HEq Y' Y → HEq f' f → HEq (G.pureMap f') (M.pureMap f)) →
      (∀ {X' Y' : P.Obj} {X Y : F.Obj} (f' : P.effStr.Hom X' Y') (f : F.effStr.Hom X Y),
        HEq X' X → HEq Y' Y → HEq f' f → HEq (G.effMap f') (M.effMap f)) →
      G = eqToHom hP ≫ M ≫ eqToHom hQ.symm := by
    intro P Q hP hQ G ho hp he
    subst hP; subst hQ; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply SymStrictEffectfulFunctor.ext
    exact StrictEffectfulFunctor.ext (fun X ↦ eq_of_heq (ho X X HEq.rfl))
      (fun {_ _} f ↦ hp f f HEq.rfl HEq.rfl HEq.rfl)
      fun {_ _} f ↦ he f f HEq.rfl HEq.rfl HEq.rfl
  exact heq (cartTwoGradMon_right_inv.{w, v, u} F) (cartTwoGradMon_right_inv.{w, v, u} F') _
    (fun _ _ hX ↦ by cases eq_of_heq hX; rfl)
    (fun _ _ hX hY hf ↦ by cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl)
    (fun _ _ hX hY hf ↦ by cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl)

private theorem cartTwoGradMon_functor_unitIso_comp
    (C : CartEGradMonCat.{w, v, u} pcmTwo.{w}) :
    cartTwoGradMonToFreyd.{w, v, u}.map (eqToHom (cartTwoGradMon_left_inv C).symm) ≫
        eqToHom (cartTwoGradMon_right_inv.{w, v, u} (cartTwoGradMonToFreyd.{w, v, u}.obj C)) =
      𝟙 (cartTwoGradMonToFreyd.{w, v, u}.obj C) := by
  have h1o : ∀ {P Q : CartEGradMonCat.{w, v, u} pcmTwo.{w}} (h : P = Q)
      (X : P.toCartGradedMonCat.Obj), HEq ((eqToHom h : P ⟶ Q).objMap X) X := by
    intro P Q h _; subst h; rfl
  have h2o : ∀ {P Q : FreydCat.{v, u}} (h : P = Q) (X : P.Obj),
      HEq ((eqToHom h : P ⟶ Q).objMap X) X := by
    intro P Q h _; subst h; rfl
  have h1p : ∀ {P Q : CartEGradMonCat.{w, v, u} pcmTwo.{w}} (h : P = Q)
      {A B : P.toCartGradedMonCat.Obj} (u : P.toCartGradedMonCat.Hom pcmTwoZero A B),
      HEq ((eqToHom h : P ⟶ Q).mapHom pcmTwoZero u) u := by
    intro P Q h _ _ _; subst h; rfl
  have h2p : ∀ {P Q : FreydCat.{v, u}} (h : P = Q) {A B : P.Obj} (u : P.pureStr.Hom A B),
      HEq ((eqToHom h : P ⟶ Q).pureMap u) u := by
    intro P Q h _ _ _; subst h; rfl
  have h1e : ∀ {P Q : CartEGradMonCat.{w, v, u} pcmTwo.{w}} (h : P = Q)
      {A B : P.toCartGradedMonCat.Obj} (u : P.toCartGradedMonCat.Hom pcmTwoOne A B),
      HEq ((eqToHom h : P ⟶ Q).mapHom pcmTwoOne u) u := by
    intro P Q h _ _ _; subst h; rfl
  have h2e : ∀ {P Q : FreydCat.{v, u}} (h : P = Q) {A B : P.Obj} (u : P.effStr.Hom A B),
      HEq ((eqToHom h : P ⟶ Q).effMap u) u := by
    intro P Q h _ _ _; subst h; rfl
  have hobj : ∀ A : (cartTwoGradMonToFreyd.{w, v, u}.obj C).Obj,
      (cartTwoGradMonToFreyd.{w, v, u}.map (eqToHom (cartTwoGradMon_left_inv C).symm) ≫
        eqToHom (cartTwoGradMon_right_inv.{w, v, u}
          (cartTwoGradMonToFreyd.{w, v, u}.obj C))).objMap A = A :=
    fun A ↦ eq_of_heq ((h2o _ _).trans (h1o _ A))
  apply SymStrictEffectfulFunctor.ext
  refine StrictEffectfulFunctor.ext hobj ?_ ?_
  · intro X Y f; exact (h2p _ _).trans (h1p _ f)
  · intro X Y f; exact (h2e _ _).trans (h1e _ f)

/-- Equivalence of categories `2-CartGradMon ≌ Freyd` (`arxivmain.tex` L1345–1356). -/
noncomputable def cartTwoGradMonEquivFreyd.{w', v', u'} :
    CartEGradMonCat.{w', v', u'} pcmTwo.{w'} ≌ FreydCat.{v', u'} where
  functor := cartTwoGradMonToFreyd.{w', v', u'}
  inverse := freydToCartTwoGradMon.{w', v', u'}
  unitIso := NatIso.ofComponents (fun C ↦ eqToIso (cartTwoGradMon_left_inv.{w', v', u'} C).symm)
    fun {C D} M ↦ by
      change M ≫ eqToHom (cartTwoGradMon_left_inv.{w', v', u'} D).symm =
        eqToHom (cartTwoGradMon_left_inv.{w', v', u'} C).symm ≫
          (cartTwoGradMonToFreyd.{w', v', u'} ⋙ freydToCartTwoGradMon.{w', v', u'}).map M
      rw [cartTwoGradMon_map_comp_eq.{w', v', u'} M, ← Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.id_comp]
  counitIso := NatIso.ofComponents (fun F ↦ eqToIso (cartTwoGradMon_right_inv.{w', v', u'} F))
    fun {F F'} M ↦ by
      change (freydToCartTwoGradMon.{w', v', u'} ⋙ cartTwoGradMonToFreyd.{w', v', u'}).map M ≫
          eqToHom (cartTwoGradMon_right_inv.{w', v', u'} F') =
        eqToHom (cartTwoGradMon_right_inv.{w', v', u'} F) ≫ M
      rw [cartTwoGradMon_right_map_comp_eq.{w', v', u'} M, Category.assoc, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
  functor_unitIso_comp := cartTwoGradMon_functor_unitIso_comp

/-- Object-level bijection `2-CartGradMon ≃ Freyd`. -/
noncomputable def cartTwoGradMonObjEquivFreyd.{w', v', u'} :
    CartEGradMonCat.{w', v', u'} pcmTwo.{w'} ≃ FreydCat.{v', u'} where
  toFun := cartTwoGradMonToFreyd.{w', v', u'}.obj
  invFun := freydToCartTwoGradMon.{w', v', u'}.obj
  left_inv := cartTwoGradMon_left_inv.{w', v', u'}
  right_inv := cartTwoGradMon_right_inv.{w', v', u'}

/-- Strict isomorphism of categories in `Cat` between `2-CartGradMon` and `Freyd`
(`arxivmain.tex` L1345–1356). -/
noncomputable def cartTwoGradMonIsoFreyd :
    Cat.of (CartEGradMonCat.{0, v, u} pcmTwo.{0}) ≅ Cat.of FreydCat.{v, u} where
  hom := cartTwoGradMonToFreyd.{0, v, u}.toCatHom
  inv := freydToCartTwoGradMon.{0, v, u}.toCatHom
  hom_inv_id := by
    ext : 1
    exact CategoryTheory.Functor.ext (fun C ↦ cartTwoGradMon_left_inv C)
      fun _ _ M ↦ cartTwoGradMon_map_comp_eq M
  inv_hom_id := by
    ext : 1
    exact CategoryTheory.Functor.ext (fun F ↦ cartTwoGradMon_right_inv.{0, v, u} F)
      fun _ _ M ↦ cartTwoGradMon_right_map_comp_eq.{0, v, u} M

/-! ### Coreflection `2-CartGradMon ↪ CartGradMonTop` (Proposition `twocartgradmonco`) -/

/-- Full subcategory inclusion `i : 2-CartGradMon ⥤ CartGradMonTop`. -/
@[expose]
def cartTwoGradMonInclusion :
    CartEGradMonCat.{w, v, u} pcmTwo.{w} ⥤ CartGradMonTop.{w, v, u} where
  obj C := ⟨pcmTwo.{w}, pcmTwoHasTopGrade.{w}, C.toCartGradedMonCat⟩
  map {_ _} M := symTwoGradMonInclusion.map M
  map_id _ := SymGradMonTopHom.ext (twoGradMonInclusion.map_id _)
  map_comp _ _ := SymGradMonTopHom.ext (twoGradMonInclusion.map_comp _ _)

@[simp]
theorem cartTwoGradMonInclusion_obj_toSymGradMonTop (C : CartEGradMonCat.{w, v, u} pcmTwo.{w}) :
    (cartTwoGradMonInclusion.obj C).toSymGradMonTop =
      symTwoGradMonInclusion.obj C.toSymEGradMonCat := rfl

@[simp]
theorem cartTwoGradMonInclusion_map {C D : CartEGradMonCat.{w, v, u} pcmTwo.{w}} (M : C ⟶ D) :
    cartTwoGradMonInclusion.map M = symTwoGradMonInclusion.map M := rfl

instance instFaithfulCartTwoGradMonInclusion : cartTwoGradMonInclusion.{w, v, u}.Faithful where
  map_injective h := symTwoGradMonInclusion.map_injective h

instance instFullCartTwoGradMonInclusion : cartTwoGradMonInclusion.{w, v, u}.Full where
  map_surjective {C D} P :=
    symTwoGradMonInclusion.map_surjective (X := C.toSymEGradMonCat) (Y := D.toSymEGradMonCat) P

/-- Squashing coreflector `R : CartGradMonTop ⥤ 2-CartGradMon` sending `(E, ⊤, C)` to its
pullback along `pcmTwoToTop E ⊤ : 2 → E`, with `(RC)_0 = C_0` and `(RC)_1 = C_⊤`. -/
@[expose]
noncomputable def cartSquashToTwoGradMon.{w', v', u'} :
    CartGradMonTop.{w', v', u'} ⥤ CartEGradMonCat.{w', v', u'} pcmTwo.{w'} where
  obj X := ⟨pullbackCartGradedMonCat (pcmTwoToTop X.base X.topGrade.top) X.fiber⟩
  map {_ _} F := symSquashToTwoGradMon.map F
  map_id _ := SymEGradMonHom.ext (squashToTwoGradMon.map_id _)
  map_comp _ _ := SymEGradMonHom.ext (squashToTwoGradMon.map_comp _ _)

@[simp]
theorem cartSquashToTwoGradMon_obj_toSymEGradMonCat (X : CartGradMonTop.{w, v, u}) :
    (cartSquashToTwoGradMon.{w, v, u}.obj X).toSymEGradMonCat =
      symSquashToTwoGradMon.{w, v, u}.obj X.toSymGradMonTop := rfl

@[simp]
theorem cartSquashToTwoGradMon_map {X Y : CartGradMonTop.{w, v, u}} (F : X ⟶ Y) :
    cartSquashToTwoGradMon.{w, v, u}.map F = symSquashToTwoGradMon.{w, v, u}.map F := rfl

/-- Component `ε_X : i(R X) ⟶ X` of the counit of
`cartTwoGradMonInclusion ⊣ cartSquashToTwoGradMon`. -/
@[expose]
noncomputable def cartSquashCounitApp (X : CartGradMonTop.{w, v, u}) :
    cartTwoGradMonInclusion.obj (cartSquashToTwoGradMon.obj X) ⟶ X :=
  symSquashCounitApp X.toSymGradMonTop

/-- Component `η_D : D ⟶ R(i D)` of the unit of
`cartTwoGradMonInclusion ⊣ cartSquashToTwoGradMon`. -/
@[expose]
noncomputable def cartSquashUnitApp (D : CartEGradMonCat.{w, v, u} pcmTwo.{w}) :
    D ⟶ cartSquashToTwoGradMon.obj (cartTwoGradMonInclusion.obj D) :=
  symSquashUnitApp D.toSymEGradMonCat

/-- Inverse morphism `R(i D) ⟶ D` witnessing that `cartSquashUnitApp D` is an isomorphism. -/
@[expose]
noncomputable def cartSquashUnitInvApp (D : CartEGradMonCat.{w, v, u} pcmTwo.{w}) :
    cartSquashToTwoGradMon.obj (cartTwoGradMonInclusion.obj D) ⟶ D :=
  symSquashUnitInvApp D.toSymEGradMonCat

instance instIsIsoCartSquashUnitApp (D : CartEGradMonCat.{w, v, u} pcmTwo.{w}) :
    IsIso (cartSquashUnitApp D) :=
  ⟨⟨cartSquashUnitInvApp D,
    SymEGradMonHom.ext (EGradMonHom.ext (fun _ ↦ rfl) fun e {_ _} f ↦
      (D.toCartGradedMonCat.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply e) _).trans
        (D.toCartGradedMonCat.toGradedMonCat.castGrade_heq
          (pcmTwoToTop_pcmTwoOne_apply e).symm f)),
    SymEGradMonHom.ext (EGradMonHom.ext (fun _ ↦ rfl) fun e {_ _} f ↦
      (D.toCartGradedMonCat.toGradedMonCat.castGrade_heq
          (pcmTwoToTop_pcmTwoOne_apply e).symm _).trans
        (D.toCartGradedMonCat.toGradedMonCat.castGrade_heq
          (pcmTwoToTop_pcmTwoOne_apply e) f))⟩⟩

/-- Canonical lift `M̂ : D ⟶ R X` of a morphism `M : i D ⟶ X` in `CartGradMonTop`. -/
@[expose]
noncomputable def cartSquashLift {D : CartEGradMonCat.{w, v, u} pcmTwo.{w}}
    {X : CartGradMonTop.{w, v, u}} (M : cartTwoGradMonInclusion.obj D ⟶ X) :
    D ⟶ cartSquashToTwoGradMon.obj X :=
  symSquashLift (D := D.toSymEGradMonCat) (X := X.toSymGradMonTop) M

/-- Factorization `i(M̂) ≫ ε_X = M` for the counit `ε_X : i(R X) ⟶ X`. -/
theorem cartSquashLift_fac {D : CartEGradMonCat.{w, v, u} pcmTwo.{w}}
    {X : CartGradMonTop.{w, v, u}} (M : cartTwoGradMonInclusion.obj D ⟶ X) :
    cartTwoGradMonInclusion.map (cartSquashLift M) ≫ cartSquashCounitApp X = M :=
  symSquashLift_fac (D := D.toSymEGradMonCat) (X := X.toSymGradMonTop) M

/-- Uniqueness of the lift `M̂ : D ⟶ R X` satisfying `i(N) ≫ ε_X = M`. -/
theorem cartSquashLift_unique {D : CartEGradMonCat.{w, v, u} pcmTwo.{w}}
    {X : CartGradMonTop.{w, v, u}} (M : cartTwoGradMonInclusion.obj D ⟶ X)
    (N : D ⟶ cartSquashToTwoGradMon.obj X)
    (hN : cartTwoGradMonInclusion.map N ≫ cartSquashCounitApp X = M) :
    N = cartSquashLift M :=
  symSquashLift_unique (D := D.toSymEGradMonCat) (X := X.toSymGradMonTop) M N hN

/-- Explicit universal property of the counit `ε_X : i(R X) ⟶ X` in `CartGradMonTop`
(Proposition `\label{twocartgradmonco}`, `arxivmain.tex` L1358–1363). -/
theorem cartCounit_universal {D : CartEGradMonCat.{w, v, u} pcmTwo.{w}}
    {X : CartGradMonTop.{w, v, u}} (M : cartTwoGradMonInclusion.obj D ⟶ X) :
    ∃! N : D ⟶ cartSquashToTwoGradMon.obj X,
      cartTwoGradMonInclusion.map N ≫ cartSquashCounitApp X = M :=
  ⟨cartSquashLift M, cartSquashLift_fac M, fun N hN ↦ cartSquashLift_unique M N hN⟩

/-- Coreflection adjunction `cartTwoGradMonInclusion ⊣ cartSquashToTwoGradMon`
(Proposition `\label{twocartgradmonco}`). -/
@[expose]
noncomputable def cartTwoGradMonCoreflection.{w', v', u'} :
    cartTwoGradMonInclusion.{w', v', u'} ⊣ cartSquashToTwoGradMon.{w', v', u'} where
  unit :=
    { app := cartSquashUnitApp
      naturality := fun {_ _} M ↦
        SymEGradMonHom.ext (twoGradMonCoreflection.unit.naturality M.toEGradMonHom) }
  counit :=
    { app := cartSquashCounitApp
      naturality := fun {_ _} F ↦
        SymGradMonTopHom.ext (twoGradMonCoreflection.counit.naturality F.toGradMonTopHom) }
  left_triangle_components D :=
    SymGradMonTopHom.ext (twoGradMonCoreflection.left_triangle_components
      D.toSymEGradMonCat.toEGradMonCat)
  right_triangle_components X :=
    SymEGradMonHom.ext (twoGradMonCoreflection.right_triangle_components
      X.toSymGradMonTop.toGradMonTop)

/-- `cartTwoGradMonInclusion : 2-CartGradMon ⥤ CartGradMonTop` is a coreflective subcategory
inclusion. -/
noncomputable instance instCoreflectiveCartTwoGradMonInclusion.{w', v', u'} :
    Coreflective cartTwoGradMonInclusion.{w', v', u'} where
  R := cartSquashToTwoGradMon.{w', v', u'}
  adj := cartTwoGradMonCoreflection.{w', v', u'}

/-- Full and faithful inclusion `Freyd ⥤ CartGradMonTop` via
`Freyd ≌ 2-CartGradMon ↪ CartGradMonTop`. -/
@[expose]
noncomputable def freydToGradMonTop.{w', v', u'} :
    FreydCat.{v', u'} ⥤ CartGradMonTop.{w', v', u'} :=
  freydToCartTwoGradMon.{w', v', u'} ⋙ cartTwoGradMonInclusion.{w', v', u'}

@[simp]
theorem freydToGradMonTop_obj_toSymGradMonTop (F : FreydCat.{v, u}) :
    (freydToGradMonTop.{w, v, u}.obj F).toSymGradMonTop =
      symEffToGradMonTop.{w, v, u}.obj F.toSymStrictEffectfulCat := rfl

@[simp]
theorem freydToGradMonTop_map {F F' : FreydCat.{v, u}} (M : F ⟶ F') :
    freydToGradMonTop.{w, v, u}.map M = symEffToGradMonTop.{w, v, u}.map M := rfl

/-- Coreflector `CartGradMonTop ⥤ Freyd` squashing any top-graded cartesian monoidal category
`(E, ⊤, C)` to the Freyd category `(C_0, C_⊤, (-)_0^⊤)`. -/
@[expose]
noncomputable def squashToFreyd.{w', v', u'} :
    CartGradMonTop.{w', v', u'} ⥤ FreydCat.{v', u'} :=
  cartSquashToTwoGradMon.{w', v', u'} ⋙ cartTwoGradMonToFreyd.{w', v', u'}

@[simp]
theorem squashToFreyd_obj_toSymStrictEffectfulCat (X : CartGradMonTop.{w, v, u}) :
    (squashToFreyd.{w, v, u}.obj X).toSymStrictEffectfulCat =
      squashToSymEff.{w, v, u}.obj X.toSymGradMonTop := rfl

@[simp]
theorem squashToFreyd_map {X Y : CartGradMonTop.{w, v, u}} (F : X ⟶ Y) :
    squashToFreyd.{w, v, u}.map F = squashToSymEff.{w, v, u}.map F := rfl

/-- Composite coreflection adjunction `freydToGradMonTop ⊣ squashToFreyd`
(Proposition `\label{twocartgradmonco}`, `arxivmain.tex` L1358–1363). -/
noncomputable def freydToGradMonTopCoreflection.{w', v', u'} :
    freydToGradMonTop.{w', v', u'} ⊣ squashToFreyd.{w', v', u'} :=
  (cartTwoGradMonEquivFreyd.{w', v', u'}.symm.toAdjunction).comp
    cartTwoGradMonCoreflection.{w', v', u'}

instance instFaithfulFreydToGradMonTop.{w', v', u'} :
    freydToGradMonTop.{w', v', u'}.Faithful where
  map_injective h :=
    cartTwoGradMonEquivFreyd.{w', v', u'}.symm.fullyFaithfulFunctor.map_injective
      (cartTwoGradMonInclusion.{w', v', u'}.map_injective h)

instance instFullFreydToGradMonTop.{w', v', u'} :
    freydToGradMonTop.{w', v', u'}.Full where
  map_surjective g := by
    rcases cartTwoGradMonInclusion.{w', v', u'}.map_surjective g with ⟨h₁, hh₁⟩
    rcases cartTwoGradMonEquivFreyd.{w', v', u'}.symm.fullyFaithfulFunctor.map_surjective h₁
      with ⟨h₀, hh₀⟩
    refine ⟨h₀, ?_⟩
    have hh₀' : freydToCartTwoGradMon.{w', v', u'}.map h₀ = h₁ := hh₀
    exact (congrArg cartTwoGradMonInclusion.{w', v', u'}.map hh₀').trans hh₁

/-- `freydToGradMonTop : Freyd ⥤ CartGradMonTop` is a coreflective subcategory inclusion. -/
noncomputable instance instCoreflectiveFreydToGradMonTop.{w', v', u'} :
    Coreflective freydToGradMonTop.{w', v', u'} where
  R := squashToFreyd.{w', v', u'}
  adj := freydToGradMonTopCoreflection.{w', v', u'}

/-! ### Non-degenerate concrete instantiation -/

/-- The non-degenerate cartesian `2`-graded monoidal category induced by the `Bool`-stateful
Freyd category `finBoolStateFreydCat`. -/
@[expose]
noncomputable def finBoolStateCartTwoGradMonCat : CartEGradMonCat.{0, 0, 0} pcmTwo.{0} :=
  freydToCartTwoGradMon.{0, 0, 0}.obj finBoolStateFreydCat

/-- Verification that `finBoolStateCartTwoGradMonCat` has nontrivial cartesian grade-`0`
projections, a genuinely non-central grade-`1` morphism, and a non-surjective regrading
`(-)_0^1`. -/
theorem finBoolStateCartTwoGradMonCat_nondegenerate :
    (∃ X : finBoolStateCartTwoGradMonCat.toCartGradedMonCat.Obj,
        finBoolStateCartTwoGradMonCat.toCartGradedMonCat.fst X X ≠
          finBoolStateCartTwoGradMonCat.toCartGradedMonCat.snd X X) ∧
      (∃ f : finBoolStateCartTwoGradMonCat.toCartGradedMonCat.Hom pcmTwoOne
          finBoolStateCartTwoGradMonCat.toCartGradedMonCat.tensorUnit
          finBoolStateCartTwoGradMonCat.toCartGradedMonCat.tensorUnit,
        ¬ (finBoolStateCartTwoGradMonCat.toCartGradedMonCat.fiberStrictPremonCat
            pcmTwoOne).IsCentral f) ∧
      (∃ f : finBoolStateCartTwoGradMonCat.toCartGradedMonCat.Hom pcmTwoOne
          finBoolStateCartTwoGradMonCat.toCartGradedMonCat.tensorUnit
          finBoolStateCartTwoGradMonCat.toCartGradedMonCat.tensorUnit,
        ∀ g : finBoolStateCartTwoGradMonCat.toCartGradedMonCat.Hom pcmTwoZero
            finBoolStateCartTwoGradMonCat.toCartGradedMonCat.tensorUnit
            finBoolStateCartTwoGradMonCat.toCartGradedMonCat.tensorUnit,
          finBoolStateCartTwoGradMonCat.toCartGradedMonCat.regrade
            (pcmTwo.zero_extLE pcmTwoOne) g ≠ f) := by
  have hr := symTwoGradMon_right_inv.{0, 0, 0} finBoolStateFreydCat.toSymStrictEffectfulCat
  have hsp :
      finBoolStateCartTwoGradMonCat.toCartGradedMonCat.fiberStrictPremonCat pcmTwoOne =
        finBoolStateFreydCat.toEffStrictPremonCat :=
    congrArg (fun E ↦ E.toStrictEffectfulCat.toEffStrictPremonCat) hr
  have hc_congr : ∀ {P Q : StrictPremonCat.{0, 0}} (hPQ : P = Q) {X Y : P.Obj}
      (u : P.str.Hom X Y) {X' Y' : Q.Obj} (u' : Q.str.Hom X' Y'),
      HEq X X' → HEq Y Y' → HEq u u' → P.IsCentral u → Q.IsCentral u' := by
    intro P Q hPQ X Y u X' Y' u' hX hY hu hc
    subst hPQ; cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hu; exact hc
  rcases finBoolState_not_isCentral with ⟨f, hf⟩
  have hf' : ∃ f' : finBoolStateCartTwoGradMonCat.toCartGradedMonCat.Hom pcmTwoOne
        finBoolStateCartTwoGradMonCat.toCartGradedMonCat.tensorUnit
        finBoolStateCartTwoGradMonCat.toCartGradedMonCat.tensorUnit,
      ¬ (finBoolStateCartTwoGradMonCat.toCartGradedMonCat.fiberStrictPremonCat pcmTwoOne).IsCentral
          f' :=
    ⟨f, fun hc ↦ hf (hc_congr hsp f f HEq.rfl HEq.rfl HEq.rfl hc)⟩
  rcases hf' with ⟨f', hf'⟩
  refine ⟨finBoolState_fst_ne_snd, ⟨f', hf'⟩, ⟨f', fun g hg ↦ hf' ?_⟩⟩
  rw [← hg]
  exact finBoolStateCartTwoGradMonCat.toCartGradedMonCat.regrade_zero_isCentral pcmTwoOne g

end Papers.arxiv_2603_16375

end
