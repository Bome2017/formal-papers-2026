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

public import «Papers».arxiv_2603_16375.SymmetricGraded

/-!
# Symmetric Effectful Categories as Symmetric 2-Graded Monoidal Categories

Formalization of the second half of Section 4.1 (`\label{symeff-sym2grad}` and
`\label{coreflective2}`) of Matthew Earnshaw, Chad Nester, and Mario Román, *Monoidal categories
graded by partial commutative monoids* (`arXiv:2603.16375`, v1), under standard Lean axioms.

## Main declarations

* `symTwoGradMonToSymEff`, `symEffToSymTwoGradedMonCat`, `symEffToSymTwoGradMon`,
  `symTwoGradMonEquivSymEff`, `symTwoGradMonObjEquivSymEff`, `symTwoGradMonIsoSymEff`:
  equivalence and strict isomorphism of categories `2-SymGradMon ≅ SymEff`.
* `symTwoGradMonInclusion`, `instFaithfulSymTwoGradMonInclusion`,
  `instFullSymTwoGradMonInclusion`: full and faithful inclusion `2-SymGradMon ↪ SymGradMonTop`.
* `symSquashToTwoGradMon`, `symSquashCounitApp`, `symSquashUnitApp`, `symSquashUnitInvApp`,
  `instIsIsoSymSquashUnitApp`, `symSquashLift`, `symSquashLift_fac`, `symSquashLift_unique`,
  `symCounit_universal`, `symTwoGradMonCoreflection`, `instCoreflectiveSymTwoGradMonInclusion`:
  coreflector `R : SymGradMonTop ⥤ 2-SymGradMon` and coreflection adjunction.
* `symEffToGradMonTop`, `squashToSymEff`, `symEffToGradMonTopCoreflection`,
  `instFaithfulSymEffToGradMonTop`, `instFullSymEffToGradMonTop`,
  `instCoreflectiveSymEffToGradMonTop`: coreflection `SymEff ↪ SymGradMonTop`.
* `finBoolStateSymTwoGradMonCat`, `finBoolStateSymTwoGradMonCat_nondegenerate`: concrete
  non-degenerate symmetric `2`-graded monoidal category with non-central grade-`1` laws.

## Source correspondence

* `symTwoGradMonToSymEff`..`symTwoGradMonIsoSymEff`: Proposition `\label{symeff-sym2grad}`
  (`arxivmain.tex` L1304–1321).
* `symTwoGradMonInclusion`..`instCoreflectiveSymEffToGradMonTop`: Proposition
  `\label{coreflective2}` (`arxivmain.tex` L1323–1328).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory

universe w v u

/-! ### Isomorphism `2-SymGradMon ≅ SymEff` (Proposition `symeff-sym2grad`) -/

/-- Functor `2-SymGradMon ⥤ SymEff` sending a symmetric `2`-graded monoidal category `C` to
the symmetric strict effectful category `(C_0, C_1, (-)_0^1)`. -/
@[expose]
noncomputable def symTwoGradMonToSymEff.{w', v', u'} :
    SymEGradMonCat.{w', v', u'} pcmTwo.{w'} ⥤ SymStrictEffectfulCat.{v', u'} where
  obj C := C.toSymGradedMonCat.toSymStrictEffectfulCat pcmTwoOne.{w'}
  map {_ _} M :=
    { toStrictEffectfulFunctor := twoGradMonToEff.{w', v', u'}.map M.toEGradMonHom
      map_braiding := M.map_braiding }
  map_id C := SymStrictEffectfulFunctor.ext (twoGradMonToEff.map_id C.toEGradMonCat)
  map_comp M N := SymStrictEffectfulFunctor.ext
    (twoGradMonToEff.map_comp M.toEGradMonHom N.toEGradMonHom)

@[simp]
theorem symTwoGradMonToSymEff_obj (C : SymEGradMonCat.{w, v, u} pcmTwo.{w}) :
    symTwoGradMonToSymEff.{w, v, u}.obj C =
      C.toSymGradedMonCat.toSymStrictEffectfulCat pcmTwoOne.{w} := rfl

@[simp]
theorem symTwoGradMonToSymEff_map_toStrictEffectfulFunctor
    {C D : SymEGradMonCat.{w, v, u} pcmTwo.{w}} (M : C ⟶ D) :
    (symTwoGradMonToSymEff.{w, v, u}.map M).toStrictEffectfulFunctor =
      twoGradMonToEff.{w, v, u}.map M.toEGradMonHom := rfl

/-- Underlying symmetric `pcmTwo`-graded monoidal category constructed from a symmetric strict
effectful category `(V, C, η)`. -/
@[expose]
noncomputable def symEffToSymTwoGradedMonCat.{w', v', u'} (E : SymStrictEffectfulCat.{v', u'}) :
    SymGradedMonCat.{w', v', u'} pcmTwo.{w'} where
  toGradedMonCat := effToTwoGradedMonCat.{w', v', u'} E.toStrictEffectfulCat
  braiding := E.braiding
  braiding_naturality {X₁ X₂ Y₁ Y₂} f g :=
    let G := effToTwoGradedMonCat.{w', v', u'} E.toStrictEffectfulCat
    let h1 : G.castGrade (pcmTwo.add_zero_eq pcmTwo.zero) (E.pureTensorHom f g) =
        E.pureTensorHom f g :=
      eq_of_heq (G.castGrade_heq (pcmTwo.add_zero_eq pcmTwo.zero) (E.pureTensorHom f g))
    let h2 : G.castGrade (pcmTwo.add_zero_eq pcmTwo.zero) (E.pureTensorHom g f) =
        E.pureTensorHom g f :=
      eq_of_heq (G.castGrade_heq (pcmTwo.add_zero_eq pcmTwo.zero) (E.pureTensorHom g f))
    (congrArg (fun u ↦ E.pureStr.comp u (E.braiding X₂ Y₂)) h1).trans
      ((E.braiding_naturality f g).trans
        (congrArg (E.pureStr.comp (E.braiding X₁ Y₁)) h2.symm))
  braiding_symm := E.braiding_symm
  braiding_assoc X Y Z :=
    let G := effToTwoGradedMonCat.{w', v', u'} E.toStrictEffectfulCat
    let h1 : G.castGrade (pcmTwo.add_zero_eq pcmTwo.zero)
          (E.pureTensorHom (E.braiding X Y) (E.pureStr.id Z)) =
        E.pureTensorHom (E.braiding X Y) (E.pureStr.id Z) :=
      eq_of_heq (G.castGrade_heq (pcmTwo.add_zero_eq pcmTwo.zero) _)
    let h2 : G.castGrade (pcmTwo.add_zero_eq pcmTwo.zero)
          (E.pureTensorHom (E.pureStr.id Y) (E.braiding X Z)) =
        E.pureTensorHom (E.pureStr.id Y) (E.braiding X Z) :=
      eq_of_heq (G.castGrade_heq (pcmTwo.add_zero_eq pcmTwo.zero) _)
    let heqComp : E.pureStr.comp
          (G.castGrade (pcmTwo.add_zero_eq pcmTwo.zero)
            (E.pureTensorHom (E.braiding X Y) (E.pureStr.id Z)))
          (E.pureStr.comp (@eqToHom E.Obj E.pureStr.toCategoryStruct _ _ (E.tensor_assoc Y X Z))
            (G.castGrade (pcmTwo.add_zero_eq pcmTwo.zero)
              (E.pureTensorHom (E.pureStr.id Y) (E.braiding X Z)))) =
        E.pureStr.comp (E.pureTensorHom (E.braiding X Y) (E.pureStr.id Z))
          (E.pureStr.comp (@eqToHom E.Obj E.pureStr.toCategoryStruct _ _ (E.tensor_assoc Y X Z))
            (E.pureTensorHom (E.pureStr.id Y) (E.braiding X Z))) :=
      congrArg₂ E.pureStr.comp h1
        (congrArg (E.pureStr.comp
          (@eqToHom E.Obj E.pureStr.toCategoryStruct _ _ (E.tensor_assoc Y X Z))) h2)
    (heq_of_eq heqComp).trans (E.braiding_assoc X Y Z)
  braiding_unit := E.braiding_unit
  braiding_interchange {a b} hab {X Y X' Y'} f g := by
    let G := effToTwoGradedMonCat.{w', v', u'} E.toStrictEffectfulCat
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
    · exact (E.braiding_naturality f g).trans
        (congrArg (E.pureStr.comp (E.braiding X X'))
          (eq_of_heq (G.castGrade_heq (pcmTwo.add_comm_eq hab).symm
            (E.pureTensorHom g f))).symm)
    · have hcast :
          G.castGrade (pcmTwo.add_comm_eq hab).symm
            (E.effStr.comp (E.effWhiskerLeft X' (E.eta f)) (E.effWhiskerRight g Y)) =
          E.effStr.comp (E.effWhiskerLeft X' (E.eta f)) (E.effWhiskerRight g Y) :=
        eq_of_heq (G.castGrade_heq (pcmTwo.add_comm_eq hab).symm _)
      refine (congrArg (E.effStr.comp _) (E.eta_braiding Y Y')).trans ?_
      refine Eq.trans ?_
        (congrArg₂ E.effStr.comp (E.eta_braiding X X').symm hcast.symm)
      calc
        E.effStr.comp (E.effStr.comp (E.effWhiskerRight (E.eta f) X') (E.effWhiskerLeft Y g))
            (E.effBraiding Y Y')
          = E.effStr.comp (E.effWhiskerRight (E.eta f) X')
              (E.effStr.comp (E.effWhiskerLeft Y g) (E.effBraiding Y Y')) :=
            E.effStr.assoc _ _ _
        _ = E.effStr.comp (E.effWhiskerRight (E.eta f) X')
              (E.effStr.comp (E.effBraiding Y X') (E.effWhiskerRight g Y)) :=
            congrArg (E.effStr.comp (E.effWhiskerRight (E.eta f) X'))
              (E.effBraiding_naturality_right Y g)
        _ = E.effStr.comp (E.effStr.comp (E.effWhiskerRight (E.eta f) X') (E.effBraiding Y X'))
              (E.effWhiskerRight g Y) :=
            (E.effStr.assoc _ _ _).symm
        _ = E.effStr.comp (E.effStr.comp (E.effBraiding X X') (E.effWhiskerLeft X' (E.eta f)))
              (E.effWhiskerRight g Y) :=
            congrArg (fun u ↦ E.effStr.comp u (E.effWhiskerRight g Y))
              (E.effBraiding_naturality_left (E.eta f) X')
        _ = E.effStr.comp (E.effBraiding X X')
              (E.effStr.comp (E.effWhiskerLeft X' (E.eta f)) (E.effWhiskerRight g Y)) :=
            E.effStr.assoc _ _ _
    · have hcast :
          G.castGrade (pcmTwo.add_comm_eq hab).symm
            (E.effStr.comp (E.effWhiskerRight (E.eta g) X) (E.effWhiskerLeft Y' f)) =
          E.effStr.comp (E.effWhiskerRight (E.eta g) X) (E.effWhiskerLeft Y' f) :=
        eq_of_heq (G.castGrade_heq (pcmTwo.add_comm_eq hab).symm _)
      refine (congrArg (E.effStr.comp _) (E.eta_braiding Y Y')).trans ?_
      refine Eq.trans ?_
        (congrArg₂ E.effStr.comp (E.eta_braiding X X').symm hcast.symm)
      calc
        E.effStr.comp (E.effStr.comp (E.effWhiskerLeft X (E.eta g)) (E.effWhiskerRight f Y'))
            (E.effBraiding Y Y')
          = E.effStr.comp (E.effWhiskerLeft X (E.eta g))
              (E.effStr.comp (E.effWhiskerRight f Y') (E.effBraiding Y Y')) :=
            E.effStr.assoc _ _ _
        _ = E.effStr.comp (E.effWhiskerLeft X (E.eta g))
              (E.effStr.comp (E.effBraiding X Y') (E.effWhiskerLeft Y' f)) :=
            congrArg (E.effStr.comp (E.effWhiskerLeft X (E.eta g)))
              (E.effBraiding_naturality_left f Y')
        _ = E.effStr.comp (E.effStr.comp (E.effWhiskerLeft X (E.eta g)) (E.effBraiding X Y'))
              (E.effWhiskerLeft Y' f) :=
            (E.effStr.assoc _ _ _).symm
        _ = E.effStr.comp (E.effStr.comp (E.effBraiding X X') (E.effWhiskerRight (E.eta g) X))
              (E.effWhiskerLeft Y' f) :=
            congrArg (fun u ↦ E.effStr.comp u (E.effWhiskerLeft Y' f))
              (E.effBraiding_naturality_right X (E.eta g))
        _ = E.effStr.comp (E.effBraiding X X')
              (E.effStr.comp (E.effWhiskerRight (E.eta g) X) (E.effWhiskerLeft Y' f)) :=
            E.effStr.assoc _ _ _
    · exact False.elim ((pcmTwo_orth_iff pcmTwoOne pcmTwoOne).mp hab ⟨rfl, rfl⟩)

@[simp]
theorem symEffToSymTwoGradedMonCat_toGradedMonCat (E : SymStrictEffectfulCat.{v, u}) :
    (symEffToSymTwoGradedMonCat.{w, v, u} E).toGradedMonCat =
      effToTwoGradedMonCat.{w, v, u} E.toStrictEffectfulCat := rfl

@[simp]
theorem symEffToSymTwoGradedMonCat_braiding (E : SymStrictEffectfulCat.{v, u}) (X Y : E.Obj) :
    (symEffToSymTwoGradedMonCat.{w, v, u} E).braiding X Y = E.braiding X Y := rfl

/-- Inverse functor `SymEff ⥤ 2-SymGradMon` constructing a symmetric `pcmTwo`-graded monoidal
category from a symmetric strict effectful category. -/
@[expose]
noncomputable def symEffToSymTwoGradMon.{w', v', u'} :
    SymStrictEffectfulCat.{v', u'} ⥤ SymEGradMonCat.{w', v', u'} pcmTwo.{w'} where
  obj E := ⟨symEffToSymTwoGradedMonCat.{w', v', u'} E⟩
  map {_ _} F :=
    { toEGradMonHom := effToTwoGradMon.{w', v', u'}.map F.toStrictEffectfulFunctor
      map_braiding := F.map_braiding }
  map_id _ := SymEGradMonHom.ext (effToTwoGradMon.map_id _)
  map_comp _ _ := SymEGradMonHom.ext (effToTwoGradMon.map_comp _ _)

@[simp]
theorem symEffToSymTwoGradMon_obj_toEGradMonCat (E : SymStrictEffectfulCat.{v, u}) :
    (symEffToSymTwoGradMon.{w, v, u}.obj E).toEGradMonCat =
      effToTwoGradMon.{w, v, u}.obj E.toStrictEffectfulCat := rfl

@[simp]
theorem symEffToSymTwoGradMon_obj_braiding (E : SymStrictEffectfulCat.{v, u}) (X Y : E.Obj) :
    (symEffToSymTwoGradMon.{w, v, u}.obj E).toSymGradedMonCat.braiding X Y =
      E.braiding X Y := rfl

@[simp]
theorem symEffToSymTwoGradMon_map_toEGradMonHom {E E' : SymStrictEffectfulCat.{v, u}}
    (F : E ⟶ E') :
    (symEffToSymTwoGradMon.{w, v, u}.map F).toEGradMonHom =
      effToTwoGradMon.{w, v, u}.map F.toStrictEffectfulFunctor := rfl

private theorem symStrictEffectfulFunctor_eq_eqToHom_comp
    {C' C D' D : SymStrictEffectfulCat.{v, u}} (hC : C' = C) (hD : D' = D)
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
  apply SymStrictEffectfulFunctor.ext
  exact StrictEffectfulFunctor.ext (fun X ↦ eq_of_heq (hobj X X HEq.rfl))
    (fun {_ _} f ↦ hpure f f HEq.rfl HEq.rfl HEq.rfl)
    fun {_ _} f ↦ heff f f HEq.rfl HEq.rfl HEq.rfl

/-- Left roundtrip object identity for `2-SymGradMon ≅ SymEff`. -/
theorem symTwoGradMon_left_inv (C : SymEGradMonCat.{w, v, u} pcmTwo.{w}) :
    symEffToSymTwoGradMon.{w, v, u}.obj (symTwoGradMonToSymEff.{w, v, u}.obj C) = C := by
  apply SymEGradMonCat.ext
  refine SymGradedMonCat.ext_of_heq
    (congrArg EGradMonCat.toGradedMonCat (twoGradMon_left_inv C.toEGradMonCat)) ?_
  refine Function.hfunext rfl fun X X' hX ↦ Function.hfunext rfl fun Y Y' hY ↦ ?_
  cases eq_of_heq hX; cases eq_of_heq hY; rfl

/-- Right roundtrip object identity for `2-SymGradMon ≅ SymEff`. -/
theorem symTwoGradMon_right_inv (E : SymStrictEffectfulCat.{v, u}) :
    symTwoGradMonToSymEff.{w, v, u}.obj (symEffToSymTwoGradMon.{w, v, u}.obj E) = E := by
  refine SymStrictEffectfulCat.ext_of_heq
    (twoGradMon_right_inv.{w, v, u} E.toStrictEffectfulCat) HEq.rfl ?_
  refine Function.hfunext rfl fun X X' hX ↦ Function.hfunext rfl fun Y Y' hY ↦ ?_
  cases eq_of_heq hX; cases eq_of_heq hY
  exact heq_of_eq (E.eta_braiding X Y)

/-- Left roundtrip morphism identity for `2-SymGradMon ≅ SymEff`. -/
theorem symTwoGradMon_map_comp_eq {C D : SymEGradMonCat.{w, v, u} pcmTwo.{w}} (M : C ⟶ D) :
    (symTwoGradMonToSymEff.{w, v, u} ⋙ symEffToSymTwoGradMon.{w, v, u}).map M =
      eqToHom (symTwoGradMon_left_inv C) ≫ M ≫ eqToHom (symTwoGradMon_left_inv D).symm :=
  symEGradMonHom_eq_eqToHom_comp (symTwoGradMon_left_inv C) (symTwoGradMon_left_inv D) _ M
    (fun _ _ hX ↦ by cases eq_of_heq hX; rfl)
    fun e {_ _ _ _} _ _ hX hY hf ↦ by
      rcases e with ⟨_ | _⟩ <;>
        (cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl)

/-- Right roundtrip morphism identity for `2-SymGradMon ≅ SymEff`. -/
theorem symTwoGradMon_right_map_comp_eq {E E' : SymStrictEffectfulCat.{v, u}} (F : E ⟶ E') :
    (symEffToSymTwoGradMon.{w, v, u} ⋙ symTwoGradMonToSymEff.{w, v, u}).map F =
      eqToHom (symTwoGradMon_right_inv.{w, v, u} E) ≫ F ≫
        eqToHom (symTwoGradMon_right_inv.{w, v, u} E').symm :=
  symStrictEffectfulFunctor_eq_eqToHom_comp
    (symTwoGradMon_right_inv.{w, v, u} E) (symTwoGradMon_right_inv.{w, v, u} E') _ F
    (fun _ _ hX ↦ by cases eq_of_heq hX; rfl)
    (fun _ _ hX hY hf ↦ by cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl)
    (fun _ _ hX hY hf ↦ by cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl)

private theorem symTwoGradMon_functor_unitIso_comp
    (C : SymEGradMonCat.{w, v, u} pcmTwo.{w}) :
    symTwoGradMonToSymEff.{w, v, u}.map (eqToHom (symTwoGradMon_left_inv C).symm) ≫
        eqToHom (symTwoGradMon_right_inv.{w, v, u} (symTwoGradMonToSymEff.{w, v, u}.obj C)) =
      𝟙 (symTwoGradMonToSymEff.{w, v, u}.obj C) := by
  have h1o : ∀ {P Q : SymEGradMonCat.{w, v, u} pcmTwo.{w}} (h : P = Q)
      (X : P.toSymGradedMonCat.Obj), HEq ((eqToHom h : P ⟶ Q).objMap X) X := by
    intro P Q h _; subst h; rfl
  have h2o : ∀ {P Q : SymStrictEffectfulCat.{v, u}} (h : P = Q) (X : P.Obj),
      HEq ((eqToHom h : P ⟶ Q).objMap X) X := by
    intro P Q h _; subst h; rfl
  have h1p : ∀ {P Q : SymEGradMonCat.{w, v, u} pcmTwo.{w}} (h : P = Q)
      {A B : P.toSymGradedMonCat.Obj} (u : P.toSymGradedMonCat.Hom pcmTwoZero A B),
      HEq ((eqToHom h : P ⟶ Q).mapHom pcmTwoZero u) u := by
    intro P Q h _ _ _; subst h; rfl
  have h2p : ∀ {P Q : SymStrictEffectfulCat.{v, u}} (h : P = Q)
      {A B : P.Obj} (u : P.pureStr.Hom A B),
      HEq ((eqToHom h : P ⟶ Q).pureMap u) u := by
    intro P Q h _ _ _; subst h; rfl
  have h1e : ∀ {P Q : SymEGradMonCat.{w, v, u} pcmTwo.{w}} (h : P = Q)
      {A B : P.toSymGradedMonCat.Obj} (u : P.toSymGradedMonCat.Hom pcmTwoOne A B),
      HEq ((eqToHom h : P ⟶ Q).mapHom pcmTwoOne u) u := by
    intro P Q h _ _ _; subst h; rfl
  have h2e : ∀ {P Q : SymStrictEffectfulCat.{v, u}} (h : P = Q)
      {A B : P.Obj} (u : P.effStr.Hom A B),
      HEq ((eqToHom h : P ⟶ Q).effMap u) u := by
    intro P Q h _ _ _; subst h; rfl
  have hobj : ∀ A : (symTwoGradMonToSymEff.{w, v, u}.obj C).Obj,
      (symTwoGradMonToSymEff.{w, v, u}.map (eqToHom (symTwoGradMon_left_inv C).symm) ≫
        eqToHom (symTwoGradMon_right_inv.{w, v, u}
          (symTwoGradMonToSymEff.{w, v, u}.obj C))).objMap A = A :=
    fun A ↦ eq_of_heq ((h2o _ _).trans (h1o _ A))
  apply SymStrictEffectfulFunctor.ext
  refine StrictEffectfulFunctor.ext hobj ?_ ?_
  · intro X Y f; exact (h2p _ _).trans (h1p _ f)
  · intro X Y f; exact (h2e _ _).trans (h1e _ f)

/-- Equivalence of categories `2-SymGradMon ≌ SymEff` (Proposition `symeff-sym2grad`). -/
noncomputable def symTwoGradMonEquivSymEff.{w', v', u'} :
    SymEGradMonCat.{w', v', u'} pcmTwo.{w'} ≌ SymStrictEffectfulCat.{v', u'} where
  functor := symTwoGradMonToSymEff.{w', v', u'}
  inverse := symEffToSymTwoGradMon.{w', v', u'}
  unitIso := NatIso.ofComponents (fun C ↦ eqToIso (symTwoGradMon_left_inv.{w', v', u'} C).symm)
    fun {C D} M ↦ by
      change M ≫ eqToHom (symTwoGradMon_left_inv.{w', v', u'} D).symm =
        eqToHom (symTwoGradMon_left_inv.{w', v', u'} C).symm ≫
          (symTwoGradMonToSymEff.{w', v', u'} ⋙ symEffToSymTwoGradMon.{w', v', u'}).map M
      rw [symTwoGradMon_map_comp_eq.{w', v', u'} M, ← Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.id_comp]
  counitIso := NatIso.ofComponents (fun E ↦ eqToIso (symTwoGradMon_right_inv.{w', v', u'} E))
    fun {E E'} F ↦ by
      change (symEffToSymTwoGradMon.{w', v', u'} ⋙ symTwoGradMonToSymEff.{w', v', u'}).map F ≫
          eqToHom (symTwoGradMon_right_inv.{w', v', u'} E') =
        eqToHom (symTwoGradMon_right_inv.{w', v', u'} E) ≫ F
      rw [symTwoGradMon_right_map_comp_eq.{w', v', u'} F, Category.assoc, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
  functor_unitIso_comp := symTwoGradMon_functor_unitIso_comp

/-- Object-level bijection `2-SymGradMon ≃ SymEff`. -/
noncomputable def symTwoGradMonObjEquivSymEff.{w', v', u'} :
    SymEGradMonCat.{w', v', u'} pcmTwo.{w'} ≃ SymStrictEffectfulCat.{v', u'} where
  toFun := symTwoGradMonToSymEff.{w', v', u'}.obj
  invFun := symEffToSymTwoGradMon.{w', v', u'}.obj
  left_inv := symTwoGradMon_left_inv.{w', v', u'}
  right_inv := symTwoGradMon_right_inv.{w', v', u'}

/-- Strict isomorphism of categories in `Cat` between `2-SymGradMon` and `SymEff`
(Proposition `symeff-sym2grad`, `arxivmain.tex` L1304–1321). -/
noncomputable def symTwoGradMonIsoSymEff :
    Cat.of (SymEGradMonCat.{0, v, u} pcmTwo.{0}) ≅ Cat.of SymStrictEffectfulCat.{v, u} where
  hom := symTwoGradMonToSymEff.{0, v, u}.toCatHom
  inv := symEffToSymTwoGradMon.{0, v, u}.toCatHom
  hom_inv_id := by
    ext : 1
    exact CategoryTheory.Functor.ext (fun C ↦ symTwoGradMon_left_inv C)
      fun _ _ M ↦ symTwoGradMon_map_comp_eq M
  inv_hom_id := by
    ext : 1
    exact CategoryTheory.Functor.ext (fun E ↦ symTwoGradMon_right_inv.{0, v, u} E)
      fun _ _ F ↦ symTwoGradMon_right_map_comp_eq.{0, v, u} F

/-! ### Coreflection `2-SymGradMon ↪ SymGradMonTop` (Proposition `coreflective2`) -/

/-- Full subcategory inclusion `i : 2-SymGradMon ⥤ SymGradMonTop`. -/
@[expose]
def symTwoGradMonInclusion :
    SymEGradMonCat.{w, v, u} pcmTwo.{w} ⥤ SymGradMonTop.{w, v, u} where
  obj C := ⟨pcmTwo.{w}, pcmTwoHasTopGrade.{w}, C.toSymGradedMonCat⟩
  map {_ _} M := ⟨twoGradMonInclusion.map M.toEGradMonHom, M.map_braiding⟩
  map_id _ := SymGradMonTopHom.ext (twoGradMonInclusion.map_id _)
  map_comp _ _ := SymGradMonTopHom.ext (twoGradMonInclusion.map_comp _ _)

@[simp]
theorem symTwoGradMonInclusion_obj_base (C : SymEGradMonCat.{w, v, u} pcmTwo.{w}) :
    (symTwoGradMonInclusion.obj C).base = pcmTwo.{w} := rfl

@[simp]
theorem symTwoGradMonInclusion_obj_topGrade (C : SymEGradMonCat.{w, v, u} pcmTwo.{w}) :
    (symTwoGradMonInclusion.obj C).topGrade = pcmTwoHasTopGrade.{w} := rfl

@[simp]
theorem symTwoGradMonInclusion_obj_fiber (C : SymEGradMonCat.{w, v, u} pcmTwo.{w}) :
    (symTwoGradMonInclusion.obj C).fiber = C.toSymGradedMonCat := rfl

@[simp]
theorem symTwoGradMonInclusion_obj_toGradMonTop (C : SymEGradMonCat.{w, v, u} pcmTwo.{w}) :
    (symTwoGradMonInclusion.obj C).toGradMonTop = twoGradMonInclusion.obj C.toEGradMonCat := rfl

@[simp]
theorem symTwoGradMonInclusion_map_toGradMonTopHom {C D : SymEGradMonCat.{w, v, u} pcmTwo.{w}}
    (M : C ⟶ D) :
    (symTwoGradMonInclusion.map M).toGradMonTopHom =
      twoGradMonInclusion.map M.toEGradMonHom := rfl

instance instFaithfulSymTwoGradMonInclusion : symTwoGradMonInclusion.{w, v, u}.Faithful where
  map_injective h :=
    SymEGradMonHom.ext
      (twoGradMonInclusion.map_injective (congrArg SymGradMonTopHom.toGradMonTopHom h))

instance instFullSymTwoGradMonInclusion : symTwoGradMonInclusion.{w, v, u}.Full where
  map_surjective {C D} P := by
    obtain ⟨m, hm⟩ := twoGradMonInclusion.map_surjective
      (X := C.toEGradMonCat) (Y := D.toEGradMonCat) P.toGradMonTopHom
    have hgr : m.toGradedMonHom = P.toGradedMonHom :=
      congrArg GradMonTopHom.toGradedMonHom hm
    refine ⟨⟨m, fun X Y ↦ ?_⟩, SymGradMonTopHom.ext hm⟩
    have hmap : HEq (m.mapHom pcmTwo.zero (C.toSymGradedMonCat.braiding X Y))
        (P.toGradedMonHom.mapHom pcmTwo.zero (C.toSymGradedMonCat.braiding X Y)) := by
      change HEq (m.toGradedMonHom.mapHom pcmTwo.zero (C.toSymGradedMonCat.braiding X Y))
        (P.toGradedMonHom.mapHom pcmTwo.zero (C.toSymGradedMonCat.braiding X Y))
      rw [hgr]
      exact HEq.rfl
    have hbr : HEq (D.toSymGradedMonCat.braiding (P.toGradedMonHom.objMap X)
          (P.toGradedMonHom.objMap Y))
        (D.toSymGradedMonCat.braiding (m.objMap X) (m.objMap Y)) := by
      change HEq (D.toSymGradedMonCat.braiding (P.toGradedMonHom.objMap X)
          (P.toGradedMonHom.objMap Y))
        (D.toSymGradedMonCat.braiding (m.toGradedMonHom.objMap X) (m.toGradedMonHom.objMap Y))
      rw [hgr]
    exact hmap.trans ((P.map_braiding X Y).trans hbr)

/-- Squashing coreflector `R : SymGradMonTop ⥤ 2-SymGradMon` sending `(E, ⊤, C)` to its pullback
along `pcmTwoToTop E ⊤ : 2 → E`, with `(RC)_0 = C_0` and `(RC)_1 = C_⊤`. -/
@[expose]
noncomputable def symSquashToTwoGradMon.{w', v', u'} :
    SymGradMonTop.{w', v', u'} ⥤ SymEGradMonCat.{w', v', u'} pcmTwo.{w'} where
  obj X := ⟨pullbackSymGradedMonCat (pcmTwoToTop X.base X.topGrade.top) X.fiber⟩
  map {X Y} F :=
    let φX := pcmTwoToTop X.base X.topGrade.top
    { toEGradMonHom := squashToTwoGradMon.map F.toGradMonTopHom
      map_braiding := fun A B ↦
        (Y.fiber.toGradedMonCat.castGrade_heq
          (gradeMap_pcmTwoToTop_apply F.toGradMonTopHom pcmTwo.zero) _).trans
          ((F.toGradedMonHom.mapHom_heq φX.map_zero rfl rfl
            (X.fiber.toGradedMonCat.castGrade_heq φX.map_zero.symm _)).trans
            ((F.map_braiding A B).trans
              (Y.fiber.toGradedMonCat.castGrade_heq
                (pcmTwoToTop Y.base Y.topGrade.top).map_zero.symm _).symm)) }
  map_id _ := SymEGradMonHom.ext (squashToTwoGradMon.map_id _)
  map_comp _ _ := SymEGradMonHom.ext (squashToTwoGradMon.map_comp _ _)

@[simp]
theorem symSquashToTwoGradMon_obj_toEGradMonCat (X : SymGradMonTop.{w, v, u}) :
    (symSquashToTwoGradMon.{w, v, u}.obj X).toEGradMonCat =
      squashToTwoGradMon.{w, v, u}.obj X.toGradMonTop := rfl

@[simp]
theorem symSquashToTwoGradMon_obj_zero_hom (X : SymGradMonTop.{w, v, u}) (A B : X.fiber.Obj) :
    (symSquashToTwoGradMon.{w, v, u}.obj X).toSymGradedMonCat.Hom pcmTwoZero.{w} A B =
      X.fiber.Hom X.base.zero A B := rfl

@[simp]
theorem symSquashToTwoGradMon_obj_one_hom (X : SymGradMonTop.{w, v, u}) (A B : X.fiber.Obj) :
    (symSquashToTwoGradMon.{w, v, u}.obj X).toSymGradedMonCat.Hom pcmTwoOne.{w} A B =
      X.fiber.Hom X.topGrade.top A B := rfl

@[simp]
theorem symSquashToTwoGradMon_map_toEGradMonHom {X Y : SymGradMonTop.{w, v, u}} (F : X ⟶ Y) :
    (symSquashToTwoGradMon.{w, v, u}.map F).toEGradMonHom =
      squashToTwoGradMon.{w, v, u}.map F.toGradMonTopHom := rfl

/-- Component `ε_X : i(R X) ⟶ X` of the counit of
`symTwoGradMonInclusion ⊣ symSquashToTwoGradMon`. -/
@[expose]
noncomputable def symSquashCounitApp (X : SymGradMonTop.{w, v, u}) :
    symTwoGradMonInclusion.obj (symSquashToTwoGradMon.obj X) ⟶ X where
  toGradMonTopHom := squashCounitApp X.toGradMonTop
  map_braiding A B :=
    X.fiber.toGradedMonCat.castGrade_heq (pcmTwoToTop X.base X.topGrade.top).map_zero.symm
      (X.fiber.braiding A B)

@[simp]
theorem symSquashCounitApp_toGradMonTopHom (X : SymGradMonTop.{w, v, u}) :
    (symSquashCounitApp X).toGradMonTopHom = squashCounitApp X.toGradMonTop := rfl

/-- Component `η_D : D ⟶ R(i D)` of the unit of
`symTwoGradMonInclusion ⊣ symSquashToTwoGradMon`. -/
@[expose]
noncomputable def symSquashUnitApp (D : SymEGradMonCat.{w, v, u} pcmTwo.{w}) :
    D ⟶ symSquashToTwoGradMon.obj (symTwoGradMonInclusion.obj D) where
  toEGradMonHom := squashUnitApp D.toEGradMonCat
  map_braiding _ _ :=
    (D.toSymGradedMonCat.toGradedMonCat.castGrade_heq
      (pcmTwoToTop_pcmTwoOne_apply pcmTwo.zero).symm _).trans
      (D.toSymGradedMonCat.toGradedMonCat.castGrade_heq
        (pcmTwoToTop pcmTwo.{w} pcmTwoOne.{w}).map_zero.symm _).symm

@[simp]
theorem symSquashUnitApp_toEGradMonHom (D : SymEGradMonCat.{w, v, u} pcmTwo.{w}) :
    (symSquashUnitApp D).toEGradMonHom = squashUnitApp D.toEGradMonCat := rfl

/-- Inverse morphism `R(i D) ⟶ D` witnessing that `symSquashUnitApp D` is an isomorphism. -/
@[expose]
noncomputable def symSquashUnitInvApp (D : SymEGradMonCat.{w, v, u} pcmTwo.{w}) :
    symSquashToTwoGradMon.obj (symTwoGradMonInclusion.obj D) ⟶ D where
  toEGradMonHom := squashUnitInvApp D.toEGradMonCat
  map_braiding _ _ :=
    (D.toSymGradedMonCat.toGradedMonCat.castGrade_heq
      (pcmTwoToTop_pcmTwoOne_apply pcmTwo.zero) _).trans
      (D.toSymGradedMonCat.toGradedMonCat.castGrade_heq
        (pcmTwoToTop pcmTwo.{w} pcmTwoOne.{w}).map_zero.symm _)

@[simp]
theorem symSquashUnitInvApp_toEGradMonHom (D : SymEGradMonCat.{w, v, u} pcmTwo.{w}) :
    (symSquashUnitInvApp D).toEGradMonHom = squashUnitInvApp D.toEGradMonCat := rfl

instance instIsIsoSymSquashUnitApp (D : SymEGradMonCat.{w, v, u} pcmTwo.{w}) :
    IsIso (symSquashUnitApp D) :=
  ⟨⟨symSquashUnitInvApp D,
    SymEGradMonHom.ext (EGradMonHom.ext (fun _ ↦ rfl) fun e {_ _} f ↦
      (D.toSymGradedMonCat.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply e) _).trans
        (D.toSymGradedMonCat.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply e).symm f)),
    SymEGradMonHom.ext (EGradMonHom.ext (fun _ ↦ rfl) fun e {_ _} f ↦
      (D.toSymGradedMonCat.toGradedMonCat.castGrade_heq
          (pcmTwoToTop_pcmTwoOne_apply e).symm _).trans
        (D.toSymGradedMonCat.toGradedMonCat.castGrade_heq (pcmTwoToTop_pcmTwoOne_apply e) f))⟩⟩

/-- Canonical lift `M̂ : D ⟶ R X` of a morphism `M : i D ⟶ X` in `SymGradMonTop`. -/
@[expose]
noncomputable def symSquashLift {D : SymEGradMonCat.{w, v, u} pcmTwo.{w}}
    {X : SymGradMonTop.{w, v, u}} (M : symTwoGradMonInclusion.obj D ⟶ X) :
    D ⟶ symSquashToTwoGradMon.obj X where
  toEGradMonHom := squashLift (D := D.toEGradMonCat) (X := X.toGradMonTop) M.toGradMonTopHom
  map_braiding A B :=
    (X.fiber.toGradedMonCat.castGrade_heq
      (DFunLike.congr_fun
        (gradMonTop_pcmTwo_gradeMap_eq (D := D.toEGradMonCat) (X := X.toGradMonTop)
          M.toGradMonTopHom)
        pcmTwo.zero) _).trans
      ((M.map_braiding A B).trans
        (X.fiber.toGradedMonCat.castGrade_heq
          (pcmTwoToTop X.base X.topGrade.top).map_zero.symm _).symm)

@[simp]
theorem symSquashLift_toEGradMonHom {D : SymEGradMonCat.{w, v, u} pcmTwo.{w}}
    {X : SymGradMonTop.{w, v, u}} (M : symTwoGradMonInclusion.obj D ⟶ X) :
    (symSquashLift M).toEGradMonHom =
      squashLift (D := D.toEGradMonCat) (X := X.toGradMonTop) M.toGradMonTopHom := rfl

/-- Factorization `i(M̂) ≫ ε_X = M` for the counit `ε_X : i(R X) ⟶ X`. -/
theorem symSquashLift_fac {D : SymEGradMonCat.{w, v, u} pcmTwo.{w}} {X : SymGradMonTop.{w, v, u}}
    (M : symTwoGradMonInclusion.obj D ⟶ X) :
    symTwoGradMonInclusion.map (symSquashLift M) ≫ symSquashCounitApp X = M :=
  SymGradMonTopHom.ext
    (squashLift_fac (D := D.toEGradMonCat) (X := X.toGradMonTop) M.toGradMonTopHom)

/-- Uniqueness of the lift `M̂ : D ⟶ R X` satisfying `i(N) ≫ ε_X = M`. -/
theorem symSquashLift_unique {D : SymEGradMonCat.{w, v, u} pcmTwo.{w}}
    {X : SymGradMonTop.{w, v, u}} (M : symTwoGradMonInclusion.obj D ⟶ X)
    (N : D ⟶ symSquashToTwoGradMon.obj X)
    (hN : symTwoGradMonInclusion.map N ≫ symSquashCounitApp X = M) :
    N = symSquashLift M :=
  SymEGradMonHom.ext
    (squashLift_unique (D := D.toEGradMonCat) (X := X.toGradMonTop) M.toGradMonTopHom
      N.toEGradMonHom (congrArg SymGradMonTopHom.toGradMonTopHom hN))

/-- Explicit universal property of the counit `ε_X : i(R X) ⟶ X` in `SymGradMonTop`
(Proposition `coreflective2`, `arxivmain.tex` L1323–1328). -/
theorem symCounit_universal {D : SymEGradMonCat.{w, v, u} pcmTwo.{w}}
    {X : SymGradMonTop.{w, v, u}} (M : symTwoGradMonInclusion.obj D ⟶ X) :
    ∃! N : D ⟶ symSquashToTwoGradMon.obj X,
      symTwoGradMonInclusion.map N ≫ symSquashCounitApp X = M :=
  ⟨symSquashLift M, symSquashLift_fac M, fun N hN ↦ symSquashLift_unique M N hN⟩

/-- Coreflection adjunction `symTwoGradMonInclusion ⊣ symSquashToTwoGradMon`
(Proposition `coreflective2`). -/
@[expose]
noncomputable def symTwoGradMonCoreflection.{w', v', u'} :
    symTwoGradMonInclusion.{w', v', u'} ⊣ symSquashToTwoGradMon.{w', v', u'} where
  unit :=
    { app := symSquashUnitApp
      naturality := fun {_ _} M ↦
        SymEGradMonHom.ext (twoGradMonCoreflection.unit.naturality M.toEGradMonHom) }
  counit :=
    { app := symSquashCounitApp
      naturality := fun {_ _} F ↦
        SymGradMonTopHom.ext (twoGradMonCoreflection.counit.naturality F.toGradMonTopHom) }
  left_triangle_components D :=
    SymGradMonTopHom.ext (twoGradMonCoreflection.left_triangle_components D.toEGradMonCat)
  right_triangle_components X :=
    SymEGradMonHom.ext (twoGradMonCoreflection.right_triangle_components X.toGradMonTop)

@[simp]
theorem symTwoGradMonCoreflection_unit_app (D : SymEGradMonCat.{w, v, u} pcmTwo.{w}) :
    symTwoGradMonCoreflection.{w, v, u}.unit.app D = symSquashUnitApp D := rfl

@[simp]
theorem symTwoGradMonCoreflection_counit_app (X : SymGradMonTop.{w, v, u}) :
    symTwoGradMonCoreflection.{w, v, u}.counit.app X = symSquashCounitApp X := rfl

/-- `symTwoGradMonInclusion : 2-SymGradMon ⥤ SymGradMonTop` is a coreflective subcategory
inclusion. -/
noncomputable instance instCoreflectiveSymTwoGradMonInclusion.{w', v', u'} :
    Coreflective symTwoGradMonInclusion.{w', v', u'} where
  R := symSquashToTwoGradMon.{w', v', u'}
  adj := symTwoGradMonCoreflection.{w', v', u'}

/-- Full and faithful inclusion `SymEff ⥤ SymGradMonTop` via
`SymEff ≌ 2-SymGradMon ↪ SymGradMonTop`. -/
@[expose]
noncomputable def symEffToGradMonTop.{w', v', u'} :
    SymStrictEffectfulCat.{v', u'} ⥤ SymGradMonTop.{w', v', u'} :=
  symEffToSymTwoGradMon.{w', v', u'} ⋙ symTwoGradMonInclusion.{w', v', u'}

@[simp]
theorem symEffToGradMonTop_obj_toGradMonTop (E : SymStrictEffectfulCat.{v, u}) :
    (symEffToGradMonTop.{w, v, u}.obj E).toGradMonTop =
      effToGradMonTop.{w, v, u}.obj E.toStrictEffectfulCat := rfl

@[simp]
theorem symEffToGradMonTop_map_toGradMonTopHom {E E' : SymStrictEffectfulCat.{v, u}}
    (F : E ⟶ E') :
    (symEffToGradMonTop.{w, v, u}.map F).toGradMonTopHom =
      effToGradMonTop.{w, v, u}.map F.toStrictEffectfulFunctor := rfl

/-- Coreflector `SymGradMonTop ⥤ SymEff` squashing any top-graded symmetric monoidal category
`(E, ⊤, C)` to the symmetric strict effectful category `(C_0, C_⊤, (-)_0^⊤)`. -/
@[expose]
noncomputable def squashToSymEff.{w', v', u'} :
    SymGradMonTop.{w', v', u'} ⥤ SymStrictEffectfulCat.{v', u'} :=
  symSquashToTwoGradMon.{w', v', u'} ⋙ symTwoGradMonToSymEff.{w', v', u'}

@[simp]
theorem squashToSymEff_obj_toStrictEffectfulCat (X : SymGradMonTop.{w, v, u}) :
    (squashToSymEff.{w, v, u}.obj X).toStrictEffectfulCat =
      squashToEff.{w, v, u}.obj X.toGradMonTop := rfl

@[simp]
theorem squashToSymEff_map_toStrictEffectfulFunctor {X Y : SymGradMonTop.{w, v, u}}
    (F : X ⟶ Y) :
    (squashToSymEff.{w, v, u}.map F).toStrictEffectfulFunctor =
      squashToEff.{w, v, u}.map F.toGradMonTopHom := rfl

/-- Composite coreflection adjunction `symEffToGradMonTop ⊣ squashToSymEff`
(Proposition `coreflective2`, `arxivmain.tex` L1323–1328). -/
noncomputable def symEffToGradMonTopCoreflection.{w', v', u'} :
    symEffToGradMonTop.{w', v', u'} ⊣ squashToSymEff.{w', v', u'} :=
  (symTwoGradMonEquivSymEff.{w', v', u'}.symm.toAdjunction).comp
    symTwoGradMonCoreflection.{w', v', u'}

instance instFaithfulSymEffToGradMonTop.{w', v', u'} :
    symEffToGradMonTop.{w', v', u'}.Faithful where
  map_injective h :=
    symTwoGradMonEquivSymEff.{w', v', u'}.symm.fullyFaithfulFunctor.map_injective
      (symTwoGradMonInclusion.{w', v', u'}.map_injective h)

instance instFullSymEffToGradMonTop.{w', v', u'} :
    symEffToGradMonTop.{w', v', u'}.Full where
  map_surjective g := by
    rcases symTwoGradMonInclusion.{w', v', u'}.map_surjective g with ⟨h₁, hh₁⟩
    rcases symTwoGradMonEquivSymEff.{w', v', u'}.symm.fullyFaithfulFunctor.map_surjective h₁
      with ⟨h₀, hh₀⟩
    refine ⟨h₀, ?_⟩
    have hh₀' : symEffToSymTwoGradMon.{w', v', u'}.map h₀ = h₁ := hh₀
    exact (congrArg symTwoGradMonInclusion.{w', v', u'}.map hh₀').trans hh₁

/-- `symEffToGradMonTop : SymEff ⥤ SymGradMonTop` is a coreflective subcategory inclusion. -/
noncomputable instance instCoreflectiveSymEffToGradMonTop.{w', v', u'} :
    Coreflective symEffToGradMonTop.{w', v', u'} where
  R := squashToSymEff.{w', v', u'}
  adj := symEffToGradMonTopCoreflection.{w', v', u'}

/-! ### Non-degenerate concrete instantiation -/

/-- The non-degenerate symmetric `2`-graded monoidal category induced by the `Bool`-stateful
Freyd category `finBoolStateFreydCat`. -/
noncomputable def finBoolStateSymTwoGradMonCat : SymEGradMonCat.{0, 0, 0} pcmTwo.{0} :=
  symEffToSymTwoGradMon.{0, 0, 0}.obj finBoolStateFreydCat.toSymStrictEffectfulCat

/-- Verification that `finBoolStateSymTwoGradMonCat` has a genuinely non-central grade-`1`
morphism and a non-surjective regrading `(-)_0^1`. -/
theorem finBoolStateSymTwoGradMonCat_nondegenerate :
    (∃ f : finBoolStateSymTwoGradMonCat.toSymGradedMonCat.Hom pcmTwoOne
        finBoolStateSymTwoGradMonCat.toSymGradedMonCat.tensorUnit
        finBoolStateSymTwoGradMonCat.toSymGradedMonCat.tensorUnit,
      ¬ (finBoolStateSymTwoGradMonCat.toSymGradedMonCat.fiberStrictPremonCat pcmTwoOne).IsCentral
          f) ∧
      (∃ f : finBoolStateSymTwoGradMonCat.toSymGradedMonCat.Hom pcmTwoOne
          finBoolStateSymTwoGradMonCat.toSymGradedMonCat.tensorUnit
          finBoolStateSymTwoGradMonCat.toSymGradedMonCat.tensorUnit,
        ∀ g : finBoolStateSymTwoGradMonCat.toSymGradedMonCat.Hom pcmTwoZero
            finBoolStateSymTwoGradMonCat.toSymGradedMonCat.tensorUnit
            finBoolStateSymTwoGradMonCat.toSymGradedMonCat.tensorUnit,
          finBoolStateSymTwoGradMonCat.toSymGradedMonCat.regrade
            (pcmTwo.zero_extLE pcmTwoOne) g ≠ f) := by
  have hr := symTwoGradMon_right_inv.{0, 0, 0} finBoolStateFreydCat.toSymStrictEffectfulCat
  have hsp :
      finBoolStateSymTwoGradMonCat.toSymGradedMonCat.fiberStrictPremonCat pcmTwoOne =
        finBoolStateFreydCat.toEffStrictPremonCat :=
    congrArg (fun E ↦ E.toStrictEffectfulCat.toEffStrictPremonCat) hr
  have hc_congr : ∀ {P Q : StrictPremonCat.{0, 0}} (hPQ : P = Q) {X Y : P.Obj}
      (u : P.str.Hom X Y) {X' Y' : Q.Obj} (u' : Q.str.Hom X' Y'),
      HEq X X' → HEq Y Y' → HEq u u' → P.IsCentral u → Q.IsCentral u' := by
    intro P Q hPQ X Y u X' Y' u' hX hY hu hc
    subst hPQ; cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hu; exact hc
  rcases finBoolState_not_isCentral with ⟨f, hf⟩
  have hf' : ∃ f' : finBoolStateSymTwoGradMonCat.toSymGradedMonCat.Hom pcmTwoOne
        finBoolStateSymTwoGradMonCat.toSymGradedMonCat.tensorUnit
        finBoolStateSymTwoGradMonCat.toSymGradedMonCat.tensorUnit,
      ¬ (finBoolStateSymTwoGradMonCat.toSymGradedMonCat.fiberStrictPremonCat pcmTwoOne).IsCentral
          f' :=
    ⟨f, fun hc ↦ hf (hc_congr hsp f f HEq.rfl HEq.rfl HEq.rfl hc)⟩
  rcases hf' with ⟨f', hf'⟩
  refine ⟨⟨f', hf'⟩, ⟨f', fun g hg ↦ hf' ?_⟩⟩
  rw [← hg]
  exact finBoolStateSymTwoGradMonCat.toSymGradedMonCat.regrade_zero_isCentral pcmTwoOne g

end Papers.arxiv_2603_16375

end
