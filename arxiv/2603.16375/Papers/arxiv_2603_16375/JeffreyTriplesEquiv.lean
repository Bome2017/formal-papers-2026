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

public import «Papers».arxiv_2603_16375.JeffreyTriples

/-!
# Equivalence and Isomorphism `3-CartGradMon ≅ JeffreyTriple`

Formalization of the Section 4.1c corollary (`arxivmain.tex` L1384–1388) of Matthew Earnshaw,
Chad Nester, and Mario Román, *Monoidal categories graded by partial commutative monoids*
(`arXiv:2603.16375`, v1), establishing the strict isomorphism of categories between cartesian
`3`-graded monoidal categories (`CartEGradMonCat pcmThree`) and Jeffrey triples (`JeffreyTriple`),
under standard Lean axioms.

## Main declarations

* `cartThreeGradMonToJeffreyTriple`: functor `3-CartGradMon ⥤ JeffreyTriple`.
* `threeFiberCat`, `threeRegrade`, `threeTensorHom`, `jeffreyTripleToThreeGradedMonCat`,
  `jeffreyTripleToCartThreeGradedMonCat`, `jeffreyTripleToCartThreeGradMon`: inverse functor
  `JeffreyTriple ⥤ 3-CartGradMon`.
* `cartThreeGradMon_left_inv`, `cartThreeGradMon_right_inv`, `cartThreeGradMon_map_comp_eq`,
  `cartThreeGradMon_right_map_comp_eq`: strict roundtrip object and morphism identities.
* `cartThreeGradMonEquivJeffreyTriple`, `cartThreeGradMonObjEquivJeffreyTriple`,
  `cartThreeGradMonIsoJeffreyTriple`: equivalence, object bijection, and strict isomorphism
  `3-CartGradMon ≅ JeffreyTriple` in `Cat`.

## Source correspondence

* `cartThreeGradMonToJeffreyTriple`..`cartThreeGradMonIsoJeffreyTriple`: Corollary
  (`arxivmain.tex` L1384–1388), combining Theorem `2-CartGradMon ≅ Freyd` with Example
  `\label{pcm3}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory

universe w v u

/-! ### Forward functor `3-CartGradMon ⥤ JeffreyTriple` -/

/-- Functor `3-CartGradMon ⥤ JeffreyTriple` sending a cartesian `pcmThree`-graded monoidal
category `C` to the Jeffrey triple `(C_0, C_1, C_2, (-)_0^1, (-)_1^2)`. -/
@[expose]
def cartThreeGradMonToJeffreyTriple.{w', v', u'} :
    CartEGradMonCat.{w', v', u'} pcmThree.{w'} ⥤ JeffreyTriple.{v', u'} where
  obj C := cartThreeGradMonObjToJeffreyTriple C.toCartGradedMonCat
  map {C D} M :=
    { objMap := M.objMap
      map_tensorUnit := M.map_tensorUnit
      map_tensorObj := M.map_tensorObj
      valMap := fun {_ _} f ↦ M.mapHom pcmThree.zero f
      valMap_id := fun X ↦ M.map_id pcmThree.zero X
      valMap_comp := fun f g ↦ M.map_comp pcmThree.zero f g
      map_valTensorHom := fun {X₁ Y₁ X₂ Y₂} f g ↦ by
        let G₁ := C.toCartGradedMonCat.toGradedMonCat
        let G₂ := D.toCartGradedMonCat.toGradedMonCat
        refine (M.toEGradMonHom.toGradedMonHom.mapHom_heq (pcmThree.add_zero_eq pcmThree.zero)
          rfl rfl (G₁.castGrade_heq (pcmThree.add_zero_eq pcmThree.zero) _)).trans ?_
        refine (M.map_tensorHom (pcmThree.orth_zero pcmThree.zero) f g).trans ?_
        exact (G₂.castGrade_heq (pcmThree.add_zero_eq pcmThree.zero) _).symm
      pureMap := fun {_ _} f ↦ M.mapHom pcmThreeOne f
      pureMap_id := fun X ↦ M.map_id pcmThreeOne X
      pureMap_comp := fun f g ↦ M.map_comp pcmThreeOne f g
      map_pureTensorHom := fun {X₁ Y₁ X₂ Y₂} f g ↦ by
        let G₁ := C.toCartGradedMonCat.toGradedMonCat
        let G₂ := D.toCartGradedMonCat.toGradedMonCat
        let h11 : pcmThree.{w'}.Orth pcmThreeOne.{w'} pcmThreeOne.{w'} :=
          (pcmThree.{w'}.orth_iff pcmThreeOne.{w'} pcmThreeOne.{w'}).mpr
            ⟨pcmThreeOne.{w'}, pcmThree_idemp_one.{w'}⟩
        let hadd := pcmThree.add_eq_of_add?_eq_some pcmThree_idemp_one.{w'}
        refine (M.toEGradMonHom.toGradedMonHom.mapHom_heq hadd rfl rfl
          (G₁.castGrade_heq hadd _)).trans ?_
        refine (M.map_tensorHom h11 f g).trans ?_
        exact (G₂.castGrade_heq hadd _).symm
      effMap := fun {_ _} f ↦ M.mapHom pcmThreeTwo f
      effMap_id := fun X ↦ M.map_id pcmThreeTwo X
      effMap_comp := fun f g ↦ M.map_comp pcmThreeTwo f g
      map_effWhiskerLeft := fun A {_ _} f ↦ by
        let G₁ := C.toCartGradedMonCat.toGradedMonCat
        let G₂ := D.toCartGradedMonCat.toGradedMonCat
        refine (M.toEGradMonHom.toGradedMonHom.mapHom_heq
          (pcmThree.zero_add_eq pcmThreeTwo.{w'}) rfl rfl
          (G₁.castGrade_heq (pcmThree.zero_add_eq pcmThreeTwo.{w'}) _)).trans ?_
        refine (M.map_tensorHom (pcmThree.zero_orth pcmThreeTwo.{w'}) (G₁.idZero A) f).trans ?_
        exact (G₂.tensorHom_heq rfl rfl rfl rfl rfl rfl
          (pcmThree.zero_orth pcmThreeTwo.{w'}) (pcmThree.zero_orth pcmThreeTwo.{w'})
          (heq_of_eq (M.map_id pcmThree.zero A)) HEq.rfl).trans
          (G₂.castGrade_heq (pcmThree.zero_add_eq pcmThreeTwo.{w'}) _).symm
      map_effWhiskerRight := fun {_ _} f A ↦ by
        let G₁ := C.toCartGradedMonCat.toGradedMonCat
        let G₂ := D.toCartGradedMonCat.toGradedMonCat
        refine (M.toEGradMonHom.toGradedMonHom.mapHom_heq
          (pcmThree.add_zero_eq pcmThreeTwo.{w'}) rfl rfl
          (G₁.castGrade_heq (pcmThree.add_zero_eq pcmThreeTwo.{w'}) _)).trans ?_
        refine (M.map_tensorHom (pcmThree.orth_zero pcmThreeTwo.{w'}) f (G₁.idZero A)).trans ?_
        exact (G₂.tensorHom_heq rfl rfl rfl rfl rfl rfl
          (pcmThree.orth_zero pcmThreeTwo.{w'}) (pcmThree.orth_zero pcmThreeTwo.{w'})
          HEq.rfl (heq_of_eq (M.map_id pcmThree.zero A))).trans
          (G₂.castGrade_heq (pcmThree.add_zero_eq pcmThreeTwo.{w'}) _).symm
      comm_jMap := fun f ↦ M.map_regrade (pcmThree.zero_extLE pcmThreeOne) f
      comm_kMap := fun f ↦ M.map_regrade pcmThree_one_extLE_two f }
  map_id _ := JeffreyTripleHom.ext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  map_comp _ _ := JeffreyTripleHom.ext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

@[simp]
theorem cartThreeGradMonToJeffreyTriple_obj (C : CartEGradMonCat.{w, v, u} pcmThree.{w}) :
    cartThreeGradMonToJeffreyTriple.{w, v, u}.obj C =
      cartThreeGradMonObjToJeffreyTriple C.toCartGradedMonCat := rfl

@[simp]
theorem cartThreeGradMonToJeffreyTriple_map_objMap
    {C D : CartEGradMonCat.{w, v, u} pcmThree.{w}} (M : C ⟶ D) (X : C.toCartGradedMonCat.Obj) :
    (cartThreeGradMonToJeffreyTriple.{w, v, u}.map M).objMap X = M.objMap X := rfl

/-! ### Inverse construction `JeffreyTriple ⥤ 3-CartGradMon` -/

/-- The grade-indexed fiber category (`0 ↦ T.valStr`, `1 ↦ T.pureStr`, `2 ↦ T.effStr`) of a
Jeffrey triple `T`. -/
@[instance_reducible, expose]
def threeFiberCat (T : JeffreyTriple.{v, u}) : pcmThree.{w} → Category.{v} T.Obj
  | ⟨⟨0, _⟩⟩ => T.valStr
  | ⟨⟨1, _⟩⟩ => T.pureStr
  | ⟨⟨2, _⟩⟩ => T.effStr
  | ⟨⟨n + 3, h⟩⟩ => False.elim (absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 n)))

/-- Regrading map `(-)_a^b` for `jeffreyTripleToThreeGradedMonCat T`, given by `J`, `K`, and
`K ∘ J`. -/
@[expose]
def threeRegrade (T : JeffreyTriple.{v, u}) :
    ∀ {a b : pcmThree.{w}}, pcmThree.extLE a b → ∀ {X Y : T.Obj},
      (threeFiberCat.{w, v, u} T a).Hom X Y → (threeFiberCat.{w, v, u} T b).Hom X Y
  | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _, _, _, f => f
  | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _, _, _, f => T.jMap f
  | ⟨⟨0, _⟩⟩, ⟨⟨2, _⟩⟩, _, _, _, f => T.kMap (T.jMap f)
  | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _, _, f => f
  | ⟨⟨1, _⟩⟩, ⟨⟨2, _⟩⟩, _, _, _, f => T.kMap f
  | ⟨⟨2, _⟩⟩, ⟨⟨2, _⟩⟩, _, _, _, f => f
  | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, h, _, _, _ => False.elim (pcmThree_not_extLE_one_zero h)
  | ⟨⟨2, _⟩⟩, ⟨⟨0, _⟩⟩, h, _, _, _ => False.elim (pcmThree_not_extLE_two_zero h)
  | ⟨⟨2, _⟩⟩, ⟨⟨1, _⟩⟩, h, _, _, _ => False.elim (pcmThree_not_extLE_two_one h)
  | ⟨⟨n + 3, h⟩⟩, _, _, _, _, _ => False.elim (absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 n)))
  | _, ⟨⟨n + 3, h⟩⟩, _, _, _, _ => False.elim (absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 n)))

/-- Partial graded monoidal product `⊗_{a, b}` on morphisms for
`jeffreyTripleToThreeGradedMonCat T`. -/
@[expose]
def threeTensorHom (T : JeffreyTriple.{v, u}) :
    ∀ {a b : pcmThree.{w}} (hab : pcmThree.Orth a b) {X Y X' Y' : T.Obj},
      (threeFiberCat.{w, v, u} T a).Hom X Y → (threeFiberCat.{w, v, u} T b).Hom X' Y' →
        (threeFiberCat.{w, v, u} T (pcmThree.add hab)).Hom (T.tensorObj X X') (T.tensorObj Y Y')
  | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _, _, _, _, _, f, g => T.valTensorHom f g
  | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _, _, _, _, _, f, g => T.pureTensorHom (T.jMap f) g
  | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, _, _, _, _, f, g => T.pureTensorHom f (T.jMap g)
  | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _, _, _, _, f, g => T.pureTensorHom f g
  | ⟨⟨0, _⟩⟩, ⟨⟨2, _⟩⟩, _, _, Y, X', _, f, g =>
    T.effStr.comp (T.effWhiskerRight (T.kMap (T.jMap f)) X') (T.effWhiskerLeft Y g)
  | ⟨⟨2, _⟩⟩, ⟨⟨0, _⟩⟩, _, X, _, _, Y', f, g =>
    T.effStr.comp (T.effWhiskerLeft X (T.kMap (T.jMap g))) (T.effWhiskerRight f Y')
  | ⟨⟨1, _⟩⟩, ⟨⟨2, _⟩⟩, _, _, Y, X', _, f, g =>
    T.effStr.comp (T.effWhiskerRight (T.kMap f) X') (T.effWhiskerLeft Y g)
  | ⟨⟨2, _⟩⟩, ⟨⟨1, _⟩⟩, _, X, _, _, Y', f, g =>
    T.effStr.comp (T.effWhiskerLeft X (T.kMap g)) (T.effWhiskerRight f Y')
  | ⟨⟨2, _⟩⟩, ⟨⟨2, _⟩⟩, hab, _, _, _, _, _, _ => False.elim (pcmThree_not_orth_two_two hab)
  | ⟨⟨n + 3, h⟩⟩, _, _, _, _, _, _, _, _ =>
    False.elim (absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 n)))
  | _, ⟨⟨n + 3, h⟩⟩, _, _, _, _, _, _, _ =>
    False.elim (absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 n)))

private theorem kMap_pureTensorHom_eq_01 (T : JeffreyTriple.{v, u}) {X Y X' Y' : T.Obj}
    (f : T.pureStr.Hom X Y) (g : T.pureStr.Hom X' Y') :
    T.kMap (T.pureTensorHom f g) =
      T.effStr.comp (T.effWhiskerRight (T.kMap f) X') (T.effWhiskerLeft Y (T.kMap g)) := by
  let _ := T.pureStr
  have h1 : T.pureTensorHom f g =
      T.pureTensorHom f (𝟙 X') ≫ T.pureTensorHom (𝟙 Y) g := by
    rw [← T.pureTensorHom_comp, Category.comp_id, Category.id_comp]
  rw [h1, T.kMap_comp, T.kMap_whiskerRight, T.kMap_whiskerLeft]

private theorem kMap_pureTensorHom_eq_10 (T : JeffreyTriple.{v, u}) {X Y X' Y' : T.Obj}
    (f : T.pureStr.Hom X Y) (g : T.pureStr.Hom X' Y') :
    T.kMap (T.pureTensorHom f g) =
      T.effStr.comp (T.effWhiskerLeft X (T.kMap g)) (T.effWhiskerRight (T.kMap f) Y') := by
  let _ := T.pureStr
  have h1 : T.pureTensorHom f g =
      T.pureTensorHom (𝟙 X) g ≫ T.pureTensorHom f (𝟙 Y') := by
    rw [← T.pureTensorHom_comp, Category.id_comp, Category.comp_id]
  rw [h1, T.kMap_comp, T.kMap_whiskerLeft, T.kMap_whiskerRight]

private theorem eff_heq_of_eqToHom {T : JeffreyTriple.{v, u}} {X₁ X₂ Y₁ Y₂ : T.Obj}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) {f : T.effStr.Hom X₁ Y₁} {g : T.effStr.Hom X₂ Y₂} :
    HEq f g ↔
      let _ := T.effStr
      eqToHom hx.symm ≫ f ≫ eqToHom hy = g := by
  let _ := T.effStr
  exact heq_iff_eqToHom_comp_eq hx hy f g

private theorem three_assoc_001 (T : JeffreyTriple.{v, u}) {X₁ Y₁ X₂ Y₂ X₃ Y₃ : T.Obj}
    (f : T.pureStr.Hom X₁ Y₁) (g : T.pureStr.Hom X₂ Y₂) (h : T.effStr.Hom X₃ Y₃) :
    HEq (T.effStr.comp (T.effWhiskerRight (T.kMap (T.pureTensorHom f g)) X₃)
        (T.effWhiskerLeft (T.tensorObj Y₁ Y₂) h))
      (T.effStr.comp (T.effWhiskerRight (T.kMap f) (T.tensorObj X₂ X₃))
        (T.effWhiskerLeft Y₁ (T.effStr.comp (T.effWhiskerRight (T.kMap g) X₃)
          (T.effWhiskerLeft Y₂ h)))) := by
  let _ := T.effStr
  let E := T.toPureEffSymStrictEffectfulCat
  have h1 : T.effWhiskerRight (T.kMap f) (T.tensorObj X₂ X₃) =
      eqToHom (T.tensor_assoc X₁ X₂ X₃).symm ≫
        T.effWhiskerRight (T.effWhiskerRight (T.kMap f) X₂) X₃ ≫
        eqToHom (T.tensor_assoc Y₁ X₂ X₃) :=
    E.toEffStrictPremonCat.whiskerRight_tensor_eq (T.kMap f) X₂ X₃
  have h2 : T.effWhiskerRight (T.effWhiskerLeft Y₁ (T.kMap g)) X₃ =
      eqToHom (T.tensor_assoc Y₁ X₂ X₃) ≫
        T.effWhiskerLeft Y₁ (T.effWhiskerRight (T.kMap g) X₃) ≫
        eqToHom (T.tensor_assoc Y₁ Y₂ X₃).symm :=
    E.toEffStrictPremonCat.whiskerLeft_whiskerRight_eq Y₁ (T.kMap g) X₃
  have h3 : T.effWhiskerLeft (T.tensorObj Y₁ Y₂) h =
      eqToHom (T.tensor_assoc Y₁ Y₂ X₃) ≫
        T.effWhiskerLeft Y₁ (T.effWhiskerLeft Y₂ h) ≫
        eqToHom (T.tensor_assoc Y₁ Y₂ Y₃).symm :=
    E.toEffStrictPremonCat.tensor_whiskerLeft_eq Y₁ Y₂ h
  refine (eff_heq_of_eqToHom (T.tensor_assoc X₁ X₂ X₃) (T.tensor_assoc Y₁ Y₂ Y₃)).mpr ?_
  change eqToHom (T.tensor_assoc X₁ X₂ X₃).symm ≫
      (T.effWhiskerRight (T.kMap (T.pureTensorHom f g)) X₃ ≫
        T.effWhiskerLeft (T.tensorObj Y₁ Y₂) h) ≫
      eqToHom (T.tensor_assoc Y₁ Y₂ Y₃) =
    T.effWhiskerRight (T.kMap f) (T.tensorObj X₂ X₃) ≫
      T.effWhiskerLeft Y₁ (T.effWhiskerRight (T.kMap g) X₃ ≫ T.effWhiskerLeft Y₂ h)
  rw [kMap_pureTensorHom_eq_01 T f g, T.effComp_whiskerRight, h1, h2, h3, T.effWhiskerLeft_comp]
  simp [Category.assoc]

private theorem three_assoc_010 (T : JeffreyTriple.{v, u}) {X₁ Y₁ X₂ Y₂ X₃ Y₃ : T.Obj}
    (f : T.pureStr.Hom X₁ Y₁) (g : T.effStr.Hom X₂ Y₂) (h : T.pureStr.Hom X₃ Y₃) :
    HEq (T.effStr.comp (T.effWhiskerLeft (T.tensorObj X₁ X₂) (T.kMap h))
        (T.effWhiskerRight (T.effStr.comp (T.effWhiskerRight (T.kMap f) X₂)
          (T.effWhiskerLeft Y₁ g)) Y₃))
      (T.effStr.comp (T.effWhiskerRight (T.kMap f) (T.tensorObj X₂ X₃))
        (T.effWhiskerLeft Y₁ (T.effStr.comp (T.effWhiskerLeft X₂ (T.kMap h))
          (T.effWhiskerRight g Y₃)))) := by
  let _ := T.effStr
  let E := T.toPureEffSymStrictEffectfulCat
  have h1 : T.effWhiskerLeft (T.tensorObj X₁ X₂) (T.kMap h) =
      eqToHom (T.tensor_assoc X₁ X₂ X₃) ≫
        T.effWhiskerLeft X₁ (T.effWhiskerLeft X₂ (T.kMap h)) ≫
        eqToHom (T.tensor_assoc X₁ X₂ Y₃).symm :=
    E.toEffStrictPremonCat.tensor_whiskerLeft_eq X₁ X₂ (T.kMap h)
  have h2 : T.effWhiskerRight (T.effWhiskerRight (T.kMap f) X₂) Y₃ =
      eqToHom (T.tensor_assoc X₁ X₂ Y₃) ≫
        T.effWhiskerRight (T.kMap f) (T.tensorObj X₂ Y₃) ≫
        eqToHom (T.tensor_assoc Y₁ X₂ Y₃).symm :=
    eqToHom_comp_eq_of_heq'' (T.tensor_assoc X₁ X₂ Y₃) (T.tensor_assoc Y₁ X₂ Y₃)
      (T.effWhiskerRight_tensor (T.kMap f) X₂ Y₃).symm
  have h3 : T.effWhiskerRight (T.effWhiskerLeft Y₁ g) Y₃ =
      eqToHom (T.tensor_assoc Y₁ X₂ Y₃) ≫
        T.effWhiskerLeft Y₁ (T.effWhiskerRight g Y₃) ≫
        eqToHom (T.tensor_assoc Y₁ Y₂ Y₃).symm :=
    E.toEffStrictPremonCat.whiskerLeft_whiskerRight_eq Y₁ g Y₃
  have hcent := T.kMap_central_left f (T.effWhiskerLeft X₂ (T.kMap h))
  refine (eff_heq_of_eqToHom (T.tensor_assoc X₁ X₂ X₃) (T.tensor_assoc Y₁ Y₂ Y₃)).mpr ?_
  change eqToHom (T.tensor_assoc X₁ X₂ X₃).symm ≫
      (T.effWhiskerLeft (T.tensorObj X₁ X₂) (T.kMap h) ≫
        T.effWhiskerRight (T.effWhiskerRight (T.kMap f) X₂ ≫ T.effWhiskerLeft Y₁ g) Y₃) ≫
      eqToHom (T.tensor_assoc Y₁ Y₂ Y₃) =
    T.effWhiskerRight (T.kMap f) (T.tensorObj X₂ X₃) ≫
      T.effWhiskerLeft Y₁ (T.effWhiskerLeft X₂ (T.kMap h) ≫ T.effWhiskerRight g Y₃)
  rw [T.effComp_whiskerRight, h1, h2, h3, T.effWhiskerLeft_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rw [← Category.assoc (T.effWhiskerLeft X₁ (T.effWhiskerLeft X₂ (T.kMap h))), hcent,
    Category.assoc]

private theorem three_assoc_100 (T : JeffreyTriple.{v, u}) {X₁ Y₁ X₂ Y₂ X₃ Y₃ : T.Obj}
    (f : T.effStr.Hom X₁ Y₁) (g : T.pureStr.Hom X₂ Y₂) (h : T.pureStr.Hom X₃ Y₃) :
    HEq (T.effStr.comp (T.effWhiskerLeft (T.tensorObj X₁ X₂) (T.kMap h))
        (T.effWhiskerRight (T.effStr.comp (T.effWhiskerLeft X₁ (T.kMap g))
          (T.effWhiskerRight f Y₂)) Y₃))
      (T.effStr.comp (T.effWhiskerLeft X₁ (T.kMap (T.pureTensorHom g h)))
        (T.effWhiskerRight f (T.tensorObj Y₂ Y₃))) := by
  let _ := T.effStr
  let E := T.toPureEffSymStrictEffectfulCat
  have h1 : T.effWhiskerLeft (T.tensorObj X₁ X₂) (T.kMap h) =
      eqToHom (T.tensor_assoc X₁ X₂ X₃) ≫
        T.effWhiskerLeft X₁ (T.effWhiskerLeft X₂ (T.kMap h)) ≫
        eqToHom (T.tensor_assoc X₁ X₂ Y₃).symm :=
    E.toEffStrictPremonCat.tensor_whiskerLeft_eq X₁ X₂ (T.kMap h)
  have h2 : T.effWhiskerRight (T.effWhiskerLeft X₁ (T.kMap g)) Y₃ =
      eqToHom (T.tensor_assoc X₁ X₂ Y₃) ≫
        T.effWhiskerLeft X₁ (T.effWhiskerRight (T.kMap g) Y₃) ≫
        eqToHom (T.tensor_assoc X₁ Y₂ Y₃).symm :=
    E.toEffStrictPremonCat.whiskerLeft_whiskerRight_eq X₁ (T.kMap g) Y₃
  have h3 : T.effWhiskerRight f (T.tensorObj Y₂ Y₃) =
      eqToHom (T.tensor_assoc X₁ Y₂ Y₃).symm ≫
        T.effWhiskerRight (T.effWhiskerRight f Y₂) Y₃ ≫
        eqToHom (T.tensor_assoc Y₁ Y₂ Y₃) :=
    E.toEffStrictPremonCat.whiskerRight_tensor_eq f Y₂ Y₃
  refine (eff_heq_of_eqToHom (T.tensor_assoc X₁ X₂ X₃) (T.tensor_assoc Y₁ Y₂ Y₃)).mpr ?_
  change eqToHom (T.tensor_assoc X₁ X₂ X₃).symm ≫
      (T.effWhiskerLeft (T.tensorObj X₁ X₂) (T.kMap h) ≫
        T.effWhiskerRight (T.effWhiskerLeft X₁ (T.kMap g) ≫ T.effWhiskerRight f Y₂) Y₃) ≫
      eqToHom (T.tensor_assoc Y₁ Y₂ Y₃) =
    T.effWhiskerLeft X₁ (T.kMap (T.pureTensorHom g h)) ≫
      T.effWhiskerRight f (T.tensorObj Y₂ Y₃)
  rw [kMap_pureTensorHom_eq_10 T g h, T.effWhiskerLeft_comp, T.effComp_whiskerRight, h1, h2, h3]
  simp [Category.assoc]

private theorem three_comp_02 (T : JeffreyTriple.{v, u}) {X Y Z X' Y' Z' : T.Obj}
    (f : T.pureStr.Hom X Y) (h : T.pureStr.Hom Y Z)
    (g : T.effStr.Hom X' Y') (k : T.effStr.Hom Y' Z') :
    T.effStr.comp (T.effWhiskerRight (T.kMap (T.pureStr.comp f h)) X')
        (T.effWhiskerLeft Z (T.effStr.comp g k)) =
      T.effStr.comp
        (T.effStr.comp (T.effWhiskerRight (T.kMap f) X') (T.effWhiskerLeft Y g))
        (T.effStr.comp (T.effWhiskerRight (T.kMap h) Y') (T.effWhiskerLeft Z k)) := by
  let _ := T.effStr
  change T.effWhiskerRight (T.kMap (T.pureStr.comp f h)) X' ≫ T.effWhiskerLeft Z (g ≫ k) =
    (T.effWhiskerRight (T.kMap f) X' ≫ T.effWhiskerLeft Y g) ≫
      (T.effWhiskerRight (T.kMap h) Y' ≫ T.effWhiskerLeft Z k)
  rw [T.kMap_comp, T.effComp_whiskerRight, T.effWhiskerLeft_comp, Category.assoc,
    ← Category.assoc (T.effWhiskerRight (T.kMap h) X'), ← T.kMap_central_left h g]
  simp [Category.assoc]

private theorem three_comp_20 (T : JeffreyTriple.{v, u}) {X Y Z X' Y' Z' : T.Obj}
    (f : T.effStr.Hom X Y) (h : T.effStr.Hom Y Z)
    (g : T.pureStr.Hom X' Y') (k : T.pureStr.Hom Y' Z') :
    T.effStr.comp (T.effWhiskerLeft X (T.kMap (T.pureStr.comp g k)))
        (T.effWhiskerRight (T.effStr.comp f h) Z') =
      T.effStr.comp
        (T.effStr.comp (T.effWhiskerLeft X (T.kMap g)) (T.effWhiskerRight f Y'))
        (T.effStr.comp (T.effWhiskerLeft Y (T.kMap k)) (T.effWhiskerRight h Z')) := by
  let _ := T.effStr
  change T.effWhiskerLeft X (T.kMap (T.pureStr.comp g k)) ≫ T.effWhiskerRight (f ≫ h) Z' =
    (T.effWhiskerLeft X (T.kMap g) ≫ T.effWhiskerRight f Y') ≫
      (T.effWhiskerLeft Y (T.kMap k) ≫ T.effWhiskerRight h Z')
  rw [T.kMap_comp, T.effWhiskerLeft_comp, T.effComp_whiskerRight, Category.assoc,
    ← Category.assoc (T.effWhiskerLeft X (T.kMap k)), ← T.kMap_central_right k f]
  simp [Category.assoc]

private theorem three_braiding_02 (T : JeffreyTriple.{v, u}) {X Y X' Y' : T.Obj}
    (f : T.pureStr.Hom X Y) (g : T.effStr.Hom X' Y') :
    T.effStr.comp
        (T.effStr.comp (T.effWhiskerRight (T.kMap f) X') (T.effWhiskerLeft Y g))
        (T.effBraiding Y Y') =
      T.effStr.comp (T.effBraiding X X')
        (T.effStr.comp (T.effWhiskerLeft X' (T.kMap f)) (T.effWhiskerRight g Y)) := by
  let _ := T.effStr
  calc
    (T.effWhiskerRight (T.kMap f) X' ≫ T.effWhiskerLeft Y g) ≫ T.effBraiding Y Y'
      = T.effWhiskerRight (T.kMap f) X' ≫ (T.effWhiskerLeft Y g ≫ T.effBraiding Y Y') :=
        Category.assoc _ _ _
    _ = T.effWhiskerRight (T.kMap f) X' ≫ (T.effBraiding Y X' ≫ T.effWhiskerRight g Y) :=
        congrArg (T.effWhiskerRight (T.kMap f) X' ≫ ·) (T.effBraiding_naturality_right Y g)
    _ = (T.effWhiskerRight (T.kMap f) X' ≫ T.effBraiding Y X') ≫ T.effWhiskerRight g Y :=
        (Category.assoc _ _ _).symm
    _ = (T.effBraiding X X' ≫ T.effWhiskerLeft X' (T.kMap f)) ≫ T.effWhiskerRight g Y :=
        congrArg (· ≫ T.effWhiskerRight g Y) (T.effBraiding_naturality_left (T.kMap f) X')
    _ = T.effBraiding X X' ≫ (T.effWhiskerLeft X' (T.kMap f) ≫ T.effWhiskerRight g Y) :=
        Category.assoc _ _ _

private theorem three_braiding_20 (T : JeffreyTriple.{v, u}) {X Y X' Y' : T.Obj}
    (f : T.effStr.Hom X Y) (g : T.pureStr.Hom X' Y') :
    T.effStr.comp
        (T.effStr.comp (T.effWhiskerLeft X (T.kMap g)) (T.effWhiskerRight f Y'))
        (T.effBraiding Y Y') =
      T.effStr.comp (T.effBraiding X X')
        (T.effStr.comp (T.effWhiskerRight (T.kMap g) X) (T.effWhiskerLeft Y' f)) := by
  let _ := T.effStr
  calc
    (T.effWhiskerLeft X (T.kMap g) ≫ T.effWhiskerRight f Y') ≫ T.effBraiding Y Y'
      = T.effWhiskerLeft X (T.kMap g) ≫ (T.effWhiskerRight f Y' ≫ T.effBraiding Y Y') :=
        Category.assoc _ _ _
    _ = T.effWhiskerLeft X (T.kMap g) ≫ (T.effBraiding X Y' ≫ T.effWhiskerLeft Y' f) :=
        congrArg (T.effWhiskerLeft X (T.kMap g) ≫ ·) (T.effBraiding_naturality_left f Y')
    _ = (T.effWhiskerLeft X (T.kMap g) ≫ T.effBraiding X Y') ≫ T.effWhiskerLeft Y' f :=
        (Category.assoc _ _ _).symm
    _ = (T.effBraiding X X' ≫ T.effWhiskerRight (T.kMap g) X) ≫ T.effWhiskerLeft Y' f :=
        congrArg (· ≫ T.effWhiskerLeft Y' f) (T.effBraiding_naturality_right X (T.kMap g))
    _ = T.effBraiding X X' ≫ (T.effWhiskerRight (T.kMap g) X ≫ T.effWhiskerLeft Y' f) :=
        Category.assoc _ _ _

/-- Underlying `pcmThree`-graded monoidal category constructed from a Jeffrey triple
`T = (V, S, C, J, K)`. -/
@[expose]
def jeffreyTripleToThreeGradedMonCat.{w', v', u'} (T : JeffreyTriple.{v', u'}) :
    GradedMonCat.{w', v', u'} pcmThree.{w'} where
  Obj := T.Obj
  tensorObj := T.tensorObj
  tensorUnit := T.tensorUnit
  tensor_assoc := T.tensor_assoc
  unit_tensor := T.unit_tensor
  tensor_unit := T.tensor_unit
  fiberCat := threeFiberCat.{w', v', u'} T
  regrade := threeRegrade.{w', v', u'} T
  regrade_id {a b} h X := by
    rcases a with ⟨⟨_ | _ | _ | _, ha⟩⟩ <;> rcases b with ⟨⟨_ | _ | _ | _, hb⟩⟩
    all_goals first
      | omega
      | exact False.elim (pcmThree_not_extLE_one_zero ‹_›)
      | exact False.elim (pcmThree_not_extLE_two_zero ‹_›)
      | exact False.elim (pcmThree_not_extLE_two_one ‹_›)
      | rfl
      | exact T.jMap_id X
      | exact T.kMap_id X
      | exact (congrArg T.kMap (T.jMap_id X)).trans (T.kMap_id X)
  regrade_comp {a b} h {X Y Z} f g := by
    rcases a with ⟨⟨_ | _ | _ | _, ha⟩⟩ <;> rcases b with ⟨⟨_ | _ | _ | _, hb⟩⟩
    all_goals first
      | omega
      | exact False.elim (pcmThree_not_extLE_one_zero ‹_›)
      | exact False.elim (pcmThree_not_extLE_two_zero ‹_›)
      | exact False.elim (pcmThree_not_extLE_two_one ‹_›)
      | rfl
      | exact T.jMap_comp f g
      | exact T.kMap_comp f g
      | exact (congrArg T.kMap (T.jMap_comp f g)).trans (T.kMap_comp _ _)
  tensorHom := threeTensorHom.{w', v', u'} T
  regrade_refl {a} {_ _} _ := by
    rcases a with ⟨⟨_ | _ | _ | _, ha⟩⟩
    all_goals first | omega | rfl
  regrade_regrade {a b c} hab hbc {_ _} _ := by
    rcases a with ⟨⟨_ | _ | _ | _, ha⟩⟩ <;>
      rcases b with ⟨⟨_ | _ | _ | _, hb⟩⟩ <;>
      rcases c with ⟨⟨_ | _ | _ | _, hc⟩⟩
    all_goals first
      | omega
      | exact False.elim (pcmThree_not_extLE_one_zero ‹_›)
      | exact False.elim (pcmThree_not_extLE_two_zero ‹_›)
      | exact False.elim (pcmThree_not_extLE_two_one ‹_›)
      | rfl
  regrade_tensorHom {a b c d} hab hcd hac hbd {X Y X' Y'} f g := by
    rcases a with ⟨⟨_ | _ | _ | _, ha⟩⟩ <;> rcases b with ⟨⟨_ | _ | _ | _, hb⟩⟩ <;>
      rcases c with ⟨⟨_ | _ | _ | _, hc⟩⟩ <;> rcases d with ⟨⟨_ | _ | _ | _, hd⟩⟩
    all_goals first
      | omega
      | exact False.elim (pcmThree_not_extLE_one_zero ‹_›)
      | exact False.elim (pcmThree_not_extLE_two_zero ‹_›)
      | exact False.elim (pcmThree_not_extLE_two_one ‹_›)
      | exact False.elim (pcmThree_not_orth_two_two ‹_›)
      | rfl
      | exact T.jMap_tensorHom f g
      | exact kMap_pureTensorHom_eq_01 T _ _
      | exact kMap_pureTensorHom_eq_10 T _ _
      | exact (congrArg T.kMap (T.jMap_tensorHom f g)).trans (kMap_pureTensorHom_eq_01 T _ _)
      | exact (congrArg T.kMap (T.jMap_tensorHom f g)).trans (kMap_pureTensorHom_eq_10 T _ _)
  tensorHom_unit_right {a X Y} f := by
    rcases a with ⟨⟨_ | _ | _ | _, ha⟩⟩
    · exact T.valTensorHom_unit_right f
    · change HEq (T.pureTensorHom f (T.jMap (T.valStr.id T.tensorUnit))) f
      rw [T.jMap_id]
      exact T.pureTensorHom_unit_right f
    · let _ := T.effStr
      change HEq (T.effWhiskerLeft X (T.kMap (T.jMap (T.valStr.id T.tensorUnit))) ≫
        T.effWhiskerRight f T.tensorUnit) f
      rw [T.jMap_id, T.kMap_id, T.effWhiskerLeft_id, Category.id_comp]
      exact T.effWhiskerRight_unit f
    · omega
  tensorHom_unit_left {a X Y} f := by
    rcases a with ⟨⟨_ | _ | _ | _, ha⟩⟩
    · exact T.valTensorHom_unit_left f
    · change HEq (T.pureTensorHom (T.jMap (T.valStr.id T.tensorUnit)) f) f
      rw [T.jMap_id]
      exact T.pureTensorHom_unit_left f
    · let _ := T.effStr
      change HEq (T.effWhiskerRight (T.kMap (T.jMap (T.valStr.id T.tensorUnit))) X ≫
        T.effWhiskerLeft T.tensorUnit f) f
      rw [T.jMap_id, T.kMap_id, T.effId_whiskerRight, Category.id_comp]
      exact T.effUnit_whiskerLeft f
    · omega
  tensorHom_assoc {a b c} hab hab_c {X₁ Y₁ X₂ Y₂ X₃ Y₃} f g h := by
    rcases a with ⟨⟨_ | _ | _ | _, ha⟩⟩ <;> rcases b with ⟨⟨_ | _ | _ | _, hb⟩⟩ <;>
      rcases c with ⟨⟨_ | _ | _ | _, hc⟩⟩
    · exact T.valTensorHom_assoc f g h
    · have hj : T.jMap (T.valTensorHom (f : T.valStr.Hom X₁ Y₁) (g : T.valStr.Hom X₂ Y₂)) =
          T.pureTensorHom (T.jMap f) (T.jMap g) := T.jMap_tensorHom f g
      exact (heq_of_eq (congrArg (fun u ↦ T.pureTensorHom u h) hj)).trans
        (T.pureTensorHom_assoc (T.jMap f) (T.jMap g) h)
    · let _ := T.effStr
      have hj : T.jMap (T.valTensorHom (f : T.valStr.Hom X₁ Y₁) (g : T.valStr.Hom X₂ Y₂)) =
          T.pureTensorHom (T.jMap f) (T.jMap g) := T.jMap_tensorHom f g
      exact (heq_of_eq (congrArg
        (fun u ↦ T.effWhiskerRight (T.kMap u) X₃ ≫ T.effWhiskerLeft (T.tensorObj Y₁ Y₂) h)
        hj)).trans (three_assoc_001 T (T.jMap f) (T.jMap g) h)
    · omega
    · exact T.pureTensorHom_assoc (T.jMap f) g (T.jMap h)
    · exact T.pureTensorHom_assoc (T.jMap f) g h
    · exact three_assoc_001 T (T.jMap f) g h
    · omega
    · exact three_assoc_010 T (T.jMap f) g (T.jMap h)
    · exact three_assoc_010 T (T.jMap f) g h
    · exact False.elim (pcmThree_not_orth_two_two hab_c)
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hj : T.jMap (T.valTensorHom (g : T.valStr.Hom X₂ Y₂) (h : T.valStr.Hom X₃ Y₃)) =
          T.pureTensorHom (T.jMap g) (T.jMap h) := T.jMap_tensorHom g h
      exact (T.pureTensorHom_assoc f (T.jMap g) (T.jMap h)).trans
        (heq_of_eq (congrArg (T.pureTensorHom f) hj.symm))
    · exact T.pureTensorHom_assoc f (T.jMap g) h
    · exact three_assoc_001 T f (T.jMap g) h
    · omega
    · exact T.pureTensorHom_assoc f g (T.jMap h)
    · exact T.pureTensorHom_assoc f g h
    · exact three_assoc_001 T f g h
    · omega
    · exact three_assoc_010 T f g (T.jMap h)
    · exact three_assoc_010 T f g h
    · exact False.elim (pcmThree_not_orth_two_two hab_c)
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hj : T.jMap (T.valTensorHom (g : T.valStr.Hom X₂ Y₂) (h : T.valStr.Hom X₃ Y₃)) =
          T.pureTensorHom (T.jMap g) (T.jMap h) := T.jMap_tensorHom g h
      exact (three_assoc_100 T f (T.jMap g) (T.jMap h)).trans
        (heq_of_eq (congrArg
          (fun u ↦ T.effStr.comp (T.effWhiskerLeft X₁ (T.kMap u))
            (T.effWhiskerRight f (T.tensorObj Y₂ Y₃))) hj.symm))
    · exact three_assoc_100 T f (T.jMap g) h
    · exact False.elim (pcmThree_not_orth_two_two hab_c)
    · omega
    · exact three_assoc_100 T f g (T.jMap h)
    · exact three_assoc_100 T f g h
    · exact False.elim (pcmThree_not_orth_two_two hab_c)
    · omega
    · exact False.elim (pcmThree_not_orth_two_two hab)
    · exact False.elim (pcmThree_not_orth_two_two hab)
    · exact False.elim (pcmThree_not_orth_two_two hab)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  tensorHom_idZero X Y := heq_of_eq (T.valTensorHom_id_id X Y)
  tensorHom_comp {a b} hab {X Y Z X' Y' Z'} f h g k := by
    rcases a with ⟨⟨_ | _ | _ | _, ha⟩⟩ <;> rcases b with ⟨⟨_ | _ | _ | _, hb⟩⟩
    · exact T.valTensorHom_comp f h g k
    · have hj : T.jMap (T.valStr.comp (f : T.valStr.Hom X Y) (h : T.valStr.Hom Y Z)) =
          T.pureStr.comp (T.jMap f) (T.jMap h) := T.jMap_comp f h
      exact (congrArg (fun u ↦ T.pureTensorHom u (T.pureStr.comp g k)) hj).trans
        (T.pureTensorHom_comp (T.jMap f) (T.jMap h) g k)
    · have hj : T.jMap (T.valStr.comp (f : T.valStr.Hom X Y) (h : T.valStr.Hom Y Z)) =
          T.pureStr.comp (T.jMap f) (T.jMap h) := T.jMap_comp f h
      exact (congrArg (fun u ↦ T.effStr.comp
          (T.effWhiskerRight (T.kMap u) X') (T.effWhiskerLeft Z (T.effStr.comp g k)))
        hj).trans (three_comp_02 T (T.jMap f) (T.jMap h) g k)
    · omega
    · have hj : T.jMap (T.valStr.comp (g : T.valStr.Hom X' Y') (k : T.valStr.Hom Y' Z')) =
          T.pureStr.comp (T.jMap g) (T.jMap k) := T.jMap_comp g k
      exact (congrArg (fun u ↦ T.pureTensorHom (T.pureStr.comp f h) u) hj).trans
        (T.pureTensorHom_comp f h (T.jMap g) (T.jMap k))
    · exact T.pureTensorHom_comp f h g k
    · exact three_comp_02 T f h g k
    · omega
    · have hj : T.jMap (T.valStr.comp (g : T.valStr.Hom X' Y') (k : T.valStr.Hom Y' Z')) =
          T.pureStr.comp (T.jMap g) (T.jMap k) := T.jMap_comp g k
      exact (congrArg (fun u ↦ T.effStr.comp
          (T.effWhiskerLeft X (T.kMap u)) (T.effWhiskerRight (T.effStr.comp f h) Z'))
        hj).trans (three_comp_20 T f h (T.jMap g) (T.jMap k))
    · exact three_comp_20 T f h g k
    · exact False.elim (pcmThree_not_orth_two_two hab)
    · omega
    · omega
    · omega
    · omega
    · omega

/-- Underlying cartesian `pcmThree`-graded monoidal category constructed from a Jeffrey triple
`T = (V, S, C, J, K)`. -/
@[expose]
def jeffreyTripleToCartThreeGradedMonCat.{w', v', u'} (T : JeffreyTriple.{v', u'}) :
    CartGradedMonCat.{w', v', u'} pcmThree.{w'} :=
  let G := jeffreyTripleToThreeGradedMonCat.{w', v', u'} T
  CartGradedMonCat.ofZeroCart G T.isTerminalUnit T.fst T.snd
    (fun (X Y : T.Obj) ↦ by
      let _ := T.valStr
      have hc : G.castGrade (pcmThree.add_zero_eq pcmThree.zero)
            (T.valTensorHom (T.valStr.id X) (T.isTerminalUnit.from Y)) =
          T.valTensorHom (T.valStr.id X) (T.isTerminalUnit.from Y) :=
        eq_of_heq (G.castGrade_heq (pcmThree.add_zero_eq pcmThree.zero) _)
      change T.fst X Y =
        T.valStr.comp
          (G.castGrade (pcmThree.add_zero_eq pcmThree.zero)
            (T.valTensorHom (T.valStr.id X) (T.isTerminalUnit.from Y)))
          (@eqToHom T.Obj T.valStr.toCategoryStruct _ _ (T.tensor_unit X))
      rw [hc]
      exact T.fst_def X Y)
    (fun (X Y : T.Obj) ↦ by
      let _ := T.valStr
      have hc : G.castGrade (pcmThree.add_zero_eq pcmThree.zero)
            (T.valTensorHom (T.isTerminalUnit.from X) (T.valStr.id Y)) =
          T.valTensorHom (T.isTerminalUnit.from X) (T.valStr.id Y) :=
        eq_of_heq (G.castGrade_heq (pcmThree.add_zero_eq pcmThree.zero) _)
      change T.snd X Y =
        T.valStr.comp
          (G.castGrade (pcmThree.add_zero_eq pcmThree.zero)
            (T.valTensorHom (T.isTerminalUnit.from X) (T.valStr.id Y)))
          (@eqToHom T.Obj T.valStr.toCategoryStruct _ _ (T.unit_tensor Y))
      rw [hc]
      exact T.snd_def X Y)
    T.isBinaryProduct
    (fun {a b} hab {X Y X' Y'} f g ↦ by
      let _ := T.valStr
      dsimp only [CartStrictMonCat.lift]
      have hj : ∀ A B : T.Obj,
          T.jMap ((T.isBinaryProduct B A).lift (Limits.BinaryFan.mk (T.snd A B) (T.fst A B))) =
            T.pureBraiding A B := T.jMap_braiding
      have hk : ∀ A B : T.Obj,
          T.kMap (T.jMap
            ((T.isBinaryProduct B A).lift (Limits.BinaryFan.mk (T.snd A B) (T.fst A B)))) =
            T.effBraiding A B := fun A B ↦ (congrArg T.kMap (hj A B)).trans (T.kMap_braiding A B)
      rcases a with ⟨⟨_ | _ | _ | _, ha⟩⟩ <;> rcases b with ⟨⟨_ | _ | _ | _, hb⟩⟩
      · have hc : G.castGrade (pcmThree.add_comm_eq hab).symm (T.valTensorHom g f) =
            T.valTensorHom g f :=
          eq_of_heq (G.castGrade_heq (pcmThree.add_comm_eq hab).symm _)
        change T.valStr.comp (T.valTensorHom f g) _ =
          T.valStr.comp _ (G.castGrade (pcmThree.add_comm_eq hab).symm (T.valTensorHom g f))
        rw [hc]
        exact T.toValCartStrictMonCat.toSymStrictMonCat.braiding_naturality f g
      · exact (congrArg (T.pureStr.comp (T.pureTensorHom (T.jMap f) g)) (hj Y Y')).trans
          ((T.pureBraiding_naturality (T.jMap f) g).trans
            (congr (congrArg T.pureStr.comp (hj X X').symm)
              (eq_of_heq (G.castGrade_heq (pcmThree.add_comm_eq hab).symm
                (G.tensorHom (pcmThree.orth_comm hab) g f))).symm))
      · exact (congrArg (T.effStr.comp (G.tensorHom hab f g)) (hk Y Y')).trans
          ((three_braiding_02 T (T.jMap f) g).trans
            (congr (congrArg T.effStr.comp (hk X X').symm)
              (eq_of_heq (G.castGrade_heq (pcmThree.add_comm_eq hab).symm
                (G.tensorHom (pcmThree.orth_comm hab) g f))).symm))
      · omega
      · exact (congrArg (T.pureStr.comp (T.pureTensorHom f (T.jMap g))) (hj Y Y')).trans
          ((T.pureBraiding_naturality f (T.jMap g)).trans
            (congr (congrArg T.pureStr.comp (hj X X').symm)
              (eq_of_heq (G.castGrade_heq (pcmThree.add_comm_eq hab).symm
                (G.tensorHom (pcmThree.orth_comm hab) g f))).symm))
      · exact (congrArg (T.pureStr.comp (T.pureTensorHom f g)) (hj Y Y')).trans
          ((T.pureBraiding_naturality f g).trans
            (congr (congrArg T.pureStr.comp (hj X X').symm)
              (eq_of_heq (G.castGrade_heq (pcmThree.add_comm_eq hab).symm
                (G.tensorHom (pcmThree.orth_comm hab) g f))).symm))
      · exact (congrArg (T.effStr.comp (G.tensorHom hab f g)) (hk Y Y')).trans
          ((three_braiding_02 T f g).trans
            (congr (congrArg T.effStr.comp (hk X X').symm)
              (eq_of_heq (G.castGrade_heq (pcmThree.add_comm_eq hab).symm
                (G.tensorHom (pcmThree.orth_comm hab) g f))).symm))
      · omega
      · exact (congrArg (T.effStr.comp (G.tensorHom hab f g)) (hk Y Y')).trans
          ((three_braiding_20 T f (T.jMap g)).trans
            (congr (congrArg T.effStr.comp (hk X X').symm)
              (eq_of_heq (G.castGrade_heq (pcmThree.add_comm_eq hab).symm
                (G.tensorHom (pcmThree.orth_comm hab) g f))).symm))
      · exact (congrArg (T.effStr.comp (G.tensorHom hab f g)) (hk Y Y')).trans
          ((three_braiding_20 T f g).trans
            (congr (congrArg T.effStr.comp (hk X X').symm)
              (eq_of_heq (G.castGrade_heq (pcmThree.add_comm_eq hab).symm
                (G.tensorHom (pcmThree.orth_comm hab) g f))).symm))
      · exact False.elim (pcmThree_not_orth_two_two hab)
      · omega
      · omega
      · omega
      · omega
      · omega)

@[simp]
theorem jeffreyTripleToCartThreeGradedMonCat_toGradedMonCat (T : JeffreyTriple.{v, u}) :
    (jeffreyTripleToCartThreeGradedMonCat.{w, v, u} T).toGradedMonCat =
      jeffreyTripleToThreeGradedMonCat.{w, v, u} T := rfl

/-- Inverse functor `JeffreyTriple ⥤ 3-CartGradMon`. -/
@[expose]
def jeffreyTripleToCartThreeGradMon.{w', v', u'} :
    JeffreyTriple.{v', u'} ⥤ CartEGradMonCat.{w', v', u'} pcmThree.{w'} where
  obj T := ⟨jeffreyTripleToCartThreeGradedMonCat.{w', v', u'} T⟩
  map {T₁ T₂} F :=
    CartEGradMonHom.ofEGradMonHom
      { objMap := F.objMap
        map_tensorUnit := F.map_tensorUnit
        map_tensorObj := F.map_tensorObj
        mapHom := fun e ↦ match e with
          | ⟨⟨0, _⟩⟩ => F.valMap
          | ⟨⟨1, _⟩⟩ => F.pureMap
          | ⟨⟨2, _⟩⟩ => F.effMap
          | ⟨⟨n + 3, h⟩⟩ => False.elim (absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 n)))
        map_id := fun e X ↦ by
          rcases e with ⟨⟨_ | _ | _ | _, he⟩⟩
          · exact F.valMap_id X
          · exact F.pureMap_id X
          · exact F.effMap_id X
          · omega
        map_comp := fun e {_ _ _} f g ↦ by
          rcases e with ⟨⟨_ | _ | _ | _, he⟩⟩
          · exact F.valMap_comp f g
          · exact F.pureMap_comp f g
          · exact F.effMap_comp f g
          · omega
        map_regrade := fun {a b} h {_ _} f ↦ by
          rcases a with ⟨⟨_ | _ | _ | _, ha⟩⟩ <;> rcases b with ⟨⟨_ | _ | _ | _, hb⟩⟩
          · rfl
          · exact F.comm_jMap f
          · exact (F.comm_kMap (T₁.jMap f)).trans (congrArg T₂.kMap (F.comm_jMap f))
          · omega
          · exact False.elim (pcmThree_not_extLE_one_zero h)
          · rfl
          · exact F.comm_kMap f
          · omega
          · exact False.elim (pcmThree_not_extLE_two_zero h)
          · exact False.elim (pcmThree_not_extLE_two_one h)
          · rfl
          · omega
          · omega
          · omega
          · omega
          · omega
        map_tensorHom := fun {a b} hab {X Y X' Y'} f g ↦ by
          have heff0 : ∀ {A B X₀ Y₀ : T₁.Obj} (u : T₁.pureStr.Hom A B)
              (v : T₁.effStr.Hom X₀ Y₀),
              HEq (F.effMap (T₁.effStr.comp (T₁.effWhiskerRight (T₁.kMap u) X₀)
                  (T₁.effWhiskerLeft B v)))
                (T₂.effStr.comp (T₂.effWhiskerRight (T₂.kMap (F.pureMap u)) (F.objMap X₀))
                  (T₂.effWhiskerLeft (F.objMap B) (F.effMap v))) := by
            intro A B X₀ Y₀ u v
            rw [F.effMap_comp]
            refine (eff_heq_of_eqToHom (F.map_tensorObj A X₀) (F.map_tensorObj B Y₀)).mpr ?_
            have h1 := @eqToHom_comp_eq_of_heq T₂.Obj T₂.effStr _ _ _ _
              (F.map_tensorObj A X₀) (F.map_tensorObj B X₀) _ _
              (F.map_effWhiskerRight (T₁.kMap u) X₀)
            have h2 := @eqToHom_comp_eq_of_heq T₂.Obj T₂.effStr _ _ _ _
              (F.map_tensorObj B X₀) (F.map_tensorObj B Y₀) _ _
              (F.map_effWhiskerLeft B v)
            rw [F.comm_kMap] at h1
            let _ := T₂.effStr
            change eqToHom (F.map_tensorObj A X₀).symm ≫
                (F.effMap (T₁.effWhiskerRight (T₁.kMap u) X₀) ≫
                  F.effMap (T₁.effWhiskerLeft B v)) ≫
                eqToHom (F.map_tensorObj B Y₀) =
              T₂.effWhiskerRight (T₂.kMap (F.pureMap u)) (F.objMap X₀) ≫
                T₂.effWhiskerLeft (F.objMap B) (F.effMap v)
            rw [← h1, ← h2]; simp [Category.assoc]
          have heff1 : ∀ {X₀ Y₀ A B : T₁.Obj} (v : T₁.effStr.Hom X₀ Y₀)
              (u : T₁.pureStr.Hom A B),
              HEq (F.effMap (T₁.effStr.comp (T₁.effWhiskerLeft X₀ (T₁.kMap u))
                  (T₁.effWhiskerRight v B)))
                (T₂.effStr.comp (T₂.effWhiskerLeft (F.objMap X₀) (T₂.kMap (F.pureMap u)))
                  (T₂.effWhiskerRight (F.effMap v) (F.objMap B))) := by
            intro X₀ Y₀ A B v u
            rw [F.effMap_comp]
            refine (eff_heq_of_eqToHom (F.map_tensorObj X₀ A) (F.map_tensorObj Y₀ B)).mpr ?_
            have h1 := @eqToHom_comp_eq_of_heq T₂.Obj T₂.effStr _ _ _ _
              (F.map_tensorObj X₀ A) (F.map_tensorObj X₀ B) _ _
              (F.map_effWhiskerLeft X₀ (T₁.kMap u))
            have h2 := @eqToHom_comp_eq_of_heq T₂.Obj T₂.effStr _ _ _ _
              (F.map_tensorObj X₀ B) (F.map_tensorObj Y₀ B) _ _
              (F.map_effWhiskerRight v B)
            rw [F.comm_kMap] at h1
            let _ := T₂.effStr
            change eqToHom (F.map_tensorObj X₀ A).symm ≫
                (F.effMap (T₁.effWhiskerLeft X₀ (T₁.kMap u)) ≫
                  F.effMap (T₁.effWhiskerRight v B)) ≫
                eqToHom (F.map_tensorObj Y₀ B) =
              T₂.effWhiskerLeft (F.objMap X₀) (T₂.kMap (F.pureMap u)) ≫
                T₂.effWhiskerRight (F.effMap v) (F.objMap B)
            rw [← h1, ← h2]; simp [Category.assoc]
          rcases a with ⟨⟨_ | _ | _ | _, ha⟩⟩ <;> rcases b with ⟨⟨_ | _ | _ | _, hb⟩⟩
          · exact F.map_valTensorHom f g
          · change HEq (F.pureMap (T₁.pureTensorHom (T₁.jMap f) g))
              (T₂.pureTensorHom (T₂.jMap (F.valMap f)) (F.pureMap g))
            rw [← F.comm_jMap f]
            exact F.map_pureTensorHom (T₁.jMap f) g
          · change HEq (F.effMap _) _
            have hj := F.comm_jMap f
            have h := heff0 (T₁.jMap f) g
            rw [hj] at h; exact h
          · omega
          · change HEq (F.pureMap (T₁.pureTensorHom f (T₁.jMap g)))
              (T₂.pureTensorHom (F.pureMap f) (T₂.jMap (F.valMap g)))
            rw [← F.comm_jMap g]
            exact F.map_pureTensorHom f (T₁.jMap g)
          · exact F.map_pureTensorHom f g
          · exact heff0 f g
          · omega
          · change HEq (F.effMap _) _
            have hj := F.comm_jMap g
            have h := heff1 f (T₁.jMap g)
            rw [hj] at h; exact h
          · exact heff1 f g
          · exact False.elim (pcmThree_not_orth_two_two hab)
          · omega
          · omega
          · omega
          · omega
          · omega }
  map_id _ := SymEGradMonHom.ext (EGradMonHom.ext (fun _ ↦ rfl) fun e {_ _} f ↦ by
    rcases e with ⟨⟨_ | _ | _ | _, he⟩⟩
    all_goals first | omega | rfl)
  map_comp _ _ := SymEGradMonHom.ext (EGradMonHom.ext (fun _ ↦ rfl) fun e {_ _} f ↦ by
    rcases e with ⟨⟨_ | _ | _ | _, he⟩⟩
    all_goals first | omega | rfl)

@[simp]
theorem jeffreyTripleToCartThreeGradMon_obj_zero_hom (T : JeffreyTriple.{v, u}) (A B : T.Obj) :
    (jeffreyTripleToCartThreeGradMon.{w, v, u}.obj T).toCartGradedMonCat.Hom pcmThreeZero.{w} A B =
      T.valStr.Hom A B := rfl

@[simp]
theorem jeffreyTripleToCartThreeGradMon_obj_one_hom (T : JeffreyTriple.{v, u}) (A B : T.Obj) :
    (jeffreyTripleToCartThreeGradMon.{w, v, u}.obj T).toCartGradedMonCat.Hom pcmThreeOne.{w} A B =
      T.pureStr.Hom A B := rfl

@[simp]
theorem jeffreyTripleToCartThreeGradMon_obj_two_hom (T : JeffreyTriple.{v, u}) (A B : T.Obj) :
    (jeffreyTripleToCartThreeGradMon.{w, v, u}.obj T).toCartGradedMonCat.Hom pcmThreeTwo.{w} A B =
      T.effStr.Hom A B := rfl

/-! ### Equivalence and strict isomorphism `3-CartGradMon ≅ JeffreyTriple` -/

/-- Left roundtrip object identity for `3-CartGradMon ≅ JeffreyTriple`. -/
theorem cartThreeGradMon_left_inv (C : CartEGradMonCat.{w, v, u} pcmThree.{w}) :
    jeffreyTripleToCartThreeGradMon.{w, v, u}.obj
        (cartThreeGradMonToJeffreyTriple.{w, v, u}.obj C) = C := by
  let G := C.toCartGradedMonCat.toGradedMonCat
  let T := cartThreeGradMonObjToJeffreyTriple C.toCartGradedMonCat
  let G' := jeffreyTripleToThreeGradedMonCat.{w, v, u} T
  have hfib : G'.fiberCat = G.fiberCat := by
    funext a
    rcases a with ⟨⟨_ | _ | _ | _, ha⟩⟩
    · rfl
    · rfl
    · rfl
    · omega
  have hG : G' = G := by
    refine GradedMonCat.ext_of_heq rfl HEq.rfl HEq.rfl (heq_of_eq hfib) ?_ ?_
    · refine Function.hfunext rfl fun a₁ a₂ ha ↦ ?_
      subst ha
      refine Function.hfunext rfl fun b₁ b₂ hb ↦ ?_
      subst hb
      refine Function.hfunext rfl fun h₁ h₂ _ ↦ ?_
      refine Function.hfunext rfl fun X₁ X₂ hx ↦ ?_
      subst hx
      refine Function.hfunext rfl fun Y₁ Y₂ hy ↦ ?_
      subst hy
      refine Function.hfunext ?_ fun f₁ f₂ hf ↦ ?_
      · rw [hfib]; rfl
      · rcases a₁ with ⟨⟨_ | _ | _ | _, ha'⟩⟩ <;> rcases b₁ with ⟨⟨_ | _ | _ | _, hb'⟩⟩
        all_goals first
          | omega
          | exact False.elim (pcmThree_not_extLE_one_zero ‹_›)
          | exact False.elim (pcmThree_not_extLE_two_zero ‹_›)
          | exact False.elim (pcmThree_not_extLE_two_one ‹_›)
          | exact hf.trans (heq_of_eq (G.regrade_refl f₂).symm)
          | exact G.regrade_heq rfl rfl rfl rfl _ _ hf
          | exact (heq_of_eq (G.regrade_regrade _ _ f₁)).trans
              (G.regrade_heq rfl rfl rfl rfl _ _ hf)
    · refine Function.hfunext rfl fun a₁ a₂ ha ↦ ?_
      subst ha
      refine Function.hfunext rfl fun b₁ b₂ hb ↦ ?_
      subst hb
      refine Function.hfunext rfl fun o₁ o₂ _ ↦ ?_
      refine Function.hfunext rfl fun X₁ X₂ hx ↦ ?_
      subst hx
      refine Function.hfunext rfl fun Y₁ Y₂ hy ↦ ?_
      subst hy
      refine Function.hfunext rfl fun X₁' X₂' hx' ↦ ?_
      subst hx'
      refine Function.hfunext rfl fun Y₁' Y₂' hy' ↦ ?_
      subst hy'
      refine Function.hfunext ?_ fun f₁ f₂ hf ↦ ?_
      · rw [hfib]; rfl
      refine Function.hfunext ?_ fun g₁ g₂ hg ↦ ?_
      · rw [hfib]; rfl
      have h01 := pcmThree.{w}.zero_extLE pcmThreeOne.{w}
      have h12 := pcmThree_one_extLE_two.{w}
      have h02 := pcmThree.{w}.zero_extLE pcmThreeTwo.{w}
      rcases a₁ with ⟨⟨_ | _ | _ | _, ha'⟩⟩ <;> rcases b₁ with ⟨⟨_ | _ | _ | _, hb'⟩⟩
      · refine (G.castGrade_heq (pcmThree.add_zero_eq pcmThree.zero) _).trans ?_
        exact G.tensorHom_heq rfl rfl rfl rfl rfl rfl _ _ hf hg
      · have hadd11 := pcmThree.add_eq_of_add?_eq_some pcmThree_idemp_one.{w}
        have h11 : pcmThree.{w}.Orth pcmThreeOne.{w} pcmThreeOne.{w} :=
          (pcmThree.{w}.orth_iff pcmThreeOne.{w} pcmThreeOne.{w}).mpr
            ⟨pcmThreeOne.{w}, pcmThree_idemp_one.{w}⟩
        refine (G.castGrade_heq hadd11 _).trans ?_
        have hr : G.tensorHom h11 (G.regrade h01 f₂) g₂ =
            G.regrade (pcmThree.add_extLE_add (hab := o₂) (hcd := h11) h01
              (pcmThree.extLE_refl pcmThreeOne)) (G.tensorHom o₂ f₂ g₂) := by
          conv_lhs => rw [← G.regrade_refl g₂]
          exact (G.regrade_tensorHom o₂ h11 h01 (pcmThree.extLE_refl pcmThreeOne) f₂ g₂).symm
        have hf' : f₁ = f₂ := eq_of_heq hf
        have hg' : g₁ = g₂ := eq_of_heq hg
        change HEq (G.tensorHom h11 (G.regrade h01 f₁) g₁) (G.tensorHom o₂ f₂ g₂)
        rw [hf', hg', hr]
        have hre : HEq (G.regrade (pcmThree.add_extLE_add (hab := o₂) (hcd := h11) h01
              (pcmThree.extLE_refl pcmThreeOne)) (G.tensorHom o₂ f₂ g₂))
            (G.regrade (pcmThree.extLE_refl (pcmThree.add o₂)) (G.tensorHom o₂ f₂ g₂)) :=
          G.regrade_heq rfl (hadd11.trans (pcmThree.zero_add_eq pcmThreeOne).symm)
            rfl rfl _ _ HEq.rfl
        rw [G.regrade_refl] at hre
        exact hre
      · have h02o : pcmThree.{w}.Orth pcmThree.zero pcmThreeTwo.{w} := o₂
        have hinter := G.interchange_le_left h02o h02 (pcmThree.zero_add_eq pcmThreeTwo) f₂ g₂
        have hf' : f₁ = f₂ := eq_of_heq hf
        have hg' : g₁ = g₂ := eq_of_heq hg
        have hcomp :
            G'.tensorHom o₁ f₁ g₁ =
              (G.fiberCat pcmThreeTwo).comp
                ((G.fiberStrictPremonCat pcmThreeTwo).whiskerRight (G.regrade h02 f₂) X₁')
                ((G.fiberStrictPremonCat pcmThreeTwo).whiskerLeft Y₁ g₂) := by
          subst hf'; subst hg'
          have hrr : G.regrade h12 (G.regrade h01 f₁) = G.regrade h02 f₁ :=
            G.regrade_regrade h01 h12 f₁
          exact congrArg (fun u ↦ (G.fiberCat pcmThreeTwo).comp
            ((G.fiberStrictPremonCat pcmThreeTwo).whiskerRight u X₁')
            ((G.fiberStrictPremonCat pcmThreeTwo).whiskerLeft Y₁ g₁)) hrr
        change HEq (G'.tensorHom o₁ f₁ g₁) (G.tensorHom o₂ f₂ g₂)
        rw [hcomp, hinter]
        exact G.castGrade_heq (pcmThree.zero_add_eq pcmThreeTwo) _
      · omega
      · have hadd11 := pcmThree.add_eq_of_add?_eq_some pcmThree_idemp_one.{w}
        have h11 : pcmThree.{w}.Orth pcmThreeOne.{w} pcmThreeOne.{w} :=
          (pcmThree.{w}.orth_iff pcmThreeOne.{w} pcmThreeOne.{w}).mpr
            ⟨pcmThreeOne.{w}, pcmThree_idemp_one.{w}⟩
        refine (G.castGrade_heq hadd11 _).trans ?_
        have hr : G.tensorHom h11 f₂ (G.regrade h01 g₂) =
            G.regrade (pcmThree.add_extLE_add (hab := o₂) (hcd := h11)
              (pcmThree.extLE_refl pcmThreeOne) h01) (G.tensorHom o₂ f₂ g₂) := by
          conv_lhs => rw [← G.regrade_refl f₂]
          exact (G.regrade_tensorHom o₂ h11 (pcmThree.extLE_refl pcmThreeOne) h01 f₂ g₂).symm
        have hf' : f₁ = f₂ := eq_of_heq hf
        have hg' : g₁ = g₂ := eq_of_heq hg
        change HEq (G.tensorHom h11 f₁ (G.regrade h01 g₁)) (G.tensorHom o₂ f₂ g₂)
        rw [hf', hg', hr]
        have hre : HEq (G.regrade (pcmThree.add_extLE_add (hab := o₂) (hcd := h11)
              (pcmThree.extLE_refl pcmThreeOne) h01) (G.tensorHom o₂ f₂ g₂))
            (G.regrade (pcmThree.extLE_refl (pcmThree.add o₂)) (G.tensorHom o₂ f₂ g₂)) :=
          G.regrade_heq rfl (hadd11.trans (pcmThree.add_zero_eq pcmThreeOne).symm)
            rfl rfl _ _ HEq.rfl
        rw [G.regrade_refl] at hre
        exact hre
      · have hadd11 := pcmThree.add_eq_of_add?_eq_some pcmThree_idemp_one.{w}
        refine (G.castGrade_heq hadd11 _).trans ?_
        exact G.tensorHom_heq rfl rfl rfl rfl rfl rfl _ _ hf hg
      · have h12o : pcmThree.{w}.Orth pcmThreeOne.{w} pcmThreeTwo.{w} := o₂
        have h12add : pcmThree.{w}.add h12o = pcmThreeTwo.{w} :=
          pcmThree.{w}.add_eq_of_add?_eq_some pcmThree_add?_one_two
        have hinter := G.interchange_le_left h12o h12 h12add f₂ g₂
        have hf' : f₁ = f₂ := eq_of_heq hf
        have hg' : g₁ = g₂ := eq_of_heq hg
        have hcomp :
            G'.tensorHom o₁ f₁ g₁ =
              (G.fiberCat pcmThreeTwo).comp
                ((G.fiberStrictPremonCat pcmThreeTwo).whiskerRight (G.regrade h12 f₂) X₁')
                ((G.fiberStrictPremonCat pcmThreeTwo).whiskerLeft Y₁ g₂) := by
          rw [hf', hg']
          rfl
        change HEq (G'.tensorHom o₁ f₁ g₁) (G.tensorHom o₂ f₂ g₂)
        rw [hcomp, hinter]
        exact G.castGrade_heq h12add _
      · omega
      · have h20o : pcmThree.{w}.Orth pcmThreeTwo.{w} pcmThree.zero := o₂
        have hinter := G.interchange_ge_right h20o h02 (pcmThree.add_zero_eq pcmThreeTwo) f₂ g₂
        have hf' : f₁ = f₂ := eq_of_heq hf
        have hg' : g₁ = g₂ := eq_of_heq hg
        have hcomp :
            G'.tensorHom o₁ f₁ g₁ =
              (G.fiberCat pcmThreeTwo).comp
                ((G.fiberStrictPremonCat pcmThreeTwo).whiskerLeft X₁ (G.regrade h02 g₂))
                ((G.fiberStrictPremonCat pcmThreeTwo).whiskerRight f₂ Y₁') := by
          subst hf'; subst hg'
          have hrr : G.regrade h12 (G.regrade h01 g₁) = G.regrade h02 g₁ :=
            G.regrade_regrade h01 h12 g₁
          exact congrArg (fun u ↦ (G.fiberCat pcmThreeTwo).comp
            ((G.fiberStrictPremonCat pcmThreeTwo).whiskerLeft X₁ u)
            ((G.fiberStrictPremonCat pcmThreeTwo).whiskerRight f₁ Y₁')) hrr
        change HEq (G'.tensorHom o₁ f₁ g₁) (G.tensorHom o₂ f₂ g₂)
        rw [hcomp, hinter]
        exact G.castGrade_heq (pcmThree.add_zero_eq pcmThreeTwo) _
      · have h21o : pcmThree.{w}.Orth pcmThreeTwo.{w} pcmThreeOne.{w} := o₂
        have h21add : pcmThree.{w}.add h21o = pcmThreeTwo.{w} :=
          pcmThree.{w}.add_eq_of_add?_eq_some pcmThree_add?_two_one
        have hinter := G.interchange_ge_right h21o h12 h21add f₂ g₂
        have hf' : f₁ = f₂ := eq_of_heq hf
        have hg' : g₁ = g₂ := eq_of_heq hg
        have hcomp :
            G'.tensorHom o₁ f₁ g₁ =
              (G.fiberCat pcmThreeTwo).comp
                ((G.fiberStrictPremonCat pcmThreeTwo).whiskerLeft X₁ (G.regrade h12 g₂))
                ((G.fiberStrictPremonCat pcmThreeTwo).whiskerRight f₂ Y₁') := by
          rw [hf', hg']
          rfl
        change HEq (G'.tensorHom o₁ f₁ g₁) (G.tensorHom o₂ f₂ g₂)
        rw [hcomp, hinter]
        exact G.castGrade_heq h21add _
      · exact False.elim (pcmThree_not_orth_two_two o₁)
      · omega
      · omega
      · omega
      · omega
      · omega
  apply CartEGradMonCat.ext
  refine CartGradedMonCat.ext_of_heq (SymGradedMonCat.ext_of_heq hG ?_)
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  refine Function.hfunext rfl fun X₁ X₂ hx ↦ Function.hfunext rfl fun Y₁ Y₂ hy ↦ ?_
  cases eq_of_heq hx; cases eq_of_heq hy
  exact heq_of_eq (C.toCartGradedMonCat.braiding_eq_lift X₁ Y₁).symm

/-- Right roundtrip object identity for `3-CartGradMon ≅ JeffreyTriple`. -/
theorem cartThreeGradMon_right_inv (T : JeffreyTriple.{v, u}) :
    cartThreeGradMonToJeffreyTriple.{w, v, u}.obj
        (jeffreyTripleToCartThreeGradMon.{w, v, u}.obj T) = T := by
  let C := jeffreyTripleToCartThreeGradedMonCat.{w, v, u} T
  let G := C.toGradedMonCat
  have hl : ∀ (A X Y : T.Obj) (f : T.effStr.Hom X Y),
      T.effStr.comp (T.effWhiskerRight (T.kMap (T.jMap (T.valStr.id A))) X)
        (T.effWhiskerLeft A f) = T.effWhiskerLeft A f := by
    intro A X Y f
    let _ := T.effStr
    change T.effWhiskerRight (T.kMap (T.jMap (T.valStr.id A))) X ≫ T.effWhiskerLeft A f =
      T.effWhiskerLeft A f
    rw [T.jMap_id, T.kMap_id, T.effId_whiskerRight, Category.id_comp]
  have hr : ∀ (X Y : T.Obj) (f : T.effStr.Hom X Y) (A : T.Obj),
      T.effStr.comp (T.effWhiskerLeft X (T.kMap (T.jMap (T.valStr.id A))))
        (T.effWhiskerRight f A) = T.effWhiskerRight f A := by
    intro X Y f A
    let _ := T.effStr
    change T.effWhiskerLeft X (T.kMap (T.jMap (T.valStr.id A))) ≫ T.effWhiskerRight f A =
      T.effWhiskerRight f A
    rw [T.jMap_id, T.kMap_id, T.effWhiskerLeft_id, Category.id_comp]
  refine JeffreyTriple.ext_of_heq rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    ?_ HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine Function.hfunext rfl fun _ _ h1 ↦ Function.hfunext rfl fun _ _ h2 ↦ ?_
    cases eq_of_heq h1; cases eq_of_heq h2
    refine Function.hfunext rfl fun _ _ h3 ↦ Function.hfunext rfl fun _ _ h4 ↦ ?_
    cases eq_of_heq h3; cases eq_of_heq h4
    refine Function.hfunext rfl fun f₁ f₂ hf ↦ Function.hfunext rfl fun g₁ g₂ hg ↦ ?_
    cases eq_of_heq hf; cases eq_of_heq hg
    exact G.castGrade_heq (pcmThree.add_zero_eq pcmThree.zero) _
  · refine Function.hfunext rfl fun _ _ h1 ↦ Function.hfunext rfl fun _ _ h2 ↦ ?_
    cases eq_of_heq h1; cases eq_of_heq h2
    refine Function.hfunext rfl fun _ _ h3 ↦ Function.hfunext rfl fun _ _ h4 ↦ ?_
    cases eq_of_heq h3; cases eq_of_heq h4
    refine Function.hfunext rfl fun f₁ f₂ hf ↦ Function.hfunext rfl fun g₁ g₂ hg ↦ ?_
    cases eq_of_heq hf; cases eq_of_heq hg
    exact G.castGrade_heq (pcmThree.add_eq_of_add?_eq_some pcmThree_idemp_one) _
  · refine Function.hfunext rfl fun X₁ X₂ hx ↦ Function.hfunext rfl fun Y₁ Y₂ hy ↦ ?_
    cases eq_of_heq hx; cases eq_of_heq hy
    exact heq_of_eq (T.jMap_braiding X₁ Y₁)
  · refine Function.hfunext rfl fun A₁ A₂ hA ↦ Function.hfunext rfl fun X₁ X₂ hx ↦ ?_
    cases eq_of_heq hA; cases eq_of_heq hx
    refine Function.hfunext rfl fun Y₁ Y₂ hy ↦ ?_
    cases eq_of_heq hy
    refine Function.hfunext rfl fun f₁ f₂ hf ↦ ?_
    cases eq_of_heq hf
    exact (G.castGrade_heq (pcmThree.zero_add_eq pcmThreeTwo) _).trans
      (heq_of_eq (hl A₁ X₁ Y₁ f₁))
  · refine Function.hfunext rfl fun X₁ X₂ hx ↦ Function.hfunext rfl fun Y₁ Y₂ hy ↦ ?_
    cases eq_of_heq hx; cases eq_of_heq hy
    refine Function.hfunext rfl fun f₁ f₂ hf ↦ Function.hfunext rfl fun A₁ A₂ hA ↦ ?_
    cases eq_of_heq hf; cases eq_of_heq hA
    exact (G.castGrade_heq (pcmThree.add_zero_eq pcmThreeTwo) _).trans
      (heq_of_eq (hr X₁ Y₁ f₁ A₁))
  · refine Function.hfunext rfl fun X₁ X₂ hx ↦ Function.hfunext rfl fun Y₁ Y₂ hy ↦ ?_
    cases eq_of_heq hx; cases eq_of_heq hy
    exact heq_of_eq ((congrArg T.kMap (T.jMap_braiding X₁ Y₁)).trans (T.kMap_braiding X₁ Y₁))
  · refine Function.hfunext rfl fun _ _ h1 ↦ Function.hfunext rfl fun _ _ h2 ↦ ?_
    cases eq_of_heq h1; cases eq_of_heq h2
    refine Function.hfunext rfl fun _ _ hf ↦ ?_
    cases eq_of_heq hf; rfl
  · refine Function.hfunext rfl fun _ _ h1 ↦ Function.hfunext rfl fun _ _ h2 ↦ ?_
    cases eq_of_heq h1; cases eq_of_heq h2
    refine Function.hfunext rfl fun _ _ hf ↦ ?_
    cases eq_of_heq hf; rfl

/-- Left roundtrip morphism identity for `3-CartGradMon ≅ JeffreyTriple`. -/
theorem cartThreeGradMon_map_comp_eq {C D : CartEGradMonCat.{w, v, u} pcmThree.{w}} (M : C ⟶ D) :
    (cartThreeGradMonToJeffreyTriple.{w, v, u} ⋙
        jeffreyTripleToCartThreeGradMon.{w, v, u}).map M =
      eqToHom (cartThreeGradMon_left_inv C) ≫ M ≫ eqToHom (cartThreeGradMon_left_inv D).symm :=
  cartEGradMonHom_eq_eqToHom_comp (cartThreeGradMon_left_inv C) (cartThreeGradMon_left_inv D) _ M
    (fun _ _ hX ↦ by cases eq_of_heq hX; rfl)
    fun e {_ _ _ _} _ _ hX hY hf ↦ by
      rcases e with ⟨⟨_ | _ | _ | _, he⟩⟩
      · cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl
      · cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl
      · cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl
      · omega

/-- Right roundtrip morphism identity for `3-CartGradMon ≅ JeffreyTriple`. -/
theorem cartThreeGradMon_right_map_comp_eq {T₁ T₂ : JeffreyTriple.{v, u}} (F : T₁ ⟶ T₂) :
    (jeffreyTripleToCartThreeGradMon.{w, v, u} ⋙
        cartThreeGradMonToJeffreyTriple.{w, v, u}).map F =
      eqToHom (cartThreeGradMon_right_inv.{w, v, u} T₁) ≫ F ≫
        eqToHom (cartThreeGradMon_right_inv.{w, v, u} T₂).symm := by
  have heq : ∀ {P Q : JeffreyTriple.{v, u}} (hP : P = T₁) (hQ : Q = T₂) (G : P ⟶ Q),
      (∀ (X' : P.Obj) (X : T₁.Obj), HEq X' X → HEq (G.objMap X') (F.objMap X)) →
      (∀ {X' Y' : P.Obj} {X Y : T₁.Obj} (f' : P.valStr.Hom X' Y') (f : T₁.valStr.Hom X Y),
        HEq X' X → HEq Y' Y → HEq f' f → HEq (G.valMap f') (F.valMap f)) →
      (∀ {X' Y' : P.Obj} {X Y : T₁.Obj} (f' : P.pureStr.Hom X' Y') (f : T₁.pureStr.Hom X Y),
        HEq X' X → HEq Y' Y → HEq f' f → HEq (G.pureMap f') (F.pureMap f)) →
      (∀ {X' Y' : P.Obj} {X Y : T₁.Obj} (f' : P.effStr.Hom X' Y') (f : T₁.effStr.Hom X Y),
        HEq X' X → HEq Y' Y → HEq f' f → HEq (G.effMap f') (F.effMap f)) →
      G = eqToHom hP ≫ F ≫ eqToHom hQ.symm := by
    intro P Q hP hQ G ho hv hp he
    subst hP; subst hQ
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact JeffreyTripleHom.ext (fun X ↦ eq_of_heq (ho X X HEq.rfl))
      (fun {_ _} f ↦ hv f f HEq.rfl HEq.rfl HEq.rfl)
      (fun {_ _} f ↦ hp f f HEq.rfl HEq.rfl HEq.rfl)
      (fun {_ _} f ↦ he f f HEq.rfl HEq.rfl HEq.rfl)
  exact heq (cartThreeGradMon_right_inv.{w, v, u} T₁)
    (cartThreeGradMon_right_inv.{w, v, u} T₂) _
    (fun _ _ hX ↦ by cases eq_of_heq hX; rfl)
    (fun _ _ hX hY hf ↦ by cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl)
    (fun _ _ hX hY hf ↦ by cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl)
    (fun _ _ hX hY hf ↦ by cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl)

private theorem cartThreeGradMon_functor_unitIso_comp
    (C : CartEGradMonCat.{w, v, u} pcmThree.{w}) :
    cartThreeGradMonToJeffreyTriple.{w, v, u}.map (eqToHom (cartThreeGradMon_left_inv C).symm) ≫
        eqToHom (cartThreeGradMon_right_inv.{w, v, u}
          (cartThreeGradMonToJeffreyTriple.{w, v, u}.obj C)) =
      𝟙 (cartThreeGradMonToJeffreyTriple.{w, v, u}.obj C) := by
  have h1o : ∀ {P Q : CartEGradMonCat.{w, v, u} pcmThree.{w}} (h : P = Q)
      (X : P.toCartGradedMonCat.Obj), HEq ((eqToHom h : P ⟶ Q).objMap X) X := by
    intro P Q h _; subst h; rfl
  have h2o : ∀ {P Q : JeffreyTriple.{v, u}} (h : P = Q) (X : P.Obj),
      HEq ((eqToHom h : P ⟶ Q).objMap X) X := by
    intro P Q h _; subst h; rfl
  have h1v : ∀ {P Q : CartEGradMonCat.{w, v, u} pcmThree.{w}} (h : P = Q)
      {A B : P.toCartGradedMonCat.Obj} (u : P.toCartGradedMonCat.Hom pcmThreeZero A B),
      HEq ((eqToHom h : P ⟶ Q).mapHom pcmThreeZero u) u := by
    intro P Q h _ _ _; subst h; rfl
  have h2v : ∀ {P Q : JeffreyTriple.{v, u}} (h : P = Q) {A B : P.Obj} (u : P.valStr.Hom A B),
      HEq ((eqToHom h : P ⟶ Q).valMap u) u := by
    intro P Q h _ _ _; subst h; rfl
  have h1p : ∀ {P Q : CartEGradMonCat.{w, v, u} pcmThree.{w}} (h : P = Q)
      {A B : P.toCartGradedMonCat.Obj} (u : P.toCartGradedMonCat.Hom pcmThreeOne A B),
      HEq ((eqToHom h : P ⟶ Q).mapHom pcmThreeOne u) u := by
    intro P Q h _ _ _; subst h; rfl
  have h2p : ∀ {P Q : JeffreyTriple.{v, u}} (h : P = Q) {A B : P.Obj} (u : P.pureStr.Hom A B),
      HEq ((eqToHom h : P ⟶ Q).pureMap u) u := by
    intro P Q h _ _ _; subst h; rfl
  have h1e : ∀ {P Q : CartEGradMonCat.{w, v, u} pcmThree.{w}} (h : P = Q)
      {A B : P.toCartGradedMonCat.Obj} (u : P.toCartGradedMonCat.Hom pcmThreeTwo A B),
      HEq ((eqToHom h : P ⟶ Q).mapHom pcmThreeTwo u) u := by
    intro P Q h _ _ _; subst h; rfl
  have h2e : ∀ {P Q : JeffreyTriple.{v, u}} (h : P = Q) {A B : P.Obj} (u : P.effStr.Hom A B),
      HEq ((eqToHom h : P ⟶ Q).effMap u) u := by
    intro P Q h _ _ _; subst h; rfl
  have hobj : ∀ A : (cartThreeGradMonToJeffreyTriple.{w, v, u}.obj C).Obj,
      (cartThreeGradMonToJeffreyTriple.{w, v, u}.map
          (eqToHom (cartThreeGradMon_left_inv C).symm) ≫
        eqToHom (cartThreeGradMon_right_inv.{w, v, u}
          (cartThreeGradMonToJeffreyTriple.{w, v, u}.obj C))).objMap A = A :=
    fun A ↦ eq_of_heq ((h2o _ _).trans (h1o _ A))
  refine JeffreyTripleHom.ext hobj ?_ ?_ ?_
  · intro X Y f; exact (h2v _ _).trans (h1v _ f)
  · intro X Y f; exact (h2p _ _).trans (h1p _ f)
  · intro X Y f; exact (h2e _ _).trans (h1e _ f)

/-- Equivalence of categories `3-CartGradMon ≌ JeffreyTriple` (`arxivmain.tex` L1384–1388). -/
def cartThreeGradMonEquivJeffreyTriple.{w', v', u'} :
    CartEGradMonCat.{w', v', u'} pcmThree.{w'} ≌ JeffreyTriple.{v', u'} where
  functor := cartThreeGradMonToJeffreyTriple.{w', v', u'}
  inverse := jeffreyTripleToCartThreeGradMon.{w', v', u'}
  unitIso :=
    NatIso.ofComponents (fun C ↦ eqToIso (cartThreeGradMon_left_inv.{w', v', u'} C).symm)
      fun {C D} M ↦ by
        change M ≫ eqToHom (cartThreeGradMon_left_inv.{w', v', u'} D).symm =
          eqToHom (cartThreeGradMon_left_inv.{w', v', u'} C).symm ≫
            (cartThreeGradMonToJeffreyTriple.{w', v', u'} ⋙
              jeffreyTripleToCartThreeGradMon.{w', v', u'}).map M
        rw [cartThreeGradMon_map_comp_eq.{w', v', u'} M, ← Category.assoc, eqToHom_trans,
          eqToHom_refl, Category.id_comp]
  counitIso :=
    NatIso.ofComponents (fun T ↦ eqToIso (cartThreeGradMon_right_inv.{w', v', u'} T))
      fun {T₁ T₂} F ↦ by
        change (jeffreyTripleToCartThreeGradMon.{w', v', u'} ⋙
              cartThreeGradMonToJeffreyTriple.{w', v', u'}).map F ≫
            eqToHom (cartThreeGradMon_right_inv.{w', v', u'} T₂) =
          eqToHom (cartThreeGradMon_right_inv.{w', v', u'} T₁) ≫ F
        rw [cartThreeGradMon_right_map_comp_eq.{w', v', u'} F, Category.assoc, Category.assoc,
          eqToHom_trans, eqToHom_refl, Category.comp_id]
  functor_unitIso_comp := cartThreeGradMon_functor_unitIso_comp

/-- Object-level bijection `3-CartGradMon ≃ JeffreyTriple`. -/
def cartThreeGradMonObjEquivJeffreyTriple.{w', v', u'} :
    CartEGradMonCat.{w', v', u'} pcmThree.{w'} ≃ JeffreyTriple.{v', u'} where
  toFun := cartThreeGradMonToJeffreyTriple.{w', v', u'}.obj
  invFun := jeffreyTripleToCartThreeGradMon.{w', v', u'}.obj
  left_inv := cartThreeGradMon_left_inv.{w', v', u'}
  right_inv := cartThreeGradMon_right_inv.{w', v', u'}

/-- Strict isomorphism of categories in `Cat` between `3-CartGradMon` and `JeffreyTriple`
(`arxivmain.tex` L1384–1388). -/
def cartThreeGradMonIsoJeffreyTriple :
    Cat.of (CartEGradMonCat.{0, v, u} pcmThree.{0}) ≅ Cat.of JeffreyTriple.{v, u} where
  hom := cartThreeGradMonToJeffreyTriple.{0, v, u}.toCatHom
  inv := jeffreyTripleToCartThreeGradMon.{0, v, u}.toCatHom
  hom_inv_id := by
    ext : 1
    exact CategoryTheory.Functor.ext (fun C ↦ cartThreeGradMon_left_inv C)
      fun _ _ M ↦ cartThreeGradMon_map_comp_eq M
  inv_hom_id := by
    ext : 1
    exact CategoryTheory.Functor.ext (fun T ↦ cartThreeGradMon_right_inv.{0, v, u} T)
      fun _ _ F ↦ cartThreeGradMon_right_map_comp_eq.{0, v, u} F

end Papers.arxiv_2603_16375

end
