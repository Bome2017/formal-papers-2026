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

public import «Papers».arxiv_2603_16375.CartesianGraded

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Jeffrey Triples as Cartesian 3-Graded Monoidal Categories

Formalization of the `3`-graded monoidal category characterization of Jeffrey triples in Section 4.1
(`arxivmain.tex` L1365–1388) of Matthew Earnshaw, Chad Nester, and Mario Román, *Monoidal
categories graded by partial commutative monoids* (`arXiv:2603.16375`, v1), under standard Lean
axioms.

## Main declarations

* `pcmThreeHasTopGrade`, `instOrderTopExtensionOrderPcmThree`, `pcmThree_idemp_one`,
  `pcmThree_one_extLE_two`, `pcmThree_not_orth_two_two`, `pcmThree_not_extLE_one_zero`,
  `pcmThree_not_extLE_two_zero`, `pcmThree_not_extLE_two_one`: top grade `2` and arithmetic API
  for the three-element partial commutative monoid `pcmThree`.
* `GradedMonCat.interchange_le_left`, `GradedMonCat.interchange_ge_right`,
  `GradedMonCat.regrade_isCentral_of_add_eq`: generalized graded interchange and centrality for
  absorbing regradings `a ≤ b` with `a ⊕ b = b`.
* `JeffreyTriple`, `JeffreyTripleHom`, `instCategoryJeffreyTriple`: category of strict Jeffrey
  triples `(V, S, C, J : V → S, K : S → C)` combining cartesian values, symmetric monoidal pure
  computations, and symmetric premonoidal effectful computations.
* `cartThreeGradMonObjToJeffreyTriple`: construction of the Jeffrey triple
  `(C_0, C_1, C_2, (-)_0^1, (-)_1^2)` from a cartesian `3`-graded monoidal category.

## Source correspondence

* `pcmThreeHasTopGrade`, `pcmThree` API: Example `\label{pcm3}` (`arxivmain.tex` L1368–1382).
* `JeffreyTriple`, `cartThreeGradMonObjToJeffreyTriple`: Corollary (`arxivmain.tex`
  L1384–1388).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory

universe w v u

/-! ### Top grade and arithmetic API for `pcmThree` -/

/-- Canonical top grade `pcmThreeTwo` on `pcmThree`. -/
@[expose]
def pcmThreeHasTopGrade : HasTopGrade pcmThree.{w} where
  top := pcmThreeTwo
  le_top a := by
    rw [pcmThree_extLE_iff]
    rcases a with ⟨x⟩
    fin_cases x <;> decide

@[simp]
theorem pcmThreeHasTopGrade_top : pcmThreeHasTopGrade.{w}.top = pcmThreeTwo.{w} := rfl

theorem pcmThreeOne_ne_zero : pcmThreeOne.{w} ≠ pcmThreeZero.{w} := by
  intro h; have := congrArg (fun x ↦ x.down.val) h; cases this

theorem pcmThreeTwo_ne_zero : pcmThreeTwo.{w} ≠ pcmThreeZero.{w} := by
  intro h; have := congrArg (fun x ↦ x.down.val) h; cases this

theorem pcmThreeTwo_ne_one : pcmThreeTwo.{w} ≠ pcmThreeOne.{w} := by
  intro h; have := congrArg (fun x ↦ x.down.val) h; cases this

/-- Any `HasTopGrade` on `pcmThree` has `top = pcmThreeTwo`. -/
theorem pcmThree_top_unique (h : HasTopGrade pcmThree.{w}) : h.top = pcmThreeTwo.{w} := by
  have hle := (pcmThree_extLE_iff pcmThreeTwo h.top).mp (h.le_top pcmThreeTwo)
  rcases htop : h.top with ⟨x⟩
  rw [htop] at hle
  fin_cases x
  · cases hle
  · exact absurd hle (by decide)
  · rfl

instance instSubsingletonHasTopGradePcmThree : Subsingleton (HasTopGrade pcmThree.{w}) :=
  ⟨fun x y ↦ HasTopGrade.ext ((pcmThree_top_unique x).trans (pcmThree_top_unique y).symm)⟩

/-- `OrderTop` instance on `ExtensionOrder pcmThree`. -/
instance instOrderTopExtensionOrderPcmThree : OrderTop (ExtensionOrder pcmThree.{w}) where
  top := ⟨pcmThreeTwo⟩
  le_top a := (ExtensionOrder.le_iff a ⟨pcmThreeTwo⟩).mpr (pcmThreeHasTopGrade.le_top a.val)

theorem pcmThree_idemp_one :
    pcmThree.{w}.add? pcmThreeOne.{w} pcmThreeOne.{w} = some pcmThreeOne.{w} := rfl

theorem pcmThree_one_extLE_two :
    pcmThree.{w}.extLE pcmThreeOne.{w} pcmThreeTwo.{w} := by
  rw [pcmThree_extLE_iff]; decide

theorem pcmThree_not_orth_two_two : ¬ pcmThree.{w}.Orth pcmThreeTwo.{w} pcmThreeTwo.{w} := by
  simp

theorem pcmThree_not_extLE_one_zero :
    ¬ pcmThree.{w}.extLE pcmThreeOne.{w} pcmThreeZero.{w} := by
  rw [pcmThree_extLE_iff]; decide

theorem pcmThree_not_extLE_two_zero :
    ¬ pcmThree.{w}.extLE pcmThreeTwo.{w} pcmThreeZero.{w} := by
  rw [pcmThree_extLE_iff]; decide

theorem pcmThree_not_extLE_two_one :
    ¬ pcmThree.{w}.extLE pcmThreeTwo.{w} pcmThreeOne.{w} := by
  rw [pcmThree_extLE_iff]; decide

/-! ### Absorbing graded interchange and centrality -/

namespace GradedMonCat

variable {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)

private theorem whiskerRight_regrade_absorbing {a b : E} (hab : E.Orth a b)
    (ha : E.extLE a b) (hadd : E.add hab = b) {X Y : C.Obj} (f : C.Hom a X Y) (A : C.Obj) :
    C.castGrade (E.add_zero_eq b)
        (C.tensorHom (E.orth_zero b) (C.regrade ha f) (C.idZero A)) =
      C.castGrade hadd (C.tensorHom hab f ((C.fiberCat b).id A)) := by
  refine eq_of_heq ?_
  have h1 : HEq (C.castGrade (E.add_zero_eq b)
        (C.tensorHom (E.orth_zero b) (C.regrade ha f) (C.idZero A)))
      (C.regrade (E.add_extLE_add (hcd := E.orth_zero b) ha (E.extLE_refl E.zero))
        (C.tensorHom (E.orth_zero a) f (C.idZero A))) := by
    refine (C.castGrade_heq (E.add_zero_eq b) _).trans (heq_of_eq ?_)
    conv_lhs => rw [← C.regrade_refl (C.idZero A)]
    exact (C.regrade_tensorHom (E.orth_zero a) (E.orth_zero b) ha (E.extLE_refl E.zero)
      f (C.idZero A)).symm
  have h2 : HEq (C.castGrade hadd (C.tensorHom hab f ((C.fiberCat b).id A)))
      (C.regrade (E.add_extLE_add (hcd := hab) (E.extLE_refl a) (E.zero_extLE b))
        (C.tensorHom (E.orth_zero a) f (C.idZero A))) := by
    refine (C.castGrade_heq hadd _).trans (heq_of_eq ?_)
    rw [C.id_eq_regrade_idZero b A]
    conv_lhs => rw [← C.regrade_refl f]
    exact (C.regrade_tensorHom (E.orth_zero a) hab (E.extLE_refl a) (E.zero_extLE b)
      f (C.idZero A)).symm
  have h12 : HEq
      (C.regrade (E.add_extLE_add (hcd := E.orth_zero b) ha (E.extLE_refl E.zero))
        (C.tensorHom (E.orth_zero a) f (C.idZero A)))
      (C.regrade (E.add_extLE_add (hcd := hab) (E.extLE_refl a) (E.zero_extLE b))
        (C.tensorHom (E.orth_zero a) f (C.idZero A))) :=
    C.regrade_heq rfl ((E.add_zero_eq b).trans hadd.symm) rfl rfl _ _ HEq.rfl
  exact h1.trans (h12.trans h2.symm)

private theorem whiskerLeft_regrade_absorbing {a b : E} (hba : E.Orth b a)
    (ha : E.extLE a b) (hadd : E.add hba = b) (A : C.Obj) {X Y : C.Obj} (f : C.Hom a X Y) :
    C.castGrade (E.zero_add_eq b)
        (C.tensorHom (E.zero_orth b) (C.idZero A) (C.regrade ha f)) =
      C.castGrade hadd (C.tensorHom hba ((C.fiberCat b).id A) f) := by
  refine eq_of_heq ?_
  have h1 : HEq (C.castGrade (E.zero_add_eq b)
        (C.tensorHom (E.zero_orth b) (C.idZero A) (C.regrade ha f)))
      (C.regrade (E.add_extLE_add (hcd := E.zero_orth b) (E.extLE_refl E.zero) ha)
        (C.tensorHom (E.zero_orth a) (C.idZero A) f)) := by
    refine (C.castGrade_heq (E.zero_add_eq b) _).trans (heq_of_eq ?_)
    conv_lhs => rw [← C.regrade_refl (C.idZero A)]
    exact (C.regrade_tensorHom (E.zero_orth a) (E.zero_orth b) (E.extLE_refl E.zero) ha
      (C.idZero A) f).symm
  have h2 : HEq (C.castGrade hadd (C.tensorHom hba ((C.fiberCat b).id A) f))
      (C.regrade (E.add_extLE_add (hcd := hba) (E.zero_extLE b) (E.extLE_refl a))
        (C.tensorHom (E.zero_orth a) (C.idZero A) f)) := by
    refine (C.castGrade_heq hadd _).trans (heq_of_eq ?_)
    rw [C.id_eq_regrade_idZero b A]
    conv_lhs => rw [← C.regrade_refl f]
    exact (C.regrade_tensorHom (E.zero_orth a) hba (E.zero_extLE b) (E.extLE_refl a)
      (C.idZero A) f).symm
  have h12 : HEq
      (C.regrade (E.add_extLE_add (hcd := E.zero_orth b) (E.extLE_refl E.zero) ha)
        (C.tensorHom (E.zero_orth a) (C.idZero A) f))
      (C.regrade (E.add_extLE_add (hcd := hba) (E.zero_extLE b) (E.extLE_refl a))
        (C.tensorHom (E.zero_orth a) (C.idZero A) f)) :=
    C.regrade_heq rfl ((E.zero_add_eq b).trans hadd.symm) rfl rfl _ _ HEq.rfl
  exact h1.trans (h12.trans h2.symm)

private theorem whiskerLeft_idZero_regrade {a b : E} (hab : E.Orth a b) (hadd : E.add hab = b)
    (A : C.Obj) {X Y : C.Obj} (g : C.Hom b X Y) :
    C.castGrade (E.zero_add_eq b) (C.tensorHom (E.zero_orth b) (C.idZero A) g) =
      C.castGrade hadd (C.tensorHom hab ((C.fiberCat a).id A) g) := by
  refine eq_of_heq ?_
  have h1 : HEq (C.castGrade (E.zero_add_eq b) (C.tensorHom (E.zero_orth b) (C.idZero A) g))
      (C.tensorHom (E.zero_orth b) (C.idZero A) g) :=
    C.castGrade_heq (E.zero_add_eq b) _
  have h2 : HEq (C.castGrade hadd (C.tensorHom hab ((C.fiberCat a).id A) g))
      (C.regrade (E.add_extLE_add (hcd := hab) (E.zero_extLE a) (E.extLE_refl b))
        (C.tensorHom (E.zero_orth b) (C.idZero A) g)) := by
    refine (C.castGrade_heq hadd _).trans (heq_of_eq ?_)
    rw [C.id_eq_regrade_idZero a A]
    conv_lhs => rw [← C.regrade_refl g]
    exact (C.regrade_tensorHom (E.zero_orth b) hab (E.zero_extLE a) (E.extLE_refl b)
      (C.idZero A) g).symm
  have h12 : HEq (C.tensorHom (E.zero_orth b) (C.idZero A) g)
      (C.regrade (E.add_extLE_add (hcd := hab) (E.zero_extLE a) (E.extLE_refl b))
        (C.tensorHom (E.zero_orth b) (C.idZero A) g)) := by
    have hre : HEq (C.regrade (E.extLE_refl (E.add (E.zero_orth b)))
          (C.tensorHom (E.zero_orth b) (C.idZero A) g))
        (C.regrade (E.add_extLE_add (hcd := hab) (E.zero_extLE a) (E.extLE_refl b))
          (C.tensorHom (E.zero_orth b) (C.idZero A) g)) :=
      C.regrade_heq rfl ((E.zero_add_eq b).trans hadd.symm) rfl rfl _ _ HEq.rfl
    rw [C.regrade_refl] at hre
    exact hre
  exact h1.trans (h12.trans h2.symm)

private theorem whiskerRight_idZero_regrade {a b : E} (hba : E.Orth b a) (hadd : E.add hba = b)
    {X Y : C.Obj} (g : C.Hom b X Y) (A : C.Obj) :
    C.castGrade (E.add_zero_eq b) (C.tensorHom (E.orth_zero b) g (C.idZero A)) =
      C.castGrade hadd (C.tensorHom hba g ((C.fiberCat a).id A)) := by
  refine eq_of_heq ?_
  have h1 : HEq (C.castGrade (E.add_zero_eq b) (C.tensorHom (E.orth_zero b) g (C.idZero A)))
      (C.tensorHom (E.orth_zero b) g (C.idZero A)) :=
    C.castGrade_heq (E.add_zero_eq b) _
  have h2 : HEq (C.castGrade hadd (C.tensorHom hba g ((C.fiberCat a).id A)))
      (C.regrade (E.add_extLE_add (hcd := hba) (E.extLE_refl b) (E.zero_extLE a))
        (C.tensorHom (E.orth_zero b) g (C.idZero A))) := by
    refine (C.castGrade_heq hadd _).trans (heq_of_eq ?_)
    rw [C.id_eq_regrade_idZero a A]
    conv_lhs => rw [← C.regrade_refl g]
    exact (C.regrade_tensorHom (E.orth_zero b) hba (E.extLE_refl b) (E.zero_extLE a)
      g (C.idZero A)).symm
  have h12 : HEq (C.tensorHom (E.orth_zero b) g (C.idZero A))
      (C.regrade (E.add_extLE_add (hcd := hba) (E.extLE_refl b) (E.zero_extLE a))
        (C.tensorHom (E.orth_zero b) g (C.idZero A))) := by
    have hre : HEq (C.regrade (E.extLE_refl (E.add (E.orth_zero b)))
          (C.tensorHom (E.orth_zero b) g (C.idZero A)))
        (C.regrade (E.add_extLE_add (hcd := hba) (E.extLE_refl b) (E.zero_extLE a))
          (C.tensorHom (E.orth_zero b) g (C.idZero A))) :=
      C.regrade_heq rfl ((E.add_zero_eq b).trans hadd.symm) rfl rfl _ _ HEq.rfl
    rw [C.regrade_refl] at hre
    exact hre
  exact h1.trans (h12.trans h2.symm)

/-- Generalized graded interchange (left-then-right): for `a ≤ b` with `a ⊕ b = b`,
`(f_a^b ⋊ X') ≫ (Y ⋉ g) = f ⊗_{a, b} g`. -/
theorem interchange_le_left {a b : E} (hab : E.Orth a b) (ha : E.extLE a b) (hadd : E.add hab = b)
    {X Y X' Y' : C.Obj} (f : C.Hom a X Y) (g : C.Hom b X' Y') :
    (C.fiberCat b).comp
        ((C.fiberStrictPremonCat b).whiskerRight (C.regrade ha f) X')
        ((C.fiberStrictPremonCat b).whiskerLeft Y g) =
      C.castGrade hadd (C.tensorHom hab f g) := by
  change (C.fiberCat b).comp
      (C.castGrade (E.add_zero_eq b)
        (C.tensorHom (E.orth_zero b) (C.regrade ha f) (C.idZero X')))
      (C.castGrade (E.zero_add_eq b) (C.tensorHom (E.zero_orth b) (C.idZero Y) g)) = _
  rw [C.whiskerRight_regrade_absorbing hab ha hadd f X',
    C.whiskerLeft_idZero_regrade hab hadd Y g, ← C.castGrade_comp, ← C.tensorHom_comp]
  have hid1 : (C.fiberCat a).comp f ((C.fiberCat a).id Y) = f := (C.fiberCat a).comp_id f
  have hid2 : (C.fiberCat b).comp ((C.fiberCat b).id X') g = g := (C.fiberCat b).id_comp g
  rw [hid1, hid2]

/-- Generalized graded interchange (right-then-left): for `a ≤ b` with `a ⊕ b = b`,
`(X ⋉ g) ≫ (f_a^b ⋊ Y') = f ⊗_{a, b} g`. -/
theorem interchange_le_right {a b : E} (hab : E.Orth a b) (ha : E.extLE a b) (hadd : E.add hab = b)
    {X Y X' Y' : C.Obj} (f : C.Hom a X Y) (g : C.Hom b X' Y') :
    (C.fiberCat b).comp
        ((C.fiberStrictPremonCat b).whiskerLeft X g)
        ((C.fiberStrictPremonCat b).whiskerRight (C.regrade ha f) Y') =
      C.castGrade hadd (C.tensorHom hab f g) := by
  change (C.fiberCat b).comp
      (C.castGrade (E.zero_add_eq b) (C.tensorHom (E.zero_orth b) (C.idZero X) g))
      (C.castGrade (E.add_zero_eq b)
        (C.tensorHom (E.orth_zero b) (C.regrade ha f) (C.idZero Y'))) = _
  rw [C.whiskerLeft_idZero_regrade hab hadd X g,
    C.whiskerRight_regrade_absorbing hab ha hadd f Y', ← C.castGrade_comp, ← C.tensorHom_comp]
  have hid1 : (C.fiberCat a).comp ((C.fiberCat a).id X) f = f := (C.fiberCat a).id_comp f
  have hid2 : (C.fiberCat b).comp g ((C.fiberCat b).id Y') = g := (C.fiberCat b).comp_id g
  rw [hid1, hid2]

/-- Generalized graded interchange for `g ⊗_{b, a} f` (right-then-left): for `a ≤ b` with
`b ⊕ a = b`, `(g ⋊ X) ≫ (Y' ⋉ f_a^b) = g ⊗_{b, a} f`. -/
theorem interchange_ge_left {a b : E} (hba : E.Orth b a) (ha : E.extLE a b) (hadd : E.add hba = b)
    {X Y X' Y' : C.Obj} (g : C.Hom b X' Y') (f : C.Hom a X Y) :
    (C.fiberCat b).comp
        ((C.fiberStrictPremonCat b).whiskerRight g X)
        ((C.fiberStrictPremonCat b).whiskerLeft Y' (C.regrade ha f)) =
      C.castGrade hadd (C.tensorHom hba g f) := by
  change (C.fiberCat b).comp
      (C.castGrade (E.add_zero_eq b) (C.tensorHom (E.orth_zero b) g (C.idZero X)))
      (C.castGrade (E.zero_add_eq b)
        (C.tensorHom (E.zero_orth b) (C.idZero Y') (C.regrade ha f))) = _
  rw [C.whiskerRight_idZero_regrade hba hadd g X,
    C.whiskerLeft_regrade_absorbing hba ha hadd Y' f, ← C.castGrade_comp, ← C.tensorHom_comp]
  have hid1 : (C.fiberCat b).comp g ((C.fiberCat b).id Y') = g := (C.fiberCat b).comp_id g
  have hid2 : (C.fiberCat a).comp ((C.fiberCat a).id X) f = f := (C.fiberCat a).id_comp f
  rw [hid1, hid2]

/-- Generalized graded interchange for `g ⊗_{b, a} f` (left-then-right): for `a ≤ b` with
`b ⊕ a = b`, `(X' ⋉ f_a^b) ≫ (g ⋊ Y) = g ⊗_{b, a} f`. -/
theorem interchange_ge_right {a b : E} (hba : E.Orth b a) (ha : E.extLE a b) (hadd : E.add hba = b)
    {X Y X' Y' : C.Obj} (g : C.Hom b X' Y') (f : C.Hom a X Y) :
    (C.fiberCat b).comp
        ((C.fiberStrictPremonCat b).whiskerLeft X' (C.regrade ha f))
        ((C.fiberStrictPremonCat b).whiskerRight g Y) =
      C.castGrade hadd (C.tensorHom hba g f) := by
  change (C.fiberCat b).comp
      (C.castGrade (E.zero_add_eq b)
        (C.tensorHom (E.zero_orth b) (C.idZero X') (C.regrade ha f)))
      (C.castGrade (E.add_zero_eq b) (C.tensorHom (E.orth_zero b) g (C.idZero Y))) = _
  rw [C.whiskerLeft_regrade_absorbing hba ha hadd X' f,
    C.whiskerRight_idZero_regrade hba hadd g Y, ← C.castGrade_comp, ← C.tensorHom_comp]
  have hid1 : (C.fiberCat b).comp ((C.fiberCat b).id X') g = g := (C.fiberCat b).id_comp g
  have hid2 : (C.fiberCat a).comp f ((C.fiberCat a).id Y) = f := (C.fiberCat a).comp_id f
  rw [hid1, hid2]

/-- If `a ≤ b` absorbs `a` under `⊕` (`a ⊕ b = b`), every regraded morphism `f_a^b` is central
in the strict premonoidal fiber `C_b`. -/
theorem regrade_isCentral_of_add_eq {a b : E} (hab : E.Orth a b) (ha : E.extLE a b)
    (hadd : E.add hab = b) {X Y : C.Obj} (f : C.Hom a X Y) :
    (C.fiberStrictPremonCat b).IsCentral (C.regrade ha f) where
  central_left g :=
    (C.interchange_le_right hab ha hadd f g).trans (C.interchange_le_left hab ha hadd f g).symm
  central_right g :=
    have hba : E.Orth b a := E.orth_comm hab
    have hadd' : E.add hba = b := (E.add_comm_eq hba).trans hadd
    (C.interchange_ge_left hba ha hadd' g f).trans (C.interchange_ge_right hba ha hadd' g f).symm

end GradedMonCat

/-! ### Jeffrey triples and their category (Section 4.1c) -/

/-- A strict Jeffrey triple `(V, S, C, J : V → S, K : S → C)` sharing a common strict monoid of
objects, where `V` is cartesian strict monoidal (values), `S` is symmetric strict monoidal (pure
computations), `C` is symmetric strict premonoidal (effectful computations), `J` is a strict
symmetric monoidal identity-on-objects functor, and `K` is a strict symmetric premonoidal
identity-on-objects functor landing in the center of `C` (`arxivmain.tex` L1365–1388). -/
structure JeffreyTriple : Type (max u v + 1) where
  /-- Common type of objects of `V`, `S`, and `C`. -/
  Obj : Type u
  /-- Cartesian value category `V`. -/
  valStr : Category.{v} Obj
  /-- Symmetric monoidal pure category `S`. -/
  pureStr : Category.{v} Obj
  /-- Symmetric premonoidal effectful category `C`. -/
  effStr : Category.{v} Obj
  /-- Strict monoidal product on objects. -/
  tensorObj : Obj → Obj → Obj
  /-- Strict monoidal unit object `I`. -/
  tensorUnit : Obj
  /-- Strict associativity on objects. -/
  tensor_assoc (X Y Z : Obj) : tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z)
  /-- Strict left unit on objects. -/
  unit_tensor (X : Obj) : tensorObj tensorUnit X = X
  /-- Strict right unit on objects. -/
  tensor_unit (X : Obj) : tensorObj X tensorUnit = X
  /-- Monoidal product of morphisms in `V`. -/
  valTensorHom : ∀ {X₁ Y₁ X₂ Y₂ : Obj},
    valStr.Hom X₁ Y₁ → valStr.Hom X₂ Y₂ → valStr.Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  /-- Value tensor preserves identities. -/
  valTensorHom_id_id (X Y : Obj) :
    valTensorHom (valStr.id X) (valStr.id Y) = valStr.id (tensorObj X Y)
  /-- Value tensor interchanges with composition. -/
  valTensorHom_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (f₁ : valStr.Hom X₁ Y₁) (g₁ : valStr.Hom Y₁ Z₁)
    (f₂ : valStr.Hom X₂ Y₂) (g₂ : valStr.Hom Y₂ Z₂),
    valTensorHom (valStr.comp f₁ g₁) (valStr.comp f₂ g₂) =
      valStr.comp (valTensorHom f₁ f₂) (valTensorHom g₁ g₂)
  /-- Value tensor right unitality. -/
  valTensorHom_unit_right : ∀ {X Y : Obj} (f : valStr.Hom X Y),
    HEq (valTensorHom f (valStr.id tensorUnit)) f
  /-- Value tensor left unitality. -/
  valTensorHom_unit_left : ∀ {X Y : Obj} (f : valStr.Hom X Y),
    HEq (valTensorHom (valStr.id tensorUnit) f) f
  /-- Value tensor associativity. -/
  valTensorHom_assoc : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj}
    (f : valStr.Hom X₁ Y₁) (g : valStr.Hom X₂ Y₂) (h : valStr.Hom X₃ Y₃),
    HEq (valTensorHom (valTensorHom f g) h) (valTensorHom f (valTensorHom g h))
  /-- Terminal unit witness in `V`. -/
  isTerminalUnit : let _ := valStr; Limits.IsTerminal tensorUnit
  /-- First projection `X ⊗ Y ⟶ X` in `V`. -/
  fst (X Y : Obj) : valStr.Hom (tensorObj X Y) X
  /-- Second projection `X ⊗ Y ⟶ Y` in `V`. -/
  snd (X Y : Obj) : valStr.Hom (tensorObj X Y) Y
  /-- Compatibility of `fst` with discarding the right factor via the terminal unit. -/
  fst_def (X Y : Obj) :
    let _ := valStr
    fst X Y = valTensorHom (𝟙 X) (isTerminalUnit.from Y) ≫ eqToHom (tensor_unit X)
  /-- Compatibility of `snd` with discarding the left factor via the terminal unit. -/
  snd_def (X Y : Obj) :
    let _ := valStr
    snd X Y = valTensorHom (isTerminalUnit.from X) (𝟙 Y) ≫ eqToHom (unit_tensor Y)
  /-- Binary product limit witness for `(X ⊗ Y, fst X Y, snd X Y)` in `V`. -/
  isBinaryProduct (X Y : Obj) :
    let _ := valStr; Limits.IsLimit (Limits.BinaryFan.mk (fst X Y) (snd X Y))
  /-- Monoidal product of morphisms in `S`. -/
  pureTensorHom : ∀ {X₁ Y₁ X₂ Y₂ : Obj},
    pureStr.Hom X₁ Y₁ → pureStr.Hom X₂ Y₂ → pureStr.Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  /-- Pure tensor preserves identities. -/
  pureTensorHom_id_id (X Y : Obj) :
    pureTensorHom (pureStr.id X) (pureStr.id Y) = pureStr.id (tensorObj X Y)
  /-- Pure tensor interchanges with composition. -/
  pureTensorHom_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (f₁ : pureStr.Hom X₁ Y₁) (g₁ : pureStr.Hom Y₁ Z₁)
    (f₂ : pureStr.Hom X₂ Y₂) (g₂ : pureStr.Hom Y₂ Z₂),
    pureTensorHom (pureStr.comp f₁ g₁) (pureStr.comp f₂ g₂) =
      pureStr.comp (pureTensorHom f₁ f₂) (pureTensorHom g₁ g₂)
  /-- Pure tensor right unitality. -/
  pureTensorHom_unit_right : ∀ {X Y : Obj} (f : pureStr.Hom X Y),
    HEq (pureTensorHom f (pureStr.id tensorUnit)) f
  /-- Pure tensor left unitality. -/
  pureTensorHom_unit_left : ∀ {X Y : Obj} (f : pureStr.Hom X Y),
    HEq (pureTensorHom (pureStr.id tensorUnit) f) f
  /-- Pure tensor associativity. -/
  pureTensorHom_assoc : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj}
    (f : pureStr.Hom X₁ Y₁) (g : pureStr.Hom X₂ Y₂) (h : pureStr.Hom X₃ Y₃),
    HEq (pureTensorHom (pureTensorHom f g) h) (pureTensorHom f (pureTensorHom g h))
  /-- Symmetry braiding `σ^S_{X, Y}` in `S`. -/
  pureBraiding (X Y : Obj) : pureStr.Hom (tensorObj X Y) (tensorObj Y X)
  /-- Naturality of the pure braiding. -/
  pureBraiding_naturality : ∀ {X₁ X₂ Y₁ Y₂ : Obj}
    (f : pureStr.Hom X₁ X₂) (g : pureStr.Hom Y₁ Y₂),
    pureStr.comp (pureTensorHom f g) (pureBraiding X₂ Y₂) =
      pureStr.comp (pureBraiding X₁ Y₁) (pureTensorHom g f)
  /-- Symmetry of the pure braiding. -/
  pureBraiding_symm (X Y : Obj) :
    pureStr.comp (pureBraiding X Y) (pureBraiding Y X) = pureStr.id (tensorObj X Y)
  /-- Pure hexagon axiom. -/
  pureBraiding_assoc (X Y Z : Obj) :
    let _ := pureStr
    HEq (pureStr.comp (pureTensorHom (pureBraiding X Y) (pureStr.id Z))
      (pureStr.comp (eqToHom (tensor_assoc Y X Z))
        (pureTensorHom (pureStr.id Y) (pureBraiding X Z))))
      (pureBraiding X (tensorObj Y Z))
  /-- Pure braiding unit axiom. -/
  pureBraiding_unit (X : Obj) : HEq (pureBraiding X tensorUnit) (pureStr.id X)
  /-- Effectful left whiskering `A ⋉ f` in `C`. -/
  effWhiskerLeft (A : Obj) {X Y : Obj} (f : effStr.Hom X Y) :
    effStr.Hom (tensorObj A X) (tensorObj A Y)
  /-- Effectful left whiskering preserves identity. -/
  effWhiskerLeft_id (A X : Obj) :
    effWhiskerLeft A (effStr.id X) = effStr.id (tensorObj A X)
  /-- Effectful left whiskering preserves composition. -/
  effWhiskerLeft_comp (A : Obj) {X Y Z : Obj} (f : effStr.Hom X Y) (g : effStr.Hom Y Z) :
    effWhiskerLeft A (effStr.comp f g) = effStr.comp (effWhiskerLeft A f) (effWhiskerLeft A g)
  /-- Effectful right whiskering `f ⋊ A` in `C`. -/
  effWhiskerRight {X Y : Obj} (f : effStr.Hom X Y) (A : Obj) :
    effStr.Hom (tensorObj X A) (tensorObj Y A)
  /-- Effectful right whiskering preserves identity. -/
  effId_whiskerRight (X A : Obj) :
    effWhiskerRight (effStr.id X) A = effStr.id (tensorObj X A)
  /-- Effectful right whiskering preserves composition. -/
  effComp_whiskerRight {X Y Z : Obj} (f : effStr.Hom X Y) (g : effStr.Hom Y Z) (A : Obj) :
    effWhiskerRight (effStr.comp f g) A = effStr.comp (effWhiskerRight f A) (effWhiskerRight g A)
  /-- Effectful mixed associativity `(A ⋉ f) ⋊ B ≍ A ⋉ (f ⋊ B)`. -/
  effWhiskerLeft_whiskerRight (A : Obj) {X Y : Obj} (f : effStr.Hom X Y) (B : Obj) :
    HEq (effWhiskerRight (effWhiskerLeft A f) B) (effWhiskerLeft A (effWhiskerRight f B))
  /-- Effectful left associativity `(A ⊗ B) ⋉ f ≍ A ⋉ (B ⋉ f)`. -/
  effTensor_whiskerLeft (A B : Obj) {X Y : Obj} (f : effStr.Hom X Y) :
    HEq (effWhiskerLeft (tensorObj A B) f) (effWhiskerLeft A (effWhiskerLeft B f))
  /-- Effectful right associativity `f ⋊ (A ⊗ B) ≍ (f ⋊ A) ⋊ B`. -/
  effWhiskerRight_tensor {X Y : Obj} (f : effStr.Hom X Y) (A B : Obj) :
    HEq (effWhiskerRight f (tensorObj A B)) (effWhiskerRight (effWhiskerRight f A) B)
  /-- Effectful left unitality `I ⋉ f ≍ f`. -/
  effUnit_whiskerLeft {X Y : Obj} (f : effStr.Hom X Y) :
    HEq (effWhiskerLeft tensorUnit f) f
  /-- Effectful right unitality `f ⋊ I ≍ f`. -/
  effWhiskerRight_unit {X Y : Obj} (f : effStr.Hom X Y) :
    HEq (effWhiskerRight f tensorUnit) f
  /-- Effectful braiding `σ^C_{X, Y}` in `C`. -/
  effBraiding (X Y : Obj) : effStr.Hom (tensorObj X Y) (tensorObj Y X)
  /-- Each effectful braiding is central (left-then-right). -/
  effBraiding_central_left : ∀ (A B : Obj) {X Y : Obj} (g : effStr.Hom X Y),
    effStr.comp (effWhiskerLeft (tensorObj A B) g) (effWhiskerRight (effBraiding A B) Y) =
      effStr.comp (effWhiskerRight (effBraiding A B) X) (effWhiskerLeft (tensorObj B A) g)
  /-- Each effectful braiding is central (right-then-left). -/
  effBraiding_central_right : ∀ (A B : Obj) {X Y : Obj} (g : effStr.Hom X Y),
    effStr.comp (effWhiskerRight g (tensorObj A B)) (effWhiskerLeft Y (effBraiding A B)) =
      effStr.comp (effWhiskerLeft X (effBraiding A B)) (effWhiskerRight g (tensorObj B A))
  /-- Effectful braiding naturality on the left. -/
  effBraiding_naturality_left : ∀ {X Y : Obj} (f : effStr.Hom X Y) (Z : Obj),
    effStr.comp (effWhiskerRight f Z) (effBraiding Y Z) =
      effStr.comp (effBraiding X Z) (effWhiskerLeft Z f)
  /-- Effectful braiding naturality on the right. -/
  effBraiding_naturality_right : ∀ (Z : Obj) {X Y : Obj} (f : effStr.Hom X Y),
    effStr.comp (effWhiskerLeft Z f) (effBraiding Z Y) =
      effStr.comp (effBraiding Z X) (effWhiskerRight f Z)
  /-- Symmetry of the effectful braiding. -/
  effBraiding_symm (X Y : Obj) :
    effStr.comp (effBraiding X Y) (effBraiding Y X) = effStr.id (tensorObj X Y)
  /-- Effectful hexagon axiom. -/
  effBraiding_assoc (X Y Z : Obj) :
    let _ := effStr
    HEq (effStr.comp (effWhiskerRight (effBraiding X Y) Z)
      (effStr.comp (eqToHom (tensor_assoc Y X Z))
        (effWhiskerLeft Y (effBraiding X Z))))
      (effBraiding X (tensorObj Y Z))
  /-- Effectful braiding unit axiom. -/
  effBraiding_unit (X : Obj) : HEq (effBraiding X tensorUnit) (effStr.id X)
  /-- Identity-on-objects inclusion functor `J : V → S`. -/
  jMap : ∀ {X Y : Obj}, valStr.Hom X Y → pureStr.Hom X Y
  /-- Preservation of identities by `J`. -/
  jMap_id (X : Obj) : jMap (valStr.id X) = pureStr.id X
  /-- Preservation of composition by `J`. -/
  jMap_comp : ∀ {X Y Z : Obj} (f : valStr.Hom X Y) (g : valStr.Hom Y Z),
    jMap (valStr.comp f g) = pureStr.comp (jMap f) (jMap g)
  /-- Preservation of tensor products by `J`. -/
  jMap_tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (f : valStr.Hom X₁ Y₁) (g : valStr.Hom X₂ Y₂),
    jMap (valTensorHom f g) = pureTensorHom (jMap f) (jMap g)
  /-- Preservation of the canonical cartesian braiding by `J`. -/
  jMap_braiding (X Y : Obj) :
    let _ := valStr
    jMap ((isBinaryProduct Y X).lift (Limits.BinaryFan.mk (snd X Y) (fst X Y))) = pureBraiding X Y
  /-- Identity-on-objects inclusion functor `K : S → C`. -/
  kMap : ∀ {X Y : Obj}, pureStr.Hom X Y → effStr.Hom X Y
  /-- Preservation of identities by `K`. -/
  kMap_id (X : Obj) : kMap (pureStr.id X) = effStr.id X
  /-- Preservation of composition by `K`. -/
  kMap_comp : ∀ {X Y Z : Obj} (f : pureStr.Hom X Y) (g : pureStr.Hom Y Z),
    kMap (pureStr.comp f g) = effStr.comp (kMap f) (kMap g)
  /-- Preservation of left whiskering by `K`. -/
  kMap_whiskerLeft (A : Obj) {X Y : Obj} (f : pureStr.Hom X Y) :
    kMap (pureTensorHom (pureStr.id A) f) = effWhiskerLeft A (kMap f)
  /-- Preservation of right whiskering by `K`. -/
  kMap_whiskerRight {X Y : Obj} (f : pureStr.Hom X Y) (A : Obj) :
    kMap (pureTensorHom f (pureStr.id A)) = effWhiskerRight (kMap f) A
  /-- Centrality of the image of `K` (left-then-right interchange). -/
  kMap_central_left : ∀ {A B X Y : Obj} (f : pureStr.Hom A B) (g : effStr.Hom X Y),
    effStr.comp (effWhiskerLeft A g) (effWhiskerRight (kMap f) Y) =
      effStr.comp (effWhiskerRight (kMap f) X) (effWhiskerLeft B g)
  /-- Centrality of the image of `K` (right-then-left interchange). -/
  kMap_central_right : ∀ {A B X Y : Obj} (f : pureStr.Hom A B) (g : effStr.Hom X Y),
    effStr.comp (effWhiskerRight g A) (effWhiskerLeft Y (kMap f)) =
      effStr.comp (effWhiskerLeft X (kMap f)) (effWhiskerRight g B)
  /-- Preservation of symmetry braidings by `K`. -/
  kMap_braiding (X Y : Obj) : kMap (pureBraiding X Y) = effBraiding X Y

namespace JeffreyTriple

/-- Extensionality for `JeffreyTriple` across heterogeneous equality of data fields. -/
theorem ext_of_heq {T₁ T₂ : JeffreyTriple.{v, u}}
    (hObj : T₁.Obj = T₂.Obj)
    (hvalStr : HEq T₁.valStr T₂.valStr)
    (hpureStr : HEq T₁.pureStr T₂.pureStr)
    (heffStr : HEq T₁.effStr T₂.effStr)
    (htensorObj : HEq T₁.tensorObj T₂.tensorObj)
    (htensorUnit : HEq T₁.tensorUnit T₂.tensorUnit)
    (hvalTensorHom : HEq (@T₁.valTensorHom) (@T₂.valTensorHom))
    (hisTerm : HEq T₁.isTerminalUnit T₂.isTerminalUnit)
    (hfst : HEq T₁.fst T₂.fst)
    (hsnd : HEq T₁.snd T₂.snd)
    (hisProd : HEq T₁.isBinaryProduct T₂.isBinaryProduct)
    (hpureTensorHom : HEq (@T₁.pureTensorHom) (@T₂.pureTensorHom))
    (hpureBraiding : HEq T₁.pureBraiding T₂.pureBraiding)
    (heffWhiskerLeft : HEq (@T₁.effWhiskerLeft) (@T₂.effWhiskerLeft))
    (heffWhiskerRight : HEq (@T₁.effWhiskerRight) (@T₂.effWhiskerRight))
    (heffBraiding : HEq T₁.effBraiding T₂.effBraiding)
    (hjMap : HEq (@T₁.jMap) (@T₂.jMap))
    (hkMap : HEq (@T₁.kMap) (@T₂.kMap)) : T₁ = T₂ := by
  cases T₁; cases T₂; dsimp only at *; subst hObj
  cases eq_of_heq hvalStr; cases eq_of_heq hpureStr; cases eq_of_heq heffStr
  cases eq_of_heq htensorObj; cases eq_of_heq htensorUnit
  cases eq_of_heq hvalTensorHom; cases eq_of_heq hisTerm
  cases eq_of_heq hfst; cases eq_of_heq hsnd; cases eq_of_heq hisProd
  cases eq_of_heq hpureTensorHom; cases eq_of_heq hpureBraiding
  cases eq_of_heq heffWhiskerLeft; cases eq_of_heq heffWhiskerRight
  cases eq_of_heq heffBraiding; cases eq_of_heq hjMap; cases eq_of_heq hkMap
  rfl

/-- Underlying cartesian strict monoidal category `V` of a Jeffrey triple. -/
@[expose]
def toValCartStrictMonCat (T : JeffreyTriple.{v, u}) : CartStrictMonCat.{v, u} where
  Obj := T.Obj
  str := T.valStr
  tensorObj := T.tensorObj
  tensorUnit := T.tensorUnit
  tensor_assoc := T.tensor_assoc
  unit_tensor := T.unit_tensor
  tensor_unit := T.tensor_unit
  tensorHom := T.valTensorHom
  tensorHom_id_id := T.valTensorHom_id_id
  tensorHom_comp := T.valTensorHom_comp
  tensorHom_unit_right := T.valTensorHom_unit_right
  tensorHom_unit_left := T.valTensorHom_unit_left
  tensorHom_assoc := T.valTensorHom_assoc
  isTerminalUnit := T.isTerminalUnit
  fst := T.fst
  snd := T.snd
  fst_def := T.fst_def
  snd_def := T.snd_def
  isBinaryProduct := T.isBinaryProduct

/-- Canonical cartesian symmetry braiding `⟨π₂, π₁⟩` in `V`. -/
@[expose]
def valBraiding (T : JeffreyTriple.{v, u}) (X Y : T.Obj) :
    T.valStr.Hom (T.tensorObj X Y) (T.tensorObj Y X) :=
  T.toValCartStrictMonCat.lift (T.snd X Y) (T.fst X Y)

/-- Underlying symmetric strict monoidal category `S` of a Jeffrey triple. -/
@[expose]
def toPureSymStrictMonCat (T : JeffreyTriple.{v, u}) : SymStrictMonCat.{v, u} where
  Obj := T.Obj
  str := T.pureStr
  tensorObj := T.tensorObj
  tensorUnit := T.tensorUnit
  tensor_assoc := T.tensor_assoc
  unit_tensor := T.unit_tensor
  tensor_unit := T.tensor_unit
  tensorHom := T.pureTensorHom
  tensorHom_id_id := T.pureTensorHom_id_id
  tensorHom_comp := T.pureTensorHom_comp
  tensorHom_unit_right := T.pureTensorHom_unit_right
  tensorHom_unit_left := T.pureTensorHom_unit_left
  tensorHom_assoc := T.pureTensorHom_assoc
  braiding := T.pureBraiding
  braiding_naturality := T.pureBraiding_naturality
  braiding_symm := T.pureBraiding_symm
  braiding_assoc := T.pureBraiding_assoc
  braiding_unit := T.pureBraiding_unit

/-- Underlying symmetric strict premonoidal category `C` of a Jeffrey triple. -/
@[expose]
def toEffSymStrictPremonCat (T : JeffreyTriple.{v, u}) : SymStrictPremonCat.{v, u} where
  Obj := T.Obj
  str := T.effStr
  tensorObj := T.tensorObj
  tensorUnit := T.tensorUnit
  tensor_assoc := T.tensor_assoc
  unit_tensor := T.unit_tensor
  tensor_unit := T.tensor_unit
  whiskerLeft := T.effWhiskerLeft
  whiskerLeft_id := T.effWhiskerLeft_id
  whiskerLeft_comp := T.effWhiskerLeft_comp
  whiskerRight := T.effWhiskerRight
  id_whiskerRight := T.effId_whiskerRight
  comp_whiskerRight := T.effComp_whiskerRight
  whiskerLeft_whiskerRight := T.effWhiskerLeft_whiskerRight
  tensor_whiskerLeft := T.effTensor_whiskerLeft
  whiskerRight_tensor := T.effWhiskerRight_tensor
  unit_whiskerLeft := T.effUnit_whiskerLeft
  whiskerRight_unit := T.effWhiskerRight_unit
  braiding := T.effBraiding
  braiding_central A B := ⟨T.effBraiding_central_left A B, T.effBraiding_central_right A B⟩
  braiding_naturality_left := T.effBraiding_naturality_left
  braiding_naturality_right := T.effBraiding_naturality_right
  braiding_symm := T.effBraiding_symm
  braiding_assoc := T.effBraiding_assoc
  braiding_unit := T.effBraiding_unit

/-- Symmetric strict effectful category `(S, C, K)` of pure and effectful computations. -/
@[expose]
def toPureEffSymStrictEffectfulCat (T : JeffreyTriple.{v, u}) : SymStrictEffectfulCat.{v, u} where
  Obj := T.Obj
  pureStr := T.pureStr
  effStr := T.effStr
  tensorObj := T.tensorObj
  tensorUnit := T.tensorUnit
  tensor_assoc := T.tensor_assoc
  unit_tensor := T.unit_tensor
  tensor_unit := T.tensor_unit
  pureTensorHom := T.pureTensorHom
  pureTensorHom_id_id := T.pureTensorHom_id_id
  pureTensorHom_comp := T.pureTensorHom_comp
  pureTensorHom_unit_right := T.pureTensorHom_unit_right
  pureTensorHom_unit_left := T.pureTensorHom_unit_left
  pureTensorHom_assoc := T.pureTensorHom_assoc
  effWhiskerLeft := T.effWhiskerLeft
  effWhiskerLeft_id := T.effWhiskerLeft_id
  effWhiskerLeft_comp := T.effWhiskerLeft_comp
  effWhiskerRight := T.effWhiskerRight
  effId_whiskerRight := T.effId_whiskerRight
  effComp_whiskerRight := T.effComp_whiskerRight
  effWhiskerLeft_whiskerRight := T.effWhiskerLeft_whiskerRight
  effTensor_whiskerLeft := T.effTensor_whiskerLeft
  effWhiskerRight_tensor := T.effWhiskerRight_tensor
  effUnit_whiskerLeft := T.effUnit_whiskerLeft
  effWhiskerRight_unit := T.effWhiskerRight_unit
  eta := T.kMap
  eta_id := T.kMap_id
  eta_comp := T.kMap_comp
  eta_whiskerLeft := T.kMap_whiskerLeft
  eta_whiskerRight := T.kMap_whiskerRight
  eta_central_left := T.kMap_central_left
  eta_central_right := T.kMap_central_right
  braiding := T.pureBraiding
  braiding_naturality := T.pureBraiding_naturality
  braiding_symm := T.pureBraiding_symm
  braiding_assoc := T.pureBraiding_assoc
  braiding_unit := T.pureBraiding_unit
  effBraiding := T.effBraiding
  effBraiding_central_left := T.effBraiding_central_left
  effBraiding_central_right := T.effBraiding_central_right
  effBraiding_naturality_left := T.effBraiding_naturality_left
  effBraiding_naturality_right := T.effBraiding_naturality_right
  effBraiding_symm := T.effBraiding_symm
  effBraiding_assoc := T.effBraiding_assoc
  effBraiding_unit := T.effBraiding_unit
  eta_braiding := T.kMap_braiding

/-- Freyd category `(V, C, K ∘ J)` induced by forgetting the intermediate pure stage. -/
@[expose]
def toValEffFreydCat (T : JeffreyTriple.{v, u}) : FreydCat.{v, u} where
  Obj := T.Obj
  pureStr := T.valStr
  effStr := T.effStr
  tensorObj := T.tensorObj
  tensorUnit := T.tensorUnit
  tensor_assoc := T.tensor_assoc
  unit_tensor := T.unit_tensor
  tensor_unit := T.tensor_unit
  pureTensorHom := T.valTensorHom
  pureTensorHom_id_id := T.valTensorHom_id_id
  pureTensorHom_comp := T.valTensorHom_comp
  pureTensorHom_unit_right := T.valTensorHom_unit_right
  pureTensorHom_unit_left := T.valTensorHom_unit_left
  pureTensorHom_assoc := T.valTensorHom_assoc
  effWhiskerLeft := T.effWhiskerLeft
  effWhiskerLeft_id := T.effWhiskerLeft_id
  effWhiskerLeft_comp := T.effWhiskerLeft_comp
  effWhiskerRight := T.effWhiskerRight
  effId_whiskerRight := T.effId_whiskerRight
  effComp_whiskerRight := T.effComp_whiskerRight
  effWhiskerLeft_whiskerRight := T.effWhiskerLeft_whiskerRight
  effTensor_whiskerLeft := T.effTensor_whiskerLeft
  effWhiskerRight_tensor := T.effWhiskerRight_tensor
  effUnit_whiskerLeft := T.effUnit_whiskerLeft
  effWhiskerRight_unit := T.effWhiskerRight_unit
  eta := fun f ↦ T.kMap (T.jMap f)
  eta_id X := by rw [T.jMap_id, T.kMap_id]
  eta_comp f g := by rw [T.jMap_comp, T.kMap_comp]
  eta_whiskerLeft A {_ _} f := by rw [T.jMap_tensorHom, T.jMap_id, T.kMap_whiskerLeft]
  eta_whiskerRight {_ _} f A := by rw [T.jMap_tensorHom, T.jMap_id, T.kMap_whiskerRight]
  eta_central_left f g := T.kMap_central_left (T.jMap f) g
  eta_central_right f g := T.kMap_central_right (T.jMap f) g
  braiding := T.toValCartStrictMonCat.toSymStrictMonCat.braiding
  braiding_naturality := T.toValCartStrictMonCat.toSymStrictMonCat.braiding_naturality
  braiding_symm := T.toValCartStrictMonCat.toSymStrictMonCat.braiding_symm
  braiding_assoc := T.toValCartStrictMonCat.toSymStrictMonCat.braiding_assoc
  braiding_unit := T.toValCartStrictMonCat.toSymStrictMonCat.braiding_unit
  effBraiding := T.effBraiding
  effBraiding_central_left := T.effBraiding_central_left
  effBraiding_central_right := T.effBraiding_central_right
  effBraiding_naturality_left := T.effBraiding_naturality_left
  effBraiding_naturality_right := T.effBraiding_naturality_right
  effBraiding_symm := T.effBraiding_symm
  effBraiding_assoc := T.effBraiding_assoc
  effBraiding_unit := T.effBraiding_unit
  eta_braiding X Y :=
    have hbr : T.jMap (T.toValCartStrictMonCat.lift (T.snd X Y) (T.fst X Y)) =
        T.pureBraiding X Y :=
      T.jMap_braiding X Y
    (congrArg T.kMap hbr).trans (T.kMap_braiding X Y)
  isTerminalUnit := T.isTerminalUnit
  fst := T.fst
  snd := T.snd
  fst_def := T.fst_def
  snd_def := T.snd_def
  isBinaryProduct := T.isBinaryProduct

/-- Morphisms in `S` coming from `J : V → S` are automatically central when `S` is viewed inside
`C`, and morphisms in `C` coming from `K : S → C` are central in `C`. -/
theorem kMap_isCentral (T : JeffreyTriple.{v, u}) {A B : T.Obj} (f : T.pureStr.Hom A B) :
    T.toEffSymStrictPremonCat.toStrictPremonCat.IsCentral (T.kMap f) where
  central_left g := T.kMap_central_left f g
  central_right g := T.kMap_central_right f g

end JeffreyTriple

/-- A morphism of Jeffrey triples `T₁ → T₂`: a shared object monoid homomorphism together with
strict monoidal/premonoidal functors `(F₀ : V₁ → V₂, F₁ : S₁ → S₂, F₂ : C₁ → C₂)` commuting with
`J` and `K`. -/
structure JeffreyTripleHom (T₁ T₂ : JeffreyTriple.{v, u}) : Type (max u v) where
  /-- Common map on objects. -/
  objMap : T₁.Obj → T₂.Obj
  /-- Strict preservation of the tensor unit. -/
  map_tensorUnit : objMap T₁.tensorUnit = T₂.tensorUnit
  /-- Strict preservation of object tensor products. -/
  map_tensorObj (X Y : T₁.Obj) :
    objMap (T₁.tensorObj X Y) = T₂.tensorObj (objMap X) (objMap Y)
  /-- Action `F₀` on value morphisms. -/
  valMap : ∀ {X Y : T₁.Obj}, T₁.valStr.Hom X Y → T₂.valStr.Hom (objMap X) (objMap Y)
  /-- Value functoriality on identities. -/
  valMap_id (X : T₁.Obj) : valMap (T₁.valStr.id X) = T₂.valStr.id (objMap X)
  /-- Value functoriality on composition. -/
  valMap_comp : ∀ {X Y Z : T₁.Obj} (f : T₁.valStr.Hom X Y) (g : T₁.valStr.Hom Y Z),
    valMap (T₁.valStr.comp f g) = T₂.valStr.comp (valMap f) (valMap g)
  /-- Preservation of value monoidal products. -/
  map_valTensorHom : ∀ {X₁ Y₁ X₂ Y₂ : T₁.Obj}
    (f : T₁.valStr.Hom X₁ Y₁) (g : T₁.valStr.Hom X₂ Y₂),
    HEq (valMap (T₁.valTensorHom f g)) (T₂.valTensorHom (valMap f) (valMap g))
  /-- Action `F₁` on pure morphisms. -/
  pureMap : ∀ {X Y : T₁.Obj}, T₁.pureStr.Hom X Y → T₂.pureStr.Hom (objMap X) (objMap Y)
  /-- Pure functoriality on identities. -/
  pureMap_id (X : T₁.Obj) : pureMap (T₁.pureStr.id X) = T₂.pureStr.id (objMap X)
  /-- Pure functoriality on composition. -/
  pureMap_comp : ∀ {X Y Z : T₁.Obj} (f : T₁.pureStr.Hom X Y) (g : T₁.pureStr.Hom Y Z),
    pureMap (T₁.pureStr.comp f g) = T₂.pureStr.comp (pureMap f) (pureMap g)
  /-- Preservation of pure monoidal products. -/
  map_pureTensorHom : ∀ {X₁ Y₁ X₂ Y₂ : T₁.Obj}
    (f : T₁.pureStr.Hom X₁ Y₁) (g : T₁.pureStr.Hom X₂ Y₂),
    HEq (pureMap (T₁.pureTensorHom f g)) (T₂.pureTensorHom (pureMap f) (pureMap g))
  /-- Action `F₂` on effectful morphisms. -/
  effMap : ∀ {X Y : T₁.Obj}, T₁.effStr.Hom X Y → T₂.effStr.Hom (objMap X) (objMap Y)
  /-- Effectful functoriality on identities. -/
  effMap_id (X : T₁.Obj) : effMap (T₁.effStr.id X) = T₂.effStr.id (objMap X)
  /-- Effectful functoriality on composition. -/
  effMap_comp : ∀ {X Y Z : T₁.Obj} (f : T₁.effStr.Hom X Y) (g : T₁.effStr.Hom Y Z),
    effMap (T₁.effStr.comp f g) = T₂.effStr.comp (effMap f) (effMap g)
  /-- Preservation of effectful left whiskering. -/
  map_effWhiskerLeft : ∀ (A : T₁.Obj) {X Y : T₁.Obj} (f : T₁.effStr.Hom X Y),
    HEq (effMap (T₁.effWhiskerLeft A f)) (T₂.effWhiskerLeft (objMap A) (effMap f))
  /-- Preservation of effectful right whiskering. -/
  map_effWhiskerRight : ∀ {X Y : T₁.Obj} (f : T₁.effStr.Hom X Y) (A : T₁.Obj),
    HEq (effMap (T₁.effWhiskerRight f A)) (T₂.effWhiskerRight (effMap f) (objMap A))
  /-- Commutation with `J : V → S`. -/
  comm_jMap : ∀ {X Y : T₁.Obj} (f : T₁.valStr.Hom X Y),
    pureMap (T₁.jMap f) = T₂.jMap (valMap f)
  /-- Commutation with `K : S → C`. -/
  comm_kMap : ∀ {X Y : T₁.Obj} (f : T₁.pureStr.Hom X Y),
    effMap (T₁.kMap f) = T₂.kMap (pureMap f)

namespace JeffreyTripleHom

@[ext]
theorem ext {T₁ T₂ : JeffreyTriple.{v, u}} {F G : JeffreyTripleHom T₁ T₂}
    (hobj : ∀ X : T₁.Obj, F.objMap X = G.objMap X)
    (hval : ∀ {X Y : T₁.Obj} (f : T₁.valStr.Hom X Y), HEq (F.valMap f) (G.valMap f))
    (hpure : ∀ {X Y : T₁.Obj} (f : T₁.pureStr.Hom X Y), HEq (F.pureMap f) (G.pureMap f))
    (heff : ∀ {X Y : T₁.Obj} (f : T₁.effStr.Hom X Y), HEq (F.effMap f) (G.effMap f)) :
    F = G := by
  have hfun : F.objMap = G.objMap := funext hobj
  cases F with
  | mk oF _ _ vF _ _ _ pF _ _ _ eF _ _ _ _ _ _ =>
    cases G with
    | mk oG _ _ vG _ _ _ pG _ _ _ eG _ _ _ _ _ _ =>
      dsimp only at hfun; subst hfun
      have hv : @vF = @vG := funext fun _ ↦ funext fun _ ↦ funext fun f ↦ eq_of_heq (hval f)
      have hp : @pF = @pG := funext fun _ ↦ funext fun _ ↦ funext fun f ↦ eq_of_heq (hpure f)
      have he : @eF = @eG := funext fun _ ↦ funext fun _ ↦ funext fun f ↦ eq_of_heq (heff f)
      subst hv; subst hp; subst he; rfl

/-- Value component `F₀ : V₁ → V₂` as a cartesian strict monoidal functor. -/
@[expose]
def toValCartStrictMonFunctor {T₁ T₂ : JeffreyTriple.{v, u}} (F : JeffreyTripleHom T₁ T₂) :
    CartStrictMonFunctor T₁.toValCartStrictMonCat T₂.toValCartStrictMonCat where
  toFunctor :=
    let _ := T₁.valStr
    let _ := T₂.valStr
    { obj := F.objMap
      map := F.valMap
      map_id := F.valMap_id
      map_comp := F.valMap_comp }
  map_tensorUnit := F.map_tensorUnit
  map_tensorObj := F.map_tensorObj
  map_tensorHom := F.map_valTensorHom

/-- Pure component `F₁ : S₁ → S₂` as a `StrictMonFunctor`. -/
@[expose]
def toPureStrictMonFunctor {T₁ T₂ : JeffreyTriple.{v, u}} (F : JeffreyTripleHom T₁ T₂) :
    StrictMonFunctor T₁.toPureSymStrictMonCat.toStrictMonCat
      T₂.toPureSymStrictMonCat.toStrictMonCat where
  toFunctor :=
    let _ := T₁.pureStr
    let _ := T₂.pureStr
    { obj := F.objMap
      map := F.pureMap
      map_id := F.pureMap_id
      map_comp := F.pureMap_comp }
  map_tensorUnit := F.map_tensorUnit
  map_tensorObj := F.map_tensorObj
  map_tensorHom := F.map_pureTensorHom

/-- Effectful component `F₂ : C₁ → C₂` as a `StrictPremonFunctor`. -/
@[expose]
def toEffStrictPremonFunctor {T₁ T₂ : JeffreyTriple.{v, u}} (F : JeffreyTripleHom T₁ T₂) :
    StrictPremonFunctor T₁.toEffSymStrictPremonCat.toStrictPremonCat
      T₂.toEffSymStrictPremonCat.toStrictPremonCat where
  toFunctor :=
    let _ := T₁.effStr
    let _ := T₂.effStr
    { obj := F.objMap
      map := F.effMap
      map_id := F.effMap_id
      map_comp := F.effMap_comp }
  map_tensorUnit := F.map_tensorUnit
  map_tensorObj := F.map_tensorObj
  map_whiskerLeft := F.map_effWhiskerLeft
  map_whiskerRight := F.map_effWhiskerRight

/-- Automatic preservation of the cartesian value braiding `⟨π₂, π₁⟩` by `F₀`. -/
theorem map_valBraiding {T₁ T₂ : JeffreyTriple.{v, u}} (F : JeffreyTripleHom T₁ T₂)
    (X Y : T₁.Obj) :
    HEq (F.valMap (T₁.valBraiding X Y)) (T₂.valBraiding (F.objMap X) (F.objMap Y)) :=
  CartStrictMonCat.map_lift_snd_fst F.toValCartStrictMonFunctor X Y

private lemma jMap_eqToHom (T : JeffreyTriple.{v, u}) {X Y : T.Obj} (h : X = Y) :
    T.jMap (@eqToHom T.Obj T.valStr.toCategoryStruct X Y h) =
      @eqToHom T.Obj T.pureStr.toCategoryStruct X Y h := by
  subst h; exact T.jMap_id X

private lemma kMap_eqToHom (T : JeffreyTriple.{v, u}) {X Y : T.Obj} (h : X = Y) :
    T.kMap (@eqToHom T.Obj T.pureStr.toCategoryStruct X Y h) =
      @eqToHom T.Obj T.effStr.toCategoryStruct X Y h := by
  subst h; exact T.kMap_id X

/-- Automatic preservation of the pure braiding by `F₁`. -/
theorem map_pureBraiding {T₁ T₂ : JeffreyTriple.{v, u}} (F : JeffreyTripleHom T₁ T₂)
    (X Y : T₁.Obj) :
    HEq (F.pureMap (T₁.pureBraiding X Y)) (T₂.pureBraiding (F.objMap X) (F.objMap Y)) := by
  have hb1 : T₁.jMap (T₁.valBraiding X Y) = T₁.pureBraiding X Y := T₁.jMap_braiding X Y
  have hb2 : T₂.jMap (T₂.valBraiding (F.objMap X) (F.objMap Y)) =
      T₂.pureBraiding (F.objMap X) (F.objMap Y) :=
    T₂.jMap_braiding (F.objMap X) (F.objMap Y)
  rw [← hb1, F.comm_jMap, ← hb2]
  have h := @eqToHom_comp_eq_of_heq T₂.Obj T₂.valStr _ _ _ _
    (F.map_tensorObj X Y) (F.map_tensorObj Y X) _ _ (F.map_valBraiding X Y)
  have hJ := congrArg T₂.jMap h
  rw [T₂.jMap_comp, T₂.jMap_comp, jMap_eqToHom, jMap_eqToHom] at hJ
  let _ := T₂.pureStr
  exact heq_of_eqToHom_comp_eq (F.map_tensorObj X Y) (F.map_tensorObj Y X) hJ

/-- Automatic preservation of the effectful braiding by `F₂`. -/
theorem map_effBraiding {T₁ T₂ : JeffreyTriple.{v, u}} (F : JeffreyTripleHom T₁ T₂)
    (X Y : T₁.Obj) :
    HEq (F.effMap (T₁.effBraiding X Y)) (T₂.effBraiding (F.objMap X) (F.objMap Y)) := by
  rw [← T₁.kMap_braiding X Y, F.comm_kMap, ← T₂.kMap_braiding]
  have h := @eqToHom_comp_eq_of_heq T₂.Obj T₂.pureStr _ _ _ _
    (F.map_tensorObj X Y) (F.map_tensorObj Y X) _ _ (F.map_pureBraiding X Y)
  have hK := congrArg T₂.kMap h
  rw [T₂.kMap_comp, T₂.kMap_comp, kMap_eqToHom, kMap_eqToHom] at hK
  let _ := T₂.effStr
  exact heq_of_eqToHom_comp_eq (F.map_tensorObj X Y) (F.map_tensorObj Y X) hK

/-- Identity morphism of Jeffrey triples. -/
@[expose]
def id (T : JeffreyTriple.{v, u}) : JeffreyTripleHom T T where
  objMap x := x
  map_tensorUnit := rfl
  map_tensorObj _ _ := rfl
  valMap f := f
  valMap_id _ := rfl
  valMap_comp _ _ := rfl
  map_valTensorHom _ _ := HEq.rfl
  pureMap f := f
  pureMap_id _ := rfl
  pureMap_comp _ _ := rfl
  map_pureTensorHom _ _ := HEq.rfl
  effMap f := f
  effMap_id _ := rfl
  effMap_comp _ _ := rfl
  map_effWhiskerLeft _ {_ _} _ := HEq.rfl
  map_effWhiskerRight {_ _} _ _ := HEq.rfl
  comm_jMap _ := rfl
  comm_kMap _ := rfl

/-- Composition of morphisms of Jeffrey triples. -/
@[expose]
def comp {T₁ T₂ T₃ : JeffreyTriple.{v, u}}
    (F : JeffreyTripleHom T₁ T₂) (G : JeffreyTripleHom T₂ T₃) : JeffreyTripleHom T₁ T₃ where
  objMap x := G.objMap (F.objMap x)
  map_tensorUnit := by rw [F.map_tensorUnit, G.map_tensorUnit]
  map_tensorObj X Y := by rw [F.map_tensorObj, G.map_tensorObj]
  valMap f := G.valMap (F.valMap f)
  valMap_id X := by rw [F.valMap_id, G.valMap_id]
  valMap_comp f g := by rw [F.valMap_comp, G.valMap_comp]
  map_valTensorHom f g :=
    (F.toValCartStrictMonFunctor.comp G.toValCartStrictMonFunctor).map_tensorHom f g
  pureMap f := G.pureMap (F.pureMap f)
  pureMap_id X := by rw [F.pureMap_id, G.pureMap_id]
  pureMap_comp f g := by rw [F.pureMap_comp, G.pureMap_comp]
  map_pureTensorHom f g :=
    (F.toPureStrictMonFunctor.comp G.toPureStrictMonFunctor).map_tensorHom f g
  effMap f := G.effMap (F.effMap f)
  effMap_id X := by rw [F.effMap_id, G.effMap_id]
  effMap_comp f g := by rw [F.effMap_comp, G.effMap_comp]
  map_effWhiskerLeft A {X Y} f :=
    (F.toEffStrictPremonFunctor.comp G.toEffStrictPremonFunctor).map_whiskerLeft A f
  map_effWhiskerRight {X Y} f A :=
    (F.toEffStrictPremonFunctor.comp G.toEffStrictPremonFunctor).map_whiskerRight f A
  comm_jMap f := by rw [F.comm_jMap, G.comm_jMap]
  comm_kMap f := by rw [F.comm_kMap, G.comm_kMap]

end JeffreyTripleHom

/-- Category instance on `JeffreyTriple`. -/
@[implicit_reducible]
instance instCategoryJeffreyTriple : Category.{max u v} JeffreyTriple.{v, u} where
  Hom := JeffreyTripleHom
  id := JeffreyTripleHom.id
  comp := JeffreyTripleHom.comp
  id_comp _ := JeffreyTripleHom.ext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  comp_id _ := JeffreyTripleHom.ext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  assoc _ _ _ := JeffreyTripleHom.ext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

private theorem jeffreyTripleHom_eq_eqToHom_comp
    {T' T S' S : JeffreyTriple.{v, u}} (hT : T' = T) (hS : S' = S)
    (F' : T' ⟶ S') (F : T ⟶ S)
    (hobj : ∀ (X' : T'.Obj) (X : T.Obj), HEq X' X → HEq (F'.objMap X') (F.objMap X))
    (hval : ∀ {X' Y' : T'.Obj} {X Y : T.Obj}
      (f' : T'.valStr.Hom X' Y') (f : T.valStr.Hom X Y),
      HEq X' X → HEq Y' Y → HEq f' f → HEq (F'.valMap f') (F.valMap f))
    (hpure : ∀ {X' Y' : T'.Obj} {X Y : T.Obj}
      (f' : T'.pureStr.Hom X' Y') (f : T.pureStr.Hom X Y),
      HEq X' X → HEq Y' Y → HEq f' f → HEq (F'.pureMap f') (F.pureMap f))
    (heff : ∀ {X' Y' : T'.Obj} {X Y : T.Obj}
      (f' : T'.effStr.Hom X' Y') (f : T.effStr.Hom X Y),
      HEq X' X → HEq Y' Y → HEq f' f → HEq (F'.effMap f') (F.effMap f)) :
    F' = eqToHom hT ≫ F ≫ eqToHom hS.symm := by
  subst hT; subst hS
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact JeffreyTripleHom.ext (fun X ↦ eq_of_heq (hobj X X HEq.rfl))
    (fun {_ _} f ↦ hval f f HEq.rfl HEq.rfl HEq.rfl)
    (fun {_ _} f ↦ hpure f f HEq.rfl HEq.rfl HEq.rfl)
    (fun {_ _} f ↦ heff f f HEq.rfl HEq.rfl HEq.rfl)

/-! ### Forward functor `3-CartGradMon ⥤ JeffreyTriple` -/

/-- The `JeffreyTriple` associated to a cartesian `pcmThree`-graded monoidal category `C`:
`(C_0, C_1, C_2, (-)_0^1, (-)_1^2)`. -/
@[expose]
def cartThreeGradMonObjToJeffreyTriple (C : CartGradedMonCat.{w, v, u} pcmThree.{w}) :
    JeffreyTriple.{v, u} :=
  let V := C.toZeroCartStrictMonCat
  let S := C.toSymGradedMonCat.symStrictMonCatOfIdempotent pcmThreeOne.{w} pcmThree_idemp_one.{w}
  let E2 := C.toSymGradedMonCat.toSymStrictEffectfulCat pcmThreeTwo.{w}
  let h01 := pcmThree.{w}.zero_extLE pcmThreeOne.{w}
  let h12 := pcmThree_one_extLE_two.{w}
  let h02 := pcmThree.{w}.zero_extLE pcmThreeTwo.{w}
  let h11 : pcmThree.{w}.Orth pcmThreeOne.{w} pcmThreeOne.{w} :=
    (pcmThree.{w}.orth_iff pcmThreeOne.{w} pcmThreeOne.{w}).mpr ⟨pcmThreeOne.{w}, rfl⟩
  let h12orth : pcmThree.{w}.Orth pcmThreeOne.{w} pcmThreeTwo.{w} :=
    (pcmThree_orth_iff pcmThreeOne.{w} pcmThreeTwo.{w}).mpr (by decide)
  let h12add : pcmThree.{w}.add h12orth = pcmThreeTwo.{w} :=
    pcmThree.{w}.add_eq_of_add?_eq_some rfl
  { Obj := C.Obj
    valStr := V.str
    pureStr := S.str
    effStr := E2.effStr
    tensorObj := C.tensorObj
    tensorUnit := C.tensorUnit
    tensor_assoc := C.tensor_assoc
    unit_tensor := C.unit_tensor
    tensor_unit := C.tensor_unit
    valTensorHom := V.tensorHom
    valTensorHom_id_id := V.tensorHom_id_id
    valTensorHom_comp := V.tensorHom_comp
    valTensorHom_unit_right := V.tensorHom_unit_right
    valTensorHom_unit_left := V.tensorHom_unit_left
    valTensorHom_assoc := V.tensorHom_assoc
    isTerminalUnit := V.isTerminalUnit
    fst := V.fst
    snd := V.snd
    fst_def := V.fst_def
    snd_def := V.snd_def
    isBinaryProduct := V.isBinaryProduct
    pureTensorHom := S.tensorHom
    pureTensorHom_id_id := S.tensorHom_id_id
    pureTensorHom_comp := S.tensorHom_comp
    pureTensorHom_unit_right := S.tensorHom_unit_right
    pureTensorHom_unit_left := S.tensorHom_unit_left
    pureTensorHom_assoc := S.tensorHom_assoc
    pureBraiding := S.braiding
    pureBraiding_naturality := S.braiding_naturality
    pureBraiding_symm := S.braiding_symm
    pureBraiding_assoc := S.braiding_assoc
    pureBraiding_unit := S.braiding_unit
    effWhiskerLeft := E2.effWhiskerLeft
    effWhiskerLeft_id := E2.effWhiskerLeft_id
    effWhiskerLeft_comp := E2.effWhiskerLeft_comp
    effWhiskerRight := E2.effWhiskerRight
    effId_whiskerRight := E2.effId_whiskerRight
    effComp_whiskerRight := E2.effComp_whiskerRight
    effWhiskerLeft_whiskerRight := E2.effWhiskerLeft_whiskerRight
    effTensor_whiskerLeft := E2.effTensor_whiskerLeft
    effWhiskerRight_tensor := E2.effWhiskerRight_tensor
    effUnit_whiskerLeft := E2.effUnit_whiskerLeft
    effWhiskerRight_unit := E2.effWhiskerRight_unit
    effBraiding := E2.effBraiding
    effBraiding_central_left := E2.effBraiding_central_left
    effBraiding_central_right := E2.effBraiding_central_right
    effBraiding_naturality_left := E2.effBraiding_naturality_left
    effBraiding_naturality_right := E2.effBraiding_naturality_right
    effBraiding_symm := E2.effBraiding_symm
    effBraiding_assoc := E2.effBraiding_assoc
    effBraiding_unit := E2.effBraiding_unit
    jMap := fun {_ _} f ↦ C.regrade h01 f
    jMap_id := fun X ↦ C.regrade_id h01 X
    jMap_comp := fun f g ↦ C.regrade_comp h01 f g
    jMap_tensorHom := fun f g ↦ by
      change C.regrade h01 (C.toGradedMonCat.castGrade (pcmThree.add_zero_eq pcmThree.zero)
          (C.tensorHom (pcmThree.orth_zero pcmThree.zero) f g)) =
        C.toGradedMonCat.castGrade (pcmThree.add_eq_of_add?_eq_some pcmThree_idemp_one)
          (C.tensorHom h11 (C.regrade h01 f) (C.regrade h01 g))
      rw [C.toGradedMonCat.regrade_castGrade]
      refine eq_of_heq ?_
      refine (C.toGradedMonCat.regrade_heq rfl rfl rfl rfl _
        (pcmThree.add_extLE_add (hcd := h11) h01 h01) HEq.rfl).trans ?_
      rw [C.regrade_tensorHom (pcmThree.orth_zero pcmThree.zero) h11 h01 h01 f g]
      exact (C.toGradedMonCat.castGrade_heq
        (pcmThree.add_eq_of_add?_eq_some pcmThree_idemp_one) _).symm
    jMap_braiding := fun X Y ↦ congrArg (C.regrade h01) (C.braiding_eq_lift X Y).symm
    kMap := fun {_ _} f ↦ C.regrade h12 f
    kMap_id := fun X ↦ C.regrade_id h12 X
    kMap_comp := fun f g ↦ C.regrade_comp h12 f g
    kMap_whiskerLeft := fun A {_ _} f ↦ by
      refine eq_of_heq ?_
      change HEq (C.regrade h12 (C.toGradedMonCat.castGrade
          (pcmThree.add_eq_of_add?_eq_some pcmThree_idemp_one)
          (C.tensorHom h11 ((C.fiberCat pcmThreeOne).id A) f)))
        (C.toGradedMonCat.castGrade (pcmThree.zero_add_eq pcmThreeTwo)
          (C.tensorHom (pcmThree.zero_orth pcmThreeTwo) (C.toGradedMonCat.idZero A)
            (C.regrade h12 f)))
      let h01' := pcmThree.{w}.zero_orth pcmThreeOne.{w}
      let u := C.tensorHom h01' (C.toGradedMonCat.idZero A) f
      have hl1 : C.tensorHom h11 ((C.fiberCat pcmThreeOne).id A) f =
          C.regrade (pcmThree.add_extLE_add (hab := h01') (hcd := h11) h01
            (pcmThree.extLE_refl pcmThreeOne)) u := by
        rw [C.toGradedMonCat.id_eq_regrade_idZero pcmThreeOne A]
        conv_lhs => rw [← C.regrade_refl f]
        exact (C.regrade_tensorHom h01' h11 h01 (pcmThree.extLE_refl pcmThreeOne)
          (C.toGradedMonCat.idZero A) f).symm
      have hr1 : C.tensorHom (pcmThree.zero_orth pcmThreeTwo) (C.toGradedMonCat.idZero A)
            (C.regrade h12 f) =
          C.regrade (pcmThree.add_extLE_add (hab := h01') (hcd := pcmThree.zero_orth pcmThreeTwo)
            (pcmThree.extLE_refl pcmThree.zero) h12) u := by
        conv_lhs => rw [← C.regrade_refl (C.toGradedMonCat.idZero A)]
        exact (C.regrade_tensorHom h01' (pcmThree.zero_orth pcmThreeTwo)
          (pcmThree.extLE_refl pcmThree.zero) h12 (C.toGradedMonCat.idZero A) f).symm
      have hLHS : HEq (C.regrade h12 (C.toGradedMonCat.castGrade
            (pcmThree.add_eq_of_add?_eq_some pcmThree_idemp_one)
            (C.tensorHom h11 ((C.fiberCat pcmThreeOne).id A) f)))
          (C.regrade (pcmThree.add_extLE_add (hab := h01') (hcd := pcmThree.zero_orth pcmThreeTwo)
            (pcmThree.extLE_refl pcmThree.zero) h12) u) := by
        rw [hl1, C.toGradedMonCat.regrade_castGrade, C.regrade_regrade]
        exact C.toGradedMonCat.regrade_heq rfl (pcmThree.zero_add_eq pcmThreeTwo).symm
          rfl rfl _ _ HEq.rfl
      have hRHS : HEq (C.toGradedMonCat.castGrade (pcmThree.zero_add_eq pcmThreeTwo)
            (C.tensorHom (pcmThree.zero_orth pcmThreeTwo) (C.toGradedMonCat.idZero A)
              (C.regrade h12 f)))
          (C.regrade (pcmThree.add_extLE_add (hab := h01') (hcd := pcmThree.zero_orth pcmThreeTwo)
            (pcmThree.extLE_refl pcmThree.zero) h12) u) := by
        rw [hr1]
        exact C.toGradedMonCat.castGrade_heq (pcmThree.zero_add_eq pcmThreeTwo) _
      exact hLHS.trans hRHS.symm
    kMap_whiskerRight := fun {_ _} f A ↦ by
      refine eq_of_heq ?_
      change HEq (C.regrade h12 (C.toGradedMonCat.castGrade
          (pcmThree.add_eq_of_add?_eq_some pcmThree_idemp_one)
          (C.tensorHom h11 f ((C.fiberCat pcmThreeOne).id A))))
        (C.toGradedMonCat.castGrade (pcmThree.add_zero_eq pcmThreeTwo)
          (C.tensorHom (pcmThree.orth_zero pcmThreeTwo) (C.regrade h12 f)
            (C.toGradedMonCat.idZero A)))
      let h10' := pcmThree.{w}.orth_zero pcmThreeOne.{w}
      let u := C.tensorHom h10' f (C.toGradedMonCat.idZero A)
      have hl1 : C.tensorHom h11 f ((C.fiberCat pcmThreeOne).id A) =
          C.regrade (pcmThree.add_extLE_add (hab := h10') (hcd := h11)
            (pcmThree.extLE_refl pcmThreeOne) h01) u := by
        rw [C.toGradedMonCat.id_eq_regrade_idZero pcmThreeOne A]
        conv_lhs => rw [← C.regrade_refl f]
        exact (C.regrade_tensorHom h10' h11 (pcmThree.extLE_refl pcmThreeOne) h01
          f (C.toGradedMonCat.idZero A)).symm
      have hr1 : C.tensorHom (pcmThree.orth_zero pcmThreeTwo) (C.regrade h12 f)
            (C.toGradedMonCat.idZero A) =
          C.regrade (pcmThree.add_extLE_add (hab := h10') (hcd := pcmThree.orth_zero pcmThreeTwo)
            h12 (pcmThree.extLE_refl pcmThree.zero)) u := by
        conv_lhs => rw [← C.regrade_refl (C.toGradedMonCat.idZero A)]
        exact (C.regrade_tensorHom h10' (pcmThree.orth_zero pcmThreeTwo) h12
          (pcmThree.extLE_refl pcmThree.zero) f (C.toGradedMonCat.idZero A)).symm
      have hLHS : HEq (C.regrade h12 (C.toGradedMonCat.castGrade
            (pcmThree.add_eq_of_add?_eq_some pcmThree_idemp_one)
            (C.tensorHom h11 f ((C.fiberCat pcmThreeOne).id A))))
          (C.regrade (pcmThree.add_extLE_add (hab := h10') (hcd := pcmThree.orth_zero pcmThreeTwo)
            h12 (pcmThree.extLE_refl pcmThree.zero)) u) := by
        rw [hl1, C.toGradedMonCat.regrade_castGrade, C.regrade_regrade]
        exact C.toGradedMonCat.regrade_heq rfl (pcmThree.add_zero_eq pcmThreeTwo).symm
          rfl rfl _ _ HEq.rfl
      have hRHS : HEq (C.toGradedMonCat.castGrade (pcmThree.add_zero_eq pcmThreeTwo)
            (C.tensorHom (pcmThree.orth_zero pcmThreeTwo) (C.regrade h12 f)
              (C.toGradedMonCat.idZero A)))
          (C.regrade (pcmThree.add_extLE_add (hab := h10') (hcd := pcmThree.orth_zero pcmThreeTwo)
            h12 (pcmThree.extLE_refl pcmThree.zero)) u) := by
        rw [hr1]
        exact C.toGradedMonCat.castGrade_heq (pcmThree.add_zero_eq pcmThreeTwo) _
      exact hLHS.trans hRHS.symm
    kMap_central_left := fun f g ↦
      (C.toGradedMonCat.regrade_isCentral_of_add_eq h12orth h12 h12add f).central_left g
    kMap_central_right := fun f g ↦
      (C.toGradedMonCat.regrade_isCentral_of_add_eq h12orth h12 h12add f).central_right g
    kMap_braiding := fun X Y ↦ by
      change C.regrade h12 (C.regrade h01 (C.braiding X Y)) = C.regrade h02 (C.braiding X Y)
      rw [C.regrade_regrade] }

end Papers.arxiv_2603_16375

end
