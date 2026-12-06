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
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Directed
public import Mathlib.Order.Lattice

import Mathlib.Tactic.FinCases

/-!
# Global Categories from PCM-Graded Monoidal Categories

Formalization of Section 5 (`arxivmain.tex` L1390–1496) and Appendix C (`arxivmain.tex`
L1890–1956) of Matthew Earnshaw, Chad Nester, and Mario Román,
*Monoidal categories graded by partial commutative monoids* (`arXiv:2603.16375v1`), under
standard Lean axioms.

## Main declarations

* `UpperBoundingMonoid`, `UpperBoundGlobalObj`, `instCategoryUpperBoundGlobalObj`: global
  categories formed via an associative, `0`-unital upper-bounding operation on grades, with
  preservation of fiber composition under idempotence.
* `LawfulExtensionSup`, `upperBoundingMonoidOfSemilatticeSup`, `JoinGlobalObj`,
  `instCategoryJoinGlobalObj`: repaired Proposition 9 when `ExtensionOrder E` is a
  join-semilattice (`SemilatticeSup`) compatible with `E.extLE`.
* `zmod3_preorder_join_globalCat_counterexample`: counterexample on `(ZMod 3, +, 0)` showing
  binary joins in a mere preorder (without antisymmetry) need not satisfy `0`-unitality or
  associativity.
* Concrete examples: `instSemilatticeSupExtensionOrderPowerset` (Example 15),
  `instSemilatticeSupExtensionOrderNatPlus` (Example 16), `addCommMonoidUpperBounding`,
  `instSemilatticeSupExtensionOrderNatMax`, and `natMaxPlusUpperBounding` (Example 17).
* `GradedHomStep`, `GradedHomRel`, `gradedHomSetoid`, `QuotientGlobalHom`, `QuotientGlobalObj`,
  `instCategoryQuotientGlobalObj`, `gradedHomRel_confluence`: quotient global category under
  directedness (Proposition 11 and Appendix C.1).
* `quotientGlobalToTopFiber`, `topFiberToQuotientGlobal`, `quotientGlobalIsoTopFiber`,
  `quotientGlobalEquivTopFiber`, `effectAlgebraQuotientGlobalIsoTopFiber`: isomorphism
  `C̄ ≅ C_⊤` when `E` has a top element (and over any `EffectAlgebra`).
* `IsTotalPCM`, `quotientGlobalStrictMonCat`: strict monoidal structure on `QuotientGlobalObj C`
  when `E` is a total commutative monoid (Proposition 13 and Appendix C.2).

## Source correspondence

* `JoinGlobalObj`, `upperBoundingMonoidOfSemilatticeSup`: Proposition 9 (`arxivmain.tex`
  L1396–1421), repaired to partial order joins (`SemilatticeSup (ExtensionOrder E)`).
* `instSemilatticeSupExtensionOrderPowerset`, `natSubset_joinGlobal_comp_example`:
  Example 15 (`arxivmain.tex` L1423–1432).
* `instSemilatticeSupExtensionOrderNatPlus`: Example 16 (`arxivmain.tex` L1434–1438).
* `UpperBoundingMonoid`, `UpperBoundGlobalObj`, idempotent composition: Proposition 10
  (`arxivmain.tex` L1440–1445).
* `addCommMonoidUpperBounding`, `natMaxPlusUpperBounding`: total monoid upper-bounding remarks
  and Example 17 (`arxivmain.tex` L1446–1454).
* `QuotientGlobalObj`, `gradedHomRel_confluence`: Proposition 11 and Appendix C.1
  (`arxivmain.tex` L1461–1471, L1892–1915).
* `quotientGlobalIsoTopFiber`, `effectAlgebraQuotientGlobalIsoTopFiber`: Proposition 12
  (`arxivmain.tex` L1473–1485).
* `IsTotalPCM`, `quotientGlobalStrictMonCat`: Proposition 13 and Appendix C.2
  (`arxivmain.tex` L1487–1494, L1917–1955).
-/

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory

universe w v u

/-! ### Upper-bounding monoids and disjoint-union global categories -/

/-- An upper-bounding monoid structure on a partial commutative monoid `(E, ⊕, 0)`: an
associative binary operation `op` on `E` with two-sided unit `E.zero` satisfying `a ≤ op a b`
and `b ≤ op a b` in the extension preorder `E.extLE`. -/
structure UpperBoundingMonoid (E : PartialCommMonoid.{w}) : Type w where
  /-- Binary upper-bounding operation on grades. -/
  op : E → E → E
  /-- Strict associativity `(a ∨ b) ∨ c = a ∨ (b ∨ c)`. -/
  op_assoc (a b c : E) : op (op a b) c = op a (op b c)
  /-- Strict left unit `0 ∨ a = a`. -/
  zero_op (a : E) : op E.zero a = a
  /-- Strict right unit `a ∨ 0 = a`. -/
  op_zero (a : E) : op a E.zero = a
  /-- Left upper bound `a ≤ op a b` in the extension preorder. -/
  extLE_op_left (a b : E) : E.extLE a (op a b)
  /-- Right upper bound `b ≤ op a b` in the extension preorder. -/
  extLE_op_right (a b : E) : E.extLE b (op a b)

@[ext]
theorem UpperBoundingMonoid.ext {E : PartialCommMonoid.{w}}
    {U V : UpperBoundingMonoid E} (h : ∀ a b : E, U.op a b = V.op a b) : U = V := by
  cases U with | mk op₁ _ _ _ _ _ =>
  cases V with | mk op₂ _ _ _ _ _ =>
  have hop : op₁ = op₂ := funext fun a ↦ funext fun b ↦ h a b
  subst hop; rfl

/-- Object wrapper for the disjoint-union global category of an `E`-graded monoidal category `C`
induced by an `UpperBoundingMonoid E`. -/
@[ext]
structure UpperBoundGlobalObj {E : PartialCommMonoid.{w}} (U : UpperBoundingMonoid E)
    (C : GradedMonCat.{w, v, u} E) : Type u where
  /-- The underlying object in `C.Obj`. -/
  obj : C.Obj

/-- Left unitality of disjoint-union global composition under an upper-bounding monoid. -/
theorem upperBoundGlobal_id_comp_raw {E : PartialCommMonoid.{w}} (U : UpperBoundingMonoid E)
    (C : GradedMonCat.{w, v, u} E) {X Y : C.Obj} (f : Σ a : E, C.Hom a X Y) :
    (⟨U.op E.zero f.1, (C.fiberCat (U.op E.zero f.1)).comp
      (C.regrade (U.extLE_op_left E.zero f.1) (C.idZero X))
      (C.regrade (U.extLE_op_right E.zero f.1) f.2)⟩ : Σ a : E, C.Hom a X Y) = f := by
  rcases f with ⟨a, f⟩
  refine Sigma.ext (U.zero_op a) ?_
  rw [C.regrade_id, (C.fiberCat (U.op E.zero a)).id_comp]
  exact (C.regrade_heq rfl (U.zero_op a) rfl rfl (U.extLE_op_right E.zero a)
    (E.extLE_refl a) HEq.rfl).trans (heq_of_eq (C.regrade_refl f))

/-- Right unitality of disjoint-union global composition under an upper-bounding monoid. -/
theorem upperBoundGlobal_comp_id_raw {E : PartialCommMonoid.{w}} (U : UpperBoundingMonoid E)
    (C : GradedMonCat.{w, v, u} E) {X Y : C.Obj} (f : Σ a : E, C.Hom a X Y) :
    (⟨U.op f.1 E.zero, (C.fiberCat (U.op f.1 E.zero)).comp
      (C.regrade (U.extLE_op_left f.1 E.zero) f.2)
      (C.regrade (U.extLE_op_right f.1 E.zero) (C.idZero Y))⟩ : Σ a : E, C.Hom a X Y) = f := by
  rcases f with ⟨a, f⟩
  refine Sigma.ext (U.op_zero a) ?_
  rw [C.regrade_id, (C.fiberCat (U.op a E.zero)).comp_id]
  exact (C.regrade_heq rfl (U.op_zero a) rfl rfl (U.extLE_op_left a E.zero)
    (E.extLE_refl a) HEq.rfl).trans (heq_of_eq (C.regrade_refl f))

private lemma triple_comp_heq {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    {a b c d d' : E} (hd : d = d')
    (had : E.extLE a d) (hbd : E.extLE b d) (hcd : E.extLE c d)
    (had' : E.extLE a d') (hbd' : E.extLE b d') (hcd' : E.extLE c d')
    {X Y Z W : C.Obj} (f : C.Hom a X Y) (g : C.Hom b Y Z) (h : C.Hom c Z W) :
    HEq ((C.fiberCat d).comp (C.regrade had f)
          ((C.fiberCat d).comp (C.regrade hbd g) (C.regrade hcd h)))
        ((C.fiberCat d').comp (C.regrade had' f)
          ((C.fiberCat d').comp (C.regrade hbd' g) (C.regrade hcd' h))) := by
  subst hd; rfl

/-- Associativity of disjoint-union global composition under an upper-bounding monoid. -/
theorem upperBoundGlobal_assoc_raw {E : PartialCommMonoid.{w}} (U : UpperBoundingMonoid E)
    (C : GradedMonCat.{w, v, u} E) {X Y Z W : C.Obj}
    (f : Σ a : E, C.Hom a X Y) (g : Σ b : E, C.Hom b Y Z) (h : Σ c : E, C.Hom c Z W) :
    (⟨U.op (U.op f.1 g.1) h.1, (C.fiberCat (U.op (U.op f.1 g.1) h.1)).comp
      (C.regrade (U.extLE_op_left (U.op f.1 g.1) h.1)
        ((C.fiberCat (U.op f.1 g.1)).comp
          (C.regrade (U.extLE_op_left f.1 g.1) f.2)
          (C.regrade (U.extLE_op_right f.1 g.1) g.2)))
      (C.regrade (U.extLE_op_right (U.op f.1 g.1) h.1) h.2)⟩ : Σ a : E, C.Hom a X W) =
    ⟨U.op f.1 (U.op g.1 h.1), (C.fiberCat (U.op f.1 (U.op g.1 h.1))).comp
      (C.regrade (U.extLE_op_left f.1 (U.op g.1 h.1)) f.2)
      (C.regrade (U.extLE_op_right f.1 (U.op g.1 h.1))
        ((C.fiberCat (U.op g.1 h.1)).comp
          (C.regrade (U.extLE_op_left g.1 h.1) g.2)
          (C.regrade (U.extLE_op_right g.1 h.1) h.2)))⟩ := by
  rcases f with ⟨a, f⟩; rcases g with ⟨b, g⟩; rcases h with ⟨c, h⟩
  refine Sigma.ext (U.op_assoc a b c) ?_
  rw [C.regrade_comp, C.regrade_regrade, C.regrade_regrade,
    (C.fiberCat (U.op (U.op a b) c)).assoc, C.regrade_comp, C.regrade_regrade, C.regrade_regrade]
  exact triple_comp_heq C (U.op_assoc a b c) _ _ _ _ _ _ f g h

/-- Category structure on `UpperBoundGlobalObj U C` with disjoint-union hom-sets
`Σ a : E, C.Hom a X Y`, grade-`0` identities, and composition graded via `U.op`. -/
instance instCategoryUpperBoundGlobalObj {E : PartialCommMonoid.{w}} (U : UpperBoundingMonoid E)
    (C : GradedMonCat.{w, v, u} E) : Category.{max w v} (UpperBoundGlobalObj U C) where
  Hom X Y := Σ a : E, C.Hom a X.obj Y.obj
  id X := ⟨E.zero, C.idZero X.obj⟩
  comp f g :=
    ⟨U.op f.1 g.1,
      (C.fiberCat (U.op f.1 g.1)).comp
        (C.regrade (U.extLE_op_left f.1 g.1) f.2)
        (C.regrade (U.extLE_op_right f.1 g.1) g.2)⟩
  id_comp f := upperBoundGlobal_id_comp_raw U C f
  comp_id f := upperBoundGlobal_comp_id_raw U C f
  assoc f g h := upperBoundGlobal_assoc_raw U C f g h

/-- Construct a morphism `X ⟶ Y` in `UpperBoundGlobalObj U C` from a grade `a` and
`f : C.Hom a X.obj Y.obj`. -/
@[expose]
def UpperBoundGlobalObj.hom {E : PartialCommMonoid.{w}} {U : UpperBoundingMonoid E}
    {C : GradedMonCat.{w, v, u} E} {X Y : UpperBoundGlobalObj U C}
    (a : E) (f : C.Hom a X.obj Y.obj) : X ⟶ Y :=
  ⟨a, f⟩

@[simp]
theorem upperBoundGlobal_hom_fst {E : PartialCommMonoid.{w}} {U : UpperBoundingMonoid E}
    {C : GradedMonCat.{w, v, u} E} {X Y : UpperBoundGlobalObj U C}
    (a : E) (f : C.Hom a X.obj Y.obj) : (UpperBoundGlobalObj.hom a f).1 = a := rfl

@[simp]
theorem upperBoundGlobal_id_eq {E : PartialCommMonoid.{w}} (U : UpperBoundingMonoid E)
    (C : GradedMonCat.{w, v, u} E) (X : UpperBoundGlobalObj U C) :
    (𝟙 X : X ⟶ X) = UpperBoundGlobalObj.hom E.zero (C.idZero X.obj) := rfl

@[simp]
theorem upperBoundGlobal_comp_eq {E : PartialCommMonoid.{w}} (U : UpperBoundingMonoid E)
    (C : GradedMonCat.{w, v, u} E) {X Y Z : UpperBoundGlobalObj U C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = UpperBoundGlobalObj.hom (U.op f.1 g.1) ((C.fiberCat (U.op f.1 g.1)).comp
      (C.regrade (U.extLE_op_left f.1 g.1) f.2)
      (C.regrade (U.extLE_op_right f.1 g.1) g.2)) := rfl

/-- When `U.op a a = a`, composing two morphisms of the same grade `a` in
`UpperBoundGlobalObj U C` coincides via `C.castGrade` with composition in `C.fiberCat a`. -/
theorem upperBoundGlobal_comp_sameGrade_castGrade {E : PartialCommMonoid.{w}}
    (U : UpperBoundingMonoid E) (C : GradedMonCat.{w, v, u} E) {a : E} (ha : U.op a a = a)
    {X Y Z : C.Obj} (f : C.Hom a X Y) (g : C.Hom a Y Z) :
    C.castGrade ha
      ((UpperBoundGlobalObj.hom (U := U) (C := C) (X := ⟨X⟩) (Y := ⟨Y⟩) a f) ≫
        UpperBoundGlobalObj.hom a g).2 =
      (C.fiberCat a).comp f g := by
  change C.castGrade ha ((C.fiberCat (U.op a a)).comp
    (C.regrade (U.extLE_op_left a a) f) (C.regrade (U.extLE_op_right a a) g)) =
    (C.fiberCat a).comp f g
  rw [C.castGrade_comp, C.castGrade_regrade, C.castGrade_regrade,
    C.regrade_refl, C.regrade_refl]

/-- Heterogeneous-equality form of same-grade composition coincidence in
`UpperBoundGlobalObj U C`. -/
theorem upperBoundGlobal_comp_sameGrade_heq {E : PartialCommMonoid.{w}}
    (U : UpperBoundingMonoid E) (C : GradedMonCat.{w, v, u} E) {a : E} (ha : U.op a a = a)
    {X Y Z : C.Obj} (f : C.Hom a X Y) (g : C.Hom a Y Z) :
    HEq ((UpperBoundGlobalObj.hom (U := U) (C := C) (X := ⟨X⟩) (Y := ⟨Y⟩) a f) ≫
      UpperBoundGlobalObj.hom a g).2 ((C.fiberCat a).comp f g) :=
  (C.castGrade_heq ha _).symm.trans
    (heq_of_eq (upperBoundGlobal_comp_sameGrade_castGrade U C ha f g))

/-- Sigma-pair equality for same-grade composition when `U.op a a = a`. -/
theorem upperBoundGlobal_comp_sameGrade_eq {E : PartialCommMonoid.{w}}
    (U : UpperBoundingMonoid E) (C : GradedMonCat.{w, v, u} E) {a : E} (ha : U.op a a = a)
    {X Y Z : C.Obj} (f : C.Hom a X Y) (g : C.Hom a Y Z) :
    (UpperBoundGlobalObj.hom (U := U) (C := C) (X := ⟨X⟩) (Y := ⟨Y⟩) a f) ≫
        UpperBoundGlobalObj.hom a g =
      UpperBoundGlobalObj.hom a ((C.fiberCat a).comp f g) :=
  Sigma.ext ha (upperBoundGlobal_comp_sameGrade_heq U C ha f g)

/-- When `U.op` is globally idempotent, composing any two morphisms of the same grade `a` in
`UpperBoundGlobalObj U C` coincides with composition in `C.fiberCat a`. -/
theorem upperBoundGlobal_comp_idem {E : PartialCommMonoid.{w}} (U : UpperBoundingMonoid E)
    (C : GradedMonCat.{w, v, u} E) (hidem : ∀ a : E, U.op a a = a) {a : E}
    {X Y Z : C.Obj} (f : C.Hom a X Y) (g : C.Hom a Y Z) :
    (UpperBoundGlobalObj.hom (U := U) (C := C) (X := ⟨X⟩) (Y := ⟨Y⟩) a f) ≫
        UpperBoundGlobalObj.hom a g =
      UpperBoundGlobalObj.hom a ((C.fiberCat a).comp f g) :=
  upperBoundGlobal_comp_sameGrade_eq U C (hidem a) f g

/-- Faithful inclusion functor from the grade-`0` fiber `FiberObj C E.zero` into
`UpperBoundGlobalObj U C`. -/
@[expose, simps]
def upperBoundGlobalZeroInclusion {E : PartialCommMonoid.{w}} (U : UpperBoundingMonoid E)
    (C : GradedMonCat.{w, v, u} E) : FiberObj C E.zero ⥤ UpperBoundGlobalObj U C where
  obj X := ⟨X.obj⟩
  map f := UpperBoundGlobalObj.hom E.zero f
  map_id _ := rfl
  map_comp f g :=
    (upperBoundGlobal_comp_sameGrade_eq U C (U.zero_op E.zero) f g).symm

theorem upperBoundGlobalZeroInclusion_faithful {E : PartialCommMonoid.{w}}
    (U : UpperBoundingMonoid E) (C : GradedMonCat.{w, v, u} E) :
    (upperBoundGlobalZeroInclusion U C).Faithful where
  map_injective {X Y f _} h := by
    let _ : C.Hom E.zero X.obj Y.obj := f
    exact eq_of_heq (Sigma.ext_iff.mp h).2

/-! ### Semilattice-join global categories and repaired Proposition 5.1 -/

/-- Compatibility of a `SemilatticeSup (ExtensionOrder E)` instance with `E.extLE`. -/
class LawfulExtensionSup (E : PartialCommMonoid.{w})
    [S : SemilatticeSup (ExtensionOrder E)] : Prop where
  /-- Order agreement `S.le a b ↔ E.extLE a.val b.val`. -/
  le_iff_extLE (a b : ExtensionOrder E) : S.le a b ↔ E.extLE a.val b.val

/-- Helper constructing a `SemilatticeSup (ExtensionOrder E)` directly on top of
`ExtensionOrder.instPreorder` from antisymmetry of `E.extLE` and a binary join operation. -/
@[expose, instance_reducible]
def semilatticeSupExtensionOrderOfAntisymm {E : PartialCommMonoid.{w}}
    (antisymm : ∀ {a b : E}, E.extLE a b → E.extLE b a → a = b)
    (sup : E → E → E)
    (le_sup_left : ∀ a b : E, E.extLE a (sup a b))
    (le_sup_right : ∀ a b : E, E.extLE b (sup a b))
    (sup_le : ∀ a b c : E, E.extLE a c → E.extLE b c → E.extLE (sup a b) c) :
    SemilatticeSup (ExtensionOrder E) where
  toPartialOrder :=
    { toPreorder := ExtensionOrder.instPreorder
      le_antisymm := fun _ _ hab hba ↦ ExtensionOrder.ext (antisymm hab hba) }
  sup a b := ⟨sup a.val b.val⟩
  le_sup_left a b := le_sup_left a.val b.val
  le_sup_right a b := le_sup_right a.val b.val
  sup_le a b c hac hbc := sup_le a.val b.val c.val hac hbc

/-- Any `SemilatticeSup` on `ExtensionOrder E` compatible with `E.extLE` gives an idempotent
`UpperBoundingMonoid E` with operation `(a, b) ↦ (⟨a⟩ ⊔ ⟨b⟩).val`. -/
@[expose]
def upperBoundingMonoidOfSemilatticeSup (E : PartialCommMonoid.{w})
    [S : SemilatticeSup (ExtensionOrder E)] [LawfulExtensionSup E] :
    UpperBoundingMonoid E where
  op a b := ((⟨a⟩ : ExtensionOrder E) ⊔ ⟨b⟩).val
  op_assoc a b c := congrArg ExtensionOrder.val (sup_assoc (⟨a⟩ : ExtensionOrder E) ⟨b⟩ ⟨c⟩)
  zero_op a := by
    apply congrArg ExtensionOrder.val
    apply le_antisymm
    · exact sup_le ((LawfulExtensionSup.le_iff_extLE (S := S) ⟨E.zero⟩ ⟨a⟩).mpr
        (E.zero_extLE a)) (S.le_refl ⟨a⟩)
    · exact le_sup_right
  op_zero a := by
    apply congrArg ExtensionOrder.val
    apply le_antisymm
    · exact sup_le (S.le_refl ⟨a⟩)
        ((LawfulExtensionSup.le_iff_extLE (S := S) ⟨E.zero⟩ ⟨a⟩).mpr (E.zero_extLE a))
    · exact le_sup_left
  extLE_op_left a b :=
    (LawfulExtensionSup.le_iff_extLE (S := S) ⟨a⟩ ((⟨a⟩ : ExtensionOrder E) ⊔ ⟨b⟩)).mp le_sup_left
  extLE_op_right a b :=
    (LawfulExtensionSup.le_iff_extLE (S := S) ⟨b⟩ ((⟨a⟩ : ExtensionOrder E) ⊔ ⟨b⟩)).mp
      le_sup_right

@[simp]
theorem upperBoundingMonoidOfSemilatticeSup_op (E : PartialCommMonoid.{w})
    [SemilatticeSup (ExtensionOrder E)] [LawfulExtensionSup E] (a b : E) :
    (upperBoundingMonoidOfSemilatticeSup E).op a b = ((⟨a⟩ : ExtensionOrder E) ⊔ ⟨b⟩).val := rfl

theorem upperBoundingMonoidOfSemilatticeSup_idem (E : PartialCommMonoid.{w})
    [SemilatticeSup (ExtensionOrder E)] [LawfulExtensionSup E] (a : E) :
    (upperBoundingMonoidOfSemilatticeSup E).op a a = a :=
  congrArg ExtensionOrder.val (sup_idem (⟨a⟩ : ExtensionOrder E))

/-- Object wrapper for the global category of an `E`-graded monoidal category `C` when
`ExtensionOrder E` is a join-semilattice compatible with `E.extLE`. -/
@[ext]
structure JoinGlobalObj {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E) :
    Type u where
  /-- The underlying object in `C.Obj`. -/
  obj : C.Obj

/-- Repaired global category structure when `ExtensionOrder E` is a `SemilatticeSup` compatible
with `E.extLE`. -/
instance instCategoryJoinGlobalObj {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    [SemilatticeSup (ExtensionOrder E)] [LawfulExtensionSup E] :
    Category.{max w v} (JoinGlobalObj C) where
  Hom X Y := Σ a : E, C.Hom a X.obj Y.obj
  id X := ⟨E.zero, C.idZero X.obj⟩
  comp f g :=
    let U := upperBoundingMonoidOfSemilatticeSup E
    ⟨U.op f.1 g.1,
      (C.fiberCat (U.op f.1 g.1)).comp
        (C.regrade (U.extLE_op_left f.1 g.1) f.2)
        (C.regrade (U.extLE_op_right f.1 g.1) g.2)⟩
  id_comp f := upperBoundGlobal_id_comp_raw (upperBoundingMonoidOfSemilatticeSup E) C f
  comp_id f := upperBoundGlobal_comp_id_raw (upperBoundingMonoidOfSemilatticeSup E) C f
  assoc f g h := upperBoundGlobal_assoc_raw (upperBoundingMonoidOfSemilatticeSup E) C f g h

/-- Construct a morphism `X ⟶ Y` in `JoinGlobalObj C` from a grade `a` and
`f : C.Hom a X.obj Y.obj`. -/
@[expose]
def JoinGlobalObj.hom {E : PartialCommMonoid.{w}} {C : GradedMonCat.{w, v, u} E}
    [SemilatticeSup (ExtensionOrder E)] [LawfulExtensionSup E]
    {X Y : JoinGlobalObj C} (a : E) (f : C.Hom a X.obj Y.obj) : X ⟶ Y :=
  ⟨a, f⟩

@[simp]
theorem joinGlobal_hom_fst {E : PartialCommMonoid.{w}} {C : GradedMonCat.{w, v, u} E}
    [SemilatticeSup (ExtensionOrder E)] [LawfulExtensionSup E]
    {X Y : JoinGlobalObj C} (a : E) (f : C.Hom a X.obj Y.obj) :
    (JoinGlobalObj.hom a f).1 = a := rfl

@[simp]
theorem joinGlobal_id_eq {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    [SemilatticeSup (ExtensionOrder E)] [LawfulExtensionSup E] (X : JoinGlobalObj C) :
    (𝟙 X : X ⟶ X) = JoinGlobalObj.hom E.zero (C.idZero X.obj) := rfl

@[simp]
theorem joinGlobal_comp_eq {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    [SemilatticeSup (ExtensionOrder E)] [LawfulExtensionSup E]
    {X Y Z : JoinGlobalObj C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g =
      JoinGlobalObj.hom ((⟨f.1⟩ : ExtensionOrder E) ⊔ ⟨g.1⟩).val
        ((C.fiberCat ((⟨f.1⟩ : ExtensionOrder E) ⊔ ⟨g.1⟩).val).comp
          (C.regrade ((upperBoundingMonoidOfSemilatticeSup E).extLE_op_left f.1 g.1) f.2)
          (C.regrade ((upperBoundingMonoidOfSemilatticeSup E).extLE_op_right f.1 g.1) g.2)) := rfl

theorem joinGlobal_comp_sameGrade_eq {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    [SemilatticeSup (ExtensionOrder E)] [LawfulExtensionSup E]
    {a : E} {X Y Z : C.Obj} (f : C.Hom a X Y) (g : C.Hom a Y Z) :
    (JoinGlobalObj.hom (C := C) (X := ⟨X⟩) (Y := ⟨Y⟩) a f) ≫ JoinGlobalObj.hom a g =
      JoinGlobalObj.hom a ((C.fiberCat a).comp f g) :=
  Sigma.ext (upperBoundingMonoidOfSemilatticeSup_idem E a) <|
    (C.castGrade_heq (upperBoundingMonoidOfSemilatticeSup_idem E a) _).symm.trans <|
      heq_of_eq <| by
        change C.castGrade (upperBoundingMonoidOfSemilatticeSup_idem E a)
            ((C.fiberCat ((upperBoundingMonoidOfSemilatticeSup E).op a a)).comp
              (C.regrade ((upperBoundingMonoidOfSemilatticeSup E).extLE_op_left a a) f)
              (C.regrade ((upperBoundingMonoidOfSemilatticeSup E).extLE_op_right a a) g)) =
          (C.fiberCat a).comp f g
        rw [C.castGrade_comp, C.castGrade_regrade, C.castGrade_regrade,
          C.regrade_refl, C.regrade_refl]

/-! ### Preorder binary-join counterexample on `ZMod 3` -/

/-- Binary-join universal property in a mere extension preorder `(E, extLE)`. -/
@[expose]
def IsPreorderExtJoin (E : PartialCommMonoid.{w}) (j : E → E → E) : Prop :=
  ∀ a b x : E,
    E.extLE a (j a b) ∧ E.extLE b (j a b) ∧ (E.extLE a x → E.extLE b x → E.extLE (j a b) x)

theorem addCommMonoidPCM_zmod3_extLE (a b : ZMod 3) :
    (addCommMonoidPCM (ZMod 3)).extLE a b :=
  ⟨b - a, congrArg some (add_sub_cancel a b)⟩

theorem addCommMonoidPCM_zmod3_not_antisymm :
    ∃ a b : ZMod 3,
      (addCommMonoidPCM (ZMod 3)).extLE a b ∧
        (addCommMonoidPCM (ZMod 3)).extLE b a ∧ a ≠ b :=
  ⟨(0 : ZMod 3), (1 : ZMod 3),
    addCommMonoidPCM_zmod3_extLE 0 1, addCommMonoidPCM_zmod3_extLE 1 0, by decide⟩

/-- Raw composition formula on `Σ a : E, C.Hom a X Y` driven by an arbitrary preorder binary
join `j` on `E`. -/
def rawPreorderJoinComp {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    (j : E → E → E) (hj : IsPreorderExtJoin E j) {X Y Z : C.Obj}
    (f : Σ a : E, C.Hom a X Y) (g : Σ b : E, C.Hom b Y Z) : Σ c : E, C.Hom c X Z :=
  ⟨j f.1 g.1, (C.fiberCat (j f.1 g.1)).comp
    (C.regrade (hj f.1 g.1 (j f.1 g.1)).1 f.2)
    (C.regrade (hj f.1 g.1 (j f.1 g.1)).2.1 g.2)⟩

/-- Counterexample showing that a mere preorder join without antisymmetry need not yield a global
category: on `addCommMonoidPCM (ZMod 3)` (whose extension preorder is indiscrete), every binary
operation satisfies the preorder join universal property, yet choosing `join₁ a b := 1` fails
identity laws and `join₂ a b := a + 2 * b` fails associativity under the disjoint-union
composition formula on `ofStrictMonCat _ finCartStrictMonCat`. -/
theorem zmod3_preorder_join_globalCat_counterexample :
    let E := addCommMonoidPCM (ZMod 3)
    let C := GradedMonCat.ofStrictMonCat E finCartStrictMonCat.toStrictMonCat
    let join₁ : ZMod 3 → ZMod 3 → ZMod 3 := fun _ _ ↦ 1
    let join₂ : ZMod 3 → ZMod 3 → ZMod 3 := fun a b ↦ a + 2 * b
    (∀ j : ZMod 3 → ZMod 3 → ZMod 3, IsPreorderExtJoin E j) ∧
      (∃ hj₁ : IsPreorderExtJoin E join₁,
        let id₁ : Σ a : ZMod 3, C.Hom a C.tensorUnit C.tensorUnit :=
          ⟨(0 : ZMod 3), C.idZero C.tensorUnit⟩
        rawPreorderJoinComp C join₁ hj₁ id₁ id₁ ≠ id₁) ∧
      (∃ hj₂ : IsPreorderExtJoin E join₂,
        let m₀ : Σ a : ZMod 3, C.Hom a C.tensorUnit C.tensorUnit :=
          ⟨(0 : ZMod 3), C.idZero C.tensorUnit⟩
        let m₁ : Σ a : ZMod 3, C.Hom a C.tensorUnit C.tensorUnit :=
          ⟨(1 : ZMod 3), C.idZero C.tensorUnit⟩
        let m₂ : Σ a : ZMod 3, C.Hom a C.tensorUnit C.tensorUnit :=
          ⟨(2 : ZMod 3), C.idZero C.tensorUnit⟩
        rawPreorderJoinComp C join₂ hj₂ (rawPreorderJoinComp C join₂ hj₂ m₀ m₁) m₂ ≠
          rawPreorderJoinComp C join₂ hj₂ m₀ (rawPreorderJoinComp C join₂ hj₂ m₁ m₂)) := by
  intro E C join₁ join₂
  have hAll : ∀ j : ZMod 3 → ZMod 3 → ZMod 3, IsPreorderExtJoin E j := fun j a b x ↦
    ⟨addCommMonoidPCM_zmod3_extLE a (j a b),
      addCommMonoidPCM_zmod3_extLE b (j a b),
      fun _ _ ↦ addCommMonoidPCM_zmod3_extLE (j a b) x⟩
  refine ⟨hAll, ⟨hAll join₁, fun heq ↦ ?_⟩, ⟨hAll join₂, fun heq ↦ ?_⟩⟩
  · have hfst : (1 : ZMod 3) = 0 := congrArg Sigma.fst heq
    exact absurd hfst (by decide)
  · have hfst : ((0 : ZMod 3) + 2 * 1) + 2 * 2 = 0 + 2 * (1 + 2 * 2) := congrArg Sigma.fst heq
    exact absurd hfst (by decide)

/-! ### Concrete global-category examples (`ex:pcmg`, `ex:totn`, `ex:upb`) -/

/-- `ex:pcmg`: the extension preorder on `powersetPCM X` is subset inclusion, so
`ExtensionOrder (powersetPCM X)` is a `SemilatticeSup` with join `S ∪ T`. -/
noncomputable instance instSemilatticeSupExtensionOrderPowerset (X : Type w) :
    SemilatticeSup (ExtensionOrder (powersetPCM X)) :=
  semilatticeSupExtensionOrderOfAntisymm
    (fun {S T} hST hTS ↦
      Set.Subset.antisymm
        ((powersetPCM_extLE_iff X S T).mp hST)
        ((powersetPCM_extLE_iff X T S).mp hTS))
    (fun S T : Set X ↦ (S ∪ T : Set X))
    (fun S T : Set X ↦ (powersetPCM_extLE_iff X S (S ∪ T)).mpr Set.subset_union_left)
    (fun S T : Set X ↦ (powersetPCM_extLE_iff X T (S ∪ T)).mpr Set.subset_union_right)
    (fun S T U : Set X ↦ fun hSU hTU ↦ (powersetPCM_extLE_iff X (S ∪ T) U).mpr
      (Set.union_subset ((powersetPCM_extLE_iff X S U).mp hSU)
        ((powersetPCM_extLE_iff X T U).mp hTU)))

instance instLawfulExtensionSupPowerset (X : Type w) :
    LawfulExtensionSup (powersetPCM X) :=
  ⟨fun _ _ ↦ Iff.rfl⟩

@[simp]
theorem powerset_extensionOrder_sup_val (X : Type w) (S T : Set X) :
    ((⟨S⟩ : ExtensionOrder (powersetPCM X)) ⊔ ⟨T⟩).val = (S ∪ T : Set X) := rfl

theorem joinGlobal_powerset_comp_grade {X : Type w}
    (C : GradedMonCat.{w, v, u} (powersetPCM X)) {ObjX ObjY ObjZ : C.Obj}
    {S T : Set X} (f : C.Hom S ObjX ObjY) (g : C.Hom T ObjY ObjZ) :
    ((JoinGlobalObj.hom (C := C) (X := ⟨ObjX⟩) (Y := ⟨ObjY⟩) S f) ≫
      JoinGlobalObj.hom T g).1 = (S ∪ T : Set X) := rfl

/-- Non-degenerate concrete instantiation of `ex:pcmg` on `natSubsetGradedMonCat`: composition
combines device subsets by union `{false} ∪ {true}`, while same-grade composition matches the
fiber category at `{false}`. -/
theorem natSubset_joinGlobal_comp_example :
    ∃ u : natSubsetGradedMonCat.Obj,
      ∃ f : natSubsetGradedMonCat.Hom ({false} : Set Bool) u u,
        (∀ g : natSubsetGradedMonCat.Hom (∅ : Set Bool) u u,
          natSubsetGradedMonCat.regrade
            ((powersetPCM Bool).zero_extLE ({false} : Set Bool)) g ≠ f) ∧
        ((JoinGlobalObj.hom (C := natSubsetGradedMonCat) (X := ⟨u⟩) (Y := ⟨u⟩)
              ({false} : Set Bool) f) ≫
            JoinGlobalObj.hom ({true} : Set Bool)
              ((natSubsetGradedMonCat.fiberCat ({true} : Set Bool)).id u)).1 =
          ({false} ∪ {true} : Set Bool) ∧
        ((JoinGlobalObj.hom (C := natSubsetGradedMonCat) (X := ⟨u⟩) (Y := ⟨u⟩)
              ({false} : Set Bool) f) ≫
            JoinGlobalObj.hom ({false} : Set Bool) f) =
          JoinGlobalObj.hom ({false} : Set Bool)
            ((natSubsetGradedMonCat.fiberCat ({false} : Set Bool)).comp f f) := by
  obtain ⟨u, f, hf⟩ := natSubsetGradedMonCat_nondegenerate.2.1
  exact ⟨u, f, hf, rfl, joinGlobal_comp_sameGrade_eq natSubsetGradedMonCat f f⟩

/-- Characterization of the extension preorder on `natPlusPCM` as `≤` on `ℕ`. -/
@[simp]
theorem natPlusPCM_extLE_iff (m n : ℕ) : natPlusPCM.extLE m n ↔ m ≤ n := by
  constructor
  · rintro ⟨k, hk⟩
    let k' : ℕ := k
    have hadd : m + k' = n := Option.some.inj hk
    omega
  · intro h
    exact ⟨(n - m : ℕ), congrArg some (Nat.add_sub_of_le h)⟩

/-- `ex:totn`: `ExtensionOrder natPlusPCM` is a `SemilatticeSup` with join `max m n`. -/
instance instSemilatticeSupExtensionOrderNatPlus :
    SemilatticeSup (ExtensionOrder natPlusPCM) :=
  semilatticeSupExtensionOrderOfAntisymm
    (fun {m n} hmn hnm ↦
      Nat.le_antisymm ((natPlusPCM_extLE_iff m n).mp hmn) ((natPlusPCM_extLE_iff n m).mp hnm))
    (fun m n : ℕ ↦ (max m n : ℕ))
    (fun m n : ℕ ↦ (natPlusPCM_extLE_iff m (max m n)).mpr (Nat.le_max_left m n))
    (fun m n : ℕ ↦ (natPlusPCM_extLE_iff n (max m n)).mpr (Nat.le_max_right m n))
    (fun m n k : ℕ ↦ fun hmk hnk ↦ (natPlusPCM_extLE_iff (max m n) k).mpr
      (Nat.max_le.mpr ⟨(natPlusPCM_extLE_iff m k).mp hmk, (natPlusPCM_extLE_iff n k).mp hnk⟩))

instance instLawfulExtensionSupNatPlus : LawfulExtensionSup natPlusPCM :=
  ⟨fun _ _ ↦ Iff.rfl⟩

@[simp]
theorem natPlus_extensionOrder_sup_val (m n : ℕ) :
    ((⟨m⟩ : ExtensionOrder natPlusPCM) ⊔ ⟨n⟩).val = max m n := rfl

/-- Any total commutative monoid `(M, +, 0)` gives an upper-bounding monoid structure on
`addCommMonoidPCM M` with operation `+`. -/
@[expose]
def addCommMonoidUpperBounding (M : Type w) [AddCommMonoid M] :
    UpperBoundingMonoid (addCommMonoidPCM M) where
  op := fun a b : M ↦ (a + b : M)
  op_assoc := fun a b c : M ↦ add_assoc a b c
  zero_op := fun a : M ↦ zero_add a
  op_zero := fun a : M ↦ add_zero a
  extLE_op_left := fun a b : M ↦ ⟨b, rfl⟩
  extLE_op_right := fun a b : M ↦ ⟨a, by change some (b + a) = some (a + b); rw [add_comm]⟩

@[simp]
theorem addCommMonoidUpperBounding_op (M : Type w) [AddCommMonoid M] (a b : M) :
    (addCommMonoidUpperBounding M).op a b = (a + b : M) := rfl

/-- On `natPlusPCM`, the monoid upper-bounding operation `+` differs from the join `max`. -/
theorem natPlus_upperBounding_add_ne_join :
    (addCommMonoidUpperBounding ℕ).op (1 : ℕ) (1 : ℕ) ≠
      (upperBoundingMonoidOfSemilatticeSup natPlusPCM).op (1 : ℕ) (1 : ℕ) := by
  change (2 : ℕ) ≠ (1 : ℕ)
  decide

/-- Characterization of the extension preorder on `natMaxPCM` as `≤` on `ℕ`. -/
@[simp]
theorem natMaxPCM_extLE_iff (m n : ℕ) : natMaxPCM.extLE m n ↔ m ≤ n := by
  constructor
  · rintro ⟨k, hk⟩
    let k' : ℕ := k
    have hmax : max m k' = n := Option.some.inj hk
    omega
  · intro h
    exact ⟨n, congrArg some (Nat.max_eq_right h)⟩

/-- `ex:upb`: `ExtensionOrder natMaxPCM` is a `SemilatticeSup` with join `max m n`. -/
instance instSemilatticeSupExtensionOrderNatMax :
    SemilatticeSup (ExtensionOrder natMaxPCM) :=
  semilatticeSupExtensionOrderOfAntisymm
    (fun {m n} hmn hnm ↦
      Nat.le_antisymm ((natMaxPCM_extLE_iff m n).mp hmn) ((natMaxPCM_extLE_iff n m).mp hnm))
    (fun m n : ℕ ↦ (max m n : ℕ))
    (fun m n : ℕ ↦ (natMaxPCM_extLE_iff m (max m n)).mpr (Nat.le_max_left m n))
    (fun m n : ℕ ↦ (natMaxPCM_extLE_iff n (max m n)).mpr (Nat.le_max_right m n))
    (fun m n k : ℕ ↦ fun hmk hnk ↦ (natMaxPCM_extLE_iff (max m n) k).mpr
      (Nat.max_le.mpr ⟨(natMaxPCM_extLE_iff m k).mp hmk, (natMaxPCM_extLE_iff n k).mp hnk⟩))

instance instLawfulExtensionSupNatMax : LawfulExtensionSup natMaxPCM :=
  ⟨fun _ _ ↦ Iff.rfl⟩

@[simp]
theorem natMax_extensionOrder_sup_val (m n : ℕ) :
    ((⟨m⟩ : ExtensionOrder natMaxPCM) ⊔ ⟨n⟩).val = max m n := rfl

/-- `ex:upb`: addition `+` defines an `UpperBoundingMonoid` on `natMaxPCM = (ℕ, max, 0)` since
`m ≤ m + n` and `n ≤ m + n` in the extension order. -/
@[expose]
def natMaxPlusUpperBounding : UpperBoundingMonoid natMaxPCM where
  op := fun m n : ℕ ↦ (m + n : ℕ)
  op_assoc := Nat.add_assoc
  zero_op := Nat.zero_add
  op_zero := Nat.add_zero
  extLE_op_left := fun m n : ℕ ↦ (natMaxPCM_extLE_iff m (m + n)).mpr (Nat.le_add_right m n)
  extLE_op_right := fun m n : ℕ ↦ (natMaxPCM_extLE_iff n (m + n)).mpr (Nat.le_add_left n m)

@[simp]
theorem natMaxPlusUpperBounding_op (m n : ℕ) :
    natMaxPlusUpperBounding.op m n = (m + n : ℕ) := rfl

/-- In `UpperBoundGlobalObj natMaxPlusUpperBounding C`, parallel composition of grades `m` and `n`
yields grade `max m n`, while sequential composition sums grades to `m + n`. -/
theorem natMaxPlus_global_comp_and_tensor :
    let C := GradedMonCat.ofStrictMonCat natMaxPCM finCartStrictMonCat.toStrictMonCat
    ∀ {m n : ℕ} {X Y Z X' Y' : C.Obj}
      (f : C.Hom m X Y) (g : C.Hom n Y Z) (h : C.Hom n X' Y'),
      ((UpperBoundGlobalObj.hom (U := natMaxPlusUpperBounding) (C := C)
          (X := ⟨X⟩) (Y := ⟨Y⟩) m f) ≫ UpperBoundGlobalObj.hom n g).1 = m + n ∧
      natMaxPCM.add (natMaxPCM_orth m n) = max m n ∧
      HEq (C.tensorHom (natMaxPCM_orth m n) f h) (C.natMaxTensorHom f h) := by
  intro C m n X Y Z X' Y' f g h
  exact ⟨rfl, natMaxPCM_add_eq m n, (C.castGrade_heq (natMaxPCM_add_eq m n) _).symm⟩

/-! ### Quotient global categories under directedness (`directedc` and Appendix C.1) -/

/-- Raw heterogeneous morphism pairs `(a, f)` with `f : C.Hom a X Y`. -/
abbrev GradedHomRaw {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    (X Y : C.Obj) : Type (max w v) :=
  Σ a : E, C.Hom a X Y

/-- Elementary regrading step `⟨a, f⟩ ~ ⟨b, f_a^b⟩` for `a ≤ b`. -/
inductive GradedHomStep {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    {X Y : C.Obj} : GradedHomRaw C X Y → GradedHomRaw C X Y → Prop
  | regrade {a b : E} (h : E.extLE a b) (f : C.Hom a X Y) :
      GradedHomStep C ⟨a, f⟩ ⟨b, C.regrade h f⟩

/-- Equivalence relation generated by `GradedHomStep C`. -/
@[expose]
def GradedHomRel {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    (X Y : C.Obj) : GradedHomRaw C X Y → GradedHomRaw C X Y → Prop :=
  Relation.EqvGen (GradedHomStep C)

theorem gradedHomRel_iff {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    (X Y : C.Obj) (u v : GradedHomRaw C X Y) :
    GradedHomRel C X Y u v ↔ Relation.EqvGen (GradedHomStep C) u v := by
  let _ := C.Obj
  exact Iff.rfl

/-- Setoid of graded morphisms modulo regrading equivalence. -/
@[expose]
def gradedHomSetoid {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    (X Y : C.Obj) : Setoid (GradedHomRaw C X Y) where
  r := GradedHomRel C X Y
  iseqv := Relation.EqvGen.is_equivalence _

/-- Quotient hom-set `∐ a, C_a(X; Y) / ≡`. -/
@[expose]
def QuotientGlobalHom {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    (X Y : C.Obj) : Type (max w v) :=
  Quotient (gradedHomSetoid C X Y)

/-- Object wrapper for the quotient global category `C̄`. -/
@[ext]
structure QuotientGlobalObj {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E) :
    Type u where
  /-- The underlying object in `C.Obj`. -/
  obj : C.Obj

/-- Constructor for quotient morphism classes `[⟨a, f⟩]` in `QuotientGlobalHom C X Y`. -/
@[expose]
def quotientGlobalMk {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    {X Y : C.Obj} (a : E) (f : C.Hom a X Y) : QuotientGlobalHom C X Y :=
  Quotient.mk (gradedHomSetoid C X Y) ⟨a, f⟩

theorem quotientGlobalMk_regrade {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    {X Y : C.Obj} {a b : E} (h : E.extLE a b) (f : C.Hom a X Y) :
    quotientGlobalMk C a f = quotientGlobalMk C b (C.regrade h f) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (@GradedHomStep.regrade E C X Y a b h f))

theorem quotientGlobalMk_eq_of_heq {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) {X Y : C.Obj} {a b : E} (hab : a = b)
    {f : C.Hom a X Y} {g : C.Hom b X Y} (hfg : HEq f g) :
    quotientGlobalMk C a f = quotientGlobalMk C b g := by
  let _ : C.Hom a X Y := f
  subst hab; cases eq_of_heq hfg; rfl

theorem quotientGlobalMk_heq {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) {X X' Y Y' : C.Obj}
    (hx : X = X') (hy : Y = Y') {a a' : E} (ha : a = a')
    {f : C.Hom a X Y} {g : C.Hom a' X' Y'} (hfg : HEq f g) :
    HEq (quotientGlobalMk C a f) (quotientGlobalMk C a' g) := by
  let _ : C.Hom a X Y := f
  subst hx; subst hy; subst ha; cases eq_of_heq hfg; rfl

theorem directed_extLE (E : PartialCommMonoid.{w}) [IsDirected (ExtensionOrder E) (· ≤ ·)]
    (a b : E) : ∃ c : E, E.extLE a c ∧ E.extLE b c := by
  obtain ⟨c, hac, hbc⟩ := IsDirected.directed (r := (· ≤ ·)) (⟨a⟩ : ExtensionOrder E) ⟨b⟩
  exact ⟨c.val, hac, hbc⟩

/-- Key confluence lemma for regrading equivalence: if `⟨a, f⟩ ≡ ⟨p, h⟩` in a directed extension
preorder, then for any grade `z : E` there exists `w ≥ z, a, p` at which `f_a^w = h_p^w`. -/
theorem gradedHomRel_confluence {E : PartialCommMonoid.{w}}
    [IsDirected (ExtensionOrder E) (· ≤ ·)] (C : GradedMonCat.{w, v, u} E) {X Y : C.Obj}
    {u v : GradedHomRaw C X Y} (huv : GradedHomRel C X Y u v) (z : E) :
    ∃ (w : E) (_ : E.extLE z w) (huw : E.extLE u.1 w) (hvw : E.extLE v.1 w),
      C.regrade huw u.2 = C.regrade hvw v.2 := by
  induction huv generalizing z with
  | rel x y hstep =>
    cases hstep with
    | regrade hab f =>
      obtain ⟨w, hzw, hbw⟩ := directed_extLE E z _
      exact ⟨w, hzw, E.extLE_trans hab hbw, hbw, (C.regrade_regrade hab hbw f).symm⟩
  | refl x =>
    obtain ⟨w, hzw, hxw⟩ := directed_extLE E z x.1
    exact ⟨w, hzw, hxw, hxw, rfl⟩
  | symm x y _ ih =>
    obtain ⟨w, hzw, hxw, hyw, heq⟩ := ih z
    exact ⟨w, hzw, hyw, hxw, heq.symm⟩
  | trans x y q _ _ ih₁ ih₂ =>
    obtain ⟨w₁, hzw₁, hxw₁, hyw₁, heq₁⟩ := ih₁ z
    obtain ⟨w, hw₁w, hyw, hqw, heq₂⟩ := ih₂ w₁
    refine ⟨w, E.extLE_trans hzw₁ hw₁w, E.extLE_trans hxw₁ hw₁w, hqw, ?_⟩
    rw [← C.regrade_regrade hxw₁ hw₁w x.2, heq₁, C.regrade_regrade hyw₁ hw₁w y.2]
    exact heq₂

/-- Simultaneous confluence for two equivalent pairs above any target grade `z : E`. -/
theorem gradedHomRel_confluence₂ {E : PartialCommMonoid.{w}}
    [IsDirected (ExtensionOrder E) (· ≤ ·)] (C : GradedMonCat.{w, v, u} E)
    {X Y Z : C.Obj} {u₁ v₁ : GradedHomRaw C X Y} {u₂ v₂ : GradedHomRaw C Y Z}
    (h₁ : GradedHomRel C X Y u₁ v₁) (h₂ : GradedHomRel C Y Z u₂ v₂) (z : E) :
    ∃ (w : E) (_ : E.extLE z w) (hu₁ : E.extLE u₁.1 w) (hv₁ : E.extLE v₁.1 w)
      (hu₂ : E.extLE u₂.1 w) (hv₂ : E.extLE v₂.1 w),
      C.regrade hu₁ u₁.2 = C.regrade hv₁ v₁.2 ∧ C.regrade hu₂ u₂.2 = C.regrade hv₂ v₂.2 := by
  obtain ⟨w₁, hzw₁, hu₁w₁, hv₁w₁, heq₁⟩ := gradedHomRel_confluence C h₁ z
  obtain ⟨w, hw₁w, hu₂w, hv₂w, heq₂⟩ := gradedHomRel_confluence C h₂ w₁
  refine ⟨w, E.extLE_trans hzw₁ hw₁w,
    E.extLE_trans hu₁w₁ hw₁w, E.extLE_trans hv₁w₁ hw₁w, hu₂w, hv₂w, ?_, heq₂⟩
  rw [← C.regrade_regrade hu₁w₁ hw₁w u₁.2, heq₁, C.regrade_regrade hv₁w₁ hw₁w v₁.2]

private theorem quotientGlobalCompRaw_independent {E : PartialCommMonoid.{w}}
    [IsDirected (ExtensionOrder E) (· ≤ ·)] (C : GradedMonCat.{w, v, u} E)
    {X Y Z : C.Obj} {a b c₁ c₂ : E}
    (ha₁ : E.extLE a c₁) (hb₁ : E.extLE b c₁)
    (ha₂ : E.extLE a c₂) (hb₂ : E.extLE b c₂)
    (f : C.Hom a X Y) (g : C.Hom b Y Z) :
    quotientGlobalMk C c₁ ((C.fiberCat c₁).comp (C.regrade ha₁ f) (C.regrade hb₁ g)) =
      quotientGlobalMk C c₂ ((C.fiberCat c₂).comp (C.regrade ha₂ f) (C.regrade hb₂ g)) := by
  obtain ⟨d, hc₁d, hc₂d⟩ := directed_extLE E c₁ c₂
  rw [quotientGlobalMk_regrade C hc₁d, quotientGlobalMk_regrade C hc₂d,
    C.regrade_comp, C.regrade_comp, C.regrade_regrade, C.regrade_regrade,
    C.regrade_regrade, C.regrade_regrade]

/-- Well-defined composition on quotient hom-sets `QuotientGlobalHom C X Y`. -/
noncomputable def quotientGlobalComp {E : PartialCommMonoid.{w}}
    [IsDirected (ExtensionOrder E) (· ≤ ·)] (C : GradedMonCat.{w, v, u} E)
    {X Y Z : C.Obj} :
    QuotientGlobalHom C X Y → QuotientGlobalHom C Y Z → QuotientGlobalHom C X Z :=
  Quotient.lift₂
    (fun f g ↦
      let hc := directed_extLE E f.1 g.1
      let c := Classical.choose hc
      let hspec := Classical.choose_spec hc
      quotientGlobalMk C c ((C.fiberCat c).comp (C.regrade hspec.1 f.2) (C.regrade hspec.2 g.2)))
    (by
      intro u₁ u₂ v₁ v₂ h₁ h₂
      dsimp only
      let c := Classical.choose (directed_extLE E u₁.1 u₂.1)
      let r := Classical.choose (directed_extLE E v₁.1 v₂.1)
      obtain ⟨z, hcz, hrz⟩ := directed_extLE E c r
      obtain ⟨w, hzw, _, _, _, _, heq₁, heq₂⟩ := gradedHomRel_confluence₂ C h₁ h₂ z
      change quotientGlobalMk C c _ = quotientGlobalMk C r _
      rw [quotientGlobalMk_regrade C (E.extLE_trans hcz hzw),
        quotientGlobalMk_regrade C (E.extLE_trans hrz hzw),
        C.regrade_comp, C.regrade_comp,
        C.regrade_regrade, C.regrade_regrade, C.regrade_regrade, C.regrade_regrade,
        heq₁, heq₂])

private theorem quotientGlobal_comp_mk_aux {E : PartialCommMonoid.{w}}
    [IsDirected (ExtensionOrder E) (· ≤ ·)] (C : GradedMonCat.{w, v, u} E)
    {X Y Z : C.Obj} {a b c : E} (hac : E.extLE a c) (hbc : E.extLE b c)
    (f : C.Hom a X Y) (g : C.Hom b Y Z) :
    quotientGlobalComp C (quotientGlobalMk C a f) (quotientGlobalMk C b g) =
      quotientGlobalMk C c ((C.fiberCat c).comp (C.regrade hac f) (C.regrade hbc g)) := by
  dsimp only [quotientGlobalComp, quotientGlobalMk, Quotient.lift₂_mk]
  exact quotientGlobalCompRaw_independent C _ _ hac hbc f g

/-- Category structure on `QuotientGlobalObj C` when `ExtensionOrder E` is directed. -/
noncomputable instance instCategoryQuotientGlobalObj {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) [IsDirected (ExtensionOrder E) (· ≤ ·)] :
    Category.{max w v} (QuotientGlobalObj C) where
  Hom X Y := QuotientGlobalHom C X.obj Y.obj
  id X := quotientGlobalMk C E.zero (C.idZero X.obj)
  comp f g := quotientGlobalComp C f g
  id_comp {X Y} f := by
    refine Quotient.inductionOn f fun ⟨a, f⟩ ↦ ?_
    change quotientGlobalComp C (quotientGlobalMk C E.zero (C.idZero X.obj))
      (quotientGlobalMk C a f) = quotientGlobalMk C a f
    rw [quotientGlobal_comp_mk_aux C (E.zero_extLE a) (E.extLE_refl a),
      C.regrade_id, C.regrade_refl, (C.fiberCat a).id_comp]
  comp_id {X Y} f := by
    refine Quotient.inductionOn f fun ⟨a, f⟩ ↦ ?_
    change quotientGlobalComp C (quotientGlobalMk C a f)
      (quotientGlobalMk C E.zero (C.idZero Y.obj)) = quotientGlobalMk C a f
    rw [quotientGlobal_comp_mk_aux C (E.extLE_refl a) (E.zero_extLE a),
      C.regrade_id, C.regrade_refl, (C.fiberCat a).comp_id]
  assoc {X Y Z W} f g h := by
    refine Quotient.inductionOn₃ f g h fun ⟨a, f⟩ ⟨b, g⟩ ⟨c, h⟩ ↦ ?_
    obtain ⟨d, had, hbd⟩ := directed_extLE E a b
    obtain ⟨e, hbe, hce⟩ := directed_extLE E b c
    change quotientGlobalComp C (quotientGlobalComp C (quotientGlobalMk C a f)
        (quotientGlobalMk C b g)) (quotientGlobalMk C c h) =
      quotientGlobalComp C (quotientGlobalMk C a f)
        (quotientGlobalComp C (quotientGlobalMk C b g) (quotientGlobalMk C c h))
    rw [quotientGlobal_comp_mk_aux C had hbd f g, quotientGlobal_comp_mk_aux C hbe hce g h]
    obtain ⟨t₁, hdt₁, hct₁⟩ := directed_extLE E d c
    obtain ⟨t₂, hat₂, het₂⟩ := directed_extLE E a e
    rw [quotientGlobal_comp_mk_aux C hdt₁ hct₁, quotientGlobal_comp_mk_aux C hat₂ het₂]
    obtain ⟨w, ht₁w, ht₂w⟩ := directed_extLE E t₁ t₂
    rw [quotientGlobalMk_regrade C ht₁w, quotientGlobalMk_regrade C ht₂w]
    simp only [C.regrade_comp, C.regrade_regrade]
    rw [(C.fiberCat w).assoc]

/-- Construct a morphism `X ⟶ Y` in `QuotientGlobalObj C` from a grade `a` and
`f : C.Hom a X.obj Y.obj`. -/
@[expose]
def QuotientGlobalObj.hom {E : PartialCommMonoid.{w}} {C : GradedMonCat.{w, v, u} E}
    [IsDirected (ExtensionOrder E) (· ≤ ·)] {X Y : QuotientGlobalObj C}
    (a : E) (f : C.Hom a X.obj Y.obj) : X ⟶ Y :=
  quotientGlobalMk C a f

theorem QuotientGlobalObj.hom_def {E : PartialCommMonoid.{w}} {C : GradedMonCat.{w, v, u} E}
    [IsDirected (ExtensionOrder E) (· ≤ ·)] {X Y : QuotientGlobalObj C}
    (a : E) (f : C.Hom a X.obj Y.obj) :
    (QuotientGlobalObj.hom a f : X ⟶ Y) = quotientGlobalMk C a f := rfl

theorem QuotientGlobalObj.hom_regrade {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    [IsDirected (ExtensionOrder E) (· ≤ ·)] {X Y : QuotientGlobalObj C} {a b : E}
    (h : E.extLE a b) (f : C.Hom a X.obj Y.obj) :
    (QuotientGlobalObj.hom a f : X ⟶ Y) = QuotientGlobalObj.hom b (C.regrade h f) :=
  quotientGlobalMk_regrade C h f

theorem QuotientGlobalObj.hom_ind {E : PartialCommMonoid.{w}} {C : GradedMonCat.{w, v, u} E}
    [IsDirected (ExtensionOrder E) (· ≤ ·)] {X Y : QuotientGlobalObj C}
    {motive : (X ⟶ Y) → Prop}
    (h : ∀ (a : E) (f : C.Hom a X.obj Y.obj), motive (QuotientGlobalObj.hom a f))
    (q : X ⟶ Y) : motive q :=
  Quotient.inductionOn q fun ⟨a, f⟩ ↦ h a f

@[simp]
theorem quotientGlobal_id_eq {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    [IsDirected (ExtensionOrder E) (· ≤ ·)] (X : QuotientGlobalObj C) :
    (𝟙 X : X ⟶ X) = QuotientGlobalObj.hom E.zero (C.idZero X.obj) := rfl

/-- Composition of equivalence classes `[⟨a, f⟩]` and `[⟨b, g⟩]` in `QuotientGlobalObj C` at
any chosen common upper bound `c ≥ a, b`. -/
theorem quotientGlobal_comp_mk {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    [IsDirected (ExtensionOrder E) (· ≤ ·)] {X Y Z : QuotientGlobalObj C}
    {a b c : E} (hac : E.extLE a c) (hbc : E.extLE b c)
    (f : C.Hom a X.obj Y.obj) (g : C.Hom b Y.obj Z.obj) :
    (QuotientGlobalObj.hom (X := X) (Y := Y) a f) ≫
        QuotientGlobalObj.hom (X := Y) (Y := Z) b g =
      QuotientGlobalObj.hom (X := X) (Y := Z) c
        ((C.fiberCat c).comp (C.regrade hac f) (C.regrade hbc g)) :=
  quotientGlobal_comp_mk_aux C hac hbc f g

/-- Canonical full, identity-on-objects quotient functor `UpperBoundGlobalObj U C ⥤
QuotientGlobalObj C` induced by an upper-bounding monoid `U`. -/
@[expose]
noncomputable def upperBoundGlobalToQuotient {E : PartialCommMonoid.{w}}
    (U : UpperBoundingMonoid E) (C : GradedMonCat.{w, v, u} E)
    [IsDirected (ExtensionOrder E) (· ≤ ·)] :
    UpperBoundGlobalObj U C ⥤ QuotientGlobalObj C where
  obj X := ⟨X.obj⟩
  map f := QuotientGlobalObj.hom f.1 f.2
  map_id _ := rfl
  map_comp {X Y Z} f g :=
    (quotientGlobal_comp_mk C (X := ⟨X.obj⟩) (Y := ⟨Y.obj⟩) (Z := ⟨Z.obj⟩)
      (U.extLE_op_left f.1 g.1) (U.extLE_op_right f.1 g.1) f.2 g.2).symm

theorem upperBoundGlobalToQuotient_surjective_hom {E : PartialCommMonoid.{w}}
    (U : UpperBoundingMonoid E) (C : GradedMonCat.{w, v, u} E)
    [IsDirected (ExtensionOrder E) (· ≤ ·)] (X Y : UpperBoundGlobalObj U C) :
    Function.Surjective ((upperBoundGlobalToQuotient U C).map (X := X) (Y := Y)) := by
  intro q
  induction q using QuotientGlobalObj.hom_ind with
  | h a f => exact ⟨⟨a, f⟩, rfl⟩

/-- Any PCM whose extension preorder has binary joins (even without antisymmetry) is directed. -/
theorem isDirected_of_preorderBinaryJoin (E : PartialCommMonoid.{w})
    (j : E → E → E) (hj : IsPreorderExtJoin E j) :
    IsDirected (ExtensionOrder E) (· ≤ ·) where
  directed a b := ⟨⟨j a.val b.val⟩, (hj a.val b.val (j a.val b.val)).1,
    (hj a.val b.val (j a.val b.val)).2.1⟩

/-- Any PCM equipped with an `UpperBoundingMonoid` has a directed extension preorder. -/
theorem isDirected_of_upperBoundingMonoid (E : PartialCommMonoid.{w})
    (U : UpperBoundingMonoid E) : IsDirected (ExtensionOrder E) (· ≤ ·) where
  directed a b := ⟨⟨U.op a.val b.val⟩, U.extLE_op_left a.val b.val, U.extLE_op_right a.val b.val⟩

/-- Any PCM whose `ExtensionOrder E` is a `SemilatticeSup` compatible with `E.extLE` is
directed. -/
theorem isDirected_of_semilatticeSup (E : PartialCommMonoid.{w})
    [SemilatticeSup (ExtensionOrder E)] [LawfulExtensionSup E] :
    IsDirected (ExtensionOrder E) (· ≤ ·) :=
  isDirected_of_upperBoundingMonoid E (upperBoundingMonoidOfSemilatticeSup E)

instance instIsDirectedExtensionOrderPowerset (X : Type w) :
    IsDirected (ExtensionOrder (powersetPCM X)) (· ≤ ·) :=
  isDirected_of_semilatticeSup (powersetPCM X)

instance instIsDirectedExtensionOrderNatPlus :
    IsDirected (ExtensionOrder natPlusPCM) (· ≤ ·) :=
  isDirected_of_semilatticeSup natPlusPCM

instance instIsDirectedExtensionOrderNatMax :
    IsDirected (ExtensionOrder natMaxPCM) (· ≤ ·) :=
  isDirected_of_semilatticeSup natMaxPCM

instance instIsDirectedExtensionOrderAddCommMonoid (M : Type w) [AddCommMonoid M] :
    IsDirected (ExtensionOrder (addCommMonoidPCM M)) (· ≤ ·) :=
  isDirected_of_upperBoundingMonoid (addCommMonoidPCM M) (addCommMonoidUpperBounding M)

/-! ### Top-element global category isomorphism (`C̄ ≅ C_⊤`) -/

/-- Any PCM whose extension preorder has a top element is directed. -/
theorem isDirected_of_top (E : PartialCommMonoid.{w}) (top : E)
    (htop : ∀ a : E, E.extLE a top) : IsDirected (ExtensionOrder E) (· ≤ ·) where
  directed a b := ⟨⟨top⟩, htop a.val, htop b.val⟩

private theorem toTopFiberHom_resp {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    (top : E) (htop : ∀ a : E, E.extLE a top) {X Y : C.Obj}
    {u v : GradedHomRaw C X Y} (huv : GradedHomRel C X Y u v) :
    C.regrade (htop u.1) u.2 = C.regrade (htop v.1) v.2 := by
  induction huv with
  | rel x y hstep =>
    cases hstep with
    | regrade hab f => exact (C.regrade_regrade hab (htop _) f).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Canonical functor `C̄ ⥤ C_⊤` sending `[⟨a, f⟩]` to `f_a^⊤` when `E` has a top element. -/
@[expose]
noncomputable def quotientGlobalToTopFiber {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) (top : E) (htop : ∀ a : E, E.extLE a top) :
    @Functor (QuotientGlobalObj C)
      (@instCategoryQuotientGlobalObj E C (isDirected_of_top E top htop))
      (FiberObj C top) (instCategoryFiberObj C top) :=
  let _ := isDirected_of_top E top htop
  { obj := fun X ↦ ⟨X.obj⟩
    map := fun {X Y} q ↦
      Quotient.liftOn q (fun p ↦ C.regrade (htop p.1) p.2) (by
        intro _ _ h; exact toTopFiberHom_resp C top htop h)
    map_id := fun X ↦ C.regrade_id (htop E.zero) X.obj
    map_comp := fun {X Y Z} q₁ q₂ ↦ by
      induction q₁ using QuotientGlobalObj.hom_ind with | h a f =>
      induction q₂ using QuotientGlobalObj.hom_ind with | h b g =>
      rw [quotientGlobal_comp_mk C (htop a) (htop b) f g]
      exact C.regrade_refl ((C.fiberCat top).comp (C.regrade (htop a) f) (C.regrade (htop b) g)) }

@[simp]
theorem quotientGlobalToTopFiber_obj {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) (top : E) (htop : ∀ a : E, E.extLE a top)
    (X : QuotientGlobalObj C) :
    @Functor.obj (QuotientGlobalObj C)
        (@instCategoryQuotientGlobalObj E C (isDirected_of_top E top htop))
        (FiberObj C top) (instCategoryFiberObj C top)
        (quotientGlobalToTopFiber C top htop) X = ⟨X.obj⟩ := rfl

@[simp]
theorem quotientGlobalToTopFiber_map_mk {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) (top : E) (htop : ∀ a : E, E.extLE a top)
    (X Y : QuotientGlobalObj C) (a : E) (f : C.Hom a X.obj Y.obj) :
    @CategoryTheory.Functor.map (QuotientGlobalObj C)
        (@instCategoryQuotientGlobalObj E C (isDirected_of_top E top htop))
        (FiberObj C top) (instCategoryFiberObj C top)
        (quotientGlobalToTopFiber C top htop) X Y
        (@QuotientGlobalObj.hom E C (isDirected_of_top E top htop) X Y a f) =
      C.regrade (htop a) f := rfl

/-- Inverse functor `C_⊤ ⥤ C̄` sending `u ∈ C_⊤(X; Y)` to `[⟨⊤, u⟩]`. -/
@[expose]
noncomputable def topFiberToQuotientGlobal {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) (top : E) (htop : ∀ a : E, E.extLE a top) :
    @Functor (FiberObj C top) (instCategoryFiberObj C top) (QuotientGlobalObj C)
      (@instCategoryQuotientGlobalObj E C (isDirected_of_top E top htop)) :=
  let _ := isDirected_of_top E top htop
  { obj := fun X ↦ ⟨X.obj⟩
    map := fun f ↦ QuotientGlobalObj.hom top f
    map_id := fun X ↦ by
      change QuotientGlobalObj.hom (X := ⟨X.obj⟩) (Y := ⟨X.obj⟩) top ((C.fiberCat top).id X.obj) =
        QuotientGlobalObj.hom (X := ⟨X.obj⟩) (Y := ⟨X.obj⟩) E.zero (C.idZero X.obj)
      rw [C.id_eq_regrade_idZero top X.obj]
      exact (QuotientGlobalObj.hom_regrade C (X := ⟨X.obj⟩) (Y := ⟨X.obj⟩)
        (E.zero_extLE top) (C.idZero X.obj)).symm
    map_comp := fun {X Y Z} u v ↦ by
      change QuotientGlobalObj.hom (X := ⟨X.obj⟩) (Y := ⟨Z.obj⟩) top ((C.fiberCat top).comp u v) =
        (QuotientGlobalObj.hom (X := ⟨X.obj⟩) (Y := ⟨Y.obj⟩) top u) ≫
          QuotientGlobalObj.hom (X := ⟨Y.obj⟩) (Y := ⟨Z.obj⟩) top v
      rw [quotientGlobal_comp_mk C (X := ⟨X.obj⟩) (Y := ⟨Y.obj⟩) (Z := ⟨Z.obj⟩)
        (E.extLE_refl top) (E.extLE_refl top) u v, C.regrade_refl, C.regrade_refl] }

@[simp]
theorem topFiberToQuotientGlobal_obj {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) (top : E) (htop : ∀ a : E, E.extLE a top)
    (X : FiberObj C top) :
    @Functor.obj (FiberObj C top) (instCategoryFiberObj C top) (QuotientGlobalObj C)
        (@instCategoryQuotientGlobalObj E C (isDirected_of_top E top htop))
        (topFiberToQuotientGlobal C top htop) X = ⟨X.obj⟩ := rfl

@[simp]
theorem topFiberToQuotientGlobal_map {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) (top : E) (htop : ∀ a : E, E.extLE a top)
    [IsDirected (ExtensionOrder E) (· ≤ ·)]
    {X Y : FiberObj C top} (u : C.Hom top X.obj Y.obj) :
    (topFiberToQuotientGlobal C top htop).map u =
      QuotientGlobalObj.hom (X := ⟨X.obj⟩) (Y := ⟨Y.obj⟩) top u := rfl

/-- Strict isomorphism of categories `C̄ ≅ C_⊤` in `Cat` when `E` has a top element and
`C.Hom` lives at universe `max w v` (so both categories share the same morphism universe). -/
noncomputable def quotientGlobalIsoTopFiber {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, max w v, u} E) (top : E) (htop : ∀ a : E, E.extLE a top) :
    @Cat.of (QuotientGlobalObj C)
        (@instCategoryQuotientGlobalObj E C (isDirected_of_top E top htop)) ≅
      Cat.of (FiberObj C top) :=
  let _ := isDirected_of_top E top htop
  { hom := @Functor.toCatHom _ _ _ _ (quotientGlobalToTopFiber C top htop)
    inv := @Functor.toCatHom _ _ _ _ (topFiberToQuotientGlobal C top htop)
    hom_inv_id := by
      ext : 1
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y q ↦ ?_
      induction q using QuotientGlobalObj.hom_ind with | h a f =>
      exact eqToHom_comp_eq_of_heq'' rfl rfl
        (heq_of_eq (QuotientGlobalObj.hom_regrade C (htop a) f).symm)
    inv_hom_id := by
      ext : 1
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y u ↦ ?_
      exact eqToHom_comp_eq_of_heq'' rfl rfl (heq_of_eq (C.regrade_refl u)) }

/-- Categorical equivalence `C̄ ≌ C_⊤` when `E` has a top element (arbitrary `w, v, u`). -/
noncomputable def quotientGlobalEquivTopFiber {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) (top : E) (htop : ∀ a : E, E.extLE a top) :
    @Equivalence (QuotientGlobalObj C) (FiberObj C top)
      (@instCategoryQuotientGlobalObj E C (isDirected_of_top E top htop))
      (instCategoryFiberObj C top) :=
  let _ := isDirected_of_top E top htop
  { functor := quotientGlobalToTopFiber C top htop
    inverse := topFiberToQuotientGlobal C top htop
    unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun {X Y} q ↦ by
      induction q using QuotientGlobalObj.hom_ind with | h a f =>
      change QuotientGlobalObj.hom a f ≫ 𝟙 Y =
        𝟙 X ≫ QuotientGlobalObj.hom top (C.regrade (htop a) f)
      rw [Category.comp_id, Category.id_comp]
      exact QuotientGlobalObj.hom_regrade C (htop a) f
    counitIso := NatIso.ofComponents (fun Y ↦ Iso.refl Y) fun {X Y} u ↦ by
      change (C.fiberCat top).comp (C.regrade (htop top) u) ((C.fiberCat top).id Y.obj) =
        (C.fiberCat top).comp ((C.fiberCat top).id X.obj) u
      rw [(C.fiberCat top).comp_id, (C.fiberCat top).id_comp]
      exact C.regrade_refl u
    functor_unitIso_comp := fun X ↦ by
      change (quotientGlobalToTopFiber C top htop).map (𝟙 X) ≫ 𝟙 _ = 𝟙 _
      rw [Category.comp_id]
      exact C.regrade_id (htop E.zero) X.obj }

/-- Corollary: for any effect algebra `ea : EffectAlgebra E`, the quotient global category `C̄` is
isomorphic in `Cat` to the top-grade fiber `C_{ea.top}`. -/
noncomputable def effectAlgebraQuotientGlobalIsoTopFiber {E : PartialCommMonoid.{w}}
    (ea : EffectAlgebra E) (C : GradedMonCat.{w, max w v, u} E) :
    @Cat.of (QuotientGlobalObj C)
        (@instCategoryQuotientGlobalObj E C (isDirected_of_top E ea.top ea.le_top)) ≅
      Cat.of (FiberObj C ea.top) :=
  quotientGlobalIsoTopFiber C ea.top ea.le_top

/-- Corollary: for any effect algebra `ea : EffectAlgebra E`, `C̄ ≌ C_{ea.top}`. -/
noncomputable def effectAlgebraQuotientGlobalEquivTopFiber {E : PartialCommMonoid.{w}}
    (ea : EffectAlgebra E) (C : GradedMonCat.{w, v, u} E) :
    @Equivalence (QuotientGlobalObj C) (FiberObj C ea.top)
      (@instCategoryQuotientGlobalObj E C (isDirected_of_top E ea.top ea.le_top))
      (instCategoryFiberObj C ea.top) :=
  quotientGlobalEquivTopFiber C ea.top ea.le_top

/-- Concrete top-fiber isomorphism on the effect algebra `intervalPCM 1`: `C̄ ≅ C_1` on
`ofStrictMonCat (intervalPCM 1 zero_le_one) finCartStrictMonCat`. -/
noncomputable def intervalOneQuotientGlobalIsoTopFiber :
    let E := intervalPCM 1 zero_le_one
    let ea := intervalEffectAlgebra 1 zero_le_one
    let C := GradedMonCat.ofStrictMonCat E finCartStrictMonCat.toStrictMonCat
    @Cat.of (QuotientGlobalObj C)
        (@instCategoryQuotientGlobalObj E C (isDirected_of_top E ea.top ea.le_top)) ≅
      Cat.of (FiberObj C ea.top) :=
  effectAlgebraQuotientGlobalIsoTopFiber (intervalEffectAlgebra 1 zero_le_one)
    (GradedMonCat.ofStrictMonCat (intervalPCM 1 zero_le_one) finCartStrictMonCat.toStrictMonCat)

/-! ### Strict monoidal structure for total commutative monoids (`globmon` and Appendix C.2) -/

/-- A partial commutative monoid `E` is total if every pair of grades is orthogonal
(`∀ a b, E.Orth a b`). -/
@[expose]
def IsTotalPCM (E : PartialCommMonoid.{w}) : Prop :=
  ∀ a b : E, E.Orth a b

theorem isTotalPCM_iff (E : PartialCommMonoid.{w}) :
    IsTotalPCM E ↔ ∀ a b : E, E.Orth a b := by
  let _ := E.carrier
  exact Iff.rfl

theorem pcmOne_isTotal : IsTotalPCM pcmOne.{w} := fun a b ↦
  (pcmOne.orth_iff a b).mpr ⟨PUnit.unit, rfl⟩

theorem addCommMonoidPCM_isTotal (M : Type w) [AddCommMonoid M] :
    IsTotalPCM (addCommMonoidPCM M) :=
  addCommMonoidPCM_orth M

theorem natMaxPCM_isTotal : IsTotalPCM natMaxPCM := natMaxPCM_orth

theorem natPlusPCM_isTotal : IsTotalPCM natPlusPCM := natPlusPCM_orth

theorem joinSemilatticePCM_isTotal (S : Type w) [SemilatticeSup S] [OrderBot S] :
    IsTotalPCM (joinSemilatticePCM S) :=
  joinSemilatticePCM_orth S

/-- Every total commutative monoid has a directed extension preorder (`a, b ≤ a ⊕ b`). -/
theorem isDirected_of_isTotalPCM {E : PartialCommMonoid.{w}} (hTotal : IsTotalPCM E) :
    IsDirected (ExtensionOrder E) (· ≤ ·) where
  directed a b :=
    ⟨⟨E.add (hTotal a.val b.val)⟩,
      E.extLE_add_left (hTotal a.val b.val), E.extLE_add_right (hTotal a.val b.val)⟩

private theorem quotientGlobalTensorRaw_step_left {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) (hTotal : IsTotalPCM E)
    {X₁ Y₁ X₂ Y₂ : C.Obj} {u₁ v₁ : GradedHomRaw C X₁ Y₁}
    (hstep : GradedHomStep C u₁ v₁) (u₂ : GradedHomRaw C X₂ Y₂) :
    quotientGlobalMk C (E.add (hTotal u₁.1 u₂.1)) (C.tensorHom (hTotal u₁.1 u₂.1) u₁.2 u₂.2) =
      quotientGlobalMk C (E.add (hTotal v₁.1 u₂.1))
        (C.tensorHom (hTotal v₁.1 u₂.1) v₁.2 u₂.2) := by
  cases hstep with
  | regrade hab f =>
    rcases u₂ with ⟨b, g⟩
    rw [quotientGlobalMk_regrade C (E.add_extLE_add hab (E.extLE_refl b)),
      C.regrade_tensorHom (hTotal _ b) (hTotal _ b) hab (E.extLE_refl b) f g, C.regrade_refl]

private theorem quotientGlobalTensorRaw_step_right {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) (hTotal : IsTotalPCM E)
    {X₁ Y₁ X₂ Y₂ : C.Obj} (u₁ : GradedHomRaw C X₁ Y₁) {u₂ v₂ : GradedHomRaw C X₂ Y₂}
    (hstep : GradedHomStep C u₂ v₂) :
    quotientGlobalMk C (E.add (hTotal u₁.1 u₂.1)) (C.tensorHom (hTotal u₁.1 u₂.1) u₁.2 u₂.2) =
      quotientGlobalMk C (E.add (hTotal u₁.1 v₂.1))
        (C.tensorHom (hTotal u₁.1 v₂.1) u₁.2 v₂.2) := by
  cases hstep with
  | regrade hbd g =>
    rcases u₁ with ⟨a, f⟩
    rw [quotientGlobalMk_regrade C (E.add_extLE_add (E.extLE_refl a) hbd),
      C.regrade_tensorHom (hTotal a _) (hTotal a _) (E.extLE_refl a) hbd f g, C.regrade_refl]

private theorem quotientGlobalTensorRaw_resp {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) (hTotal : IsTotalPCM E)
    {X₁ Y₁ X₂ Y₂ : C.Obj} {u₁ v₁ : GradedHomRaw C X₁ Y₁} {u₂ v₂ : GradedHomRaw C X₂ Y₂}
    (h₁ : GradedHomRel C X₁ Y₁ u₁ v₁) (h₂ : GradedHomRel C X₂ Y₂ u₂ v₂) :
    quotientGlobalMk C (E.add (hTotal u₁.1 u₂.1)) (C.tensorHom (hTotal u₁.1 u₂.1) u₁.2 u₂.2) =
      quotientGlobalMk C (E.add (hTotal v₁.1 v₂.1))
        (C.tensorHom (hTotal v₁.1 v₂.1) v₁.2 v₂.2) := by
  have hl : ∀ u₂ : GradedHomRaw C X₂ Y₂,
      quotientGlobalMk C (E.add (hTotal u₁.1 u₂.1))
          (C.tensorHom (hTotal u₁.1 u₂.1) u₁.2 u₂.2) =
        quotientGlobalMk C (E.add (hTotal v₁.1 u₂.1))
          (C.tensorHom (hTotal v₁.1 u₂.1) v₁.2 u₂.2) := fun u₂ ↦ by
    induction h₁ with
    | rel _ _ hstep => exact quotientGlobalTensorRaw_step_left C hTotal hstep u₂
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hr : ∀ v₁ : GradedHomRaw C X₁ Y₁,
      quotientGlobalMk C (E.add (hTotal v₁.1 u₂.1))
          (C.tensorHom (hTotal v₁.1 u₂.1) v₁.2 u₂.2) =
        quotientGlobalMk C (E.add (hTotal v₁.1 v₂.1))
          (C.tensorHom (hTotal v₁.1 v₂.1) v₁.2 v₂.2) := fun v₁ ↦ by
    induction h₂ with
    | rel _ _ hstep => exact quotientGlobalTensorRaw_step_right C hTotal v₁ hstep
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (hl u₂).trans (hr v₁)

/-- Monoidal product on quotient hom-sets `[⟨a, f⟩] ⊗ [⟨b, g⟩] := [⟨a ⊕ b, f ⊗ g⟩]`. -/
@[expose]
def quotientGlobalTensorHom {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) (hTotal : IsTotalPCM E) {X₁ Y₁ X₂ Y₂ : C.Obj} :
    QuotientGlobalHom C X₁ Y₁ → QuotientGlobalHom C X₂ Y₂ →
      QuotientGlobalHom C (C.tensorObj X₁ X₂) (C.tensorObj Y₁ Y₂) :=
  Quotient.lift₂
    (fun u₁ u₂ ↦ quotientGlobalMk C (E.add (hTotal u₁.1 u₂.1))
      (C.tensorHom (hTotal u₁.1 u₂.1) u₁.2 u₂.2))
    (by intro _ _ _ _ h₁ h₂; exact quotientGlobalTensorRaw_resp C hTotal h₁ h₂)

/-- When `(E, ⊕, 0)` is a total commutative monoid, the quotient global category
`QuotientGlobalObj C` exists and carries a strict monoidal structure (`globmon`). -/
@[expose]
noncomputable def quotientGlobalStrictMonCat {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) (hTotal : IsTotalPCM E) :
    StrictMonCat.{max w v, u} :=
  let _ := isDirected_of_isTotalPCM hTotal
  { Obj := QuotientGlobalObj C
    str := instCategoryQuotientGlobalObj C
    tensorObj := fun X Y ↦ ⟨C.tensorObj X.obj Y.obj⟩
    tensorUnit := ⟨C.tensorUnit⟩
    tensor_assoc := fun X Y Z ↦ congrArg QuotientGlobalObj.mk (C.tensor_assoc X.obj Y.obj Z.obj)
    unit_tensor := fun X ↦ congrArg QuotientGlobalObj.mk (C.unit_tensor X.obj)
    tensor_unit := fun X ↦ congrArg QuotientGlobalObj.mk (C.tensor_unit X.obj)
    tensorHom := fun f g ↦ quotientGlobalTensorHom C hTotal f g
    tensorHom_id_id := fun X Y ↦
      quotientGlobalMk_eq_of_heq C (E.add_zero_eq E.zero) (C.tensorHom_idZero X.obj Y.obj)
    tensorHom_comp := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ g₁ f₂ g₂ ↦ by
      induction f₁ using QuotientGlobalObj.hom_ind with | h a f₁ =>
      induction g₁ using QuotientGlobalObj.hom_ind with | h a' g₁ =>
      induction f₂ using QuotientGlobalObj.hom_ind with | h b f₂ =>
      induction g₂ using QuotientGlobalObj.hom_ind with | h b' g₂ =>
      let aa' := E.add (hTotal a a')
      let bb' := E.add (hTotal b b')
      have ha₁ : E.extLE a aa' := E.extLE_add_left (hTotal a a')
      have ha₂ : E.extLE a' aa' := E.extLE_add_right (hTotal a a')
      have hb₁ : E.extLE b bb' := E.extLE_add_left (hTotal b b')
      have hb₂ : E.extLE b' bb' := E.extLE_add_right (hTotal b b')
      have hab₁ : E.extLE (E.add (hTotal a b)) (E.add (hTotal aa' bb')) :=
        E.add_extLE_add ha₁ hb₁
      have hab₂ : E.extLE (E.add (hTotal a' b')) (E.add (hTotal aa' bb')) :=
        E.add_extLE_add ha₂ hb₂
      change quotientGlobalTensorHom C hTotal
          (QuotientGlobalObj.hom (X := X₁) (Y := Y₁) a f₁ ≫
            QuotientGlobalObj.hom (X := Y₁) (Y := Z₁) a' g₁)
          (QuotientGlobalObj.hom (X := X₂) (Y := Y₂) b f₂ ≫
            QuotientGlobalObj.hom (X := Y₂) (Y := Z₂) b' g₂) =
        QuotientGlobalObj.hom (X := ⟨C.tensorObj X₁.obj X₂.obj⟩)
            (Y := ⟨C.tensorObj Y₁.obj Y₂.obj⟩)
            (E.add (hTotal a b)) (C.tensorHom (hTotal a b) f₁ f₂) ≫
          QuotientGlobalObj.hom (X := ⟨C.tensorObj Y₁.obj Y₂.obj⟩)
            (Y := ⟨C.tensorObj Z₁.obj Z₂.obj⟩)
            (E.add (hTotal a' b')) (C.tensorHom (hTotal a' b') g₁ g₂)
      rw [quotientGlobal_comp_mk C ha₁ ha₂ f₁ g₁, quotientGlobal_comp_mk C hb₁ hb₂ f₂ g₂,
        quotientGlobal_comp_mk C (X := ⟨C.tensorObj X₁.obj X₂.obj⟩)
          (Y := ⟨C.tensorObj Y₁.obj Y₂.obj⟩) (Z := ⟨C.tensorObj Z₁.obj Z₂.obj⟩)
          hab₁ hab₂ (C.tensorHom (hTotal a b) f₁ f₂) (C.tensorHom (hTotal a' b') g₁ g₂)]
      change quotientGlobalMk C (E.add (hTotal aa' bb'))
          (C.tensorHom (hTotal aa' bb')
            ((C.fiberCat aa').comp (C.regrade ha₁ f₁) (C.regrade ha₂ g₁))
            ((C.fiberCat bb').comp (C.regrade hb₁ f₂) (C.regrade hb₂ g₂))) = _
      rw [C.tensorHom_comp,
        C.regrade_tensorHom (hTotal a b) (hTotal aa' bb') ha₁ hb₁ f₁ f₂,
        C.regrade_tensorHom (hTotal a' b') (hTotal aa' bb') ha₂ hb₂ g₁ g₂]
      rfl
    tensorHom_unit_right := fun {X Y} f ↦ by
      refine Quotient.inductionOn f fun ⟨a, f⟩ ↦ ?_
      exact quotientGlobalMk_heq C (C.tensor_unit X.obj) (C.tensor_unit Y.obj)
        (E.add_zero_eq a) (C.tensorHom_unit_right f)
    tensorHom_unit_left := fun {X Y} f ↦ by
      refine Quotient.inductionOn f fun ⟨a, f⟩ ↦ ?_
      exact quotientGlobalMk_heq C (C.unit_tensor X.obj) (C.unit_tensor Y.obj)
        (E.zero_add_eq a) (C.tensorHom_unit_left f)
    tensorHom_assoc := fun {X₁ Y₁ X₂ Y₂ X₃ Y₃} f g h ↦ by
      refine Quotient.inductionOn₃ f g h fun ⟨a, f⟩ ⟨b, g⟩ ⟨c, h⟩ ↦ ?_
      exact quotientGlobalMk_heq C (C.tensor_assoc X₁.obj X₂.obj X₃.obj)
        (C.tensor_assoc Y₁.obj Y₂.obj Y₃.obj)
        (E.add_assoc_eq (hTotal a b) (hTotal (E.add (hTotal a b)) c)
          (hTotal b c) (hTotal a (E.add (hTotal b c))))
        (C.tensorHom_assoc' (hTotal a b) (hTotal b c)
          (hTotal (E.add (hTotal a b)) c) (hTotal a (E.add (hTotal b c))) f g h) }

/-- Canonical Mathlib `MonoidalCategory` structure on `QuotientGlobalObj C` when `E` is total. -/
@[expose, instance_reducible]
noncomputable def quotientGlobalMonoidalCategory {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) (hTotal : IsTotalPCM E) :
    @MonoidalCategory (QuotientGlobalObj C)
      (@instCategoryQuotientGlobalObj E C (isDirected_of_isTotalPCM hTotal)) :=
  (quotientGlobalStrictMonCat C hTotal).toMonoidalCategory

@[simp]
theorem quotientGlobalStrictMonCat_tensorHom_mk {E : PartialCommMonoid.{w}}
    (C : GradedMonCat.{w, v, u} E) (hTotal : IsTotalPCM E)
    {X₁ Y₁ X₂ Y₂ : QuotientGlobalObj C} {a b : E}
    (f : C.Hom a X₁.obj Y₁.obj) (g : C.Hom b X₂.obj Y₂.obj) :
    (quotientGlobalStrictMonCat C hTotal).tensorHom
        (@QuotientGlobalObj.hom E C (isDirected_of_isTotalPCM hTotal) X₁ Y₁ a f)
        (@QuotientGlobalObj.hom E C (isDirected_of_isTotalPCM hTotal) X₂ Y₂ b g) =
      @QuotientGlobalObj.hom E C (isDirected_of_isTotalPCM hTotal)
        ⟨C.tensorObj X₁.obj X₂.obj⟩ ⟨C.tensorObj Y₁.obj Y₂.obj⟩
        (E.add (hTotal a b)) (C.tensorHom (hTotal a b) f g) := rfl

/-- Non-degenerate instantiation of Proposition `globmon`: the quotient global category of
`ofStrictMonCat natMaxPCM natSubsetGradedMonCat.zeroStrictMonCat` is a genuine strict monoidal
category with at least two distinct objects. -/
noncomputable def natMaxQuotientStrictMonCat : StrictMonCat.{0, 0} :=
  quotientGlobalStrictMonCat
    (GradedMonCat.ofStrictMonCat natMaxPCM natSubsetGradedMonCat.zeroStrictMonCat)
    natMaxPCM_isTotal

theorem natMaxQuotientStrictMonCat_nondegenerate :
    ∃ X Y : natMaxQuotientStrictMonCat.Obj, X ≠ Y := by
  obtain ⟨X, Y, hXY⟩ := natSubsetGradedMonCat_nondegenerate.1
  exact ⟨⟨X⟩, ⟨Y⟩, fun h ↦ hXY (congrArg (@QuotientGlobalObj.obj natMaxPCM _) h)⟩

end Papers.arxiv_2603_16375

end
