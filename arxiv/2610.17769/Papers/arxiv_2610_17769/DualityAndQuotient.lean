module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamad Maassarani, "Quandles with
   isomorphic representation categories", arXiv:2610.17769 (v1),
   https://arxiv.org/abs/2610.17769. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17769.Defs

import Mathlib.Tactic.Group

/-!
# Conjugation Quotients and Quandle Duality

Section 2, Propositions 2.1 and 2.2 of Mohamad Maassarani, *"Quandles with isomorphic
representation categories"* (`arXiv:2610.17769v1`,
`Quandles_with_isomorphic_representation_categories.tex`, lines 110–141), formalized under
standard Lean axioms:

1. **Non-injective quandles and conjugation images (Proposition 2.1)**: For any quandle `Q`,
   the conjugation-image subquandle `Rack.envelRange Q` is injective, `Rack.EnvelGroup Q` is
   isomorphic to `Rack.EnvelGroup (Rack.envelRange Q)`, and `Quandle.FDRep k Q` is isomorphic in
   `Cat` to `Quandle.FDRep k (Rack.envelRange Q)` via additive, `k`-linear, and monoidal
   functors. When `Q` is finite and non-injective, `IsEmpty (Q ≃◃ Rack.envelRange Q)`. The
   concrete `3`-element quandle `ThreeElemQuandle` witnesses this phenomenon.
2. **Duality (Proposition 2.2)**: For any quandle `Q`, `Rack.EnvelGroup Q ≃* Rack.EnvelGroup Qᵐᵒᵖ`,
   `Quandle.FDRep k Q` and `Quandle.FDRep k Qᵐᵒᵖ` are isomorphic in `Cat` via additive,
   `k`-linear, and monoidal functors, and `Rack.IsInjective Q ↔ Rack.IsInjective Qᵐᵒᵖ`.

## Main declarations

- `Papers.arxiv_2610_17769.envelRange_isInjective`,
  `Papers.arxiv_2610_17769.not_equiv_envelRange`,
  `Papers.arxiv_2610_17769.envelGroupIsoEnvelRange`,
  `Papers.arxiv_2610_17769.fdRepIsoEnvelRange`,
  `Papers.arxiv_2610_17769.not_isInjective_threeElemNonInjectiveQuandle`,
  `Papers.arxiv_2610_17769.threeElemNonInjectiveQuandle_witness`,
  `Papers.arxiv_2610_17769.threeElemNonInjectiveQuandle_card_and_witness`: Proposition 2.1 and
  the `3`-element non-injective quandle witness.
- `Papers.arxiv_2610_17769.envelGroupIsoOpposite`,
  `Papers.arxiv_2610_17769.fdRepIsoOpposite`,
  `Papers.arxiv_2610_17769.isInjective_iff_opposite`: Proposition 2.2.
-/

@[expose] public section

open CategoryTheory
open scoped Quandles CategoryTheory.Action

universe u w

namespace Papers.arxiv_2610_17769

section Prop2_1

/-- The conjugation-image subquandle `Rack.envelRange Q` is injective. -/
theorem envelRange_isInjective (Q : Type w) [Quandle Q] :
    Rack.IsInjective (Rack.envelRange Q) :=
  Rack.isInjective_envelRange Q

/-- Proposition 2.1(1): For a finite non-injective quandle `Q`, `Q` and `Rack.envelRange Q` are
not isomorphic as quandles. -/
theorem not_equiv_envelRange {Q : Type w} [Quandle Q] [Finite Q] (h : ¬ Rack.IsInjective Q) :
    IsEmpty (Q ≃◃ Rack.envelRange Q) :=
  Rack.not_nonempty_equiv_envelRange_of_not_isInjective h

/-- Enveloping group isomorphism between `Q` and `Rack.envelRange Q`. -/
def envelGroupIsoEnvelRange (Q : Type w) [Quandle Q] :
    Rack.EnvelGroup Q ≃* Rack.EnvelGroup (Rack.envelRange Q) :=
  (Rack.EnvelGroup.envelRangeEquiv Q).symm

/-- Proposition 2.1(2): Strict category isomorphism in `Cat` between `Quandle.FDRep k Q` and
`Quandle.FDRep k (Rack.envelRange Q)`. -/
def fdRepIsoEnvelRange (k : Type u) [CommRing k] (Q : Type w) [Quandle Q] :
    Cat.of (Quandle.FDRep k Q) ≅ Cat.of (Quandle.FDRep k (Rack.envelRange Q)) :=
  (Quandle.FDRep.catIsoFDRepEnvelGroup k Q) ≪≫
    (Action.catIsoOfMulEquiv (FGModuleCat.{u} k) (Rack.EnvelGroup.envelRangeEquiv Q)) ≪≫
    (Quandle.FDRep.catIsoFDRepEnvelGroup k (Rack.envelRange Q)).symm

/-- Forward functor of `fdRepIsoEnvelRange k Q`. -/
def fdRepIsoEnvelRangeHomFunctor (k : Type u) [CommRing k] (Q : Type w) [Quandle Q] :
    Quandle.FDRep k Q ⥤ Quandle.FDRep k (Rack.envelRange Q) :=
  (fdRepIsoEnvelRange k Q).hom.toFunctor

/-- Inverse functor of `fdRepIsoEnvelRange k Q`. -/
def fdRepIsoEnvelRangeInvFunctor (k : Type u) [CommRing k] (Q : Type w) [Quandle Q] :
    Quandle.FDRep k (Rack.envelRange Q) ⥤ Quandle.FDRep k Q :=
  (fdRepIsoEnvelRange k Q).inv.toFunctor

/-- Proposition 2.1(2): The forward functor of `fdRepIsoEnvelRange k Q` is additive. -/
instance instAdditiveFdRepIsoEnvelRangeHom (k : Type u) [CommRing k] (Q : Type w) [Quandle Q] :
    (fdRepIsoEnvelRangeHomFunctor k Q).Additive :=
  inferInstanceAs
    (RackAction.toActionEnvelGroup (FGModuleCat.{u} k) Q ⋙
      Action.res (FGModuleCat.{u} k) (Rack.EnvelGroup.envelRangeEquiv Q).toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k) (Rack.envelRange Q)).Additive

/-- Proposition 2.1(2): The inverse functor of `fdRepIsoEnvelRange k Q` is additive. -/
instance instAdditiveFdRepIsoEnvelRangeInv (k : Type u) [CommRing k] (Q : Type w) [Quandle Q] :
    (fdRepIsoEnvelRangeInvFunctor k Q).Additive :=
  inferInstanceAs
    (RackAction.toActionEnvelGroup (FGModuleCat.{u} k) (Rack.envelRange Q) ⋙
      Action.res (FGModuleCat.{u} k) (Rack.EnvelGroup.envelRangeEquiv Q).symm.toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k) Q).Additive

/-- Proposition 2.1(2): The forward functor of `fdRepIsoEnvelRange k Q` is `k`-linear. -/
instance instLinearFdRepIsoEnvelRangeHom (k : Type u) [CommRing k] (Q : Type w) [Quandle Q] :
    (fdRepIsoEnvelRangeHomFunctor k Q).Linear k :=
  inferInstanceAs
    ((RackAction.toActionEnvelGroup (FGModuleCat.{u} k) Q ⋙
      Action.res (FGModuleCat.{u} k) (Rack.EnvelGroup.envelRangeEquiv Q).toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k) (Rack.envelRange Q)).Linear k)

/-- Proposition 2.1(2): The inverse functor of `fdRepIsoEnvelRange k Q` is `k`-linear. -/
instance instLinearFdRepIsoEnvelRangeInv (k : Type u) [CommRing k] (Q : Type w) [Quandle Q] :
    (fdRepIsoEnvelRangeInvFunctor k Q).Linear k :=
  inferInstanceAs
    ((RackAction.toActionEnvelGroup (FGModuleCat.{u} k) (Rack.envelRange Q) ⋙
      Action.res (FGModuleCat.{u} k) (Rack.EnvelGroup.envelRangeEquiv Q).symm.toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k) Q).Linear k)

/-- Proposition 2.1(2): The forward functor of `fdRepIsoEnvelRange k Q` is monoidal. -/
noncomputable instance instMonoidalFdRepIsoEnvelRangeHom (k : Type u) [CommRing k]
    (Q : Type w) [Quandle Q] :
    (fdRepIsoEnvelRangeHomFunctor k Q).Monoidal :=
  inferInstanceAs
    (RackAction.toActionEnvelGroup (FGModuleCat.{u} k) Q ⋙
      Action.res (FGModuleCat.{u} k) (Rack.EnvelGroup.envelRangeEquiv Q).toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k) (Rack.envelRange Q)).Monoidal

/-- Proposition 2.1(2): The inverse functor of `fdRepIsoEnvelRange k Q` is monoidal. -/
noncomputable instance instMonoidalFdRepIsoEnvelRangeInv (k : Type u) [CommRing k]
    (Q : Type w) [Quandle Q] :
    (fdRepIsoEnvelRangeInvFunctor k Q).Monoidal :=
  inferInstanceAs
    (RackAction.toActionEnvelGroup (FGModuleCat.{u} k) (Rack.envelRange Q) ⋙
      Action.res (FGModuleCat.{u} k) (Rack.EnvelGroup.envelRangeEquiv Q).symm.toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k) Q).Monoidal

/-- `ThreeElemQuandle` is a concrete `3`-element non-injective finite quandle (where `1` and `2`
have identical image in `Rack.EnvelGroup ThreeElemQuandle`). -/
theorem not_isInjective_threeElemNonInjectiveQuandle :
    ¬ Rack.IsInjective ThreeElemQuandle := by
  intro hinj
  have hcomm :
      Rack.toEnvelGroup ThreeElemQuandle (.ofFin 1) *
        Rack.toEnvelGroup ThreeElemQuandle (.ofFin 0) *
        (Rack.toEnvelGroup ThreeElemQuandle (.ofFin 1))⁻¹ =
        Rack.toEnvelGroup ThreeElemQuandle (.ofFin 0) := by
    rw [← Rack.toEnvelGroup_act]
    exact congrArg (Rack.toEnvelGroup ThreeElemQuandle) (by simp)
  have hact01 :
      Rack.toEnvelGroup ThreeElemQuandle (.ofFin 0) *
        Rack.toEnvelGroup ThreeElemQuandle (.ofFin 1) *
        (Rack.toEnvelGroup ThreeElemQuandle (.ofFin 0))⁻¹ =
        Rack.toEnvelGroup ThreeElemQuandle (.ofFin 2) := by
    rw [← Rack.toEnvelGroup_act]
    exact congrArg (Rack.toEnvelGroup ThreeElemQuandle) (by simp)
  have h01 :
      Rack.toEnvelGroup ThreeElemQuandle (.ofFin 0) *
        Rack.toEnvelGroup ThreeElemQuandle (.ofFin 1) =
        Rack.toEnvelGroup ThreeElemQuandle (.ofFin 1) *
        Rack.toEnvelGroup ThreeElemQuandle (.ofFin 0) := by
    calc
      Rack.toEnvelGroup ThreeElemQuandle (.ofFin 0) *
          Rack.toEnvelGroup ThreeElemQuandle (.ofFin 1) =
            (Rack.toEnvelGroup ThreeElemQuandle (.ofFin 1) *
              Rack.toEnvelGroup ThreeElemQuandle (.ofFin 0) *
              (Rack.toEnvelGroup ThreeElemQuandle (.ofFin 1))⁻¹) *
            Rack.toEnvelGroup ThreeElemQuandle (.ofFin 1) := by
          rw [hcomm]
      _ = Rack.toEnvelGroup ThreeElemQuandle (.ofFin 1) *
            Rack.toEnvelGroup ThreeElemQuandle (.ofFin 0) := by
          group
  have h12 :
      Rack.toEnvelGroup ThreeElemQuandle (.ofFin 1) =
        Rack.toEnvelGroup ThreeElemQuandle (.ofFin 2) := by
    rw [← hact01, h01]
    group
  have heq : (1 : Fin 3) = 2 := congrArg ThreeElemQuandle.val (hinj h12)
  exact absurd heq (by decide)

/-- Combined non-isomorphism and representation-category isomorphism for the concrete `3`-element
non-injective quandle `ThreeElemQuandle` and its injective conjugation image
`Rack.envelRange ThreeElemQuandle`. -/
theorem threeElemNonInjectiveQuandle_witness (k : Type u) [CommRing k] :
    IsEmpty (ThreeElemQuandle ≃◃ Rack.envelRange ThreeElemQuandle) ∧
      Rack.IsInjective (Rack.envelRange ThreeElemQuandle) ∧
      Nonempty (Cat.of (Quandle.FDRep k ThreeElemQuandle) ≅
        Cat.of (Quandle.FDRep k (Rack.envelRange ThreeElemQuandle))) :=
  ⟨not_equiv_envelRange not_isInjective_threeElemNonInjectiveQuandle,
    envelRange_isInjective ThreeElemQuandle,
    ⟨fdRepIsoEnvelRange k ThreeElemQuandle⟩⟩

/-- Cardinality `3` together with the non-isomorphism, injectivity of the conjugation image, and
representation-category isomorphism for `ThreeElemQuandle`. -/
theorem threeElemNonInjectiveQuandle_card_and_witness (k : Type u) [CommRing k] :
    Nat.card ThreeElemQuandle = 3 ∧
      IsEmpty (ThreeElemQuandle ≃◃ Rack.envelRange ThreeElemQuandle) ∧
      Rack.IsInjective (Rack.envelRange ThreeElemQuandle) ∧
      Nonempty (Cat.of (Quandle.FDRep k ThreeElemQuandle) ≅
        Cat.of (Quandle.FDRep k (Rack.envelRange ThreeElemQuandle))) :=
  ⟨card_threeElemQuandle, threeElemNonInjectiveQuandle_witness k⟩

end Prop2_1

section Prop2_2

/-- Proposition 2.2(1): For any quandle `Q`, the enveloping group `Rack.EnvelGroup Q` is
isomorphic to `Rack.EnvelGroup Qᵐᵒᵖ`. -/
def envelGroupIsoOpposite (Q : Type w) [Quandle Q] :
    Rack.EnvelGroup Q ≃* Rack.EnvelGroup Qᵐᵒᵖ :=
  Rack.EnvelGroup.oppositeEquiv Q

/-- Proposition 2.2(2): Strict category isomorphism in `Cat` between `Quandle.FDRep k Q` and
`Quandle.FDRep k Qᵐᵒᵖ`. -/
def fdRepIsoOpposite (k : Type u) [CommRing k] (Q : Type w) [Quandle Q] :
    Cat.of (Quandle.FDRep k Q) ≅ Cat.of (Quandle.FDRep k Qᵐᵒᵖ) :=
  (Quandle.FDRep.catIsoFDRepEnvelGroup k Q) ≪≫
    (Action.catIsoOfMulEquiv (FGModuleCat.{u} k) (Rack.EnvelGroup.oppositeEquiv Q).symm) ≪≫
    (Quandle.FDRep.catIsoFDRepEnvelGroup k Qᵐᵒᵖ).symm

/-- Forward functor of `fdRepIsoOpposite k Q`. -/
def fdRepIsoOppositeHomFunctor (k : Type u) [CommRing k] (Q : Type w) [Quandle Q] :
    Quandle.FDRep k Q ⥤ Quandle.FDRep k Qᵐᵒᵖ :=
  (fdRepIsoOpposite k Q).hom.toFunctor

/-- Inverse functor of `fdRepIsoOpposite k Q`. -/
def fdRepIsoOppositeInvFunctor (k : Type u) [CommRing k] (Q : Type w) [Quandle Q] :
    Quandle.FDRep k Qᵐᵒᵖ ⥤ Quandle.FDRep k Q :=
  (fdRepIsoOpposite k Q).inv.toFunctor

/-- Proposition 2.2(2): The forward functor of `fdRepIsoOpposite k Q` is additive. -/
instance instAdditiveFdRepIsoOppositeHom (k : Type u) [CommRing k] (Q : Type w) [Quandle Q] :
    (fdRepIsoOppositeHomFunctor k Q).Additive :=
  inferInstanceAs
    (RackAction.toActionEnvelGroup (FGModuleCat.{u} k) Q ⋙
      Action.res (FGModuleCat.{u} k) (Rack.EnvelGroup.oppositeEquiv Q).symm.toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k) Qᵐᵒᵖ).Additive

/-- Proposition 2.2(2): The inverse functor of `fdRepIsoOpposite k Q` is additive. -/
instance instAdditiveFdRepIsoOppositeInv (k : Type u) [CommRing k] (Q : Type w) [Quandle Q] :
    (fdRepIsoOppositeInvFunctor k Q).Additive :=
  inferInstanceAs
    (RackAction.toActionEnvelGroup (FGModuleCat.{u} k) Qᵐᵒᵖ ⋙
      Action.res (FGModuleCat.{u} k) (Rack.EnvelGroup.oppositeEquiv Q).toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k) Q).Additive

/-- Proposition 2.2(2): The forward functor of `fdRepIsoOpposite k Q` is `k`-linear. -/
instance instLinearFdRepIsoOppositeHom (k : Type u) [CommRing k] (Q : Type w) [Quandle Q] :
    (fdRepIsoOppositeHomFunctor k Q).Linear k :=
  inferInstanceAs
    ((RackAction.toActionEnvelGroup (FGModuleCat.{u} k) Q ⋙
      Action.res (FGModuleCat.{u} k) (Rack.EnvelGroup.oppositeEquiv Q).symm.toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k) Qᵐᵒᵖ).Linear k)

/-- Proposition 2.2(2): The inverse functor of `fdRepIsoOpposite k Q` is `k`-linear. -/
instance instLinearFdRepIsoOppositeInv (k : Type u) [CommRing k] (Q : Type w) [Quandle Q] :
    (fdRepIsoOppositeInvFunctor k Q).Linear k :=
  inferInstanceAs
    ((RackAction.toActionEnvelGroup (FGModuleCat.{u} k) Qᵐᵒᵖ ⋙
      Action.res (FGModuleCat.{u} k) (Rack.EnvelGroup.oppositeEquiv Q).toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k) Q).Linear k)

/-- Proposition 2.2(2): The forward functor of `fdRepIsoOpposite k Q` is monoidal. -/
noncomputable instance instMonoidalFdRepIsoOppositeHom (k : Type u) [CommRing k]
    (Q : Type w) [Quandle Q] :
    (fdRepIsoOppositeHomFunctor k Q).Monoidal :=
  inferInstanceAs
    (RackAction.toActionEnvelGroup (FGModuleCat.{u} k) Q ⋙
      Action.res (FGModuleCat.{u} k) (Rack.EnvelGroup.oppositeEquiv Q).symm.toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k) Qᵐᵒᵖ).Monoidal

/-- Proposition 2.2(2): The inverse functor of `fdRepIsoOpposite k Q` is monoidal. -/
noncomputable instance instMonoidalFdRepIsoOppositeInv (k : Type u) [CommRing k]
    (Q : Type w) [Quandle Q] :
    (fdRepIsoOppositeInvFunctor k Q).Monoidal :=
  inferInstanceAs
    (RackAction.toActionEnvelGroup (FGModuleCat.{u} k) Qᵐᵒᵖ ⋙
      Action.res (FGModuleCat.{u} k) (Rack.EnvelGroup.oppositeEquiv Q).toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k) Q).Monoidal

/-- Proposition 2.2(3): A quandle `Q` is injective if and only if its dual `Qᵐᵒᵖ` is injective. -/
theorem isInjective_iff_opposite (Q : Type w) [Quandle Q] :
    Rack.IsInjective Q ↔ Rack.IsInjective Qᵐᵒᵖ :=
  Rack.isInjective_opposite_iff Q

end Prop2_2

end Papers.arxiv_2610_17769

end
