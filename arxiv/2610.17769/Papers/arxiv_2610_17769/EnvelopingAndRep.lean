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

public import PaperLib.Algebra.Quandle.Representations

/-!
# Enveloping Group, Unbundled Representations, and Categorical Equivalence

Section 1 of Mohamad Maassarani, *"Quandles with isomorphic representation categories"*
(`arXiv:2610.17769v1`).

## Main declarations

- `Papers.arxiv_2610_17769.repEquivEnvelGroupRep`,
  `Papers.arxiv_2610_17769.repEquivEnvelGroupRep_apply`,
  `Papers.arxiv_2610_17769.intertwinerBijective`: unbundled 1-to-1 correspondence between
  quandle representations `Q →◃ Quandle.Conj (LinearMap.GeneralLinearGroup k V)` and group
  representations `Rack.EnvelGroup Q →* LinearMap.GeneralLinearGroup k V`, and bijective
  identification of intertwining operators in `Quandle.FDRep k Q` vs `FDRep k (Rack.EnvelGroup Q)`
  (Proposition 1.1).
- `Papers.arxiv_2610_17769.fdRepIsoEnvelGroup`,
  `Papers.arxiv_2610_17769.fdRepIsoEnvelGroupHomFunctor`,
  `Papers.arxiv_2610_17769.fdRepIsoEnvelGroupInvFunctor`,
  `Papers.arxiv_2610_17769.fdRepEquivEnvelGroup`: strict isomorphism in `Cat` between
  `Quandle.FDRep k Q` and `FDRep k (Rack.EnvelGroup Q)` whose underlying functors are
  `Functor.Additive`, `Functor.Linear k`, and `Functor.Monoidal` (Proposition 1.2).

## Source correspondence

- `Quandles_with_isomorphic_representation_categories.tex`:
  - Section 1.1–1.4, Proposition 1.1: `repEquivEnvelGroupRep`, `intertwinerToEnvelGroup`,
    `intertwinerBijective`.
  - Section 1.4, Proposition 1.2: `fdRepIsoEnvelGroup`, `fdRepEquivEnvelGroup`.
-/

@[expose] public section

open CategoryTheory
open scoped Quandles

universe u v w

namespace Papers.arxiv_2610_17769

section Prop1_1

variable {k : Type u} [Ring k]

/-- Proposition 1.1(1): For a quandle `Q` and a `k`-module `V`, the universal property of
`Rack.toEnvelGroup Q` yields a 1-to-1 correspondence between unbundled quandle representations
`Q →◃ Quandle.Conj (LinearMap.GeneralLinearGroup k V)` and group representations
`Rack.EnvelGroup Q →* LinearMap.GeneralLinearGroup k V`. -/
def repEquivEnvelGroupRep (Q : Type w) [Quandle Q] {V : Type v} [AddCommGroup V] [Module k V] :
    (Q →◃ Quandle.Conj (LinearMap.GeneralLinearGroup k V)) ≃
      (Rack.EnvelGroup Q →* LinearMap.GeneralLinearGroup k V) :=
  Quandle.FDRep.unbundledRepEquiv Q

@[simp, grind =]
theorem repEquivEnvelGroupRep_apply (Q : Type w) [Quandle Q] {V : Type v} [AddCommGroup V]
    [Module k V] (ρ : Q →◃ Quandle.Conj (LinearMap.GeneralLinearGroup k V)) (x : Q) :
    repEquivEnvelGroupRep Q ρ (Rack.toEnvelGroup Q x) = ρ x :=
  Quandle.FDRep.unbundledRepEquiv_apply Q ρ x

@[simp, grind =]
theorem repEquivEnvelGroupRep_symm_apply (Q : Type w) [Quandle Q] {V : Type v} [AddCommGroup V]
    [Module k V] (φ : Rack.EnvelGroup Q →* LinearMap.GeneralLinearGroup k V) (x : Q) :
    (repEquivEnvelGroupRep Q).symm φ x = φ (Rack.toEnvelGroup Q x) :=
  Quandle.FDRep.unbundledRepEquiv_symm_apply Q φ x

/-- Proposition 1.1(2)–(3) map on homs: an intertwining operator `h` between two quandle
representations `M, N : Quandle.FDRep k Q` is an intertwining operator between the corresponding
group representations in `FDRep k (Rack.EnvelGroup Q)`. -/
def intertwinerToEnvelGroup (Q : Type w) [Quandle Q] {M N : Quandle.FDRep k Q}
    (h : M ⟶ N) :
    (RackAction.toActionEnvelGroup (FGModuleCat.{u} k) Q).obj M ⟶
      (RackAction.toActionEnvelGroup (FGModuleCat.{u} k) Q).obj N :=
  (RackAction.toActionEnvelGroup (FGModuleCat.{u} k) Q).map h

@[simp]
theorem intertwinerToEnvelGroup_hom (Q : Type w) [Quandle Q] {M N : Quandle.FDRep k Q}
    (h : M ⟶ N) : (intertwinerToEnvelGroup Q h).hom = h.hom :=
  rfl

/-- Proposition 1.1(2)–(3): The assignment sending an intertwining operator in `Quandle.FDRep k Q`
to the same underlying linear map viewed as an intertwiner in `FDRep k (Rack.EnvelGroup Q)` is
bijective (indeed, an isomorphism on Hom sets preserving identity underlying morphisms). -/
theorem intertwinerBijective (Q : Type w) [Quandle Q] (M N : Quandle.FDRep k Q) :
    Function.Bijective (intertwinerToEnvelGroup (k := k) Q (M := M) (N := N)) := by
  refine ⟨fun h₁ h₂ hEq ↦ ?_, fun g ↦ ?_⟩
  · apply RackAction.hom_ext
    exact congrArg Action.Hom.hom hEq
  · refine ⟨⟨g.hom, fun x ↦ g.comm (Rack.toEnvelGroup Q x)⟩, ?_⟩
    apply Action.hom_ext
    rfl

end Prop1_1

section Prop1_2

variable (k : Type u) [CommRing k] (Q : Type w) [Quandle Q]

/-- Proposition 1.2(1): Strict category isomorphism in `Cat` between the
category of finite-dimensional `k`-linear quandle representations `Quandle.FDRep k Q` and
group representations `FDRep k (Rack.EnvelGroup Q)`. -/
def fdRepIsoEnvelGroup :
    Cat.of (Quandle.FDRep k Q) ≅ Cat.of (_root_.FDRep k (Rack.EnvelGroup Q)) :=
  Quandle.FDRep.catIsoFDRepEnvelGroup k Q

/-- Equivalence version of Proposition 1.2 between `Quandle.FDRep k Q` and
`FDRep k (Rack.EnvelGroup Q)`. -/
abbrev fdRepEquivEnvelGroup :
    Quandle.FDRep k Q ≌ _root_.FDRep k (Rack.EnvelGroup Q) :=
  Quandle.FDRep.equivFDRepEnvelGroup k Q

/-- The underlying forward functor of `fdRepIsoEnvelGroup k Q`. -/
def fdRepIsoEnvelGroupHomFunctor :
    Quandle.FDRep k Q ⥤ _root_.FDRep k (Rack.EnvelGroup Q) :=
  (fdRepIsoEnvelGroup k Q).hom.toFunctor

/-- The underlying inverse functor of `fdRepIsoEnvelGroup k Q`. -/
def fdRepIsoEnvelGroupInvFunctor :
    _root_.FDRep k (Rack.EnvelGroup Q) ⥤ Quandle.FDRep k Q :=
  (fdRepIsoEnvelGroup k Q).inv.toFunctor

@[simp]
theorem fdRepIsoEnvelGroupHomFunctor_eq :
    fdRepIsoEnvelGroupHomFunctor k Q =
      RackAction.toActionEnvelGroup (FGModuleCat.{u} k) Q :=
  rfl

@[simp]
theorem fdRepIsoEnvelGroupInvFunctor_eq :
    fdRepIsoEnvelGroupInvFunctor k Q =
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k) Q :=
  rfl

/-- Proposition 1.2(2): The forward functor `(fdRepIsoEnvelGroup k Q).hom.toFunctor` is
additive. -/
instance instAdditiveFdRepIsoHom :
    (fdRepIsoEnvelGroupHomFunctor k Q).Additive :=
  inferInstanceAs (RackAction.toActionEnvelGroup (FGModuleCat.{u} k) Q).Additive

/-- Proposition 1.2(2): The inverse functor `(fdRepIsoEnvelGroup k Q).inv.toFunctor` is
additive. -/
instance instAdditiveFdRepIsoInv :
    (fdRepIsoEnvelGroupInvFunctor k Q).Additive :=
  inferInstanceAs (RackAction.ofActionEnvelGroup (FGModuleCat.{u} k) Q).Additive

/-- Proposition 1.2(2): The forward functor `(fdRepIsoEnvelGroup k Q).hom.toFunctor` is
`k`-linear. -/
instance instLinearFdRepIsoHom :
    (fdRepIsoEnvelGroupHomFunctor k Q).Linear k :=
  inferInstanceAs ((RackAction.toActionEnvelGroup (FGModuleCat.{u} k) Q).Linear k)

/-- Proposition 1.2(2): The inverse functor `(fdRepIsoEnvelGroup k Q).inv.toFunctor` is
`k`-linear. -/
instance instLinearFdRepIsoInv :
    (fdRepIsoEnvelGroupInvFunctor k Q).Linear k :=
  inferInstanceAs ((RackAction.ofActionEnvelGroup (FGModuleCat.{u} k) Q).Linear k)

/-- Proposition 1.2(2): The forward functor `(fdRepIsoEnvelGroup k Q).hom.toFunctor` is
monoidal (preserving tensor products and unit representation). -/
noncomputable instance instMonoidalFdRepIsoHom :
    (fdRepIsoEnvelGroupHomFunctor k Q).Monoidal :=
  inferInstanceAs (RackAction.toActionEnvelGroup (FGModuleCat.{u} k) Q).Monoidal

/-- Proposition 1.2(2): The inverse functor `(fdRepIsoEnvelGroup k Q).inv.toFunctor` is
monoidal (preserving tensor products and unit representation). -/
noncomputable instance instMonoidalFdRepIsoInv :
    (fdRepIsoEnvelGroupInvFunctor k Q).Monoidal :=
  inferInstanceAs (RackAction.ofActionEnvelGroup (FGModuleCat.{u} k) Q).Monoidal

end Prop1_2

end Papers.arxiv_2610_17769

end
