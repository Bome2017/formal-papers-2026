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

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-!
# Finite Injective Alexander Quandles in Example 2.3 (`arXiv:2610.17769`)

Formalization of Section 2, Example 2.3 of Mohamad Maassarani, *"Quandles with isomorphic
representation categories"* (`arXiv:2610.17769v1`,
`Quandles_with_isomorphic_representation_categories.tex`, lines 144–148):

- Injectivity of finite abelian Alexander quandles `Al(A, t)` (`finiteAbelianAlexander_isInjective`)
  and canonical identification with `Quandle.Alexander (ZMod p) (ZMod p) t`
  (`finiteAbelianAlexanderZModEquiv`).
- Explicit dual identification `(Al(ZMod 5, 2))ᵐᵒᵖ ≃◃ Al(ZMod 5, 3)`, non-isomorphism, injectivity,
  and isomorphism of enveloping groups and additive, `k`-linear, and monoidal representation
  categories (`zmod5TwoDualEquivThree`, `zmod5Two_not_equiv_three`, `zmod5Two_envelGroupIso_three`,
  `zmod5Two_fdRepIso_three`).
- General prime-modulus family `Al(ZMod p, t)` with `(t : ZMod p) ^ 2 ≠ 1` (and `t : ℕ` with
  `¬ t ^ 2 ≡ 1 [MOD p]`) vs `Al(ZMod p, t⁻¹) ≃◃ Al(ZMod p, t)ᵐᵒᵖ`
  (`primeAlexanderDual_not_equiv`, `primeAlexander_not_equiv_opposite`,
  `primeAlexanderNat_not_equiv_opposite`, `primeAlexander_envelGroupIso_dual`,
  `primeAlexander_fdRepIso_dual`).
-/

@[expose] public section

open CategoryTheory
open scoped Quandles CategoryTheory.Action

universe u

namespace Papers.arxiv_2610_17769

/-- Action formula `(x ◃ y).val = (1 - (t : ℤ)) • x.val + t • y.val` on
`finiteAbelianAlexander A t ht`. -/
theorem finiteAbelianAlexander_act_val {A : Type*} [AddCommGroup A] [Finite A]
    {t : ℕ} {ht : Nat.Coprime t (Nat.card A)}
    (x y : finiteAbelianAlexander A t ht) :
    (x ◃ y).val = (1 - (t : ℤ)) • x.val + t • y.val := by
  change coprimeMulAddAut A t ht y.val + x.val - coprimeMulAddAut A t ht x.val = _
  rw [coprimeMulAddAut_apply, coprimeMulAddAut_apply, sub_zsmul, one_zsmul, natCast_zsmul]
  abel

/-- Example 2.3 (general `Al(A, t)`): Every finite abelian Alexander quandle `Al(A, t)` with
`Nat.Coprime t (Nat.card A)` is injective. -/
theorem finiteAbelianAlexander_isInjective (A : Type*) [AddCommGroup A] [Finite A]
    (t : ℕ) (ht : Nat.Coprime t (Nat.card A)) :
    Rack.IsInjective (finiteAbelianAlexander A t ht) :=
  Quandle.AddAlexander.isInjective (coprimeMulAddAut A t ht)

/-- Canonical quandle isomorphism between `finiteAbelianAlexander (ZMod p) (t : ZMod p).val ht` and
`Quandle.Alexander (ZMod p) (ZMod p) t` for prime `p` and `t : (ZMod p)ˣ`. -/
noncomputable def finiteAbelianAlexanderZModEquiv {p : ℕ} [Fact p.Prime] (t : (ZMod p)ˣ)
    (ht : Nat.Coprime (t : ZMod p).val (Nat.card (ZMod p))) :
    finiteAbelianAlexander (ZMod p) (t : ZMod p).val ht ≃◃
      Quandle.Alexander (ZMod p) (ZMod p) t :=
  (Quandle.AddAlexander.mapEquiv (coprimeMulAddAut (ZMod p) (t : ZMod p).val ht)
    (DistribMulAction.toAddEquiv (ZMod p) t) (AddEquiv.refl (ZMod p)) fun m ↦ by
      simp only [AddEquiv.refl_apply, coprimeMulAddAut_apply, DistribMulAction.toAddEquiv_apply,
        nsmul_eq_mul, ZMod.natCast_zmod_val, Units.smul_def, smul_eq_mul]).trans
    (Quandle.AddAlexander.equivAlexander (ZMod p) (ZMod p) t)

/-- In `(ZMod 5)ˣ`, the inverse of `2` is `3`. -/
theorem zmod5Two_inv : zmod5Two⁻¹ = zmod5Three := by
  symm
  apply Units.ext
  rw [Units.inv_eq_of_mul_eq_one_left]
  simp only [coe_zmod5Two, coe_zmod5Three]
  decide

/-- The units `2` and `3` in `(ZMod 5)ˣ` are distinct. -/
theorem zmod5Two_ne_three : zmod5Two ≠ zmod5Three := by
  intro h
  have hval := congrArg Units.val h
  simp only [coe_zmod5Two, coe_zmod5Three] at hval
  exact absurd hval (by decide)

/-- Example 2.3: The dual of `Al(ZMod 5, 2)` is isomorphic to `Al(ZMod 5, 3)`. -/
def zmod5TwoDualEquivThree :
    (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Two)ᵐᵒᵖ ≃◃
      Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Three :=
  (Quandle.Alexander.oppositeEquiv (ZMod 5) (ZMod 5) zmod5Two).trans
    (zmod5Two_inv ▸ ShelfEquiv.refl (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Two⁻¹))

/-- Example 2.3: `Al(ZMod 5, 2)` and `Al(ZMod 5, 3)` are injective finite quandles. -/
theorem zmod5Two_and_three_isInjective :
    Rack.IsInjective (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Two) ∧
      Rack.IsInjective (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Three) :=
  ⟨Quandle.Alexander.isInjective zmod5Two, Quandle.Alexander.isInjective zmod5Three⟩

/-- Example 2.3: `Al(ZMod 5, 2)` and `Al(ZMod 5, 3)` are not isomorphic as quandles. -/
theorem zmod5Two_not_equiv_three :
    IsEmpty (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Two ≃◃
      Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Three) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨fun e ↦
    zmod5Two_ne_three ((Quandle.Alexander.zmod_prime_equiv_iff zmod5Two zmod5Three).mp ⟨e⟩)⟩

/-- Example 2.3: `Al(ZMod 5, 2)` and `Al(ZMod 5, 3)` have isomorphic enveloping groups. -/
def zmod5Two_envelGroupIso_three :
    Rack.EnvelGroup (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Two) ≃*
      Rack.EnvelGroup (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Three) :=
  (Rack.EnvelGroup.oppositeEquiv (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Two)).trans
    (Rack.EnvelGroup.mapEquiv zmod5TwoDualEquivThree)

/-- Example 2.3: `Quandle.FDRep k (Al(ZMod 5, 2))` and `Quandle.FDRep k (Al(ZMod 5, 3))` are
strictly isomorphic in `Cat`. -/
def zmod5Two_fdRepIso_three (k : Type u) [CommRing k] :
    Cat.of (Quandle.FDRep k (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Two)) ≅
      Cat.of (Quandle.FDRep k (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Three)) :=
  (Quandle.FDRep.catIsoFDRepEnvelGroup k (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Two)) ≪≫
    (Action.catIsoOfMulEquiv (FGModuleCat.{u} k) zmod5Two_envelGroupIso_three.symm) ≪≫
    (Quandle.FDRep.catIsoFDRepEnvelGroup k
      (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Three)).symm

/-- Forward functor of `zmod5Two_fdRepIso_three k`. -/
def zmod5Two_fdRepIso_three_homFunctor (k : Type u) [CommRing k] :
    Quandle.FDRep k (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Two) ⥤
      Quandle.FDRep k (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Three) :=
  (zmod5Two_fdRepIso_three k).hom.toFunctor

/-- Inverse functor of `zmod5Two_fdRepIso_three k`. -/
def zmod5Two_fdRepIso_three_invFunctor (k : Type u) [CommRing k] :
    Quandle.FDRep k (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Three) ⥤
      Quandle.FDRep k (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Two) :=
  (zmod5Two_fdRepIso_three k).inv.toFunctor

/-- Example 2.3: The forward functor between `Quandle.FDRep k (Al(ZMod 5, 2))` and
`Quandle.FDRep k (Al(ZMod 5, 3))` is additive. -/
instance instAdditiveZMod5Hom (k : Type u) [CommRing k] :
    (zmod5Two_fdRepIso_three_homFunctor k).Additive :=
  inferInstanceAs
    (RackAction.toActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Two) ⋙
      Action.res (FGModuleCat.{u} k) zmod5Two_envelGroupIso_three.symm.toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Three)).Additive

/-- Example 2.3: The inverse functor between `Quandle.FDRep k (Al(ZMod 5, 3))` and
`Quandle.FDRep k (Al(ZMod 5, 2))` is additive. -/
instance instAdditiveZMod5Inv (k : Type u) [CommRing k] :
    (zmod5Two_fdRepIso_three_invFunctor k).Additive :=
  inferInstanceAs
    (RackAction.toActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Three) ⋙
      Action.res (FGModuleCat.{u} k) zmod5Two_envelGroupIso_three.toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Two)).Additive

/-- Example 2.3: The forward functor between `Quandle.FDRep k (Al(ZMod 5, 2))` and
`Quandle.FDRep k (Al(ZMod 5, 3))` is `k`-linear. -/
instance instLinearZMod5Hom (k : Type u) [CommRing k] :
    (zmod5Two_fdRepIso_three_homFunctor k).Linear k :=
  inferInstanceAs
    ((RackAction.toActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Two) ⋙
      Action.res (FGModuleCat.{u} k) zmod5Two_envelGroupIso_three.symm.toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Three)).Linear k)

/-- Example 2.3: The inverse functor between `Quandle.FDRep k (Al(ZMod 5, 3))` and
`Quandle.FDRep k (Al(ZMod 5, 2))` is `k`-linear. -/
instance instLinearZMod5Inv (k : Type u) [CommRing k] :
    (zmod5Two_fdRepIso_three_invFunctor k).Linear k :=
  inferInstanceAs
    ((RackAction.toActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Three) ⋙
      Action.res (FGModuleCat.{u} k) zmod5Two_envelGroupIso_three.toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Two)).Linear k)

/-- Example 2.3: The forward functor between `Quandle.FDRep k (Al(ZMod 5, 2))` and
`Quandle.FDRep k (Al(ZMod 5, 3))` is monoidal. -/
noncomputable instance instMonoidalZMod5Hom (k : Type u) [CommRing k] :
    (zmod5Two_fdRepIso_three_homFunctor k).Monoidal :=
  inferInstanceAs
    (RackAction.toActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Two) ⋙
      Action.res (FGModuleCat.{u} k) zmod5Two_envelGroupIso_three.symm.toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Three)).Monoidal

/-- Example 2.3: The inverse functor between `Quandle.FDRep k (Al(ZMod 5, 3))` and
`Quandle.FDRep k (Al(ZMod 5, 2))` is monoidal. -/
noncomputable instance instMonoidalZMod5Inv (k : Type u) [CommRing k] :
    (zmod5Two_fdRepIso_three_invFunctor k).Monoidal :=
  inferInstanceAs
    (RackAction.toActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Three) ⋙
      Action.res (FGModuleCat.{u} k) zmod5Two_envelGroupIso_three.toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod 5) (ZMod 5) zmod5Two)).Monoidal

/-- Example 2.3 (general prime `p` family): For prime `p` and `t : (ZMod p)ˣ` with
`(t : ZMod p) ^ 2 ≠ 1`, `Al(ZMod p, t)` and `Al(ZMod p, t⁻¹)` (hence `Al(ZMod p, t)ᵐᵒᵖ`) are
non-isomorphic finite injective quandles. -/
theorem primeAlexanderDual_not_equiv {p : ℕ} [Fact p.Prime] (t : (ZMod p)ˣ)
    (ht2 : (t : ZMod p) ^ 2 ≠ 1) :
    IsEmpty (Quandle.Alexander (ZMod p) (ZMod p) t ≃◃
      Quandle.Alexander (ZMod p) (ZMod p) t⁻¹) := by
  refine ⟨fun e ↦ ht2 ?_⟩
  have hts : t = t⁻¹ := (Quandle.Alexander.zmod_prime_equiv_iff t t⁻¹).mp ⟨e⟩
  calc
    (t : ZMod p) ^ 2 = (t : ZMod p) * (t : ZMod p) := sq _
    _ = (t : ZMod p) * (↑t⁻¹ : ZMod p) := by rw [← hts]
    _ = 1 := Units.mul_inv t

/-- Example 2.3 (general prime `p` family): `Al(ZMod p, t)` and `Al(ZMod p, t)ᵐᵒᵖ` are not
isomorphic when `(t : ZMod p) ^ 2 ≠ 1`. -/
theorem primeAlexander_not_equiv_opposite {p : ℕ} [Fact p.Prime] (t : (ZMod p)ˣ)
    (ht2 : (t : ZMod p) ^ 2 ≠ 1) :
    IsEmpty (Quandle.Alexander (ZMod p) (ZMod p) t ≃◃
      (Quandle.Alexander (ZMod p) (ZMod p) t)ᵐᵒᵖ) :=
  ⟨fun e ↦ (primeAlexanderDual_not_equiv t ht2).false
    (e.trans (Quandle.Alexander.oppositeEquiv (ZMod p) (ZMod p) t))⟩

/-- Example 2.3 (general prime `p` family): Both `Al(ZMod p, t)` and `Al(ZMod p, t⁻¹)` are
injective. -/
theorem primeAlexander_and_dual_isInjective {p : ℕ} (t : (ZMod p)ˣ) :
    Rack.IsInjective (Quandle.Alexander (ZMod p) (ZMod p) t) ∧
      Rack.IsInjective (Quandle.Alexander (ZMod p) (ZMod p) t⁻¹) :=
  ⟨Quandle.Alexander.isInjective t, Quandle.Alexander.isInjective t⁻¹⟩

/-- Example 2.3 (general prime `p` family): `Al(ZMod p, t)` and `Al(ZMod p, t⁻¹)` have
isomorphic enveloping groups. -/
def primeAlexander_envelGroupIso_dual {p : ℕ} (t : (ZMod p)ˣ) :
    Rack.EnvelGroup (Quandle.Alexander (ZMod p) (ZMod p) t) ≃*
      Rack.EnvelGroup (Quandle.Alexander (ZMod p) (ZMod p) t⁻¹) :=
  (Rack.EnvelGroup.oppositeEquiv (Quandle.Alexander (ZMod p) (ZMod p) t)).trans
    (Rack.EnvelGroup.mapEquiv (Quandle.Alexander.oppositeEquiv (ZMod p) (ZMod p) t))

/-- Example 2.3 (general prime `p` family): `Quandle.FDRep k (Al(ZMod p, t))` and
`Quandle.FDRep k (Al(ZMod p, t⁻¹))` are strictly isomorphic in `Cat`. -/
def primeAlexander_fdRepIso_dual (k : Type u) [CommRing k] {p : ℕ} (t : (ZMod p)ˣ) :
    Cat.of (Quandle.FDRep k (Quandle.Alexander (ZMod p) (ZMod p) t)) ≅
      Cat.of (Quandle.FDRep k (Quandle.Alexander (ZMod p) (ZMod p) t⁻¹)) :=
  (Quandle.FDRep.catIsoFDRepEnvelGroup k (Quandle.Alexander (ZMod p) (ZMod p) t)) ≪≫
    (Action.catIsoOfMulEquiv (FGModuleCat.{u} k) (primeAlexander_envelGroupIso_dual t).symm) ≪≫
    (Quandle.FDRep.catIsoFDRepEnvelGroup k (Quandle.Alexander (ZMod p) (ZMod p) t⁻¹)).symm

/-- Forward functor of `primeAlexander_fdRepIso_dual k t`. -/
def primeAlexander_fdRepIso_dual_homFunctor (k : Type u) [CommRing k] {p : ℕ} (t : (ZMod p)ˣ) :
    Quandle.FDRep k (Quandle.Alexander (ZMod p) (ZMod p) t) ⥤
      Quandle.FDRep k (Quandle.Alexander (ZMod p) (ZMod p) t⁻¹) :=
  (primeAlexander_fdRepIso_dual k t).hom.toFunctor

/-- Inverse functor of `primeAlexander_fdRepIso_dual k t`. -/
def primeAlexander_fdRepIso_dual_invFunctor (k : Type u) [CommRing k] {p : ℕ} (t : (ZMod p)ˣ) :
    Quandle.FDRep k (Quandle.Alexander (ZMod p) (ZMod p) t⁻¹) ⥤
      Quandle.FDRep k (Quandle.Alexander (ZMod p) (ZMod p) t) :=
  (primeAlexander_fdRepIso_dual k t).inv.toFunctor

/-- Example 2.3 (general prime `p` family): The forward functor between
`Quandle.FDRep k (Al(ZMod p, t))` and `Quandle.FDRep k (Al(ZMod p, t⁻¹))` is additive. -/
instance instAdditivePrimeAlexanderHom (k : Type u) [CommRing k] {p : ℕ} (t : (ZMod p)ˣ) :
    (primeAlexander_fdRepIso_dual_homFunctor k t).Additive :=
  inferInstanceAs
    (RackAction.toActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod p) (ZMod p) t) ⋙
      Action.res (FGModuleCat.{u} k) (primeAlexander_envelGroupIso_dual t).symm.toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod p) (ZMod p) t⁻¹)).Additive

/-- Example 2.3 (general prime `p` family): The inverse functor between
`Quandle.FDRep k (Al(ZMod p, t⁻¹))` and `Quandle.FDRep k (Al(ZMod p, t))` is additive. -/
instance instAdditivePrimeAlexanderInv (k : Type u) [CommRing k] {p : ℕ} (t : (ZMod p)ˣ) :
    (primeAlexander_fdRepIso_dual_invFunctor k t).Additive :=
  inferInstanceAs
    (RackAction.toActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod p) (ZMod p) t⁻¹) ⋙
      Action.res (FGModuleCat.{u} k) (primeAlexander_envelGroupIso_dual t).toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod p) (ZMod p) t)).Additive

/-- Example 2.3 (general prime `p` family): The forward functor between
`Quandle.FDRep k (Al(ZMod p, t))` and `Quandle.FDRep k (Al(ZMod p, t⁻¹))` is `k`-linear. -/
instance instLinearPrimeAlexanderHom (k : Type u) [CommRing k] {p : ℕ} (t : (ZMod p)ˣ) :
    (primeAlexander_fdRepIso_dual_homFunctor k t).Linear k :=
  inferInstanceAs
    ((RackAction.toActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod p) (ZMod p) t) ⋙
      Action.res (FGModuleCat.{u} k) (primeAlexander_envelGroupIso_dual t).symm.toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod p) (ZMod p) t⁻¹)).Linear k)

/-- Example 2.3 (general prime `p` family): The inverse functor between
`Quandle.FDRep k (Al(ZMod p, t⁻¹))` and `Quandle.FDRep k (Al(ZMod p, t))` is `k`-linear. -/
instance instLinearPrimeAlexanderInv (k : Type u) [CommRing k] {p : ℕ} (t : (ZMod p)ˣ) :
    (primeAlexander_fdRepIso_dual_invFunctor k t).Linear k :=
  inferInstanceAs
    ((RackAction.toActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod p) (ZMod p) t⁻¹) ⋙
      Action.res (FGModuleCat.{u} k) (primeAlexander_envelGroupIso_dual t).toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod p) (ZMod p) t)).Linear k)

/-- Example 2.3 (general prime `p` family): The forward functor between
`Quandle.FDRep k (Al(ZMod p, t))` and `Quandle.FDRep k (Al(ZMod p, t⁻¹))` is monoidal. -/
noncomputable instance instMonoidalPrimeAlexanderHom (k : Type u) [CommRing k]
    {p : ℕ} (t : (ZMod p)ˣ) :
    (primeAlexander_fdRepIso_dual_homFunctor k t).Monoidal :=
  inferInstanceAs
    (RackAction.toActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod p) (ZMod p) t) ⋙
      Action.res (FGModuleCat.{u} k) (primeAlexander_envelGroupIso_dual t).symm.toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod p) (ZMod p) t⁻¹)).Monoidal

/-- Example 2.3 (general prime `p` family): The inverse functor between
`Quandle.FDRep k (Al(ZMod p, t⁻¹))` and `Quandle.FDRep k (Al(ZMod p, t))` is monoidal. -/
noncomputable instance instMonoidalPrimeAlexanderInv (k : Type u) [CommRing k]
    {p : ℕ} (t : (ZMod p)ˣ) :
    (primeAlexander_fdRepIso_dual_invFunctor k t).Monoidal :=
  inferInstanceAs
    (RackAction.toActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod p) (ZMod p) t⁻¹) ⋙
      Action.res (FGModuleCat.{u} k) (primeAlexander_envelGroupIso_dual t).toMonoidHom ⋙
      RackAction.ofActionEnvelGroup (FGModuleCat.{u} k)
        (Quandle.Alexander (ZMod p) (ZMod p) t)).Monoidal

/-- Example 2.3 (natural-number parameter `t : ℕ`): `Al(ZMod p, t)` and `Al(ZMod p, t)ᵐᵒᵖ` are not
isomorphic when `p` is prime, `Nat.Coprime t p`, and `¬ t ^ 2 ≡ 1 [MOD p]`. -/
theorem primeAlexanderNat_not_equiv_opposite {p : ℕ} [Fact p.Prime] (t : ℕ)
    (htp : Nat.Coprime t p) (ht2 : ¬ t ^ 2 ≡ 1 [MOD p]) :
    IsEmpty (finiteAbelianAlexander (ZMod p) t (by simpa [Nat.card_zmod] using htp) ≃◃
      (finiteAbelianAlexander (ZMod p) t (by simpa [Nat.card_zmod] using htp))ᵐᵒᵖ) := by
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime t htp
  have hu : (u : ZMod p) = (t : ZMod p) := ZMod.coe_unitOfCoprime t htp
  have hu2 : (u : ZMod p) ^ 2 ≠ 1 := by
    intro h
    apply ht2
    rw [hu, ← Nat.cast_pow, ← Nat.cast_one] at h
    exact (ZMod.natCast_eq_natCast_iff (t ^ 2) 1 p).mp h
  let ht : Nat.Coprime t (Nat.card (ZMod p)) := by simpa [Nat.card_zmod] using htp
  let e₀ : finiteAbelianAlexander (ZMod p) t ht ≃◃ Quandle.Alexander (ZMod p) (ZMod p) u :=
    (Quandle.AddAlexander.mapEquiv (coprimeMulAddAut (ZMod p) t ht)
      (DistribMulAction.toAddEquiv (ZMod p) u) (AddEquiv.refl (ZMod p)) fun m ↦ by
        simp only [AddEquiv.refl_apply, coprimeMulAddAut_apply, DistribMulAction.toAddEquiv_apply,
          nsmul_eq_mul, Units.smul_def, smul_eq_mul, hu]).trans
      (Quandle.AddAlexander.equivAlexander (ZMod p) (ZMod p) u)
  refine ⟨fun e ↦ (primeAlexander_not_equiv_opposite u hu2).false ?_⟩
  refine
    { toFun := fun y ↦ MulOpposite.op (e₀ (MulOpposite.unop (e (e₀.symm y))))
      invFun := fun y ↦ e₀ (e.symm (MulOpposite.op (e₀.symm (MulOpposite.unop y))))
      left_inv := fun y ↦ by simp
      right_inv := fun y ↦ by simp
      map_act' := fun {y₁ y₂} ↦ ?_ }
  have hact := e.map_act (e₀.symm y₁) (e₀.symm y₂)
  have hunop : MulOpposite.unop (e (e₀.symm y₁ ◃ e₀.symm y₂)) =
      MulOpposite.unop (e (e₀.symm y₁)) ◃⁻¹ MulOpposite.unop (e (e₀.symm y₂)) := by
    rw [hact]
    rfl
  change MulOpposite.op (e₀ (MulOpposite.unop (e (e₀.symm (y₁ ◃ y₂))))) =
    MulOpposite.op (e₀ (MulOpposite.unop (e (e₀.symm y₁))) ◃⁻¹
      e₀ (MulOpposite.unop (e (e₀.symm y₂))))
  rw [e₀.symm.map_act, hunop, e₀.map_invAct]

end Papers.arxiv_2610_17769

end
