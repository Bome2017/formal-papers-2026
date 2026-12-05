module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fariha Iftikhar, Gábor P. Nagy,
   "Enumeration of Nilpotent Loops by Orbit Counting", arXiv:2602.17788v1,
   https://arxiv.org/abs/2602.17788. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Nilpotent
public import Mathlib.Algebra.Group.Action.Opposite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Tactic.Abel

/-!
# Normalized Loop Cocycles, Central Extensions, and the Affine Automorphism Group

Formalization of Sections 3–4 (and the extension-class framework `\boldQ(F, A)` of Section 2)
from Fariha Iftikhar and Gábor P. Nagy, *Enumeration of Nilpotent Loops by Orbit Counting*
(`arXiv:2602.17788v1`).

## Main declarations

- `NormCocycle` (`C(F, A)`): normalized 2-cocycles `θ : F × F → A` satisfying
  `θ (1, x) = θ (x, 1) = 0`, equipped with `AddCommGroup`, `Module R`, `Fintype`, `Finite`, and
  cardinality `|A| ^ (|F| - 1) ^ 2`.
- `MapZero` (`\mathrm{Map}_0(F, A)`), `loopHomSubgroup` (`\mathrm{Hom}(F, A)`),
  `coboundaryMap` (`\partial`), `coboundarySubgroup` (`B(F, A)`), `coboundaryMap_ker_eq`, and
  `coboundarySubgroup_equiv_quotient`: coboundary homomorphism and isomorphism
  `B(F, A) ≃+ MapZero F A ⧸ loopHomSubgroup F A`.
- `CartesianLoop` (`X(F, A, θ)`), `CartesianLoop.instLoop`, `prop_cocycles_forward`,
  `exists_cartesianLoop_iso_of_quotientEquiv`, `prop_cocycles_converse`: Cartesian central
  extension loop on `F × A` via `Loop.CartesianExt (Loop.trivialRightAction F A)` and the forward
  and converse cocycle parametrization of central loop extensions.
- `AutStar` (`\mathrm{Aut}^*(F, A)`), `actPair`, `actLinearCocycle`, `actCocycle`: the affine
  automorphism group and its right group actions on `F × A` and `C(F, A)`, together with the
  affine combination identity (`actCocycle_affineCombination`, `actCocycle_zmod_affineCombination`).
- `isoOfAutStar`, `autStarOfIso`, `existsUnique_autStar_of_iso`, `CentralExtPair`,
  `CentralExtClass` (`\boldQ(F, A)`), `centralExtClassEquivOrbits`: correspondence between
  `AutStar F A`-equivariance of cocycles and center-preserving loop isomorphisms, yielding the
  bijection between `\boldQ(F, A)` and `AutStar F A`-orbits on `C(F, A)` for every loop `F` and
  abelian group `A`.
- `bolCocycle`, `bolCartesianLoop_not_mul_assoc`, `errata_lemma1_inv_counterexample`:
  non-associative witness and proof-step inverse formula counterexample.

## Source correspondence

- `\label{eq:Qbold}`: `CentralExtPair`, `CentralExtPair.Equiv`, `CentralExtClass`,
  `CentralExtClass.ofLoop`.
- `\label{prop:cocycles}`: `CartesianLoop`, `prop_cocycles_forward`,
  `exists_cartesianLoop_iso_of_quotientEquiv`, `prop_cocycles_converse`,
  `coboundaryMap`, `coboundaryMap_ker_eq`, `coboundarySubgroup_equiv_quotient`.
- `\label{def:1}`, `\label{def:2}`: `AutStar`, `AutStar.instGroup`, `actPair`, `actPair_one`,
  `actPair_mul`, `instMulActionOppositeProd`.
- `\label{eq:Astar-action}`, `\label{lem:why-affine}`, `\label{lem:affine-action-on-cocycles}`:
  `actLinearCocycle`, `actCocycle`, `actCocycle_eq_actLinearCocycle_add`,
  `actCocycle_affineCombination_finset`, `actCocycle_affineCombination`,
  `actCocycle_zmod_affineCombination`, `actCocycle_one`, `actCocycle_mul`,
  `instMulActionOppositeNormCocycle`.
- `\label{lemma:1}`, `\label{lemma:2}`, `\label{thm:Q-orbits}`: `isoOfAutStar`,
  `isoOfAutStar_image_centerSubloop`, `autStarOfIso`, `existsUnique_autStar_of_iso`,
  `centralExtClassEquivOrbits`, `natCard_centralExtClass_eq`.
- In the proof of Lemma 4.6 (`lemma:1`), the displayed inverse formula for
  `f(x, a) = (x^\alpha, a^\beta + \tau(x))` is written
  `(x^{\alpha^{-1}}, a^{\beta^{-1}} - \tau(x))`; the true inverse is `actPair g⁻¹`
  (see `errata_lemma1_inv_counterexample`), under which Lemma 4.6 holds in full.
-/

@[expose] public section

namespace Papers.arxiv_2602_17788

universe u v w

/-! ### Normalized Loop Cocycles `C(F, A)` -/

/-- A normalized 2-cocycle `θ : F × F → A`, satisfying `θ (1, x) = 0` and `θ (x, 1) = 0` for all
`x : F`. -/
structure NormCocycle (F : Type*) (A : Type*) [One F] [Zero A] where
  /-- Underlying binary map `F × F → A`. -/
  toFun : F × F → A
  /-- Left normalization `θ (1, x) = 0`. -/
  map_one_left' : ∀ x : F, toFun (1, x) = 0
  /-- Right normalization `θ (x, 1) = 0`. -/
  map_one_right' : ∀ x : F, toFun (x, 1) = 0

namespace NormCocycle

section Basic
variable {F : Type*} {A : Type*} [One F] [Zero A]

/-- `FunLike` instance coercing a `NormCocycle` to a function `F × F → A`. -/
instance instFunLike : FunLike (NormCocycle F A) (F × F) A where
  coe θ := θ.toFun
  coe_injective θ₁ θ₂ h := by cases θ₁; cases θ₂; congr

/-- Extensionality for `NormCocycle` on pairs `(x, y)`. -/
@[ext]
theorem ext {θ₁ θ₂ : NormCocycle F A} (h : ∀ p : F × F, θ₁ p = θ₂ p) : θ₁ = θ₂ :=
  DFunLike.ext θ₁ θ₂ h

/-- Curried extensionality for `NormCocycle`. -/
theorem ext_curry {θ₁ θ₂ : NormCocycle F A} (h : ∀ x y : F, θ₁ (x, y) = θ₂ (x, y)) : θ₁ = θ₂ :=
  ext fun ⟨x, y⟩ ↦ h x y

@[simp] theorem coe_mk (f : F × F → A) (hl : ∀ x, f (1, x) = 0) (hr : ∀ x, f (x, 1) = 0) :
    ((⟨f, hl, hr⟩ : NormCocycle F A) : F × F → A) = f := rfl
@[simp, grind =] theorem map_one_left (θ : NormCocycle F A) (x : F) : θ (1, x) = 0 :=
  θ.map_one_left' x
@[simp, grind =] theorem map_one_right (θ : NormCocycle F A) (x : F) : θ (x, 1) = 0 :=
  θ.map_one_right' x

/-- Every `NormCocycle` satisfies `Loop.IsNormalizedFactorSet`. -/
theorem isNormalizedFactorSet (θ : NormCocycle F A) : Loop.IsNormalizedFactorSet θ :=
  fun x ↦ ⟨θ.map_one_left x, θ.map_one_right x⟩

/-- Equivalence between `NormCocycle F A` and
`{θ : F × F → A // ∀ x, θ (1, x) = 0 ∧ θ (x, 1) = 0}`. -/
def equivSubtype :
    NormCocycle F A ≃ {θ : F × F → A // ∀ x : F, θ (1, x) = 0 ∧ θ (x, 1) = 0} where
  toFun θ := ⟨θ, θ.isNormalizedFactorSet⟩
  invFun θ := ⟨θ.1, fun x ↦ (θ.2 x).1, fun x ↦ (θ.2 x).2⟩
  left_inv _ := rfl; right_inv _ := rfl

/-- Equivalence between `NormCocycle F A` and functions on
`{x : F // x ≠ 1} × {x : F // x ≠ 1}`. -/
noncomputable def equivNonOneProd [DecidableEq F] :
    NormCocycle F A ≃ ({x : F // x ≠ 1} × {x : F // x ≠ 1} → A) where
  toFun θ p := θ (p.1.1, p.2.1)
  invFun f :=
    { toFun := fun p ↦
        if h₁ : p.1 = 1 then 0 else if h₂ : p.2 = 1 then 0 else f (⟨p.1, h₁⟩, ⟨p.2, h₂⟩)
      map_one_left' := fun x ↦ by dsimp only; split_ifs with h <;> first | rfl | exact absurd rfl h
      map_one_right' := fun x ↦ by
        dsimp only; split_ifs with h₁ h₂ <;> first | rfl | exact absurd rfl h₂ }
  left_inv θ := ext_curry fun x y ↦ by
    by_cases hx : x = 1 <;> [subst hx; by_cases hy : y = 1] <;> simp_all
  right_inv f := funext fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ by simp [hx, hy]

instance instDecidableEq [Fintype F] [DecidableEq A] : DecidableEq (NormCocycle F A) :=
  fun θ₁ θ₂ ↦ decidable_of_iff ((θ₁ : F × F → A) = θ₂) DFunLike.coe_injective.eq_iff
instance instFinite [Finite F] [Finite A] : Finite (NormCocycle F A) :=
  Finite.of_injective (fun θ : NormCocycle F A ↦ (θ : F × F → A)) DFunLike.coe_injective
instance instFintype [DecidableEq F] [Fintype F] [DecidableEq A] [Fintype A] :
    Fintype (NormCocycle F A) := Fintype.ofEquiv _ equivSubtype.symm

/-- Cardinality of the cocycle space: `|C(F, A)| = |A| ^ (|F| - 1) ^ 2`. -/
theorem fintypeCard [DecidableEq F] [Fintype F] [DecidableEq A] [Fintype A] :
    Fintype.card (NormCocycle F A) = (Fintype.card A) ^ (Fintype.card F - 1) ^ 2 := by
  rw [Fintype.card_congr equivNonOneProd, Fintype.card_fun, Fintype.card_prod,
    (Fintype.card_subtype_compl (· = (1 : F))).trans (congrArg _ (Fintype.card_subtype_eq 1)), sq]

end Basic

section Algebra
variable {F : Type*} {A : Type*} [One F] [AddCommGroup A]

/-- Zero cocycle `0 : NormCocycle F A`. -/
instance instZero : Zero (NormCocycle F A) := ⟨⟨0, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
/-- Pointwise addition of normalized cocycles. -/
instance instAdd : Add (NormCocycle F A) :=
  ⟨fun θ₁ θ₂ ↦ ⟨fun p ↦ θ₁ p + θ₂ p, fun x ↦ by simp, fun x ↦ by simp⟩⟩
/-- Pointwise negation of a normalized cocycle. -/
instance instNeg : Neg (NormCocycle F A) :=
  ⟨fun θ ↦ ⟨fun p ↦ -θ p, fun x ↦ by simp, fun x ↦ by simp⟩⟩
/-- Pointwise subtraction of normalized cocycles. -/
instance instSub : Sub (NormCocycle F A) :=
  ⟨fun θ₁ θ₂ ↦ ⟨fun p ↦ θ₁ p - θ₂ p, fun x ↦ by simp, fun x ↦ by simp⟩⟩
/-- Scalar multiplication on normalized cocycles for any `SMulZeroClass S A`. -/
instance instSMul {S : Type*} [SMulZeroClass S A] : SMul S (NormCocycle F A) :=
  ⟨fun r θ ↦ ⟨fun p ↦ r • θ p, fun x ↦ by rw [θ.map_one_left, smul_zero],
    fun x ↦ by rw [θ.map_one_right, smul_zero]⟩⟩

theorem coe_zero : ((0 : NormCocycle F A) : F × F → A) = 0 := rfl
theorem coe_add (θ₁ θ₂ : NormCocycle F A) :
    ((θ₁ + θ₂ : NormCocycle F A) : F × F → A) = θ₁ + θ₂ := rfl
theorem coe_neg (θ : NormCocycle F A) : ((-θ : NormCocycle F A) : F × F → A) = -θ := rfl
theorem coe_sub (θ₁ θ₂ : NormCocycle F A) :
    ((θ₁ - θ₂ : NormCocycle F A) : F × F → A) = θ₁ - θ₂ := rfl
theorem coe_smul {S : Type*} [SMulZeroClass S A] (r : S) (θ : NormCocycle F A) :
    ((r • θ : NormCocycle F A) : F × F → A) = r • (θ : F × F → A) := rfl
@[simp] theorem zero_apply (p : F × F) : (0 : NormCocycle F A) p = 0 := rfl
@[simp] theorem add_apply (θ₁ θ₂ : NormCocycle F A) (p : F × F) :
    (θ₁ + θ₂) p = θ₁ p + θ₂ p := rfl
@[simp] theorem neg_apply (θ : NormCocycle F A) (p : F × F) : (-θ) p = -θ p := rfl
@[simp] theorem sub_apply (θ₁ θ₂ : NormCocycle F A) (p : F × F) :
    (θ₁ - θ₂) p = θ₁ p - θ₂ p := rfl
@[simp] theorem smul_apply {S : Type*} [SMulZeroClass S A] (r : S) (θ : NormCocycle F A)
    (p : F × F) : (r • θ) p = r • θ p := rfl

/-- Pointwise abelian group structure on `NormCocycle F A`. -/
instance instAddCommGroup : AddCommGroup (NormCocycle F A) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Coercion of `NormCocycle F A` to functions `F × F → A` as an `AddMonoidHom`. -/
def coeFnAddMonoidHom : NormCocycle F A →+ (F × F → A) where
  toFun := DFunLike.coe; map_zero' := coe_zero; map_add' := coe_add

@[simp] theorem coeFnAddMonoidHom_apply (θ : NormCocycle F A) : coeFnAddMonoidHom θ = θ := rfl

/-- Pointwise `R`-module structure on `NormCocycle F A` whenever `Module R A`. -/
instance instModule {R : Type*} [Semiring R] [Module R A] : Module R (NormCocycle F A) :=
  Function.Injective.module R coeFnAddMonoidHom DFunLike.coe_injective coe_smul

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (θ : ι → NormCocycle F A) (p : F × F) :
    (∑ i ∈ s, θ i) p = ∑ i ∈ s, θ i p := by
  rw [← coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]; rfl

end Algebra

end NormCocycle

/-! ### Normalized Maps `Map_0(F, A)`, Loop Homomorphisms `Hom(F, A)`, and Coboundaries `B(F, A)` -/

/-- The space `\mathrm{Map}_0(F, A)` of identity-preserving maps `τ : F → A` with `τ 1 = 0`. -/
structure MapZero (F : Type*) (A : Type*) [One F] [Zero A] where
  /-- Underlying function `F → A`. -/
  toFun : F → A
  /-- Normalization condition `τ 1 = 0`. -/
  map_one' : toFun 1 = 0

namespace MapZero

section Basic
variable {F : Type*} {A : Type*} [One F] [Zero A]

/-- `FunLike` instance coercing a `MapZero` to a function `F → A`. -/
instance instFunLike : FunLike (MapZero F A) F A where
  coe τ := τ.toFun
  coe_injective τ₁ τ₂ h := by cases τ₁; cases τ₂; congr

/-- Extensionality for `MapZero`. -/
@[ext]
theorem ext {τ₁ τ₂ : MapZero F A} (h : ∀ x : F, τ₁ x = τ₂ x) : τ₁ = τ₂ :=
  DFunLike.ext τ₁ τ₂ h

@[simp] theorem coe_mk (f : F → A) (h : f 1 = 0) : ((⟨f, h⟩ : MapZero F A) : F → A) = f := rfl
@[simp, grind =] theorem map_one (τ : MapZero F A) : τ 1 = 0 := τ.map_one'

/-- Equivalence between `MapZero F A` and `{τ : F → A // τ 1 = 0}`. -/
def equivSubtype : MapZero F A ≃ {τ : F → A // τ 1 = 0} where
  toFun τ := ⟨τ, τ.map_one⟩; invFun τ := ⟨τ.1, τ.2⟩; left_inv _ := rfl; right_inv _ := rfl

/-- Equivalence between `MapZero F A` and functions on `{x : F // x ≠ 1}`. -/
noncomputable def equivNonOne [DecidableEq F] : MapZero F A ≃ ({x : F // x ≠ 1} → A) where
  toFun τ x := τ x.1
  invFun f := ⟨fun x ↦ if hx : x = 1 then 0 else f ⟨x, hx⟩,
    by split_ifs with h <;> first | rfl | exact absurd rfl h⟩
  left_inv τ := ext fun x ↦ by by_cases hx : x = 1 <;> [subst hx; skip] <;> simp_all
  right_inv f := funext fun ⟨x, hx⟩ ↦ by
    change (if h : x = 1 then 0 else f ⟨x, h⟩) = f ⟨x, hx⟩
    split_ifs with h <;> first | exact absurd h hx | rfl

instance instDecidableEq [Fintype F] [DecidableEq A] : DecidableEq (MapZero F A) :=
  fun τ₁ τ₂ ↦ decidable_of_iff ((τ₁ : F → A) = τ₂) DFunLike.coe_injective.eq_iff
instance instFinite [Finite F] [Finite A] : Finite (MapZero F A) :=
  Finite.of_injective (fun τ : MapZero F A ↦ (τ : F → A)) DFunLike.coe_injective
instance instFintype [DecidableEq F] [Fintype F] [DecidableEq A] [Fintype A] :
    Fintype (MapZero F A) := Fintype.ofEquiv _ equivSubtype.symm

/-- Cardinality of `MapZero F A`: `|MapZero F A| = |A| ^ (|F| - 1)`. -/
theorem fintypeCard [DecidableEq F] [Fintype F] [DecidableEq A] [Fintype A] :
    Fintype.card (MapZero F A) = (Fintype.card A) ^ (Fintype.card F - 1) := by
  rw [Fintype.card_congr equivNonOne, Fintype.card_fun,
    (Fintype.card_subtype_compl (· = (1 : F))).trans (congrArg _ (Fintype.card_subtype_eq 1))]

end Basic

section Algebra
variable {F : Type*} {A : Type*} [One F] [AddCommGroup A]

/-- Zero map `0 : MapZero F A`. -/
instance instZero : Zero (MapZero F A) := ⟨⟨0, rfl⟩⟩
/-- Pointwise addition in `MapZero F A`. -/
instance instAdd : Add (MapZero F A) := ⟨fun τ₁ τ₂ ↦ ⟨fun x ↦ τ₁ x + τ₂ x, by simp⟩⟩
/-- Pointwise negation in `MapZero F A`. -/
instance instNeg : Neg (MapZero F A) := ⟨fun τ ↦ ⟨fun x ↦ -τ x, by simp⟩⟩
/-- Pointwise subtraction in `MapZero F A`. -/
instance instSub : Sub (MapZero F A) := ⟨fun τ₁ τ₂ ↦ ⟨fun x ↦ τ₁ x - τ₂ x, by simp⟩⟩
/-- Scalar multiplication on `MapZero F A` for any `SMulZeroClass S A`. -/
instance instSMul {S : Type*} [SMulZeroClass S A] : SMul S (MapZero F A) :=
  ⟨fun r τ ↦ ⟨fun x ↦ r • τ x, by rw [τ.map_one, smul_zero]⟩⟩

theorem coe_zero : ((0 : MapZero F A) : F → A) = 0 := rfl
theorem coe_add (τ₁ τ₂ : MapZero F A) : ((τ₁ + τ₂ : MapZero F A) : F → A) = τ₁ + τ₂ := rfl
theorem coe_neg (τ : MapZero F A) : ((-τ : MapZero F A) : F → A) = -τ := rfl
theorem coe_sub (τ₁ τ₂ : MapZero F A) : ((τ₁ - τ₂ : MapZero F A) : F → A) = τ₁ - τ₂ := rfl
theorem coe_smul {S : Type*} [SMulZeroClass S A] (r : S) (τ : MapZero F A) :
    ((r • τ : MapZero F A) : F → A) = r • (τ : F → A) := rfl
@[simp] theorem zero_apply (x : F) : (0 : MapZero F A) x = 0 := rfl
@[simp] theorem add_apply (τ₁ τ₂ : MapZero F A) (x : F) : (τ₁ + τ₂) x = τ₁ x + τ₂ x := rfl
@[simp] theorem neg_apply (τ : MapZero F A) (x : F) : (-τ) x = -τ x := rfl
@[simp] theorem sub_apply (τ₁ τ₂ : MapZero F A) (x : F) : (τ₁ - τ₂) x = τ₁ x - τ₂ x := rfl
@[simp] theorem smul_apply {S : Type*} [SMulZeroClass S A] (r : S) (τ : MapZero F A) (x : F) :
    (r • τ) x = r • τ x := rfl

/-- Pointwise abelian group structure on `MapZero F A`. -/
instance instAddCommGroup : AddCommGroup (MapZero F A) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Coercion of `MapZero F A` to functions `F → A` as an `AddMonoidHom`. -/
def coeFnAddMonoidHom : MapZero F A →+ (F → A) where
  toFun := DFunLike.coe; map_zero' := coe_zero; map_add' := coe_add

@[simp] theorem coeFnAddMonoidHom_apply (τ : MapZero F A) : coeFnAddMonoidHom τ = τ := rfl

/-- Pointwise `R`-module structure on `MapZero F A` whenever `Module R A`. -/
instance instModule {R : Type*} [Semiring R] [Module R A] : Module R (MapZero F A) :=
  Function.Injective.module R coeFnAddMonoidHom DFunLike.coe_injective coe_smul

end Algebra

end MapZero

section Coboundary

/-- The subgroup `\mathrm{Hom}(F, A)` of `MapZero F A` consisting of loop homomorphisms
`τ : F → A` satisfying `τ (x * y) = τ x + τ y`. -/
def loopHomSubgroup (F A : Type*) [MulOneClass F] [AddCommGroup A] : AddSubgroup (MapZero F A) where
  carrier := {τ : MapZero F A | ∀ x y : F, τ (x * y) = τ x + τ y}
  zero_mem' _ _ := (zero_add (0 : A)).symm
  add_mem' {τ₁ τ₂} h₁ h₂ x y := by
    change τ₁ (x * y) + τ₂ (x * y) = (τ₁ x + τ₂ x) + (τ₁ y + τ₂ y)
    rw [h₁ x y, h₂ x y]; abel
  neg_mem' {τ} h x y := by change -τ (x * y) = -τ x + -τ y; rw [h x y]; abel

@[simp, grind =] theorem mem_loopHomSubgroup_iff {F A : Type*} [MulOneClass F] [AddCommGroup A]
    {τ : MapZero F A} : τ ∈ loopHomSubgroup F A ↔ ∀ x y : F, τ (x * y) = τ x + τ y := Iff.rfl

/-- Additive isomorphism identifying `loopHomSubgroup F A` with
`Additive (F →* Multiplicative A)`. -/
def loopHomSubgroupEquivMonoidHom (F A : Type*) [MulOneClass F] [AddCommGroup A] :
    loopHomSubgroup F A ≃+ Additive (F →* Multiplicative A) where
  toFun τ := Additive.ofMul
    { toFun := fun x ↦ Multiplicative.ofAdd (τ.1 x)
      map_one' := by rw [τ.1.map_one, ofAdd_zero]
      map_mul' := fun x y ↦ by rw [τ.2 x y, ofAdd_add] }
  invFun φ :=
    ⟨{ toFun := fun x ↦ Multiplicative.toAdd (Additive.toMul φ x)
       map_one' := by rw [map_one, toAdd_one] },
     fun x y ↦ by
       change Multiplicative.toAdd ((Additive.toMul φ) (x * y)) =
         Multiplicative.toAdd ((Additive.toMul φ) x) + Multiplicative.toAdd ((Additive.toMul φ) y)
       rw [map_mul, toAdd_mul]⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

/-- The coboundary homomorphism `\partial : \mathrm{Map}_0(F, A) \to C(F, A)` given by
`\partial \tau(x, y) = \tau(xy) - \tau(x) - \tau(y)`. -/
def coboundaryMap (F A : Type*) [MulOneClass F] [AddCommGroup A] :
    MapZero F A →+ NormCocycle F A where
  toFun τ :=
    { toFun := fun p ↦ τ (p.1 * p.2) - τ p.1 - τ p.2
      map_one_left' := fun x ↦ by rw [one_mul, τ.map_one, sub_zero, sub_self]
      map_one_right' := fun x ↦ by rw [mul_one, τ.map_one, sub_self, zero_sub, neg_zero] }
  map_zero' := NormCocycle.ext_curry fun _ _ ↦ by simp
  map_add' τ₁ τ₂ := NormCocycle.ext_curry fun x y ↦ by
    change (τ₁ + τ₂) (x * y) - (τ₁ + τ₂) x - (τ₁ + τ₂) y =
      (τ₁ (x * y) - τ₁ x - τ₁ y) + (τ₂ (x * y) - τ₂ x - τ₂ y)
    simp only [MapZero.add_apply]; abel

@[simp, grind =] theorem coboundaryMap_apply {F A : Type*} [MulOneClass F] [AddCommGroup A]
    (τ : MapZero F A) (x y : F) :
    coboundaryMap F A τ (x, y) = τ (x * y) - τ x - τ y := rfl

/-- The coboundary homomorphism `coboundaryMap` promoted to an `R`-linear map whenever
`Module R A`. -/
def coboundaryLinearMap (F A R : Type*) [MulOneClass F] [AddCommGroup A] [Semiring R]
    [Module R A] : MapZero F A →ₗ[R] NormCocycle F A where
  toFun := coboundaryMap F A
  map_add' := map_add (coboundaryMap F A)
  map_smul' r τ := NormCocycle.ext_curry fun x y ↦ by
    dsimp only [RingHom.id_apply]
    rw [coboundaryMap_apply, NormCocycle.smul_apply, coboundaryMap_apply, MapZero.smul_apply,
      MapZero.smul_apply, MapZero.smul_apply, smul_sub, smul_sub]

@[simp] theorem coboundaryLinearMap_apply {F A : Type*} [MulOneClass F] [AddCommGroup A]
    (R : Type*) [Semiring R] [Module R A] (τ : MapZero F A) (p : F × F) :
    coboundaryLinearMap F A R τ p = coboundaryMap F A τ p := rfl

/-- The subgroup `B(F, A) \le C(F, A)` of coboundaries, i.e., the range of `coboundaryMap F A`. -/
def coboundarySubgroup (F A : Type*) [MulOneClass F] [AddCommGroup A] :
    AddSubgroup (NormCocycle F A) := (coboundaryMap F A).range

@[simp, grind =] theorem mem_coboundarySubgroup_iff {F A : Type*} [MulOneClass F] [AddCommGroup A]
    {θ : NormCocycle F A} :
    θ ∈ coboundarySubgroup F A ↔ ∃ τ : MapZero F A, coboundaryMap F A τ = θ := Iff.rfl

/-- The kernel of `coboundaryMap F A` is `loopHomSubgroup F A`. -/
theorem coboundaryMap_ker_eq (F A : Type*) [MulOneClass F] [AddCommGroup A] :
    (coboundaryMap F A).ker = loopHomSubgroup F A := by
  ext τ
  rw [AddMonoidHom.mem_ker, mem_loopHomSubgroup_iff]
  constructor
  · intro h x y
    have hxy := DFunLike.congr_fun h (x, y)
    rw [coboundaryMap_apply, NormCocycle.zero_apply] at hxy
    rw [eq_add_of_sub_eq (sub_eq_zero.mp hxy), add_comm]
  · intro h
    exact NormCocycle.ext_curry fun x y ↦ by
      rw [coboundaryMap_apply, NormCocycle.zero_apply, h x y]; abel

/-- First isomorphism theorem for coboundaries:
`B(F, A) \simeq+ \mathrm{Map}_0(F, A) / \mathrm{Hom}(F, A)`. -/
noncomputable def coboundarySubgroup_equiv_quotient (F A : Type*) [MulOneClass F] [AddCommGroup A] :
    coboundarySubgroup F A ≃+ (MapZero F A ⧸ loopHomSubgroup F A) :=
  (QuotientAddGroup.quotientKerEquivRange (coboundaryMap F A)).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq (coboundaryMap_ker_eq F A))

end Coboundary

/-! ### Cartesian Central Extensions `X(F, A, θ)` and `prop:cocycles` -/

/-- The Cartesian central extension `X(F, A, θ)` on `F × A` with multiplication
`(x, a) * (y, b) = (x * y, a + b + θ (x, y))`, realized via `Loop.CartesianExt`. -/
def CartesianLoop {F : Type u} {A : Type v} [One F] [AddCommGroup A]
    (θ : NormCocycle F A) : Type (max u v) :=
  Loop.CartesianExt (Loop.trivialRightAction F A) θ

namespace CartesianLoop

section Basic
variable {F : Type u} {A : Type v} [One F] [AddCommGroup A] {θ : NormCocycle F A}

/-- Construct an element `(x, a)` of `CartesianLoop θ`. -/
def mk (x : F) (a : A) : CartesianLoop θ := ⟨x, a⟩
/-- First coordinate in `F` of an element of `CartesianLoop θ`. -/
def fst (p : CartesianLoop θ) : F := Loop.CartesianExt.fst p
/-- Second coordinate in `A` of an element of `CartesianLoop θ`. -/
def snd (p : CartesianLoop θ) : A := Loop.CartesianExt.snd p

@[simp, grind =] theorem mk_fst (x : F) (a : A) : (mk (θ := θ) x a).fst = x := rfl
@[simp, grind =] theorem mk_snd (x : F) (a : A) : (mk (θ := θ) x a).snd = a := rfl
@[simp, grind =] theorem eta (p : CartesianLoop θ) : mk p.fst p.snd = p := rfl

/-- Extensionality for elements of `CartesianLoop θ`. -/
@[ext]
theorem ext {p q : CartesianLoop θ} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) : p = q :=
  Loop.CartesianExt.ext h₁ h₂

/-- Underlying set bijection `CartesianLoop θ ≃ F × A`. -/
def equivProd (θ : NormCocycle F A) : CartesianLoop θ ≃ F × A where
  toFun p := (p.fst, p.snd); invFun p := mk p.1 p.2; left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem equivProd_apply (p : CartesianLoop θ) : equivProd θ p = (p.fst, p.snd) := rfl
@[simp] theorem equivProd_symm_apply (p : F × A) : (equivProd θ).symm p = mk p.1 p.2 := rfl

instance instDecidableEq [DecidableEq F] [DecidableEq A] : DecidableEq (CartesianLoop θ) :=
  Equiv.decidableEq (equivProd θ)
instance instFinite [Finite F] [Finite A] : Finite (CartesianLoop θ) :=
  Finite.of_equiv (F × A) (equivProd θ).symm
instance instFintype [Fintype F] [Fintype A] : Fintype (CartesianLoop θ) :=
  Fintype.ofEquiv (F × A) (equivProd θ).symm

theorem fintypeCard [Fintype F] [Fintype A] :
    Fintype.card (CartesianLoop θ) = Fintype.card F * Fintype.card A := by
  rw [Fintype.card_congr (equivProd θ), Fintype.card_prod]
theorem natCard : Nat.card (CartesianLoop θ) = Nat.card F * Nat.card A := by
  rw [Nat.card_congr (equivProd θ), Nat.card_prod]

end Basic

section LoopAPI
open Loop in
section
variable {F : Type u} {A : Type v} [Loop F] [AddCommGroup A] (θ : NormCocycle F A)

/-- Canonical loop structure on `CartesianLoop θ`. -/
@[instance_reducible]
instance instLoop : Loop (CartesianLoop θ) :=
  CartesianExt.loopOfAction (isRightLoopAction_trivialRightAction F A) θ.isNormalizedFactorSet

@[simp, grind =] theorem one_fst : (1 : CartesianLoop θ).fst = 1 :=
  CartesianExt.one_fst (isRightLoopAction_trivialRightAction F A) θ.isNormalizedFactorSet
@[simp, grind =] theorem one_snd : (1 : CartesianLoop θ).snd = 0 :=
  CartesianExt.one_snd (isRightLoopAction_trivialRightAction F A) θ.isNormalizedFactorSet
@[simp, grind =] theorem mul_fst (p q : CartesianLoop θ) : (p * q).fst = p.fst * q.fst :=
  CartesianExt.mul_fst (isRightLoopAction_trivialRightAction F A) θ.isNormalizedFactorSet p q
@[simp, grind =] theorem mul_snd (p q : CartesianLoop θ) :
    (p * q).snd = p.snd + q.snd + θ (p.fst, q.fst) := by
  have h : (p * q).snd = θ (p.fst, q.fst) + p.snd + q.snd := by
    have h0 := CartesianExt.mul_snd (isRightLoopAction_trivialRightAction F A)
      θ.isNormalizedFactorSet p q
    rwa [trivialRightAction_apply] at h0
  rw [h]; abel

/-- Canonical central inclusion `Multiplicative A →* CartesianLoop θ`. -/
def inl : Multiplicative A →* CartesianLoop θ :=
  CartesianExt.inl (isRightLoopAction_trivialRightAction F A) θ.isNormalizedFactorSet
/-- Canonical quotient projection `CartesianLoop θ →* F`. -/
def proj : CartesianLoop θ →* F :=
  CartesianExt.proj (isRightLoopAction_trivialRightAction F A) θ.isNormalizedFactorSet
/-- Canonical normalized section `F → CartesianLoop θ`, `x ↦ (x, 0)`. -/
def sec (x : F) : CartesianLoop θ := mk x 0

theorem sec_def (x : F) : sec θ x = mk x 0 := rfl

@[simp, grind =] theorem inl_apply (k : Multiplicative A) :
    inl θ k = mk 1 (Multiplicative.toAdd k) :=
  CartesianExt.inl_apply (isRightLoopAction_trivialRightAction F A) θ.isNormalizedFactorSet k
@[simp, grind =] theorem proj_apply (p : CartesianLoop θ) : proj θ p = p.fst :=
  CartesianExt.proj_apply (isRightLoopAction_trivialRightAction F A) θ.isNormalizedFactorSet p
@[simp, grind =] theorem sec_fst (x : F) : (sec θ x).fst = x := rfl
@[simp, grind =] theorem sec_snd (x : F) : (sec θ x).snd = 0 := rfl

/-- The central subloop `1 × A = {(1, a) | a ∈ A}` inside `CartesianLoop θ`. -/
def centerSubloop : Set (CartesianLoop θ) := {p : CartesianLoop θ | p.fst = 1}

@[simp, grind =] theorem mem_centerSubloop_iff {p : CartesianLoop θ} :
    p ∈ centerSubloop θ ↔ p.fst = 1 := Iff.rfl

theorem range_inl_eq_centerSubloop : Set.range (inl θ) = centerSubloop θ := by
  ext p
  simp only [Set.mem_range, inl_apply, mem_centerSubloop_iff]
  refine ⟨by rintro ⟨k, rfl⟩; rfl, fun hp ↦ ⟨Multiplicative.ofAdd p.snd, ext hp.symm rfl⟩⟩

/-- `(CartesianLoop.inl θ, CartesianLoop.proj θ)` is a nuclear loop extension. -/
theorem isNuclearExtension : IsNuclearExtension (inl θ) (proj θ) :=
  CartesianExt.isNuclearExtension (isRightLoopAction_trivialRightAction F A)
    θ.isNormalizedFactorSet

/-- Every element `(1, a)` lies in `Loop.center (CartesianLoop θ)`. -/
theorem inl_mem_center (a : A) : mk (θ := θ) 1 a ∈ center (CartesianLoop θ) :=
  CartesianExt.inl_mem_center_trivialAction θ.isNormalizedFactorSet a

/-- `centerSubloop θ` is contained in `Loop.center (CartesianLoop θ)`. -/
theorem centerSubloop_subset_center : centerSubloop θ ⊆ center (CartesianLoop θ) := by
  intro p hp
  rw [mem_centerSubloop_iff] at hp
  rw [ext (p := p) (q := mk 1 p.snd) hp rfl]
  exact inl_mem_center θ p.snd

/-- `centerSubloop θ` is a subloop of `CartesianLoop θ`. -/
theorem isSubloop_centerSubloop : IsSubloop (centerSubloop θ) := by
  rw [← range_inl_eq_centerSubloop]; exact isSubloop_range (inl θ)

/-- `centerSubloop θ` is a normal subloop of `CartesianLoop θ`. -/
theorem isNormalSubloop_centerSubloop : IsNormalSubloop (centerSubloop θ) :=
  isNormalSubloop_of_subset_center (isSubloop_centerSubloop θ) (centerSubloop_subset_center θ)

/-- Multiplicative equivalence `Multiplicative A ≃* centerSubloop θ`. -/
def centerSubloopEquiv :
    let _ := subloopLoop (CartesianLoop θ) (isSubloop_centerSubloop θ)
    Multiplicative A ≃* centerSubloop θ :=
  let _ := subloopLoop (CartesianLoop θ) (isSubloop_centerSubloop θ)
  { toFun := fun k ↦ ⟨inl θ k, (range_inl_eq_centerSubloop θ) ▸ ⟨k, rfl⟩⟩
    invFun := fun p ↦ Multiplicative.ofAdd p.1.snd
    left_inv := fun k ↦ by simp
    right_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (ext (by simpa using hp.symm) rfl)
    map_mul' := fun k₁ k₂ ↦ Subtype.ext (map_mul (inl θ) k₁ k₂) }

/-- Quotient loop isomorphism `CartesianLoop θ / centerSubloop θ ≃* F`. -/
def quotientEquiv : Loop.Quotient (centerSubloop θ) (isNormalSubloop_centerSubloop θ) ≃* F :=
  let hN := isNormalSubloop_centerSubloop θ
  let φ : Loop.Quotient (centerSubloop θ) hN →* F :=
    Loop.Quotient.lift hN (proj θ) fun p hp ↦ by rwa [proj_apply, ← mem_centerSubloop_iff]
  let ψ : F →* Loop.Quotient (centerSubloop θ) hN :=
    { toFun := fun x ↦ Loop.Quotient.mk' hN (sec θ x)
      map_one' := rfl
      map_mul' := fun x y ↦ by
        rw [← map_mul, Loop.Quotient.mk'_eq_mk'_iff, mem_centerSubloop_iff]
        apply Quasigroup.mul_left_cancel (x := (sec θ (x * y)).fst)
        rw [← mul_fst, Quasigroup.mul_ldiv_cancel, mul_fst, sec_fst, sec_fst, sec_fst, mul_one] }
  { toFun := φ
    invFun := ψ
    left_inv := Loop.Quotient.ind hN fun p ↦ by
      change Loop.Quotient.mk' hN (sec θ (proj θ p)) = Loop.Quotient.mk' hN p
      rw [Loop.Quotient.mk'_eq_mk'_iff, mem_centerSubloop_iff]
      apply Quasigroup.mul_left_cancel (x := (sec θ (proj θ p)).fst)
      rw [← mul_fst, Quasigroup.mul_ldiv_cancel, sec_fst, proj_apply, mul_one]
    right_inv := fun x ↦ by change proj θ (sec θ x) = x; simp
    map_mul' := map_mul φ }

@[simp] theorem quotientEquiv_mk' (p : CartesianLoop θ) :
    quotientEquiv θ (Loop.Quotient.mk' (isNormalSubloop_centerSubloop θ) p) = p.fst := rfl

/-- Characterization of `Loop.center (CartesianLoop θ)`. -/
theorem mem_center_iff (z : F) (a : A) :
    mk (θ := θ) z a ∈ center (CartesianLoop θ) ↔
      z ∈ center F ∧
      (∀ x : F, θ (z, x) = θ (x, z)) ∧
      (∀ x y : F, θ (x, y) + θ (x * y, z) = θ (y, z) + θ (x, y * z)) ∧
      (∀ x y : F, θ (x, z) + θ (x * z, y) = θ (z, y) + θ (x, z * y)) ∧
      (∀ x y : F, θ (z, x) + θ (z * x, y) = θ (x, y) + θ (z, x * y)) :=
  CartesianExt.mem_center_trivialAction_iff θ.isNormalizedFactorSet z a

/-- Characterization of `Loop.centerTorsionSet (CartesianLoop θ) p` when `p` annihilates `A`. -/
theorem mem_centerTorsionSet_iff {p : ℕ} (hpA : ∀ a : A, p • a = 0) (z : F) (a : A) :
    mk (θ := θ) z a ∈ centerTorsionSet (CartesianLoop θ) p ↔
      z ∈ centerTorsionSet F p ∧
      (∀ x : F, θ (z, x) = θ (x, z)) ∧
      (∀ x y : F, θ (x, y) + θ (x * y, z) = θ (y, z) + θ (x, y * z)) ∧
      (∀ x y : F, θ (x, z) + θ (x * z, y) = θ (z, y) + θ (x, z * y)) ∧
      (∀ x y : F, θ (z, x) + θ (z * x, y) = θ (x, y) + θ (z, x * y)) ∧
      ∑ i ∈ Finset.range p, θ (powLeft F z i, z) = 0 :=
  CartesianExt.mem_centerTorsionSet_trivialAction_iff θ.isNormalizedFactorSet hpA z a

/-- Formula for left-associated powers of `sec θ z` in `CartesianLoop θ`. -/
theorem sec_powLeft (z : F) (k : ℕ) :
    powLeft (CartesianLoop θ) (sec θ z) k =
      mk (powLeft F z k) (∑ i ∈ Finset.range k, θ (powLeft F z i, z)) :=
  CartesianExt.sec_powLeft_trivialAction θ.isNormalizedFactorSet z k

end
end LoopAPI

end CartesianLoop

section PropCocycles

/-- Forward direction of the cocycle extension theorem: for every normalized cocycle
`θ : NormCocycle F A`, `CartesianLoop θ` is a loop with central subloop `1 × A` isomorphic to
`Multiplicative A` and quotient isomorphic to `F`. -/
theorem prop_cocycles_forward {F : Type u} {A : Type v} [Loop F] [AddCommGroup A]
    (θ : NormCocycle F A) :
    CartesianLoop.centerSubloop θ ⊆ Loop.center (CartesianLoop θ) ∧
    (let _ := Loop.subloopLoop (CartesianLoop θ) (CartesianLoop.isSubloop_centerSubloop θ)
     Nonempty (Multiplicative A ≃* CartesianLoop.centerSubloop θ)) ∧
    Nonempty
      (Loop.Quotient (CartesianLoop.centerSubloop θ)
        (CartesianLoop.isNormalSubloop_centerSubloop θ) ≃* F) :=
  ⟨CartesianLoop.centerSubloop_subset_center θ,
   ⟨CartesianLoop.centerSubloopEquiv θ⟩,
   ⟨CartesianLoop.quotientEquiv θ⟩⟩

/-- Canonical commutative group structure on a subloop `K ⊆ Loop.center L`. -/
@[instance_reducible]
def subloopCenterCommGroup {L : Type*} [Loop L] {K : Set L} (hsub : Loop.IsSubloop K)
    (hK : K ⊆ Loop.center L) : CommGroup K where
  __ := Loop.subloopNucleusGroup L hsub (fun _ hx ↦ (hK hx).1)
  mul_comm a b := Subtype.ext ((hK a.2).2 b.1)

/-- Strong converse of the cocycle extension theorem: given any loop `L` with a central subloop
`K ⊆ Loop.center L`, an isomorphism `eK : Multiplicative A ≃* K`, and a quotient isomorphism
`eQ : L / K ≃* F`, there exists a normalized cocycle `θ : NormCocycle F A` and a loop isomorphism
`φ : L ≃* CartesianLoop θ` carrying `K` onto `1 × A`. -/
theorem exists_cartesianLoop_iso_of_quotientEquiv {L : Type w} {F : Type u} {A : Type v}
    [Loop L] [Loop F] [AddCommGroup A] {K : Set L} (hsub : Loop.IsSubloop K)
    (hK : K ⊆ Loop.center L)
    (eK : let _ := Loop.subloopLoop L hsub; Multiplicative A ≃* K)
    (eQ : Loop.Quotient K (Loop.isNormalSubloop_of_subset_center hsub hK) ≃* F) :
    ∃ (θ : NormCocycle F A) (φ : L ≃* CartesianLoop θ),
      φ '' K = CartesianLoop.centerSubloop θ := by
  let hN := Loop.isNormalSubloop_of_subset_center hsub hK
  let _ := Loop.subloopLoop L hsub
  let i : Multiplicative A →* L :=
    { toFun := fun k ↦ (eK k).1, map_one' := congrArg Subtype.val (map_one eK),
      map_mul' := fun k₁ k₂ ↦ congrArg Subtype.val (map_mul eK k₁ k₂) }
  let p : L →* F := eQ.toMonoidHom.comp (Loop.Quotient.mk' hN)
  have hi_inj : Function.Injective i := fun _ _ h ↦ eK.injective (Subtype.ext h)
  have hp_surj : Function.Surjective p := eQ.surjective.comp (Loop.Quotient.mk'_surjective hN)
  have hrange : Set.range i = K := by
    ext x
    refine ⟨by rintro ⟨k, rfl⟩; exact (eK k).2, fun hx ↦ ⟨eK.symm ⟨x, hx⟩, ?_⟩⟩
    change (eK (eK.symm ⟨x, hx⟩)).1 = x; rw [eK.apply_symm_apply]
  have hker : {x : L | p x = 1} = K := by
    ext x
    change eQ (Loop.Quotient.mk' hN x) = 1 ↔ x ∈ K
    rw [← map_one eQ, eQ.apply_eq_iff_eq, Loop.Quotient.mk'_eq_one_iff]
  have hext : Loop.IsExtension i p := ⟨hi_inj, hp_surj, hrange.trans hker.symm⟩
  have hnuc : Loop.IsNuclearExtension i p := ⟨hext, fun x hx ↦ (hK (hrange ▸ hx)).1⟩
  obtain ⟨s, hs⟩ := Loop.exists_normalizedSection hp_surj
  let θ : NormCocycle F A :=
    { toFun := Loop.addSectionFactorSet hext hs
      map_one_left' := Loop.addSectionFactorSet_one_left hext hs
      map_one_right' := Loop.addSectionFactorSet_one_right hext hs }
  have htriv : Loop.addNuclearAction hnuc = Loop.trivialRightAction F A :=
    Loop.addNuclearAction_eq_of_conj_eq hnuc fun e z ↦ by
      have hzK : i (Multiplicative.ofAdd z) ∈ K := hrange ▸ ⟨Multiplicative.ofAdd z, rfl⟩
      rw [(hK hzK).2 e, Loop.trivialRightAction_apply]
  let ψ : CartesianLoop θ →* L :=
    { toFun := fun q ↦ s q.fst * i (Multiplicative.ofAdd q.snd)
      map_one' := by
        rw [CartesianLoop.one_fst, CartesianLoop.one_snd, hs.map_one, one_mul, ofAdd_zero,
          map_one i]
      map_mul' := fun q₁ q₂ ↦ by
        rw [CartesianLoop.mul_fst, CartesianLoop.mul_snd]
        have hmul := Loop.nuclear_section_mul_inl_mul hnuc hs q₁.fst q₂.fst q₁.snd q₂.snd
        rw [htriv, Loop.trivialRightAction_apply] at hmul
        have hθ : θ (q₁.fst, q₂.fst) =
            Loop.addSectionFactorSet hnuc.1 hs (q₁.fst, q₂.fst) := rfl
        change s (q₁.fst * q₂.fst) *
            i (Multiplicative.ofAdd (q₁.snd + q₂.snd + θ (q₁.fst, q₂.fst))) =
          (s q₁.fst * i (Multiplicative.ofAdd q₁.snd)) *
            (s q₂.fst * i (Multiplicative.ofAdd q₂.snd))
        rw [hθ, hmul]; congr 2; abel_nf }
  have h_inl : ∀ k : Multiplicative A, ψ (CartesianLoop.inl θ k) = i k := fun k ↦ by
    change s (CartesianLoop.inl θ k).fst *
      i (Multiplicative.ofAdd (CartesianLoop.inl θ k).snd) = i k
    rw [CartesianLoop.inl_apply, CartesianLoop.mk_fst, CartesianLoop.mk_snd, hs.map_one, one_mul,
      ofAdd_toAdd]
  have hbij : Function.Bijective ψ :=
    Loop.bijective_of_comp_inl_of_proj_comp (CartesianLoop.isNuclearExtension θ).1 hext ψ h_inl
      fun q ↦ by
        change p (s q.fst * i (Multiplicative.ofAdd q.snd)) = CartesianLoop.proj θ q
        rw [map_mul, hs.proj_apply, hext.proj_inl, mul_one, CartesianLoop.proj_apply]
  let φ : L ≃* CartesianLoop θ := (MulEquiv.ofBijective ψ hbij).symm
  have h_phi : ∀ k : Multiplicative A, φ (i k) = CartesianLoop.inl θ k := fun k ↦
    φ.symm.injective (by rw [MulEquiv.symm_apply_apply]; exact (h_inl k).symm)
  refine ⟨θ, φ, ?_⟩
  rw [← hrange, ← CartesianLoop.range_inl_eq_centerSubloop]
  ext q
  exact ⟨by rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, (h_phi k).symm⟩,
    by rintro ⟨k, rfl⟩; exact ⟨i k, ⟨k, rfl⟩, h_phi k⟩⟩

/-- Converse direction of the cocycle extension theorem: if `L` is a loop with central subloop
`K ⊆ Loop.center L` isomorphic to `Multiplicative A`, then `L ≃* CartesianLoop θ` for some
`θ : NormCocycle (L / K) A` carrying `K` onto `1 × A`. -/
theorem prop_cocycles_converse {L : Type*} {A : Type*} [Loop L] [AddCommGroup A]
    {K : Set L} (hsub : Loop.IsSubloop K) (hK : K ⊆ Loop.center L)
    (eK : let _ := Loop.subloopLoop L hsub; Multiplicative A ≃* K) :
    ∃ (θ : NormCocycle (Loop.Quotient K (Loop.isNormalSubloop_of_subset_center hsub hK)) A)
      (φ : L ≃* CartesianLoop θ), φ '' K = CartesianLoop.centerSubloop θ :=
  exists_cartesianLoop_iso_of_quotientEquiv hsub hK eK (MulEquiv.refl _)

/-- Intrinsic form of the converse cocycle theorem using the canonical abelian group `Additive K`
on any central subloop `K ⊆ Loop.center L`. -/
theorem prop_cocycles_converse_of_subloop {L : Type*} [Loop L] {K : Set L}
    (hsub : Loop.IsSubloop K) (hK : K ⊆ Loop.center L) :
    let _ := subloopCenterCommGroup hsub hK
    ∃ (θ : NormCocycle (Loop.Quotient K (Loop.isNormalSubloop_of_subset_center hsub hK))
        (Additive K)) (φ : L ≃* CartesianLoop θ), φ '' K = CartesianLoop.centerSubloop θ := by
  let _ := subloopCenterCommGroup hsub hK
  let eK : @MulEquiv (Multiplicative (Additive K)) K _ (Loop.subloopLoop L hsub).toMul :=
    { toFun := fun k ↦ Additive.toMul (Multiplicative.toAdd k),
      invFun := fun k ↦ Multiplicative.ofAdd (Additive.ofMul k),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  exact prop_cocycles_converse hsub hK eK

end PropCocycles

/-! ### The Affine Automorphism Group `Aut*(F, A)` and its Right Actions -/

/-- The affine automorphism group `\mathrm{Aut}^*(F, A)` consisting of triples `(α, β, τ)` with
`α ∈ \mathrm{Aut}(F)`, `β ∈ \mathrm{Aut}(A)`, and `τ ∈ \mathrm{Map}_0(F, A)`. -/
@[ext]
structure AutStar (F : Type*) (A : Type*) [Mul F] [One F] [Add A] [Zero A] where
  /-- Loop automorphism component `α ∈ \mathrm{Aut}(F)`. -/
  alpha : MulAut F
  /-- Additive group automorphism component `β ∈ \mathrm{Aut}(A)`. -/
  beta : AddAut A
  /-- Normalized translation map `τ : F → A` with `τ 1 = 0`. -/
  tau : MapZero F A

namespace AutStar

section Group
variable {F : Type*} {A : Type*} [MulOneClass F] [AddCommGroup A]

/-- Underlying product equivalence `AutStar F A ≃ MulAut F × AddAut A × MapZero F A`. -/
def equivProd : AutStar F A ≃ MulAut F × AddAut A × MapZero F A where
  toFun g := (g.alpha, g.beta, g.tau)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEq [DecidableEq F] [Fintype F] [DecidableEq A] [Fintype A] :
    DecidableEq (AutStar F A) :=
  let _ : DecidableEq (MulAut F) :=
    fun a b ↦ decidable_of_iff ((a : F → F) = b) DFunLike.coe_injective.eq_iff
  let _ : DecidableEq (AddAut A) :=
    fun a b ↦ decidable_of_iff ((a : A → A) = b) DFunLike.coe_injective.eq_iff
  Equiv.decidableEq equivProd

instance instFinite [Finite F] [Finite A] : Finite (AutStar F A) :=
  let _ : Finite (MulAut F) :=
    Finite.of_injective (fun α : MulAut F ↦ (α : F → F)) DFunLike.coe_injective
  let _ : Finite (AddAut A) :=
    Finite.of_injective (fun β : AddAut A ↦ (β : A → A)) DFunLike.coe_injective
  Finite.of_equiv _ equivProd.symm

instance instFintype [DecidableEq F] [Fintype F] [DecidableEq A] [Fintype A] :
    Fintype (AutStar F A) := Fintype.ofEquiv _ equivProd.symm

/-- Group structure on `AutStar F A` with right-action-compatible block multiplication
`(α, β, τ)(α', β', τ') = (α ⬝ α', β ⬝ β', α τ' + τ β')`, where `(α ⬝ α')(x) = α'(α(x))`,
`(β ⬝ β')(a) = β'(β(a))`, `(α τ')(x) = τ'(α(x))`, and `(τ β')(x) = β'(τ(x))`. -/
instance instGroup : Group (AutStar F A) where
  one := ⟨1, 0, 0⟩
  mul g g' :=
    { alpha := g.alpha.trans g'.alpha, beta := g.beta.trans g'.beta,
      tau := ⟨fun x ↦ g'.tau (g.alpha x) + g'.beta (g.tau x), by simp⟩ }
  inv g :=
    { alpha := g.alpha⁻¹, beta := -g.beta,
      tau := ⟨fun x ↦ -(g.beta.symm (g.tau (g.alpha.symm x))), by simp⟩ }
  mul_assoc g₁ g₂ g₃ := by
    apply AutStar.ext <;> [rfl; rfl; ext x]
    change g₃.tau (g₂.alpha (g₁.alpha x)) +
        g₃.beta (g₂.tau (g₁.alpha x) + g₂.beta (g₁.tau x)) =
      (g₃.tau (g₂.alpha (g₁.alpha x)) + g₃.beta (g₂.tau (g₁.alpha x))) +
        g₃.beta (g₂.beta (g₁.tau x))
    rw [map_add, add_assoc]
  one_mul g := by
    apply AutStar.ext <;> [exact rfl; exact rfl; ext x]
    change g.tau ((1 : MulAut F) x) + g.beta ((0 : MapZero F A) x) = g.tau x; simp
  mul_one g := by
    apply AutStar.ext <;> [exact rfl; exact rfl; ext x]
    change (0 : MapZero F A) (g.alpha x) + (0 : AddAut A) (g.tau x) = g.tau x; simp
  inv_mul_cancel g := by
    apply AutStar.ext
    · exact MulEquiv.symm_trans_self g.alpha
    · exact AddEquiv.symm_trans_self g.beta
    · ext x
      change g.tau (g.alpha.symm x) + g.beta (-(g.beta.symm (g.tau (g.alpha.symm x)))) = 0
      rw [map_neg, AddEquiv.apply_symm_apply, add_neg_cancel]

@[simp] theorem one_alpha : (1 : AutStar F A).alpha = 1 := rfl
@[simp] theorem one_beta : (1 : AutStar F A).beta = 0 := rfl
@[simp] theorem one_tau : (1 : AutStar F A).tau = 0 := rfl
theorem mul_alpha (g g' : AutStar F A) : (g * g').alpha = g.alpha.trans g'.alpha := rfl
theorem mul_beta (g g' : AutStar F A) : (g * g').beta = g.beta.trans g'.beta := rfl
@[simp] theorem mul_alpha_apply (g g' : AutStar F A) (x : F) :
    (g * g').alpha x = g'.alpha (g.alpha x) := rfl
@[simp] theorem mul_beta_apply (g g' : AutStar F A) (a : A) :
    (g * g').beta a = g'.beta (g.beta a) := rfl
@[simp] theorem mul_tau_apply (g g' : AutStar F A) (x : F) :
    (g * g').tau x = g'.tau (g.alpha x) + g'.beta (g.tau x) := rfl
theorem inv_alpha (g : AutStar F A) : g⁻¹.alpha = g.alpha.symm := rfl
theorem inv_beta (g : AutStar F A) : g⁻¹.beta = -g.beta := rfl
@[simp] theorem inv_alpha_apply (g : AutStar F A) (x : F) : g⁻¹.alpha x = g.alpha.symm x := rfl
@[simp] theorem inv_beta_apply (g : AutStar F A) (a : A) : g⁻¹.beta a = g.beta.symm a := rfl
@[simp] theorem inv_tau_apply (g : AutStar F A) (x : F) :
    g⁻¹.tau x = -(g.beta.symm (g.tau (g.alpha.symm x))) := rfl

/-- Embed a translation map `τ : MapZero F A` as `(1, 0, τ) : AutStar F A`. -/
def ofTau (τ : MapZero F A) : AutStar F A := ⟨1, 0, τ⟩

@[simp] theorem ofTau_alpha (τ : MapZero F A) : (ofTau τ).alpha = 1 := rfl
@[simp] theorem ofTau_beta (τ : MapZero F A) : (ofTau τ).beta = 0 := rfl
@[simp] theorem ofTau_tau (τ : MapZero F A) : (ofTau τ).tau = τ := rfl

end Group

section PairAction
variable {F : Type*} {A : Type*} [MulOneClass F] [AddCommGroup A]

/-- Right action of `AutStar F A` on `F × A`:
`(x, a)^{(α, β, τ)} = (x^α, a^β + τ(x))`. -/
def actPair (g : AutStar F A) (p : F × A) : F × A :=
  (g.alpha p.1, g.beta p.2 + g.tau p.1)

@[simp, grind =] theorem actPair_apply (g : AutStar F A) (x : F) (a : A) :
    actPair g (x, a) = (g.alpha x, g.beta a + g.tau x) := rfl

/-- Identity element acts trivially on `F × A`. -/
theorem actPair_one (p : F × A) : actPair (1 : AutStar F A) p = p := by
  simp [actPair]

/-- Right group-action compatibility on `F × A`:
`actPair (g * g') p = actPair g' (actPair g p)`. -/
theorem actPair_mul (g g' : AutStar F A) (p : F × A) :
    actPair (g * g') p = actPair g' (actPair g p) := by
  rcases p with ⟨x, a⟩
  simp only [actPair_apply, mul_alpha_apply, mul_beta_apply, mul_tau_apply, map_add]
  ext <;> [rfl; abel_nf]

/-- `MulAction (AutStar F A)ᵐᵒᵖ (F × A)` instance realizing `actPair` as a right group action
(`p <• g = actPair g p`). -/
instance instMulActionOppositeProd : MulAction (AutStar F A)ᵐᵒᵖ (F × A) where
  smul g p := actPair g.unop p
  one_smul p := actPair_one p
  mul_smul g₁ g₂ p := actPair_mul g₂.unop g₁.unop p

section
open scoped RightActions

@[simp] theorem op_smul_prod (p : F × A) (g : AutStar F A) : p <• g = actPair g p := rfl

end

end PairAction

section CocycleAction
variable {F : Type*} {A : Type*} [MulOneClass F] [AddCommGroup A]

/-- Linear right action of `(α, β) ∈ \mathrm{Aut}(F) × \mathrm{Aut}(A)` on normalized cocycles:
`\theta^{(α, β)}(x, y) = β(\theta(α⁻¹ x, α⁻¹ y))`. -/
def actLinearCocycle (α : MulAut F) (β : AddAut A) (θ : NormCocycle F A) :
    NormCocycle F A where
  toFun p := β (θ (α.symm p.1, α.symm p.2))
  map_one_left' x := by rw [map_one, θ.map_one_left, map_zero]
  map_one_right' x := by rw [map_one, θ.map_one_right, map_zero]

@[simp, grind =] theorem actLinearCocycle_apply (α : MulAut F) (β : AddAut A)
    (θ : NormCocycle F A) (x y : F) :
    actLinearCocycle α β θ (x, y) = β (θ (α.symm x, α.symm y)) := rfl

/-- `actLinearCocycle α β` is an additive group automorphism of `NormCocycle F A`. -/
def actLinearCocycleAddEquiv (α : MulAut F) (β : AddAut A) :
    NormCocycle F A ≃+ NormCocycle F A where
  toFun := actLinearCocycle α β
  invFun := actLinearCocycle α.symm β.symm
  left_inv θ := NormCocycle.ext_curry fun x y ↦ by simp
  right_inv θ := NormCocycle.ext_curry fun x y ↦ by simp
  map_add' θ₁ θ₂ := NormCocycle.ext_curry fun x y ↦ by simp

/-- Affine right action of `AutStar F A` on `NormCocycle F A`:
`θ^{(α, β, τ)}(x, y) = β(θ(α⁻¹ x, α⁻¹ y)) + τ(α⁻¹(x * y)) - τ(α⁻¹ x) - τ(α⁻¹ y)`. -/
def actCocycle (g : AutStar F A) (θ : NormCocycle F A) : NormCocycle F A where
  toFun p :=
    g.beta (θ (g.alpha.symm p.1, g.alpha.symm p.2)) +
      g.tau (g.alpha.symm (p.1 * p.2)) - g.tau (g.alpha.symm p.1) - g.tau (g.alpha.symm p.2)
  map_one_left' x := by
    rw [one_mul, map_one, θ.map_one_left, map_zero, g.tau.map_one, zero_add, sub_zero, sub_self]
  map_one_right' x := by
    rw [mul_one, map_one, θ.map_one_right, map_zero, g.tau.map_one, zero_add, sub_self, sub_zero]

@[simp, grind =] theorem actCocycle_apply (g : AutStar F A) (θ : NormCocycle F A) (x y : F) :
    actCocycle g θ (x, y) =
      g.beta (θ (g.alpha.symm x, g.alpha.symm y)) +
        g.tau (g.alpha.symm (x * y)) - g.tau (g.alpha.symm x) - g.tau (g.alpha.symm y) := rfl

/-- Decomposition of the affine action into its linear part plus the twisted coboundary:
`θ^{(α, β, τ)} = θ^{(α, β)} + (\partial \tau)^\alpha`. -/
theorem actCocycle_eq_actLinearCocycle_add (g : AutStar F A) (θ : NormCocycle F A) :
    actCocycle g θ =
      actLinearCocycle g.alpha g.beta θ + actLinearCocycle g.alpha 0 (coboundaryMap F A g.tau) := by
  refine NormCocycle.ext_curry fun x y ↦ ?_
  simp only [actCocycle_apply, NormCocycle.add_apply, actLinearCocycle_apply, AddAut.zero_apply,
    coboundaryMap_apply, ← map_mul g.alpha.symm]
  abel

/-- `actCocycle g` preserves integer affine combinations (`∑ i ∈ s, k i = 1`). -/
theorem actCocycle_affineCombination_finset (g : AutStar F A) {ι : Type*} (s : Finset ι)
    (k : ι → ℤ) (θ : ι → NormCocycle F A) (hk : ∑ i ∈ s, k i = 1) :
    actCocycle g (∑ i ∈ s, k i • θ i) = ∑ i ∈ s, k i • actCocycle g (θ i) := by
  let L := actLinearCocycleAddEquiv g.alpha g.beta
  let b := actLinearCocycle g.alpha 0 (coboundaryMap F A g.tau)
  calc actCocycle g (∑ i ∈ s, k i • θ i)
      = L (∑ i ∈ s, k i • θ i) + b := actCocycle_eq_actLinearCocycle_add g _
    _ = (∑ i ∈ s, k i • L (θ i)) + (∑ i ∈ s, k i) • b := by
        rw [hk, one_zsmul, map_sum]; simp [map_zsmul]
    _ = ∑ i ∈ s, (k i • L (θ i) + k i • b) := by
        rw [Finset.sum_add_distrib, Finset.sum_smul]
    _ = ∑ i ∈ s, k i • actCocycle g (θ i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [actCocycle_eq_actLinearCocycle_add g (θ i), smul_add]; rfl

/-- `actCocycle g` preserves `Fin m`-indexed integer affine combinations (`∑ i, k i = 1`). -/
theorem actCocycle_affineCombination (g : AutStar F A) {m : ℕ} (k : Fin m → ℤ)
    (θ : Fin m → NormCocycle F A) (hk : ∑ i : Fin m, k i = 1) :
    actCocycle g (∑ i : Fin m, k i • θ i) = ∑ i : Fin m, k i • actCocycle g (θ i) :=
  actCocycle_affineCombination_finset g Finset.univ k θ hk

/-- `actCocycle g` preserves `(ZMod p)`-affine combinations (`∑ i, k i = 1`) whenever `A` is a
`(ZMod p)`-module. -/
theorem actCocycle_zmod_affineCombination {p : ℕ} [Module (ZMod p) A] (g : AutStar F A)
    {m : ℕ} (k : Fin m → ZMod p) (θ : Fin m → NormCocycle F A) (hk : ∑ i : Fin m, k i = 1) :
    actCocycle g (∑ i : Fin m, k i • θ i) = ∑ i : Fin m, k i • actCocycle g (θ i) := by
  let L := (actLinearCocycleAddEquiv g.alpha g.beta).toAddMonoidHom.toZModLinearMap p
  let b := actLinearCocycle g.alpha 0 (coboundaryMap F A g.tau)
  calc actCocycle g (∑ i : Fin m, k i • θ i)
      = L (∑ i : Fin m, k i • θ i) + b := actCocycle_eq_actLinearCocycle_add g _
    _ = (∑ i : Fin m, k i • L (θ i)) + (∑ i : Fin m, k i) • b := by
        rw [hk, one_smul (ZMod p), map_sum]; simp [map_smul]
    _ = ∑ i : Fin m, (k i • L (θ i) + k i • b) := by
        simp only [Finset.sum_add_distrib, Finset.sum_smul]
    _ = ∑ i : Fin m, k i • actCocycle g (θ i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [L, b]
        rw [actCocycle_eq_actLinearCocycle_add g (θ i), smul_add]; rfl

/-- The identity element of `AutStar F A` acts trivially on `NormCocycle F A`. -/
theorem actCocycle_one (θ : NormCocycle F A) : actCocycle (1 : AutStar F A) θ = θ := by
  refine NormCocycle.ext_curry fun x y ↦ ?_
  have h1 : ∀ z : F, (1 : MulAut F).symm z = z := fun _ ↦ rfl
  simp [actCocycle_apply, h1]

/-- Right group-action compatibility on `NormCocycle F A`:
`actCocycle (g * h) θ = actCocycle h (actCocycle g θ)`. -/
theorem actCocycle_mul (g h : AutStar F A) (θ : NormCocycle F A) :
    actCocycle (g * h) θ = actCocycle h (actCocycle g θ) := by
  refine NormCocycle.ext_curry fun x y ↦ ?_
  simp only [actCocycle_apply, mul_alpha, mul_beta, mul_tau_apply, MulEquiv.symm_trans_apply,
    AddEquiv.trans_apply, MulEquiv.apply_symm_apply, map_mul h.alpha.symm, map_add, map_sub]
  abel

/-- `MulAction (AutStar F A)ᵐᵒᵖ (NormCocycle F A)` instance realizing `actCocycle` as a right
group action (`θ <• g = actCocycle g θ`). -/
instance instMulActionOppositeNormCocycle : MulAction (AutStar F A)ᵐᵒᵖ (NormCocycle F A) where
  smul g θ := actCocycle g.unop θ
  one_smul θ := actCocycle_one θ
  mul_smul g₁ g₂ θ := actCocycle_mul g₂.unop g₁.unop θ

section
open scoped RightActions
@[simp] theorem op_smul_normCocycle (θ : NormCocycle F A) (g : AutStar F A) :
    θ <• g = actCocycle g θ := rfl
end

end CocycleAction

end AutStar

/-! ### Isomorphisms of Extensions Induced by `Aut*(F, A)` (`lemma:1`, `lemma:2`) -/

section IsoExtension
variable {F : Type u} {A : Type v} [Loop F] [AddCommGroup A]

/-- Every element `g = (α, β, τ) ∈ \mathrm{Aut}^*(F, A)` induces a loop isomorphism
`X(F, A, θ) ≃* X(F, A, θ^g)` sending `(x, a)` to `(x^α, a^β + τ(x))`. -/
def isoOfAutStar (g : AutStar F A) (θ : NormCocycle F A) :
    CartesianLoop θ ≃* CartesianLoop (AutStar.actCocycle g θ) where
  toFun p := CartesianLoop.mk (g.alpha p.fst) (g.beta p.snd + g.tau p.fst)
  invFun q := CartesianLoop.mk (g⁻¹.alpha q.fst) (g⁻¹.beta q.snd + g⁻¹.tau q.fst)
  left_inv p := by
    have hp := AutStar.actPair_mul g g⁻¹ (p.fst, p.snd)
    rw [mul_inv_cancel, AutStar.actPair_one] at hp
    exact CartesianLoop.ext (congrArg Prod.fst hp).symm (congrArg Prod.snd hp).symm
  right_inv q := by
    have hq := AutStar.actPair_mul g⁻¹ g (q.fst, q.snd)
    rw [inv_mul_cancel, AutStar.actPair_one] at hq
    exact CartesianLoop.ext (congrArg Prod.fst hq).symm (congrArg Prod.snd hq).symm
  map_mul' p q := by
    apply CartesianLoop.ext
    · simp [CartesianLoop.mul_fst, map_mul]
    · simp only [CartesianLoop.mk_fst, CartesianLoop.mk_snd, CartesianLoop.mul_fst,
        CartesianLoop.mul_snd, AutStar.actCocycle_apply, ← map_mul g.alpha,
        MulEquiv.symm_apply_apply, map_add]
      abel

@[simp] theorem isoOfAutStar_apply (g : AutStar F A) (θ : NormCocycle F A) (p : CartesianLoop θ) :
    isoOfAutStar g θ p = CartesianLoop.mk (g.alpha p.fst) (g.beta p.snd + g.tau p.fst) := rfl

@[simp] theorem isoOfAutStar_symm_apply (g : AutStar F A) (θ : NormCocycle F A)
    (q : CartesianLoop (AutStar.actCocycle g θ)) :
    (isoOfAutStar g θ).symm q =
      CartesianLoop.mk (g.alpha.symm q.fst) (g.beta.symm (q.snd - g.tau (g.alpha.symm q.fst))) := by
  apply CartesianLoop.ext
  · rfl
  · change g.beta.symm q.snd + -(g.beta.symm (g.tau (g.alpha.symm q.fst))) =
      g.beta.symm (q.snd - g.tau (g.alpha.symm q.fst))
    rw [map_sub, sub_eq_add_neg]

/-- `isoOfAutStar g θ` maps `centerSubloop θ` onto `centerSubloop (actCocycle g θ)`. -/
theorem isoOfAutStar_image_centerSubloop (g : AutStar F A) (θ : NormCocycle F A) :
    isoOfAutStar g θ '' CartesianLoop.centerSubloop θ =
      CartesianLoop.centerSubloop (AutStar.actCocycle g θ) := by
  ext q
  simp only [Set.mem_image, CartesianLoop.mem_centerSubloop_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩; change g.alpha p.fst = 1; rw [hp, map_one]
  · intro hq
    refine ⟨(isoOfAutStar g θ).symm q, ?_, (isoOfAutStar g θ).apply_symm_apply q⟩
    change g.alpha.symm q.fst = 1; rw [hq, map_one]

private lemma iso_center_fst_eq {θ μ : NormCocycle F A} (f : CartesianLoop θ ≃* CartesianLoop μ)
    (hf : f '' CartesianLoop.centerSubloop θ = CartesianLoop.centerSubloop μ) (a : A) :
    (f (CartesianLoop.mk 1 a)).fst = 1 := by
  have hm : f (CartesianLoop.mk 1 a) ∈ CartesianLoop.centerSubloop μ := by
    rw [← hf]; exact ⟨CartesianLoop.mk 1 a, rfl, rfl⟩
  exact hm

private lemma iso_apply_split {θ μ : NormCocycle F A} (f : CartesianLoop θ ≃* CartesianLoop μ)
    (hf : f '' CartesianLoop.centerSubloop θ = CartesianLoop.centerSubloop μ) (x : F) (a : A) :
    f (CartesianLoop.mk x a) = CartesianLoop.mk (f (CartesianLoop.mk x 0)).fst
      ((f (CartesianLoop.mk 1 a)).snd + (f (CartesianLoop.mk x 0)).snd) := by
  have hsplit : CartesianLoop.mk (θ := θ) x a = CartesianLoop.mk x 0 * CartesianLoop.mk 1 a := by
    apply CartesianLoop.ext <;> simp
  rw [hsplit, map_mul]
  apply CartesianLoop.ext
  · rw [CartesianLoop.mul_fst, iso_center_fst_eq f hf a, mul_one]; rfl
  · rw [CartesianLoop.mul_snd, iso_center_fst_eq f hf a, μ.map_one_right, add_zero, add_comm]; rfl

/-- Extract the unique affine automorphism `(α, β, τ) ∈ \mathrm{Aut}^*(F, A)` induced by a
loop isomorphism `f : X(F, A, θ) ≃* X(F, A, μ)` preserving `1 × A`. -/
def autStarOfIso {θ μ : NormCocycle F A} (f : CartesianLoop θ ≃* CartesianLoop μ)
    (hf : f '' CartesianLoop.centerSubloop θ = CartesianLoop.centerSubloop μ) :
    AutStar F A :=
  have hsymm : f.symm '' CartesianLoop.centerSubloop μ = CartesianLoop.centerSubloop θ := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨f x, hf ▸ ⟨x, hx, rfl⟩, f.symm_apply_apply x⟩⟩
    rintro ⟨y, hy, rfl⟩
    have hy' : y ∈ f '' CartesianLoop.centerSubloop θ := hf.symm ▸ hy
    rcases hy' with ⟨z, hz, hfz⟩
    have hz' : f.symm y = z := f.symm_apply_eq.mpr hfz.symm
    rw [hz']; exact hz
  let β : AddAut A :=
    { toFun := fun a ↦ (f (CartesianLoop.mk 1 a)).snd
      invFun := fun b ↦ (f.symm (CartesianLoop.mk 1 b)).snd
      left_inv := fun a ↦ by
        dsimp only
        have h1 : CartesianLoop.mk (θ := μ) 1 (f (CartesianLoop.mk 1 a)).snd =
            f (CartesianLoop.mk 1 a) := CartesianLoop.ext (iso_center_fst_eq f hf a).symm rfl
        rw [h1, f.symm_apply_apply]; rfl
      right_inv := fun b ↦ by
        dsimp only
        have h1 : CartesianLoop.mk (θ := θ) 1 (f.symm (CartesianLoop.mk 1 b)).snd =
            f.symm (CartesianLoop.mk 1 b) :=
          CartesianLoop.ext (iso_center_fst_eq f.symm hsymm b).symm rfl
        rw [h1, f.apply_symm_apply]; rfl
      map_add' := fun a b ↦ by
        have hmul : CartesianLoop.mk (θ := θ) 1 (a + b) =
            CartesianLoop.mk 1 a * CartesianLoop.mk 1 b := by apply CartesianLoop.ext <;> simp
        rw [hmul, map_mul, CartesianLoop.mul_snd, iso_center_fst_eq f hf a, μ.map_one_left,
          add_zero] }
  let τ : MapZero F A :=
    { toFun := fun x ↦ (f (CartesianLoop.mk x 0)).snd
      map_one' := by
        rw [CartesianLoop.ext (p := CartesianLoop.mk 1 0) (q := 1) rfl rfl,
          map_one f, CartesianLoop.one_snd] }
  let α : MulAut F :=
    { toFun := fun x ↦ (f (CartesianLoop.mk x 0)).fst
      invFun := fun y ↦ (f.symm (CartesianLoop.mk y 0)).fst
      left_inv := fun x ↦ by
        dsimp only
        have h1 := congrArg CartesianLoop.fst (f.symm_apply_apply (CartesianLoop.mk x 0))
        rw [← CartesianLoop.eta (f (CartesianLoop.mk x 0)),
          iso_apply_split f.symm hsymm, CartesianLoop.mk_fst] at h1
        exact h1
      right_inv := fun y ↦ by
        dsimp only
        have h1 := congrArg CartesianLoop.fst (f.apply_symm_apply (CartesianLoop.mk y 0))
        rw [← CartesianLoop.eta (f.symm (CartesianLoop.mk y 0)),
          iso_apply_split f hf, CartesianLoop.mk_fst] at h1
        exact h1
      map_mul' := fun x y ↦ by
        have hprod : CartesianLoop.mk (θ := θ) x 0 * CartesianLoop.mk y 0 =
            CartesianLoop.mk (x * y) (θ (x, y)) := by apply CartesianLoop.ext <;> simp
        have h1 := congrArg CartesianLoop.fst (congrArg f hprod)
        rw [iso_apply_split f hf (x * y) (θ (x, y)), CartesianLoop.mk_fst,
          map_mul, CartesianLoop.mul_fst] at h1
        exact h1.symm }
  ⟨α, β, τ⟩

/-- Every loop isomorphism `f : X(F, A, θ) ≃* X(F, A, μ)` satisfying `f (1 × A) = 1 × A` is
induced by `g = autStarOfIso f hf` and satisfies `μ = actCocycle g θ`. -/
theorem autStarOfIso_spec {θ μ : NormCocycle F A} (f : CartesianLoop θ ≃* CartesianLoop μ)
    (hf : f '' CartesianLoop.centerSubloop θ = CartesianLoop.centerSubloop μ) :
    (∀ p : CartesianLoop θ,
      f p = CartesianLoop.mk ((autStarOfIso f hf).alpha p.fst)
        ((autStarOfIso f hf).beta p.snd + (autStarOfIso f hf).tau p.fst)) ∧
    μ = AutStar.actCocycle (autStarOfIso f hf) θ := by
  let g := autStarOfIso f hf
  refine ⟨fun p ↦ ?_, ?_⟩
  · rw [← CartesianLoop.eta p]
    exact iso_apply_split f hf p.fst p.snd
  · refine NormCocycle.ext_curry fun u v ↦ ?_
    let x := g.alpha.symm u
    let y := g.alpha.symm v
    have hprod : CartesianLoop.mk (θ := θ) x 0 * CartesianLoop.mk y 0 =
        CartesianLoop.mk (x * y) (θ (x, y)) := by apply CartesianLoop.ext <;> simp
    have hsnd := congrArg CartesianLoop.snd (congrArg f hprod)
    have hα : ∀ z, (f (CartesianLoop.mk z 0)).fst = g.alpha z := fun _ ↦ rfl
    have hτ : ∀ z, (f (CartesianLoop.mk z 0)).snd = g.tau z := fun _ ↦ rfl
    have hβ : ∀ a, (f (CartesianLoop.mk 1 a)).snd = g.beta a := fun _ ↦ rfl
    rw [map_mul, CartesianLoop.mul_snd, iso_apply_split f hf (x * y) (θ (x, y)),
      iso_apply_split f hf x 0, iso_apply_split f hf y 0] at hsnd
    simp only [hα, hτ, hβ, CartesianLoop.mk_fst, CartesianLoop.mk_snd, g.tau.map_one, zero_add,
      MulEquiv.apply_symm_apply, x, y, ← map_mul g.alpha.symm] at hsnd
    change μ (u, v) = AutStar.actCocycle g θ (u, v)
    rw [AutStar.actCocycle_apply, ← hsnd]
    abel

/-- Existence and uniqueness of `g ∈ \mathrm{Aut}^*(F, A)` inducing `f : X(F, A, θ) ≃* X(F, A, μ)`
with `f (1 × A) = 1 × A`. -/
theorem existsUnique_autStar_of_iso {θ μ : NormCocycle F A}
    (f : CartesianLoop θ ≃* CartesianLoop μ)
    (hf : f '' CartesianLoop.centerSubloop θ = CartesianLoop.centerSubloop μ) :
    ∃! g : AutStar F A,
      (∀ p : CartesianLoop θ,
        f p = CartesianLoop.mk (g.alpha p.fst) (g.beta p.snd + g.tau p.fst)) ∧
      μ = AutStar.actCocycle g θ := by
  refine ⟨autStarOfIso f hf, autStarOfIso_spec f hf, ?_⟩
  rintro g' ⟨hfp, _⟩
  apply AutStar.ext
  · ext x
    have hx := congrArg CartesianLoop.fst (hfp (CartesianLoop.mk x 0))
    have hx0 := congrArg CartesianLoop.fst ((autStarOfIso_spec f hf).1 (CartesianLoop.mk x 0))
    rw [hx0] at hx; exact hx.symm
  · ext a
    have ha := congrArg CartesianLoop.snd (hfp (CartesianLoop.mk 1 a))
    have ha0 := congrArg CartesianLoop.snd ((autStarOfIso_spec f hf).1 (CartesianLoop.mk 1 a))
    rw [ha0] at ha; simpa using ha.symm
  · ext x
    have hx := congrArg CartesianLoop.snd (hfp (CartesianLoop.mk x 0))
    have hx0 := congrArg CartesianLoop.snd ((autStarOfIso_spec f hf).1 (CartesianLoop.mk x 0))
    rw [hx0] at hx; simpa using hx.symm

end IsoExtension

/-! ### Central Extension Isomorphism Classes `\boldQ(F, A)` and `thm:Q-orbits` -/

/-- A central loop extension pair `(L, K)` with `K ⊆ Loop.center L`, `Multiplicative A ≃* K`, and
`L / K ≃* F`, representing a member of `\boldQ(F, A)`. -/
structure CentralExtPair (F : Type u) (A : Type v) [Loop F] [AddCommGroup A] :
    Type (max u v + 1) where
  /-- Underlying loop carrier. -/
  Carrier : Type (max u v)
  /-- Loop structure on `Carrier`. -/
  [instLoop : Loop Carrier]
  /-- Distinguished central subloop isomorphic to `Multiplicative A`. -/
  centerSubloop : Set Carrier
  /-- Proof that `centerSubloop` is a subloop of `Carrier`. -/
  isSubloop : Loop.IsSubloop centerSubloop
  /-- Proof that `centerSubloop` is contained in `Loop.center Carrier`. -/
  subset_center : centerSubloop ⊆ Loop.center Carrier
  /-- Witness that `centerSubloop` is isomorphic to `Multiplicative A`. -/
  center_equiv :
    let _ := Loop.subloopLoop Carrier isSubloop
    Nonempty (Multiplicative A ≃* centerSubloop)
  /-- Witness that `Carrier / centerSubloop` is isomorphic to `F`. -/
  quotient_equiv :
    Nonempty
      (Loop.Quotient centerSubloop
        (Loop.isNormalSubloop_of_subset_center isSubloop subset_center) ≃* F)

private lemma mulEquiv_image_symm_eq {α β : Type*} [Mul α] [Mul β] (e : α ≃* β)
    {s : Set α} {t : Set β} (h : e '' s = t) : e.symm '' t = s := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨e x, h ▸ ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  rintro ⟨y, hy, rfl⟩; rcases h ▸ hy with ⟨z, hz, rfl⟩; simpa using hz

private lemma mulEquiv_image_trans_eq {α β γ : Type*} [Mul α] [Mul β] [Mul γ]
    (e₁ : α ≃* β) (e₂ : β ≃* γ) {s : Set α} {t : Set β} {u : Set γ}
    (h₁ : e₁ '' s = t) (h₂ : e₂ '' t = u) : (e₁.trans e₂) '' s = u := by
  ext z
  refine ⟨by rintro ⟨x, hx, rfl⟩; exact h₂ ▸ ⟨e₁ x, h₁ ▸ ⟨x, hx, rfl⟩, rfl⟩, fun hz ↦ by
    rcases h₂ ▸ hz with ⟨y, hy, rfl⟩; rcases h₁ ▸ hy with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩⟩

namespace CentralExtPair

section Equiv
variable {F : Type u} {A : Type v} [Loop F] [AddCommGroup A]

instance instLoopCarrier (E : CentralExtPair F A) : Loop E.Carrier := E.instLoop

/-- Pair isomorphism between central extension pairs `(L₁, K₁)` and `(L₂, K₂)`: a loop
isomorphism `f : L₁ ≃* L₂` satisfying `f '' K₁ = K₂`. -/
def Equiv (E₁ E₂ : CentralExtPair F A) : Prop :=
  ∃ f : E₁.Carrier ≃* E₂.Carrier, f '' E₁.centerSubloop = E₂.centerSubloop

theorem equiv_iff {E₁ E₂ : CentralExtPair F A} :
    Equiv E₁ E₂ ↔ ∃ f : E₁.Carrier ≃* E₂.Carrier, f '' E₁.centerSubloop = E₂.centerSubloop :=
  Iff.rfl

/-- `CentralExtPair.Equiv` is an equivalence relation (`Setoid`). -/
def setoid : Setoid (CentralExtPair F A) where
  r := Equiv
  iseqv :=
    { refl := fun E ↦ ⟨MulEquiv.refl E.Carrier, Set.image_id E.centerSubloop⟩,
      symm := by rintro E₁ E₂ ⟨f, hf⟩; exact ⟨f.symm, mulEquiv_image_symm_eq f hf⟩,
      trans := by
        rintro E₁ E₂ E₃ ⟨f, hf⟩ ⟨g, hg⟩
        exact ⟨f.trans g, mulEquiv_image_trans_eq f g hf hg⟩ }

/-- Construct a `CentralExtPair F A` from a normalized cocycle `θ : NormCocycle F A`. -/
def ofCocycle (θ : NormCocycle F A) : CentralExtPair F A :=
  { Carrier := CartesianLoop θ, instLoop := CartesianLoop.instLoop θ,
    centerSubloop := CartesianLoop.centerSubloop θ,
    isSubloop := CartesianLoop.isSubloop_centerSubloop θ,
    subset_center := CartesianLoop.centerSubloop_subset_center θ,
    center_equiv := ⟨CartesianLoop.centerSubloopEquiv θ⟩,
    quotient_equiv := ⟨CartesianLoop.quotientEquiv θ⟩ }

end Equiv

end CentralExtPair

/-- The set `\boldQ(F, A)` of isomorphism classes `[L, A]` of central extensions of `F` by `A`. -/
def CentralExtClass (F : Type u) (A : Type v) [Loop F] [AddCommGroup A] : Type (max u v + 1) :=
  _root_.Quotient (CentralExtPair.setoid (F := F) (A := A))

namespace CentralExtClass

section API
variable {F : Type u} {A : Type v} [Loop F] [AddCommGroup A]

/-- Canonical quotient class `[L, K]` of a `CentralExtPair F A`. -/
def mk (E : CentralExtPair F A) : CentralExtClass F A :=
  _root_.Quotient.mk (CentralExtPair.setoid (F := F) (A := A)) E

theorem mk_eq_mk_iff {E₁ E₂ : CentralExtPair F A} :
    mk E₁ = mk E₂ ↔ CentralExtPair.Equiv E₁ E₂ := _root_.Quotient.eq
theorem ind {P : CentralExtClass F A → Prop} (h : ∀ E, P (mk E)) (c : CentralExtClass F A) :
    P c := _root_.Quotient.ind h c

/-- Embed any central extension `(L, K)` (with `L` in an arbitrary universe `w`) into
`CentralExtClass F A`. -/
noncomputable def ofLoop (L : Type w) [Loop L] (K : Set L) (hsub : Loop.IsSubloop K)
    (hK : K ⊆ Loop.center L)
    (heK : let _ := Loop.subloopLoop L hsub; Nonempty (Multiplicative A ≃* K))
    (heQ : Nonempty (Loop.Quotient K (Loop.isNormalSubloop_of_subset_center hsub hK) ≃* F)) :
    CentralExtClass F A :=
  mk (CentralExtPair.ofCocycle
    (exists_cartesianLoop_iso_of_quotientEquiv hsub hK heK.some heQ.some).choose)

/-- Compatibility of `CentralExtClass.ofLoop` with `CentralExtClass.mk` when
`L : Type (max u v)`. -/
theorem ofLoop_eq_mk (E : CentralExtPair F A) :
    ofLoop E.Carrier E.centerSubloop E.isSubloop E.subset_center E.center_equiv E.quotient_equiv =
      mk E := by
  classical
  let hex := exists_cartesianLoop_iso_of_quotientEquiv E.isSubloop E.subset_center
    E.center_equiv.some E.quotient_equiv.some
  change mk (CentralExtPair.ofCocycle hex.choose) = mk E
  rw [mk_eq_mk_iff]; obtain ⟨φ, hφ⟩ := hex.choose_spec
  exact ⟨φ.symm, mulEquiv_image_symm_eq φ hφ⟩

/-- Two central extensions `(L₁, K₁)` and `(L₂, K₂)` in arbitrary universes represent the same class
in `\boldQ(F, A)` if and only if there is a loop isomorphism `f : L₁ ≃* L₂` with `f '' K₁ = K₂`. -/
theorem ofLoop_eq_ofLoop_iff {L₁ : Type*} {L₂ : Type*} [Loop L₁] [Loop L₂]
    {K₁ : Set L₁} {K₂ : Set L₂} (hsub₁ : Loop.IsSubloop K₁) (hsub₂ : Loop.IsSubloop K₂)
    (hK₁ : K₁ ⊆ Loop.center L₁) (hK₂ : K₂ ⊆ Loop.center L₂)
    (heK₁ : let _ := Loop.subloopLoop L₁ hsub₁; Nonempty (Multiplicative A ≃* K₁))
    (heK₂ : let _ := Loop.subloopLoop L₂ hsub₂; Nonempty (Multiplicative A ≃* K₂))
    (heQ₁ : Nonempty (Loop.Quotient K₁ (Loop.isNormalSubloop_of_subset_center hsub₁ hK₁) ≃* F))
    (heQ₂ : Nonempty (Loop.Quotient K₂ (Loop.isNormalSubloop_of_subset_center hsub₂ hK₂) ≃* F)) :
    ofLoop L₁ K₁ hsub₁ hK₁ heK₁ heQ₁ = ofLoop L₂ K₂ hsub₂ hK₂ heK₂ heQ₂ ↔
      ∃ f : L₁ ≃* L₂, f '' K₁ = K₂ := by
  classical
  let hex₁ := exists_cartesianLoop_iso_of_quotientEquiv hsub₁ hK₁ heK₁.some heQ₁.some
  let hex₂ := exists_cartesianLoop_iso_of_quotientEquiv hsub₂ hK₂ heK₂.some heQ₂.some
  change mk (CentralExtPair.ofCocycle hex₁.choose) =
    mk (CentralExtPair.ofCocycle hex₂.choose) ↔ ∃ f : L₁ ≃* L₂, f '' K₁ = K₂
  rw [mk_eq_mk_iff]
  obtain ⟨φ₁, hφ₁⟩ := hex₁.choose_spec
  obtain ⟨φ₂, hφ₂⟩ := hex₂.choose_spec
  exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨(φ₁.trans ψ).trans φ₂.symm, mulEquiv_image_trans_eq (φ₁.trans ψ) φ₂.symm
      (mulEquiv_image_trans_eq φ₁ ψ hφ₁ hψ) (mulEquiv_image_symm_eq φ₂ hφ₂)⟩,
    fun ⟨f, hf⟩ ↦ ⟨(φ₁.symm.trans f).trans φ₂, mulEquiv_image_trans_eq (φ₁.symm.trans f) φ₂
      (mulEquiv_image_trans_eq φ₁.symm f (mulEquiv_image_symm_eq φ₁ hφ₁) hf) hφ₂⟩⟩

end API

end CentralExtClass

section OrbitBijection
variable (F : Type u) (A : Type v) [Loop F] [AddCommGroup A]

/-- Bijection between `\boldQ(F, A)` (`CentralExtClass F A`) and the orbits of `Aut*(F, A)` on
`C(F, A)` for every loop `F` and every abelian group `A`. -/
noncomputable def centralExtClassEquivOrbits :
    CentralExtClass F A ≃ MulAction.orbitRel.Quotient (AutStar F A)ᵐᵒᵖ (NormCocycle F A) :=
  let toFun :
      MulAction.orbitRel.Quotient (AutStar F A)ᵐᵒᵖ (NormCocycle F A) → CentralExtClass F A :=
    Quotient.lift (fun θ ↦ CentralExtClass.mk (CentralExtPair.ofCocycle θ)) fun θ₁ θ₂ hrel ↦ by
      rcases (MulAction.orbitRel_apply.mp hrel) with ⟨g, hg⟩
      have h₂ : AutStar.actCocycle g.unop⁻¹ θ₁ = θ₂ := by
        have hg' : AutStar.actCocycle g.unop θ₂ = θ₁ := hg
        rw [← hg', ← AutStar.actCocycle_mul, mul_inv_cancel, AutStar.actCocycle_one]
      rw [CentralExtClass.mk_eq_mk_iff]
      change ∃ f : CartesianLoop θ₁ ≃* CartesianLoop θ₂,
        f '' CartesianLoop.centerSubloop θ₁ = CartesianLoop.centerSubloop θ₂
      rw [← h₂]
      exact ⟨isoOfAutStar g.unop⁻¹ θ₁, isoOfAutStar_image_centerSubloop g.unop⁻¹ θ₁⟩
  (Equiv.ofBijective toFun
    ⟨Quotient.ind₂ fun θ₁ θ₂ h ↦ by
      change CentralExtClass.mk (CentralExtPair.ofCocycle θ₁) =
        CentralExtClass.mk (CentralExtPair.ofCocycle θ₂) at h
      rw [CentralExtClass.mk_eq_mk_iff] at h
      rcases h with ⟨f, hf⟩
      obtain ⟨g, ⟨_, hμ⟩, _⟩ := existsUnique_autStar_of_iso f hf
      apply Quotient.sound
      change (MulAction.orbitRel (AutStar F A)ᵐᵒᵖ (NormCocycle F A)).r θ₁ θ₂
      rw [MulAction.orbitRel_apply]
      refine ⟨MulOpposite.op g⁻¹, ?_⟩
      change AutStar.actCocycle g⁻¹ θ₂ = θ₁
      rw [hμ, ← AutStar.actCocycle_mul, mul_inv_cancel, AutStar.actCocycle_one],
     fun c ↦ by
      refine CentralExtClass.ind (P := fun c ↦ ∃ a, toFun a = c) (fun E ↦ ?_) c
      obtain ⟨θ, φ, hφ⟩ := exists_cartesianLoop_iso_of_quotientEquiv E.isSubloop E.subset_center
        E.center_equiv.some E.quotient_equiv.some
      refine ⟨Quotient.mk'' θ, ?_⟩
      change CentralExtClass.mk (CentralExtPair.ofCocycle θ) = CentralExtClass.mk E
      rw [CentralExtClass.mk_eq_mk_iff]
      change ∃ f : CartesianLoop θ ≃* E.Carrier,
        f '' CartesianLoop.centerSubloop θ = E.centerSubloop
      refine ⟨φ.symm, ?_⟩
      ext x
      refine ⟨?_, fun hx ↦ ⟨φ x, hφ ▸ ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩⟩
      rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ φ '' E.centerSubloop := hφ.symm ▸ hy
      rcases hy' with ⟨z, hz, hfz⟩
      have hz' : φ.symm y = z := φ.symm_apply_eq.mpr hfz.symm
      rw [hz']; exact hz⟩).symm

@[simp] theorem centralExtClassEquivOrbits_symm_mk (θ : NormCocycle F A) :
    (centralExtClassEquivOrbits F A).symm (Quotient.mk'' θ) =
      CentralExtClass.mk (CentralExtPair.ofCocycle θ) := rfl

@[simp] theorem centralExtClassEquivOrbits_ofCocycle (θ : NormCocycle F A) :
    centralExtClassEquivOrbits F A (CentralExtClass.mk (CentralExtPair.ofCocycle θ)) =
      Quotient.mk'' θ := by
  apply (centralExtClassEquivOrbits F A).symm.injective
  rw [Equiv.symm_apply_apply, centralExtClassEquivOrbits_symm_mk]

/-- Cardinality equality `|\boldQ(F, A)| = |C(F, A) / Aut*(F, A)|`. -/
theorem natCard_centralExtClass_eq :
    Nat.card (CentralExtClass F A) =
      Nat.card (MulAction.orbitRel.Quotient (AutStar F A)ᵐᵒᵖ (NormCocycle F A)) :=
  Nat.card_congr (centralExtClassEquivOrbits F A)

end OrbitBijection

/-! ### Non-Associative Witness and Proof-Step Inverse Counterexample -/

section Witnesses

/-- Normalized non-associative cocycle on `Multiplicative (ZMod 2 × ZMod 2)` with values in
`ZMod 2`, realizing the 8-element left Bol loop `Loop.LeftBolLoop8` as
`CartesianLoop bolCocycle`. -/
def bolCocycle : NormCocycle (Multiplicative (ZMod 2 × ZMod 2)) (ZMod 2) where
  toFun := Loop.bolFactorSet
  map_one_left' x := (Loop.isNormalizedFactorSet_bolFactorSet x).1
  map_one_right' x := (Loop.isNormalizedFactorSet_bolFactorSet x).2

/-- `CartesianLoop bolCocycle` is a genuine non-associative central extension in
`CentralExtClass (Multiplicative (ZMod 2 × ZMod 2)) (ZMod 2)`. -/
theorem bolCartesianLoop_not_mul_assoc :
    ¬ ∀ x y z : CartesianLoop bolCocycle, (x * y) * z = x * (y * z) := by
  intro h
  have h1 := congrArg CartesianLoop.snd
    (h (CartesianLoop.mk (Multiplicative.ofAdd (1, 0)) 0)
      (CartesianLoop.mk (Multiplicative.ofAdd (0, 1)) 0)
      (CartesianLoop.mk (Multiplicative.ofAdd (1, 0)) 0))
  change (1 : ZMod 2) = 0 at h1
  exact one_ne_zero h1

/-- Counterexample showing that the naive inverse formula
`(x^{\alpha^{-1}}, a^{\beta^{-1}} - \tau(x))` fails to invert
`f(x, a) = (x^\alpha, a^\beta + \tau(x))` when `\alpha` acts nontrivially on `\tau`, whereas
`actPair g⁻¹` is the exact two-sided inverse. -/
theorem errata_lemma1_inv_counterexample :
    ∃ (F A : Type) (_ : Loop F) (_ : AddCommGroup A) (g : AutStar F A) (p : F × A),
      let naiveInv : F × A → F × A := fun q ↦ (g.alpha.symm q.1, g.beta.symm q.2 - g.tau q.1)
      naiveInv (AutStar.actPair g p) ≠ p ∧
      AutStar.actPair g⁻¹ (AutStar.actPair g p) = p := by
  let α : MulAut (Multiplicative (ZMod 3)) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (-Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd (-Multiplicative.toAdd x)
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_mul' := fun x y ↦ by rw [toAdd_mul, neg_add, ofAdd_add] }
  let τ : MapZero (Multiplicative (ZMod 3)) (ZMod 2) :=
    { toFun := fun x ↦ if x = Multiplicative.ofAdd (1 : ZMod 3) then 1 else 0
      map_one' := by
        have h : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd (1 : ZMod 3) := by decide
        simp [h] }
  let g : AutStar (Multiplicative (ZMod 3)) (ZMod 2) := ⟨α, 0, τ⟩
  let p : Multiplicative (ZMod 3) × ZMod 2 := (Multiplicative.ofAdd 1, 0)
  refine ⟨Multiplicative (ZMod 3), ZMod 2, inferInstance, inferInstance, g, p, ?_, ?_⟩
  · intro h
    have hsnd := congrArg Prod.snd h
    have h0 : ∀ a : ZMod 2, (0 : AddAut (ZMod 2)).symm a = a := fun _ ↦ rfl
    have hα : ∀ x : Multiplicative (ZMod 3),
        α x = Multiplicative.ofAdd (-Multiplicative.toAdd x) := fun _ ↦ rfl
    have hτ : ∀ x : Multiplicative (ZMod 3),
        τ x = if x = Multiplicative.ofAdd (1 : ZMod 3) then 1 else 0 := fun _ ↦ rfl
    have hneg : Multiplicative.ofAdd (-Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 3))) ≠
        Multiplicative.ofAdd 1 := by decide
    have h_eq : (if Multiplicative.ofAdd (1 : ZMod 3) = Multiplicative.ofAdd 1 then (1 : ZMod 2)
        else 0) = 1 := by split_ifs with h' <;> [rfl; exact absurd rfl h']
    have h_ne : (if Multiplicative.ofAdd
          (-Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 3))) = Multiplicative.ofAdd 1
        then (1 : ZMod 2) else 0) = 0 := by split_ifs with h' <;> [exact absurd h' hneg; rfl]
    dsimp only [AutStar.actPair, g, p] at hsnd
    rw [AddAut.zero_apply, zero_add, hτ, hα, hτ, h_eq, h0, h_ne, sub_zero] at hsnd
    exact one_ne_zero hsnd
  · rw [← AutStar.actPair_mul, mul_inv_cancel, AutStar.actPair_one]

end Witnesses

end Papers.arxiv_2602_17788
