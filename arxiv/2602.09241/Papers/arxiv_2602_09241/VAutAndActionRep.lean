module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manuel Clementino, Andrea Montoli,
   "Algebraic exponentiation and action representability for V-groups", arXiv:2602.09241,
   https://arxiv.org/abs/2602.09241v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09241.VGroupLimits

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# `VAut`, $S$-Protomodularity, and $S$-Action Representability for $V$-Groups

This module formalizes the second half of Section 4 of Clementino--Montoli (*Algebraic
exponentiation and action representability for $V$-groups*, `arXiv:2602.09241v1`):

- The `V`-group `VAut V X` (`VAutObj X`) of `V`-group automorphisms with evaluation `V`-functor
  `VAut.evalEnrichedFunctor` and Proposition `\label{p:action rep}` characterizing semidirect
  extensions with product structure over idempotent base `V`-groups.
- The pullback-stable class `productPointClass V` of points whose domains carry the product
  `V`-category structure, Proposition `\label{p:S-protomod}` (`isSProtomodular_VGroupCat` for
  cartesian `V`, together with the remark `isStrongPoint_of_isProductTensorPoint` holding over
  any integral quantale `V`).
- The $S$-action representability theorem `isSActionRepresentable_VGroupCat` with representing
  object `VAutObj X` (`vAutSActorRep`).

## Main declarations

- `Papers.arxiv_2602_09241.VAut`, `Papers.arxiv_2602_09241.VAutObj`,
  `Papers.arxiv_2602_09241.VAut.evalEnrichedFunctor`,
  `Papers.arxiv_2602_09241.vAutEquivAut`: `V`-group of `V`-group automorphisms.
- `Papers.arxiv_2602_09241.prop_action_rep`: Proposition `\label{p:action rep}`.
- `Papers.arxiv_2602_09241.IsProductTensorPoint`,
  `Papers.arxiv_2602_09241.isStrongPoint_of_isProductTensorPoint`,
  `Papers.arxiv_2602_09241.productPointClass`,
  `Papers.arxiv_2602_09241.isSProtomodular_VGroupCat`: Proposition `\label{p:S-protomod}` and
  its integral-quantale strong-point remark.
- `Papers.arxiv_2602_09241.vAutSActorRep`,
  `Papers.arxiv_2602_09241.isSActionRepresentable_VGroupCat`: $S$-action representability of
  `VGroupCat V` for cartesian `V`.

## Source correspondence

- `VGp_SLacc_submitted.tex`, Section 4 (`\label{p:action rep}`, and the
  $S$-action representability theorem).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_09241

open CategoryTheory CategoryTheory.Limits MultiplicativeLattice ZeroObject
open scoped Papers.arxiv_2602_09241.QuantaleMonoidal

universe w u

section VAutAndActionRep

/-- The group `VAut V X` of automorphisms of a `V`-group `X` that are isomorphisms in `VGroupCat V`
(i.e. group automorphisms preserving `(x ⟶[V] x')` in both directions). -/
structure VAut (V : Type w) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (X : Type u) [Group X] [EnrichedCategory V X] where
  /-- The underlying group automorphism of `X`. -/
  toMulAut : MulAut X
  /-- Preservation and reflection of the `V`-category structure. -/
  map_eHom_eq' : ∀ x x' : X, (toMulAut x ⟶[V] toMulAut x') = (x ⟶[V] x')

namespace VAut

variable {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
variable {X : Type u} [Group X] [EnrichedCategory V X]

@[ext]
lemma ext {f g : VAut V X} (h : f.toMulAut = g.toMulAut) : f = g := by
  cases f
  cases g
  congr

instance : FunLike (VAut V X) X X where
  coe f := f.toMulAut
  coe_injective _ _ h := ext (MulEquiv.ext (congrFun h))

@[simp]
lemma coe_toMulAut (f : VAut V X) (x : X) : (f.toMulAut : X → X) x = f x := rfl

@[simp]
lemma map_eHom_eq (f : VAut V X) (x x' : X) : (f x ⟶[V] f x') = (x ⟶[V] x') :=
  f.map_eHom_eq' x x'

instance instGroup : Group (VAut V X) where
  mul f g := ⟨f.toMulAut * g.toMulAut, fun x x' ↦ by
    change (f (g x) ⟶[V] f (g x')) = (x ⟶[V] x')
    rw [f.map_eHom_eq, g.map_eHom_eq]⟩
  one := ⟨1, fun _ _ ↦ rfl⟩
  inv f := ⟨f.toMulAut⁻¹, fun x x' ↦ by
    have h := f.map_eHom_eq (f.toMulAut⁻¹ x) (f.toMulAut⁻¹ x')
    have hx : f (f.toMulAut⁻¹ x) = x := f.toMulAut.apply_symm_apply x
    have hx' : f (f.toMulAut⁻¹ x') = x' := f.toMulAut.apply_symm_apply x'
    rw [hx, hx'] at h
    exact h.symm⟩
  mul_assoc f g h := ext (mul_assoc _ _ _)
  one_mul f := ext (one_mul _)
  mul_one f := ext (mul_one _)
  inv_mul_cancel f := ext (inv_mul_cancel _)

@[simp]
lemma mul_apply (f g : VAut V X) (x : X) : (f * g) x = f (g x) := rfl

@[simp]
lemma one_apply (x : X) : (1 : VAut V X) x = x := rfl

@[simp]
lemma inv_apply (f : VAut V X) (x : X) : f⁻¹ x = f.toMulAut.symm x := rfl

variable (V X) in
/-- Canonical group monomorphism `VAut V X →* MulAut X`. -/
@[expose, simps]
def toMulAutHom : VAut V X →* MulAut X where
  toFun := toMulAut
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Equip `VAut V X` with the pointwise infimum `V`-category structure
`c(f, g) = ⨅ x : X, (f x ⟶[V] g x)`. -/
@[expose, instance_reducible]
def instEnrichedCategory : EnrichedCategory V (VAut V X) :=
  enrichedCategoryOfQuantaleRel (fun f g : VAut V X ↦ ⨅ x : X, (f x ⟶[V] g x))
    (fun f ↦ le_iInf fun x ↦ eHom_refl (f x))
    (fun f g h ↦ le_iInf fun x ↦
      (mul_le_mul' (iInf_le _ x) (iInf_le _ x)).trans (eHom_trans (f x) (g x) (h x)))

attribute [local instance] instEnrichedCategory

lemma eHom_def (f g : VAut V X) : (f ⟶[V] g) = ⨅ x : X, (f x ⟶[V] g x) := rfl

lemma isVGroup : IsVGroup V (VAut V X) :=
  ⟨fun f₁ f₂ g₁ g₂ ↦ le_iInf fun x ↦ by
    calc (f₁ ⟶[V] f₂) * (g₁ ⟶[V] g₂)
      _ ≤ (f₁ (g₁ x) ⟶[V] f₂ (g₁ x)) * (g₁ x ⟶[V] g₂ x) :=
          mul_le_mul' (iInf_le _ (g₁ x)) (iInf_le _ x)
      _ = (f₁ (g₁ x) ⟶[V] f₂ (g₁ x)) * (f₂ (g₁ x) ⟶[V] f₂ (g₂ x)) := by
          rw [f₂.map_eHom_eq]
      _ ≤ (f₁ (g₁ x) ⟶[V] f₂ (g₂ x)) := eHom_trans _ _ _⟩

/-- Evaluation map `X × VAut V X → X` is a `V`-functor `(X, a) ⊗ VAut V X → (X, a)`. -/
lemma eval_functor :
    ∀ x₁ x₂ : X, ∀ f₁ f₂ : VAut V X,
      (x₁ ⟶[V] x₂) * (f₁ ⟶[V] f₂) ≤ (f₁ x₁ ⟶[V] f₂ x₂) := by
  intro x₁ x₂ f₁ f₂
  calc (x₁ ⟶[V] x₂) * (f₁ ⟶[V] f₂)
    _ ≤ (x₁ ⟶[V] x₂) * (f₁ x₂ ⟶[V] f₂ x₂) := mul_le_mul_left' (iInf_le _ x₂) _
    _ = (f₁ x₁ ⟶[V] f₁ x₂) * (f₁ x₂ ⟶[V] f₂ x₂) := by rw [f₁.map_eHom_eq]
    _ ≤ (f₁ x₁ ⟶[V] f₂ x₂) := eHom_trans _ _ _

/-- Evaluation `V`-functor `(X, a) ⊗ VAut V X → (X, a)` sending `(x, f) ↦ f x`. -/
@[expose]
def evalEnrichedFunctor :
    @EnrichedFunctor V _ _ (X × VAut V X)
      (TauCeti.tensorEnrichedCategory (V := V) (C := X) (D := VAut V X)) X _ :=
  let instEC : EnrichedCategory V (X × VAut V X) :=
    TauCeti.tensorEnrichedCategory (V := V) (C := X) (D := VAut V X)
  @enrichedFunctorMk V _ _ _ (X × VAut V X) X instEC _ (fun p ↦ p.2 p.1)
    fun p₁ p₂ ↦ eval_functor p₁.1 p₂.1 p₁.2 p₂.2

end VAut

variable {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- The bundled `V`-group `VAut(X)` in `VGroupCat V` associated to `X : VGroupCat V`. -/
@[expose]
def VAutObj (X : VGroupCat.{w, u} V) : VGroupCat.{w, u} V :=
  @VGroupCat.mk V _ _ _ (VAut V X) inferInstance
    (VAut.instEnrichedCategory (V := V) (X := X))
    (VAut.isVGroup (V := V) (X := X))

/-- Group isomorphism identifying `VAutObj X` with `VAut V X`. -/
@[expose]
def VAutObj.equiv (X : VGroupCat.{w, u} V) : VAutObj X ≃* VAut V X :=
  MulEquiv.refl (VAut V X)

@[simp]
lemma VAutObj.equiv_symm_apply {X : VGroupCat.{w, u} V} (f : VAut V X) (x : X) :
    VAutObj.equiv X ((VAutObj.equiv X).symm f) x = f x :=
  rfl

@[simp]
lemma VAutObj.equiv_mul_apply {X : VGroupCat.{w, u} V} (f g : VAutObj X) (x : X) :
    VAutObj.equiv X (f * g) x = VAutObj.equiv X f (VAutObj.equiv X g x) :=
  rfl

@[simp]
lemma VAutObj.equiv_one_apply {X : VGroupCat.{w, u} V} (x : X) :
    VAutObj.equiv X 1 x = x :=
  rfl

lemma VAutObj.ext {X : VGroupCat.{w, u} V} {f g : VAutObj X}
    (h : ∀ x : X, equiv X f x = equiv X g x) : f = g :=
  (equiv X).injective (VAut.ext (MulEquiv.ext h))

lemma vAutObj_eHom {X : VGroupCat.{w, u} V} (f g : VAutObj X) :
    (f ⟶[V] g) = ⨅ x : X, (VAutObj.equiv X f x ⟶[V] VAutObj.equiv X g x) :=
  rfl

/-- Convert `f : VAut V X` into an automorphism in `Aut X` for `X : VGroupCat V`. -/
@[expose]
def VAut.toIso {X : VGroupCat.{w, u} V} (f : VAut V X) : X ≅ X :=
  VGroupCat.isoMk f.toMulAut
    (fun x x' ↦ le_of_eq (f.map_eHom_eq x x').symm)
    (fun x x' ↦ le_of_eq (f.map_eHom_eq x x'))

/-- For `X : VGroupCat V`, `VAutObj X` is isomorphic as a group to `CategoryTheory.Aut X`. -/
@[expose]
def vAutEquivAut (X : VGroupCat.{w, u} V) : VAutObj X ≃* Aut X where
  toFun f := Aut.of (VAut.toIso (VAutObj.equiv X f))
  invFun e := (VAutObj.equiv X).symm
    ⟨{ toFun := e.asIso.hom
       invFun := e.asIso.inv
       left_inv x := congrArg (fun m : X ⟶ X ↦ m x) e.asIso.hom_inv_id
       right_inv x := congrArg (fun m : X ⟶ X ↦ m x) e.asIso.inv_hom_id
       map_mul' x y := map_mul e.asIso.hom x y },
     fun x x' ↦ le_antisymm
       (by
         have h := VGroupCat.map_le e.asIso.inv (e.asIso.hom x) (e.asIso.hom x')
         have hx : e.asIso.inv (e.asIso.hom x) = x :=
           congrArg (fun m : X ⟶ X ↦ m x) e.asIso.hom_inv_id
         have hx' : e.asIso.inv (e.asIso.hom x') = x' :=
           congrArg (fun m : X ⟶ X ↦ m x') e.asIso.hom_inv_id
         simpa [hx, hx'] using h)
       (VGroupCat.map_le e.asIso.hom x x')⟩
  left_inv f := VAutObj.ext fun _ ↦ rfl
  right_inv _ := Aut.ext (Iso.ext (VGroupCat.hom_ext fun _ ↦ rfl))
  map_mul' _ _ := Aut.ext (Iso.ext (VGroupCat.hom_ext fun _ ↦ rfl))

/-- Let `(X, a)` and `(Y, b)` be $V$-groups over an integral quantale `V`, `φ : Y →* MulAut X` a
group action, and assume `Y` has an idempotent $V$-category structure (`IsIdempotentVCat V Y`).
Then the following are equivalent:
1. `X ⋊[φ] Y` with `a ⊗ b` is a $V$-group (equivalently `tensorSemidirectSplitExt` is a split
   extension in `VGroupCat V`);
2. `(x, y) ↦ (φ y x, y)` is a $V$-functor `(X, a) ⊗ (Y, b) → (X, a) ⊗ (Y, b)`;
3. `φ` corestricts to a $V$-homomorphism `Y ⟶ VAutObj X` in `VGroupCat V`. -/
theorem prop_action_rep [IsIntegral V] (X Y : VGroupCat.{w, u} V)
    (hidem : IsIdempotentVCat V Y) (φ : Y →* MulAut X) :
    (@IsVGroup V _ _ _ (X ⋊[φ] Y) _ (tensorSemidirectEnrichedCategory (V := V) φ) ↔
      (∀ x₁ x₂ : X, ∀ y₁ y₂ : Y,
        (x₁ ⟶[V] x₂) * (y₁ ⟶[V] y₂) ≤ (φ y₁ x₁ ⟶[V] φ y₂ x₂) * (y₁ ⟶[V] y₂))) ∧
    ((∀ x₁ x₂ : X, ∀ y₁ y₂ : Y,
        (x₁ ⟶[V] x₂) * (y₁ ⟶[V] y₂) ≤ (φ y₁ x₁ ⟶[V] φ y₂ x₂) * (y₁ ⟶[V] y₂)) ↔
      ∃ ψ : Y ⟶ VAutObj X, ∀ y : Y, (VAutObj.equiv X (ψ y)).toMulAut = φ y) := by
  refine ⟨cm_theorem_7_2 X Y φ, ?_⟩
  constructor
  · intro hbar
    have hVAut (y : Y) : ∀ x x' : X, (φ y x ⟶[V] φ y x') = (x ⟶[V] x') := by
      have hle (z : Y) (x x' : X) : (x ⟶[V] x') ≤ (φ z x ⟶[V] φ z x') := by
        calc (x ⟶[V] x') = (x ⟶[V] x') * 1 := (mul_one _).symm
          _ ≤ (x ⟶[V] x') * (z ⟶[V] z) := mul_le_mul_left' (eHom_refl z) _
          _ ≤ (φ z x ⟶[V] φ z x') * (z ⟶[V] z) := hbar x x' z z
          _ ≤ (φ z x ⟶[V] φ z x') := mul_le_left _ _
      intro x x'
      refine le_antisymm ?_ (hle y x x')
      simpa using hle y⁻¹ (φ y x) (φ y x')
    let ψ : Y ⟶ VAutObj X :=
      { toMonoidHom :=
          { toFun y := (VAutObj.equiv X).symm ⟨φ y, hVAut y⟩
            map_one' := VAutObj.ext fun x ↦ by
              rw [VAutObj.equiv_symm_apply, VAutObj.equiv_one_apply]
              change φ 1 x = x
              simp
            map_mul' y₁ y₂ := VAutObj.ext fun x ↦ by
              rw [VAutObj.equiv_symm_apply, VAutObj.equiv_mul_apply,
                VAutObj.equiv_symm_apply, VAutObj.equiv_symm_apply]
              change φ (y₁ * y₂) x = φ y₁ (φ y₂ x)
              simp }
        map_le' y₁ y₂ := by
          rw [vAutObj_eHom]
          refine le_iInf fun x ↦ ?_
          change (y₁ ⟶[V] y₂) ≤ (φ y₁ x ⟶[V] φ y₂ x)
          calc (y₁ ⟶[V] y₂) = 1 * (y₁ ⟶[V] y₂) := (one_mul _).symm
            _ ≤ (x ⟶[V] x) * (y₁ ⟶[V] y₂) := mul_le_mul_right' (eHom_refl x) _
            _ ≤ (φ y₁ x ⟶[V] φ y₂ x) * (y₁ ⟶[V] y₂) := hbar x x y₁ y₂
            _ ≤ (φ y₁ x ⟶[V] φ y₂ x) := mul_le_left _ _ }
    exact ⟨ψ, fun _ ↦ rfl⟩
  · rintro ⟨ψ, hψ⟩ x₁ x₂ y₁ y₂
    have h1 (y : Y) : (x₁ ⟶[V] x₂) ≤ (φ y x₁ ⟶[V] φ y x₂) := by
      have h := (VAutObj.equiv X (ψ y)).map_eHom_eq x₁ x₂
      change ((VAutObj.equiv X (ψ y)).toMulAut x₁ ⟶[V]
        (VAutObj.equiv X (ψ y)).toMulAut x₂) = _ at h
      rw [hψ y] at h
      exact le_of_eq h.symm
    have h2 : (y₁ ⟶[V] y₂) ≤ (φ y₁ x₂ ⟶[V] φ y₂ x₂) := by
      have h : (y₁ ⟶[V] y₂) ≤
          (VAutObj.equiv X (ψ y₁) x₂ ⟶[V] VAutObj.equiv X (ψ y₂) x₂) := by
        calc (y₁ ⟶[V] y₂) ≤ (ψ y₁ ⟶[V] ψ y₂) := VGroupCat.map_le ψ y₁ y₂
          _ = ⨅ z : X, (VAutObj.equiv X (ψ y₁) z ⟶[V] VAutObj.equiv X (ψ y₂) z) :=
              vAutObj_eHom _ _
          _ ≤ (VAutObj.equiv X (ψ y₁) x₂ ⟶[V] VAutObj.equiv X (ψ y₂) x₂) := iInf_le _ x₂
      change (y₁ ⟶[V] y₂) ≤
        ((VAutObj.equiv X (ψ y₁)).toMulAut x₂ ⟶[V]
          (VAutObj.equiv X (ψ y₂)).toMulAut x₂) at h
      rwa [hψ y₁, hψ y₂] at h
    calc (x₁ ⟶[V] x₂) * (y₁ ⟶[V] y₂)
      _ = (x₁ ⟶[V] x₂) * ((y₁ ⟶[V] y₂) * (y₁ ⟶[V] y₂)) := by
          rw [(isIdempotentVCat_iff V Y).mp hidem y₁ y₂]
      _ ≤ (φ y₁ x₁ ⟶[V] φ y₁ x₂) * ((φ y₁ x₂ ⟶[V] φ y₂ x₂) * (y₁ ⟶[V] y₂)) :=
          mul_le_mul' (h1 y₁) (mul_le_mul_right' h2 _)
      _ = ((φ y₁ x₁ ⟶[V] φ y₁ x₂) * (φ y₁ x₂ ⟶[V] φ y₂ x₂)) * (y₁ ⟶[V] y₂) := by ac_rfl
      _ ≤ (φ y₁ x₁ ⟶[V] φ y₂ x₂) * (y₁ ⟶[V] y₂) :=
          mul_le_mul_right' (eHom_trans _ _ _) _

/-- Explicit `EnrichedFunctor` bridge for condition (ii) of `prop_action_rep`: the quantale
inequality for `(x, y) ↦ (φ y x, y)` holds iff `(x, y) ↦ (φ y x, y)` is the object map of an
enriched endofunctor on the tensor `V`-category `(X, a) ⊗ (Y, b)`. -/
theorem barAction_isEnrichedFunctor_iff (X Y : VGroupCat.{w, u} V) (φ : Y →* MulAut X) :
    (∀ x₁ x₂ : X, ∀ y₁ y₂ : Y,
      (x₁ ⟶[V] x₂) * (y₁ ⟶[V] y₂) ≤ (φ y₁ x₁ ⟶[V] φ y₂ x₂) * (y₁ ⟶[V] y₂)) ↔
      ∃ F : @EnrichedFunctor V _ _ (X × Y)
          (TauCeti.tensorEnrichedCategory (V := V) (C := X) (D := Y)) (X × Y)
          (TauCeti.tensorEnrichedCategory (V := V) (C := X) (D := Y)),
        F.obj = fun p ↦ (φ p.2 p.1, p.2) := by
  let instEC : EnrichedCategory V (X × Y) :=
    TauCeti.tensorEnrichedCategory (V := V) (C := X) (D := Y)
  constructor
  · intro hbar
    refine ⟨@enrichedFunctorMk V _ _ _ (X × Y) (X × Y) instEC instEC
      (fun p ↦ (φ p.2 p.1, p.2)) fun p₁ p₂ ↦ ?_, rfl⟩
    exact hbar p₁.1 p₂.1 p₁.2 p₂.2
  · rintro ⟨F, hF⟩ x₁ x₂ y₁ y₂
    have hmap := @eFunctor_map_le V _ _ _ (X × Y) (X × Y) instEC instEC F (x₁, y₁) (x₂, y₂)
    have h1 : F.obj (x₁, y₁) = (φ y₁ x₁, y₁) := congrFun hF (x₁, y₁)
    have h2 : F.obj (x₂, y₂) = (φ y₂ x₂, y₂) := congrFun hF (x₂, y₂)
    change ((x₁ ⟶[V] x₂) * (y₁ ⟶[V] y₂)) ≤
      ((F.obj (x₁, y₁)).1 ⟶[V] (F.obj (x₂, y₂)).1) *
        ((F.obj (x₁, y₁)).2 ⟶[V] (F.obj (x₂, y₂)).2) at hmap
    rwa [h1, h2] at hmap

end VAutAndActionRep

section SProtomodularity

variable {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- A point `P : PtCat B` in `VGroupCat V` has the tensor product `V`-category structure when its
domain hom satisfies `(a ⟶[V] a') ≤ ((a * (P.s (P.p a))⁻¹) ⟶[V] (a' * (P.s (P.p a'))⁻¹)) *
(P.p a ⟶[V] P.p a')` (with the reverse inequality holding automatically via `cm_prop_7_6_kerProj`).
-/
def IsProductTensorPoint {B : VGroupCat.{w, u} V} (P : PtCat B) : Prop :=
  ∀ a a' : P.obj,
    (a ⟶[V] a') ≤ ((a * (P.s (P.p a))⁻¹) ⟶[V] (a' * (P.s (P.p a'))⁻¹)) * (P.p a ⟶[V] P.p a')

@[simp, grind =]
lemma isProductTensorPoint_iff {B : VGroupCat.{w, u} V} (P : PtCat B) :
    IsProductTensorPoint P ↔
      ∀ a a' : P.obj,
        (a ⟶[V] a') ≤ ((a * (P.s (P.p a))⁻¹) ⟶[V] (a' * (P.s (P.p a'))⁻¹)) *
          (P.p a ⟶[V] P.p a') :=
  Iff.rfl

/-- Equivalent equality characterization of `IsProductTensorPoint P`: the hom-value `(a ⟶[V] a')`
equals the tensor product of the kernel-projection hom and the base hom. -/
theorem isProductTensorPoint_iff_eq_tensor {B : VGroupCat.{w, u} V} (P : PtCat B) :
    IsProductTensorPoint P ↔
      ∀ a a' : P.obj,
        (a ⟶[V] a') =
          ((a * (P.s (P.p a))⁻¹) ⟶[V] (a' * (P.s (P.p a'))⁻¹)) * (P.p a ⟶[V] P.p a') :=
  ⟨fun h a a' ↦ le_antisymm (h a a') (cm_prop_7_6_kerProj P.p P.s a a'),
    fun h a a' ↦ le_of_eq (h a a')⟩

section IntegralStrongPoint

variable [IsIntegral V]

/-- Over any integral quantale `V` (not necessarily cartesian), every point whose domain has the
tensor-product `V`-category structure is a strong point in `VGroupCat V`. -/
theorem isStrongPoint_of_isProductTensorPoint {B : VGroupCat.{w, u} V} (P : PtCat B)
    (hP : IsProductTensorPoint P) : IsStrongPoint P := by
  rw [isStrongPoint_iff]
  rintro E g M m hm ⟨u, hu⟩ ⟨v, hv⟩
  have hm_inj : Function.Injective m := (VGroupCat.mono_iff_injective m).mp hm
  have hps (a : P.obj) : P.p (P.s (P.p a)) = P.p a :=
    congrArg (fun q : B ⟶ B ↦ q (P.p a)) P.sec
  have hkerCond (a : P.obj) : P.p (a * (P.s (P.p a))⁻¹) = g (1 : E) := by
    rw [map_mul, map_inv, hps, mul_inv_cancel, map_one]
  let liftKer (a : P.obj) :=
    (VGroupCat.pullbackIsoPullbackObj P.p g).inv
      (VGroupCat.pullbackMk (a * (P.s (P.p a))⁻¹) (1 : E) (hkerCond a))
  have hliftKer (a : P.obj) : Limits.pullback.fst P.p g (liftKer a) = a * (P.s (P.p a))⁻¹ := by
    have hfst :=
      congrArg (fun q ↦ q (liftKer a)) (VGroupCat.pullbackIsoPullbackObj_hom_fst P.p g)
    have hid : (VGroupCat.pullbackIsoPullbackObj P.p g).hom (liftKer a) =
        VGroupCat.pullbackMk (a * (P.s (P.p a))⁻¹) (1 : E) (hkerCond a) :=
      congrArg (fun q : VGroupCat.pullbackObj P.p g ⟶ VGroupCat.pullbackObj P.p g ↦ q _)
        (VGroupCat.pullbackIsoPullbackObj P.p g).inv_hom_id
    rw [← hfst, VGroupCat.comp_apply, hid, VGroupCat.pullbackFst_mk]
  have hbij : Function.Bijective m := by
    refine ⟨hm_inj, fun a ↦ ⟨u (liftKer a) * v (P.p a), ?_⟩⟩
    have hu_a : m (u (liftKer a)) = a * (P.s (P.p a))⁻¹ := by
      calc m (u (liftKer a)) = (u ≫ m) (liftKer a) := rfl
        _ = Limits.pullback.fst P.p g (liftKer a) := congrArg (fun q ↦ q (liftKer a)) hu
        _ = a * (P.s (P.p a))⁻¹ := hliftKer a
    have hv_a : m (v (P.p a)) = P.s (P.p a) := congrArg (fun q ↦ q (P.p a)) hv
    rw [map_mul, hu_a, hv_a, inv_mul_cancel_right]
  refine (VGroupCat.isIso_iff_bijective_and_reflects m).mpr ⟨hbij, fun z z' ↦ ?_⟩
  let a := m z
  let a' := m z'
  have hz : z = u (liftKer a) * v (P.p a) := hm_inj (by
    have hu_a : m (u (liftKer a)) = a * (P.s (P.p a))⁻¹ :=
      (congrArg (fun q ↦ q (liftKer a)) hu).trans (hliftKer a)
    have hv_a : m (v (P.p a)) = P.s (P.p a) := congrArg (fun q ↦ q (P.p a)) hv
    rw [map_mul, hu_a, hv_a, inv_mul_cancel_right])
  have hz' : z' = u (liftKer a') * v (P.p a') := hm_inj (by
    have hu_a' : m (u (liftKer a')) = a' * (P.s (P.p a'))⁻¹ :=
      (congrArg (fun q ↦ q (liftKer a')) hu).trans (hliftKer a')
    have hv_a' : m (v (P.p a')) = P.s (P.p a') := congrArg (fun q ↦ q (P.p a')) hv
    rw [map_mul, hu_a', hv_a', inv_mul_cancel_right])
  have hker_le : ((a * (P.s (P.p a))⁻¹) ⟶[V] (a' * (P.s (P.p a'))⁻¹)) ≤
      (liftKer a ⟶[V] liftKer a') := by
    let p₀ := VGroupCat.pullbackMk (a * (P.s (P.p a))⁻¹) (1 : E) (hkerCond a)
    let p₀' := VGroupCat.pullbackMk (a' * (P.s (P.p a'))⁻¹) (1 : E) (hkerCond a')
    have hp0 : (p₀ ⟶[V] p₀') = ((a * (P.s (P.p a))⁻¹) ⟶[V] (a' * (P.s (P.p a'))⁻¹)) := by
      rw [VGroupCat.pullbackObj_eHom, VGroupCat.pullbackFst_mk, VGroupCat.pullbackFst_mk,
        VGroupCat.pullbackSnd_mk, VGroupCat.pullbackSnd_mk]
      exact le_antisymm inf_le_left (le_inf le_rfl (le_trans le_top
        (by rw [← one_eq_top]; exact eHom_refl (1 : E))))
    rw [← hp0]
    exact VGroupCat.map_le (VGroupCat.pullbackIsoPullbackObj P.p g).inv p₀ p₀'
  calc (m z ⟶[V] m z')
    _ ≤ ((a * (P.s (P.p a))⁻¹) ⟶[V] (a' * (P.s (P.p a'))⁻¹)) * (P.p a ⟶[V] P.p a') :=
        hP a a'
    _ ≤ (u (liftKer a) ⟶[V] u (liftKer a')) * (v (P.p a) ⟶[V] v (P.p a')) :=
        mul_le_mul' (hker_le.trans (VGroupCat.map_le u (liftKer a) (liftKer a')))
          (VGroupCat.map_le v (P.p a) (P.p a'))
    _ ≤ (z ⟶[V] z') := by
        rw [hz, hz']
        exact IsVGroup.mul_functor _ _ _ _

end IntegralStrongPoint

/-- Transfer the ker-projection functoriality property across an isomorphism of points in
`TotalPtCat (VGroupCat V)`. -/
private lemma kerProj_le_of_isIso {B B' : VGroupCat.{w, u} V} {P : PtCat B} {P' : PtCat B'}
    (eDom : P.obj ≅ P'.obj) (eBase : B ≅ B')
    (hp : P.p ≫ eBase.hom = eDom.hom ≫ P'.p)
    (hs : P.s ≫ eDom.hom = eBase.hom ≫ P'.s)
    (hP' : ∀ x y : P'.obj,
      (x ⟶[V] y) ≤ ((x * (P'.s (P'.p x))⁻¹) ⟶[V] (y * (P'.s (P'.p y))⁻¹)))
    (a b : P.obj) :
    (a ⟶[V] b) ≤ ((a * (P.s (P.p a))⁻¹) ⟶[V] (b * (P.s (P.p b))⁻¹)) := by
  have hk (x : P.obj) :
      eDom.hom (x * (P.s (P.p x))⁻¹) = eDom.hom x * (P'.s (P'.p (eDom.hom x)))⁻¹ := by
    have hpx : P'.p (eDom.hom x) = eBase.hom (P.p x) :=
      (congrArg (fun m : P.obj ⟶ B' ↦ m x) hp).symm
    have hsx : eDom.hom (P.s (P.p x)) = P'.s (eBase.hom (P.p x)) :=
      congrArg (fun m : B ⟶ P'.obj ↦ m (P.p x)) hs
    rw [map_mul, map_inv, hpx, hsx]
  have ha : eDom.inv (eDom.hom (a * (P.s (P.p a))⁻¹)) = a * (P.s (P.p a))⁻¹ :=
    congrArg (fun m : P.obj ⟶ P.obj ↦ m (a * (P.s (P.p a))⁻¹)) eDom.hom_inv_id
  have hb : eDom.inv (eDom.hom (b * (P.s (P.p b))⁻¹)) = b * (P.s (P.p b))⁻¹ :=
    congrArg (fun m : P.obj ⟶ P.obj ↦ m (b * (P.s (P.p b))⁻¹)) eDom.hom_inv_id
  calc (a ⟶[V] b)
    _ ≤ (eDom.hom a ⟶[V] eDom.hom b) := VGroupCat.map_le eDom.hom a b
    _ ≤ ((eDom.hom a * (P'.s (P'.p (eDom.hom a)))⁻¹) ⟶[V]
        (eDom.hom b * (P'.s (P'.p (eDom.hom b)))⁻¹)) := hP' _ _
    _ = (eDom.hom (a * (P.s (P.p a))⁻¹) ⟶[V] eDom.hom (b * (P.s (P.p b))⁻¹)) := by
        rw [hk a, hk b]
    _ ≤ (eDom.inv (eDom.hom (a * (P.s (P.p a))⁻¹)) ⟶[V]
        eDom.inv (eDom.hom (b * (P.s (P.p b))⁻¹))) := VGroupCat.map_le eDom.inv _ _
    _ = ((a * (P.s (P.p a))⁻¹) ⟶[V] (b * (P.s (P.p b))⁻¹)) := by rw [ha, hb]

private noncomputable def isoProdObj (A B : VGroupCat.{w, u} V) :
    A ⨯ B ≅ VGroupCat.prodObj A B :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit (pair A B)) (VGroupCat.prodIsLimit A B)

private lemma isoProdObj_hom_fst (A B : VGroupCat.{w, u} V) :
    (isoProdObj A B).hom ≫ VGroupCat.prodFst A B = Limits.prod.fst :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (limit.isLimit (pair A B)) (VGroupCat.prodIsLimit A B) ⟨.left⟩

private lemma isoProdObj_hom_snd (A B : VGroupCat.{w, u} V) :
    (isoProdObj A B).hom ≫ VGroupCat.prodSnd A B = Limits.prod.snd :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (limit.isLimit (pair A B)) (VGroupCat.prodIsLimit A B) ⟨.right⟩

section CartesianProtomodularity

variable [IsCartesianQuantale V]

/-- When `V` is cartesian, `IsProductTensorPoint P` is equivalent to functoriality of the
semidirect-kernel projection `a ↦ a * (P.s (P.p a))⁻¹`. -/
lemma isProductTensorPoint_iff_kerProj_le {B : VGroupCat.{w, u} V} (P : PtCat B) :
    IsProductTensorPoint P ↔
      ∀ a a' : P.obj, (a ⟶[V] a') ≤ ((a * (P.s (P.p a))⁻¹) ⟶[V] (a' * (P.s (P.p a'))⁻¹)) := by
  constructor
  · intro h a a'
    exact (h a a').trans (mul_le_left _ _)
  · intro h a a'
    rw [IsCartesianQuantale.mul_eq_inf]
    exact le_inf (h a a') (VGroupCat.map_le P.p a a')

variable (V) in
/-- For a cartesian quantale `V`, the pullback-stable class `S` (`productPointClass V`) of points
in `VGroupCat V` whose domain carries the product `V`-category structure. -/
@[expose]
noncomputable def productPointClass : PointClass (VGroupCat.{w, u} V) where
  mem _ P := ∀ a a' : P.obj, (a ⟶[V] a') ≤ ((a * (P.s (P.p a))⁻¹) ⟶[V] (a' * (P.s (P.p a'))⁻¹))
  iso_closed B P Q e hP a' b' := by
    let eDom : Q.obj ≅ P.obj := (PtCat.forget B).mapIso e.symm
    have hp : Q.p ≫ (Iso.refl B).hom = eDom.hom ≫ P.p := by
      change Q.p ≫ 𝟙 B = e.inv.hom ≫ P.p
      rw [Category.comp_id]
      exact e.inv.w_p.symm
    have hs : Q.s ≫ eDom.hom = (Iso.refl B).hom ≫ P.s := by
      change Q.s ≫ e.inv.hom = 𝟙 B ≫ P.s
      rw [Category.id_comp]
      exact e.inv.w_s
    exact kerProj_le_of_isIso eDom (Iso.refl B) hp hs hP a' b'
  pullback_stable E B g P hP q q' := by
    let iso := VGroupCat.pullbackIsoPullbackObj P.p g
    let Q := (PtCat.pullback g).obj P
    let isoHom : Q.obj ⟶ VGroupCat.pullbackObj P.p g := iso.hom
    let isoInv : VGroupCat.pullbackObj P.p g ⟶ Q.obj := iso.inv
    let p := isoHom q
    let p' := isoHom q'
    have hfst (x : Q.obj) :
        Limits.pullback.fst P.p g x = VGroupCat.pullbackFst P.p g (isoHom x) :=
      (congrArg (fun m ↦ m x) (VGroupCat.pullbackIsoPullbackObj_hom_fst P.p g)).symm
    have hsnd (x : Q.obj) :
        Limits.pullback.snd P.p g x = VGroupCat.pullbackSnd P.p g (isoHom x) :=
      (congrArg (fun m ↦ m x) (VGroupCat.pullbackIsoPullbackObj_hom_snd P.p g)).symm
    have hp1 (x : Q.obj) :
        VGroupCat.pullbackFst P.p g (isoHom (Q.s (Q.p x))) =
          P.s (g (VGroupCat.pullbackSnd P.p g (isoHom x))) := by
      calc VGroupCat.pullbackFst P.p g (isoHom (Q.s (Q.p x)))
        _ = Limits.pullback.fst P.p g (Q.s (Q.p x)) := (hfst _).symm
        _ = P.s (g (Q.p x)) := by
            change ((Q.s ≫ Limits.pullback.fst P.p g) (Q.p x)) = _
            have hq : Q.s ≫ Limits.pullback.fst P.p g = g ≫ P.s := Limits.pullback.lift_fst _ _ _
            rw [hq]
            rfl
        _ = P.s (g (VGroupCat.pullbackSnd P.p g (isoHom x))) := by rw [← hsnd x]; rfl
    have hp2 (x : Q.obj) :
        VGroupCat.pullbackSnd P.p g (isoHom (Q.s (Q.p x))) =
          VGroupCat.pullbackSnd P.p g (isoHom x) := by
      calc VGroupCat.pullbackSnd P.p g (isoHom (Q.s (Q.p x)))
        _ = Limits.pullback.snd P.p g (Q.s (Q.p x)) := (hsnd _).symm
        _ = Q.p x := congrArg (fun m : E ⟶ E ↦ m (Q.p x)) Q.sec
        _ = VGroupCat.pullbackSnd P.p g (isoHom x) := hsnd x
    have hcond (x : Q.obj) :
        P.p (VGroupCat.pullbackFst P.p g (isoHom x)) =
          g (VGroupCat.pullbackSnd P.p g (isoHom x)) :=
      (isoHom x).2
    have hker1 (x : Q.obj) :
        VGroupCat.pullbackFst P.p g (isoHom (x * (Q.s (Q.p x))⁻¹)) =
          VGroupCat.pullbackFst P.p g (isoHom x) *
            (P.s (P.p (VGroupCat.pullbackFst P.p g (isoHom x))))⁻¹ := by
      rw [map_mul, map_inv, map_mul, map_inv, hp1 x, ← hcond x]
    have hker2 (x : Q.obj) :
        VGroupCat.pullbackSnd P.p g (isoHom (x * (Q.s (Q.p x))⁻¹)) = 1 := by
      rw [map_mul, map_inv, map_mul, map_inv, hp2 x, mul_inv_cancel]
    have hle1 : (q ⟶[V] q') ≤ (p ⟶[V] p') := VGroupCat.map_le isoHom q q'
    have hle2 : (p ⟶[V] p') ≤
        (VGroupCat.pullbackFst P.p g p ⟶[V] VGroupCat.pullbackFst P.p g p') := inf_le_left
    have hle3 := hP (VGroupCat.pullbackFst P.p g p) (VGroupCat.pullbackFst P.p g p')
    have hle4 : (isoHom (q * (Q.s (Q.p q))⁻¹) ⟶[V] isoHom (q' * (Q.s (Q.p q'))⁻¹)) =
        ((VGroupCat.pullbackFst P.p g p *
            (P.s (P.p (VGroupCat.pullbackFst P.p g p)))⁻¹) ⟶[V]
          (VGroupCat.pullbackFst P.p g p' *
            (P.s (P.p (VGroupCat.pullbackFst P.p g p')))⁻¹)) := by
      rw [VGroupCat.pullbackObj_eHom, hker1 q, hker1 q', hker2 q, hker2 q']
      exact le_antisymm inf_le_left (le_inf le_rfl (le_trans le_top
        (by rw [← one_eq_top]; exact eHom_refl (1 : E))))
    have hle5 : (isoHom (q * (Q.s (Q.p q))⁻¹) ⟶[V] isoHom (q' * (Q.s (Q.p q'))⁻¹)) ≤
        ((q * (Q.s (Q.p q))⁻¹) ⟶[V] (q' * (Q.s (Q.p q'))⁻¹)) := by
      have h := VGroupCat.map_le isoInv (isoHom (q * (Q.s (Q.p q))⁻¹))
        (isoHom (q' * (Q.s (Q.p q'))⁻¹))
      have hq : isoInv (isoHom (q * (Q.s (Q.p q))⁻¹)) = q * (Q.s (Q.p q))⁻¹ :=
        congrArg (fun m : Q.obj ⟶ Q.obj ↦ m _) iso.hom_inv_id
      have hq' : isoInv (isoHom (q' * (Q.s (Q.p q'))⁻¹)) = q' * (Q.s (Q.p q'))⁻¹ :=
        congrArg (fun m : Q.obj ⟶ Q.obj ↦ m _) iso.hom_inv_id
      rwa [hq, hq'] at h
    exact (hle1.trans (hle2.trans hle3)).trans (by rw [← hle4]; exact hle5)

@[simp, grind =]
lemma productPointClass_mem_iff {B : VGroupCat.{w, u} V} (P : PtCat B) :
    (productPointClass V).mem P ↔
      ∀ a a' : P.obj,
        (a ⟶[V] a') ≤ ((a * (P.s (P.p a))⁻¹) ⟶[V] (a' * (P.s (P.p a'))⁻¹)) :=
  Iff.rfl

/-- Over a cartesian quantale `V`, membership in `productPointClass V` is equivalent to equality
of `(a ⟶[V] a')` with the product hom-value. -/
theorem productPointClass_mem_iff_eq_prod {B : VGroupCat.{w, u} V} (P : PtCat B) :
    (productPointClass V).mem P ↔
      ∀ a a' : P.obj,
        (a ⟶[V] a') =
          ((a * (P.s (P.p a))⁻¹) ⟶[V] (a' * (P.s (P.p a'))⁻¹)) * (P.p a ⟶[V] P.p a') :=
  (isProductTensorPoint_iff_kerProj_le P).symm.trans (isProductTensorPoint_iff_eq_tensor P)

private instance instIsClosedUnderIsomorphismsProductPointClass :
    (productPointClass.{w, u} V).toObjectProperty.IsClosedUnderIsomorphisms where
  of_iso e hP :=
    kerProj_le_of_isIso
      ((TotalPtCat.dom (VGroupCat.{w, u} V)).mapIso e.symm)
      ((TotalPtCat.cod (VGroupCat.{w, u} V)).mapIso e.symm)
      e.inv.w_p.symm e.inv.w_s hP

/-- For any cartesian quantale `V`, `VGroupCat V` is $S$-protomodular with respect to
`productPointClass V`. -/
theorem isSProtomodular_VGroupCat :
    IsSProtomodular (VGroupCat.{w, u} V) (productPointClass V) := by
  rw [isSProtomodular_iff]
  refine ⟨fun B P hP ↦ isStrongPoint_of_isProductTensorPoint P
      ((isProductTensorPoint_iff_kerProj_le P).mpr hP), ?_⟩
  refine isClosedUnderFiniteLimits_of_terminal_prod_equalizer
    (productPointClass V).toObjectProperty ?_ ?_ ?_
  · intro a a'
    let Punit : TotalPtCat (VGroupCat.{w, u} V) :=
      { base := VGroupCat.unitObj.{w, u} (V := V)
        pt :=
          { obj := VGroupCat.unitObj.{w, u} (V := V)
            p := 𝟙 _
            s := 𝟙 _
            sec := Category.id_comp _ } }
    have hTermUnit : IsTerminal Punit :=
      IsTerminal.ofUniqueHom
        (fun X ↦
          { domHom := (VGroupCat.unitObjIsTerminal.{w, u} (V := V)).from X.pt.obj
            baseHom := (VGroupCat.unitObjIsTerminal.{w, u} (V := V)).from X.base
            w_p := (VGroupCat.unitObjIsTerminal.{w, u} (V := V)).hom_ext _ _
            w_s := (VGroupCat.unitObjIsTerminal.{w, u} (V := V)).hom_ext _ _ })
        (fun _ _ ↦ TotalPtCat.hom_ext
          ((VGroupCat.unitObjIsTerminal.{w, u} (V := V)).hom_ext _ _)
          ((VGroupCat.unitObjIsTerminal.{w, u} (V := V)).hom_ext _ _))
    let eTerm : ⊤_ TotalPtCat (VGroupCat.{w, u} V) ≅ Punit :=
      IsLimit.conePointUniqueUpToIso terminalIsTerminal hTermUnit
    have hsub : ∀ x y : (⊤_ TotalPtCat (VGroupCat.{w, u} V)).pt.obj, x = y := fun x y ↦ by
      have hx : eTerm.inv.domHom (eTerm.hom.domHom x) = x :=
        congrArg (fun m ↦ m.domHom x) eTerm.hom_inv_id
      have hy : eTerm.inv.domHom (eTerm.hom.domHom y) = y :=
        congrArg (fun m ↦ m.domHom y) eTerm.hom_inv_id
      have hu : eTerm.hom.domHom x = eTerm.hom.domHom y :=
        (VGroupCat.unitObj_subsingleton (V := V)).elim _ _
      rw [← hx, ← hy, hu]
    change (a ⟶[V] a') ≤ _
    rw [hsub (a * _) (a' * _)]
    exact le_top.trans (by rw [← one_eq_top]; exact eHom_refl _)
  · intro P₁ P₂ hP₁ hP₂
    have hdom := TotalPtCat.preservesLimitsOfShape_dom_cod
      (C := VGroupCat.{w, u} V) (J := Discrete WalkingPair)
    have instDom := hdom.1
    have instCod := hdom.2
    let domF := TotalPtCat.dom (VGroupCat.{w, u} V)
    let codF := TotalPtCat.cod (VGroupCat.{w, u} V)
    let eDom₀ : domF.obj (P₁ ⨯ P₂) ≅ domF.obj P₁ ⨯ domF.obj P₂ :=
      PreservesLimitPair.iso domF P₁ P₂
    let eDom : (P₁ ⨯ P₂).pt.obj ≅ VGroupCat.prodObj P₁.pt.obj P₂.pt.obj :=
      eDom₀ ≪≫ isoProdObj (domF.obj P₁) (domF.obj P₂)
    let eBase₀ : codF.obj (P₁ ⨯ P₂) ≅ codF.obj P₁ ⨯ codF.obj P₂ :=
      PreservesLimitPair.iso codF P₁ P₂
    let eBase : (P₁ ⨯ P₂).base ≅ VGroupCat.prodObj P₁.base P₂.base :=
      eBase₀ ≪≫ isoProdObj (codF.obj P₁) (codF.obj P₂)
    let Pprod : PtCat (VGroupCat.prodObj P₁.base P₂.base) :=
      { obj := VGroupCat.prodObj P₁.pt.obj P₂.pt.obj
        p := VGroupCat.prodLift (VGroupCat.prodFst _ _ ≫ P₁.pt.p)
          (VGroupCat.prodSnd _ _ ≫ P₂.pt.p)
        s := VGroupCat.prodLift (VGroupCat.prodFst _ _ ≫ P₁.pt.s)
          (VGroupCat.prodSnd _ _ ≫ P₂.pt.s)
        sec := VGroupCat.hom_ext fun b ↦ VGroupCat.ProdCarrier.ext
          (congrArg (fun m ↦ m (VGroupCat.prodFst P₁.base P₂.base b)) P₁.pt.sec)
          (congrArg (fun m ↦ m (VGroupCat.prodSnd P₁.base P₂.base b)) P₂.pt.sec) }
    have hPprod : (productPointClass V).mem Pprod := by
      intro p p'
      exact le_inf (inf_le_left.trans (hP₁ _ _)) (inf_le_right.trans (hP₂ _ _))
    have h_eDom_fst : eDom.hom ≫ VGroupCat.prodFst _ _ = (prod.fst : P₁ ⨯ P₂ ⟶ P₁).domHom := by
      calc (eDom₀.hom ≫ (isoProdObj (domF.obj P₁) (domF.obj P₂)).hom) ≫
            VGroupCat.prodFst (domF.obj P₁) (domF.obj P₂)
        _ = eDom₀.hom ≫ ((isoProdObj (domF.obj P₁) (domF.obj P₂)).hom ≫
            VGroupCat.prodFst (domF.obj P₁) (domF.obj P₂)) := Category.assoc _ _ _
        _ = eDom₀.hom ≫ Limits.prod.fst := by rw [isoProdObj_hom_fst]
        _ = domF.map prod.fst := prodComparison_fst domF P₁ P₂
    have h_eDom_snd : eDom.hom ≫ VGroupCat.prodSnd _ _ = (prod.snd : P₁ ⨯ P₂ ⟶ P₂).domHom := by
      calc (eDom₀.hom ≫ (isoProdObj (domF.obj P₁) (domF.obj P₂)).hom) ≫
            VGroupCat.prodSnd (domF.obj P₁) (domF.obj P₂)
        _ = eDom₀.hom ≫ ((isoProdObj (domF.obj P₁) (domF.obj P₂)).hom ≫
            VGroupCat.prodSnd (domF.obj P₁) (domF.obj P₂)) := Category.assoc _ _ _
        _ = eDom₀.hom ≫ Limits.prod.snd := by rw [isoProdObj_hom_snd]
        _ = domF.map prod.snd := prodComparison_snd domF P₁ P₂
    have h_eBase_fst : eBase.hom ≫ VGroupCat.prodFst _ _ =
        (prod.fst : P₁ ⨯ P₂ ⟶ P₁).baseHom := by
      calc (eBase₀.hom ≫ (isoProdObj (codF.obj P₁) (codF.obj P₂)).hom) ≫
            VGroupCat.prodFst (codF.obj P₁) (codF.obj P₂)
        _ = eBase₀.hom ≫ ((isoProdObj (codF.obj P₁) (codF.obj P₂)).hom ≫
            VGroupCat.prodFst (codF.obj P₁) (codF.obj P₂)) := Category.assoc _ _ _
        _ = eBase₀.hom ≫ Limits.prod.fst := by rw [isoProdObj_hom_fst]
        _ = codF.map prod.fst := prodComparison_fst codF P₁ P₂
    have h_eBase_snd : eBase.hom ≫ VGroupCat.prodSnd _ _ =
        (prod.snd : P₁ ⨯ P₂ ⟶ P₂).baseHom := by
      calc (eBase₀.hom ≫ (isoProdObj (codF.obj P₁) (codF.obj P₂)).hom) ≫
            VGroupCat.prodSnd (codF.obj P₁) (codF.obj P₂)
        _ = eBase₀.hom ≫ ((isoProdObj (codF.obj P₁) (codF.obj P₂)).hom ≫
            VGroupCat.prodSnd (codF.obj P₁) (codF.obj P₂)) := Category.assoc _ _ _
        _ = eBase₀.hom ≫ Limits.prod.snd := by rw [isoProdObj_hom_snd]
        _ = codF.map prod.snd := prodComparison_snd codF P₁ P₂
    have hp_fst : Pprod.p ≫ VGroupCat.prodFst _ _ = VGroupCat.prodFst _ _ ≫ P₁.pt.p :=
      VGroupCat.hom_ext fun _ ↦ rfl
    have hp_snd : Pprod.p ≫ VGroupCat.prodSnd _ _ = VGroupCat.prodSnd _ _ ≫ P₂.pt.p :=
      VGroupCat.hom_ext fun _ ↦ rfl
    have hs_fst : Pprod.s ≫ VGroupCat.prodFst _ _ = VGroupCat.prodFst _ _ ≫ P₁.pt.s :=
      VGroupCat.hom_ext fun _ ↦ rfl
    have hs_snd : Pprod.s ≫ VGroupCat.prodSnd _ _ = VGroupCat.prodSnd _ _ ≫ P₂.pt.s :=
      VGroupCat.hom_ext fun _ ↦ rfl
    have h_p_comm : (P₁ ⨯ P₂).pt.p ≫ eBase.hom = eDom.hom ≫ Pprod.p := by
      refine IsLimit.hom_ext (VGroupCat.prodIsLimit P₁.base P₂.base) ?_
      rintro ⟨_ | _⟩
      · change ((P₁ ⨯ P₂).pt.p ≫ eBase.hom) ≫ VGroupCat.prodFst _ _ =
          (eDom.hom ≫ Pprod.p) ≫ VGroupCat.prodFst _ _
        rw [Category.assoc, h_eBase_fst, ← (prod.fst : P₁ ⨯ P₂ ⟶ P₁).w_p,
          Category.assoc eDom.hom, hp_fst, ← Category.assoc, h_eDom_fst]
      · change ((P₁ ⨯ P₂).pt.p ≫ eBase.hom) ≫ VGroupCat.prodSnd _ _ =
          (eDom.hom ≫ Pprod.p) ≫ VGroupCat.prodSnd _ _
        rw [Category.assoc, h_eBase_snd, ← (prod.snd : P₁ ⨯ P₂ ⟶ P₂).w_p,
          Category.assoc eDom.hom, hp_snd, ← Category.assoc, h_eDom_snd]
    have h_s_comm : (P₁ ⨯ P₂).pt.s ≫ eDom.hom = eBase.hom ≫ Pprod.s := by
      refine IsLimit.hom_ext (VGroupCat.prodIsLimit P₁.pt.obj P₂.pt.obj) ?_
      rintro ⟨_ | _⟩
      · change ((P₁ ⨯ P₂).pt.s ≫ eDom.hom) ≫ VGroupCat.prodFst _ _ =
          (eBase.hom ≫ Pprod.s) ≫ VGroupCat.prodFst _ _
        rw [Category.assoc, h_eDom_fst, (prod.fst : P₁ ⨯ P₂ ⟶ P₁).w_s,
          Category.assoc eBase.hom, hs_fst, ← Category.assoc, h_eBase_fst]
      · change ((P₁ ⨯ P₂).pt.s ≫ eDom.hom) ≫ VGroupCat.prodSnd _ _ =
          (eBase.hom ≫ Pprod.s) ≫ VGroupCat.prodSnd _ _
        rw [Category.assoc, h_eDom_snd, (prod.snd : P₁ ⨯ P₂ ⟶ P₂).w_s,
          Category.assoc eBase.hom, hs_snd, ← Category.assoc, h_eBase_snd]
    exact kerProj_le_of_isIso eDom eBase h_p_comm h_s_comm hPprod
  · intro P₁ P₂ f g hP₁ _
    have hdom := (TotalPtCat.preservesLimitsOfShape_dom_cod
      (C := VGroupCat.{w, u} V) (J := WalkingParallelPair)).1
    let E := equalizer f g
    let ι : E ⟶ P₁ := equalizer.ι f g
    let domF := TotalPtCat.dom (VGroupCat.{w, u} V)
    let eDom : domF.obj E ≅ equalizer (domF.map f) (domF.map g) :=
      PreservesEqualizer.iso domF f g
    have hι_fac : domF.map ι = eDom.hom ≫ equalizer.ι (domF.map f) (domF.map g) :=
      ((Iso.eq_inv_comp eDom).mp (PreservesEqualizer.iso_inv_ι domF f g).symm).symm
    have hi_refl (x x' : domF.obj E) :
        ((domF.map ι) x ⟶[V] (domF.map ι) x') ≤ (x ⟶[V] x') := by
      have heq := VGroupCat.equalizer_reflects_eHom
        (equalizerIsEqualizer (domF.map f) (domF.map g)) (eDom.hom x) (eDom.hom x')
      have hix : (domF.map ι) x = equalizer.ι (domF.map f) (domF.map g) (eDom.hom x) :=
        congrArg (fun m ↦ m x) hι_fac
      have hix' : (domF.map ι) x' = equalizer.ι (domF.map f) (domF.map g) (eDom.hom x') :=
        congrArg (fun m ↦ m x') hι_fac
      have hx : eDom.inv (eDom.hom x) = x := congrArg (fun m ↦ m x) eDom.hom_inv_id
      have hx' : eDom.inv (eDom.hom x') = x' := congrArg (fun m ↦ m x') eDom.hom_inv_id
      calc ((domF.map ι) x ⟶[V] (domF.map ι) x')
        _ = (equalizer.ι (domF.map f) (domF.map g) (eDom.hom x) ⟶[V]
              equalizer.ι (domF.map f) (domF.map g) (eDom.hom x')) := by rw [hix, hix']
        _ = (eDom.hom x ⟶[V] eDom.hom x') := heq
        _ ≤ (eDom.inv (eDom.hom x) ⟶[V] eDom.inv (eDom.hom x')) :=
            VGroupCat.map_le eDom.inv (eDom.hom x) (eDom.hom x')
        _ = (x ⟶[V] x') := by rw [hx, hx']
    have hι_ker (a : E.pt.obj) :
        ι.domHom (a * (E.pt.s (E.pt.p a))⁻¹) =
          ι.domHom a * (P₁.pt.s (P₁.pt.p (ι.domHom a)))⁻¹ := by
      have hp : P₁.pt.p (ι.domHom a) = ι.baseHom (E.pt.p a) :=
        congrArg (fun m : E.pt.obj ⟶ P₁.base ↦ m a) ι.w_p
      have hs : ι.domHom (E.pt.s (E.pt.p a)) = P₁.pt.s (ι.baseHom (E.pt.p a)) :=
        congrArg (fun m : E.base ⟶ P₁.pt.obj ↦ m (E.pt.p a)) ι.w_s
      rw [map_mul, map_inv, hp, hs]
    intro a a'
    calc (a ⟶[V] a')
      _ ≤ (ι.domHom a ⟶[V] ι.domHom a') := VGroupCat.map_le ι.domHom a a'
      _ ≤ ((ι.domHom a * (P₁.pt.s (P₁.pt.p (ι.domHom a)))⁻¹) ⟶[V]
          (ι.domHom a' * (P₁.pt.s (P₁.pt.p (ι.domHom a')))⁻¹)) := hP₁ _ _
      _ = (ι.domHom (a * (E.pt.s (E.pt.p a))⁻¹) ⟶[V]
          ι.domHom (a' * (E.pt.s (E.pt.p a'))⁻¹)) := by rw [hι_ker a, hι_ker a']
      _ ≤ ((a * (E.pt.s (E.pt.p a))⁻¹) ⟶[V] (a' * (E.pt.s (E.pt.p a'))⁻¹)) := hi_refl _ _

end CartesianProtomodularity

section SActionRepresentabilityTheorem

variable [IsCartesianQuantale V]

/-- Extract the conjugation action `Y ⟶ VAutObj X` from a split extension in
`SSplitExtOverCat (productPointClass V) Y X`. -/
private noncomputable def sSplitExtToVAut {Y X : VGroupCat.{w, u} V}
    (E : SSplitExtOverCat (productPointClass V) Y X) : Y ⟶ VAutObj X :=
  let e := E.toSplitExtOverCat
  let φ := splitExtAction e.w e.isKernel e.sec
  { toMonoidHom :=
      { toFun y := (VAutObj.equiv X).symm
          ⟨φ y, fun x x' ↦ (cm_lemma_7_1 e.w e.isKernel e.sec y x x').symm⟩
        map_one' := VAutObj.ext fun x ↦ by
          change φ 1 x = x
          simp [φ]
        map_mul' y₁ y₂ := VAutObj.ext fun x ↦ by
          change φ (y₁ * y₂) x = φ y₁ (φ y₂ x)
          simp [φ] }
    map_le' y₁ y₂ := by
      rw [vAutObj_eHom]
      refine le_iInf fun x ↦ ?_
      change (y₁ ⟶[V] y₂) ≤ (φ y₁ x ⟶[V] φ y₂ x)
      let a := e.β y₁ * e.k x
      let a' := e.β y₂ * e.k x
      have hαa : e.α a = y₁ := by
        have h1 : e.α (e.β y₁) = y₁ := congrArg (fun m : Y ⟶ Y ↦ m y₁) e.sec
        have h2 : e.α (e.k x) = 1 := by
          have h := congrArg (fun m : X ⟶ Y ↦ m x) e.w
          rwa [VGroupCat.comp_apply, VGroupCat.zero_apply] at h
        rw [map_mul, h1, h2, mul_one]
      have hαa' : e.α a' = y₂ := by
        have h1 : e.α (e.β y₂) = y₂ := congrArg (fun m : Y ⟶ Y ↦ m y₂) e.sec
        have h2 : e.α (e.k x) = 1 := by
          have h := congrArg (fun m : X ⟶ Y ↦ m x) e.w
          rwa [VGroupCat.comp_apply, VGroupCat.zero_apply] at h
        rw [map_mul, h1, h2, mul_one]
      have ha_ker : a * (e.β (e.α a))⁻¹ = e.k (φ y₁ x) := by
        rw [hαa, splitExtAction_spec]
      have ha'_ker : a' * (e.β (e.α a'))⁻¹ = e.k (φ y₂ x) := by
        rw [hαa', splitExtAction_spec]
      have hmem : (a ⟶[V] a') ≤ ((a * (e.β (e.α a))⁻¹) ⟶[V] (a' * (e.β (e.α a'))⁻¹)) :=
        (productPointClass_mem_iff e.toPtCat).mp E.mem_S a a'
      calc (y₁ ⟶[V] y₂)
        _ = (y₁ ⟶[V] y₂) * 1 := (mul_one _).symm
        _ ≤ (e.β y₁ ⟶[V] e.β y₂) * (e.k x ⟶[V] e.k x) :=
            mul_le_mul' (VGroupCat.map_le e.β y₁ y₂) (eHom_refl (e.k x))
        _ ≤ (a ⟶[V] a') := IsVGroup.mul_functor _ _ _ _
        _ ≤ ((a * (e.β (e.α a))⁻¹) ⟶[V] (a' * (e.β (e.α a'))⁻¹)) := hmem
        _ = (e.k (φ y₁ x) ⟶[V] e.k (φ y₂ x)) := by rw [ha_ker, ha'_ker]
        _ = (φ y₁ x ⟶[V] φ y₂ x) := VGroupCat.kernel_reflects_eHom e.isKernel _ _ }

private lemma sSplitExtToVAut_respects_iso {Y X : VGroupCat.{w, u} V}
    {E₁ E₂ : SSplitExtOverCat (productPointClass V) Y X}
    (h : sSplitExtOverSetoid (productPointClass V) Y X E₁ E₂) :
    sSplitExtToVAut E₁ = sSplitExtToVAut E₂ := by
  obtain ⟨θ⟩ := h
  refine VGroupCat.hom_ext fun y ↦ VAutObj.ext fun x ↦ ?_
  have hk_inj : Function.Injective E₂.toSplitExtOverCat.k :=
    (VGroupCat.mono_iff_injective E₂.toSplitExtOverCat.k).mp
      (Limits.mono_of_isLimit_fork E₂.toSplitExtOverCat.isKernel)
  apply hk_inj
  have h1 : E₁.toSplitExtOverCat.k ≫ θ.hom.θ = E₂.toSplitExtOverCat.k := θ.hom.comm_k
  have h2 : E₁.toSplitExtOverCat.β ≫ θ.hom.θ = E₂.toSplitExtOverCat.β := θ.hom.comm_β
  have hk₁ (z : X) : θ.hom.θ (E₁.toSplitExtOverCat.k z) = E₂.toSplitExtOverCat.k z :=
    congrArg (fun m ↦ m z) h1
  have hβ₁ (z : Y) : θ.hom.θ (E₁.toSplitExtOverCat.β z) = E₂.toSplitExtOverCat.β z :=
    congrArg (fun m ↦ m z) h2
  change E₂.toSplitExtOverCat.k
      (splitExtAction E₁.toSplitExtOverCat.w E₁.toSplitExtOverCat.isKernel
        E₁.toSplitExtOverCat.sec y x) =
    E₂.toSplitExtOverCat.k
      (splitExtAction E₂.toSplitExtOverCat.w E₂.toSplitExtOverCat.isKernel
        E₂.toSplitExtOverCat.sec y x)
  rw [← hk₁, splitExtAction_spec, splitExtAction_spec, map_mul, map_mul, map_inv, hk₁, hβ₁]

/-- Construct the product-structure split extension in `SSplitExtOverCat (productPointClass V) Y X`
from a `V`-group homomorphism `ψ : Y ⟶ VAutObj X`. -/
private noncomputable def vAutToSSplitExt {Y X : VGroupCat.{w, u} V} (ψ : Y ⟶ VAutObj X) :
    SSplitExtOverCat (productPointClass V) Y X :=
  let φ : Y →* MulAut X :=
    (VAut.toMulAutHom V X).comp ((VAutObj.equiv X).toMonoidHom.comp ψ.toMonoidHom)
  let hbar : ∀ x₁ x₂ : X, ∀ y₁ y₂ : Y,
      (x₁ ⟶[V] x₂) * (y₁ ⟶[V] y₂) ≤ (φ y₁ x₁ ⟶[V] φ y₂ x₂) * (y₁ ⟶[V] y₂) :=
    ((prop_action_rep X Y (isIdempotentVCat_of_isCartesianQuantale Y) φ).2).mpr ⟨ψ, fun _ ↦ rfl⟩
  let E := tensorSemidirectSplitExt X Y φ hbar
  { toSplitExtOverCat := E
    mem_S p q := by
      let p0 : X ⋊[φ] Y := p
      let q0 : X ⋊[φ] Y := q
      have hdecomp (r : X ⋊[φ] Y) :
          r * (SemidirectProduct.inr r.right)⁻¹ = SemidirectProduct.inl r.left := by
        have hr : SemidirectProduct.inl r.left * SemidirectProduct.inr r.right = r := by
          ext <;> simp
        calc r * (SemidirectProduct.inr r.right)⁻¹
          _ = (SemidirectProduct.inl r.left * SemidirectProduct.inr r.right) *
              (SemidirectProduct.inr r.right)⁻¹ := by rw [hr]
          _ = SemidirectProduct.inl r.left := mul_inv_cancel_right _ _
      have hp : (p * (E.β (E.α p))⁻¹ : E.A) = (SemidirectProduct.inl p0.left : X ⋊[φ] Y) :=
        hdecomp p0
      have hq : (q * (E.β (E.α q))⁻¹ : E.A) = (SemidirectProduct.inl q0.left : X ⋊[φ] Y) :=
        hdecomp q0
      rw [hp, hq]
      change (p0.left ⟶[V] q0.left) * (p0.right ⟶[V] q0.right) ≤
        (p0.left ⟶[V] q0.left) * (1 ⟶[V] (1 : Y))
      calc (p0.left ⟶[V] q0.left) * (p0.right ⟶[V] q0.right)
        _ ≤ (p0.left ⟶[V] q0.left) := mul_le_left _ _
        _ = (p0.left ⟶[V] q0.left) * 1 := (mul_one _).symm
        _ ≤ (p0.left ⟶[V] q0.left) * (1 ⟶[V] (1 : Y)) := mul_le_mul_left' (eHom_refl (1 : Y)) _ }

/-- Explicit $S$-actor representation of `X : VGroupCat V` by `VAutObj X` when `V` is
cartesian. -/
noncomputable def vAutSActorRep (X : VGroupCat.{w, u} V) :
    SActorRep (productPointClass V) X where
  actor := VAutObj X
  equiv Y :=
    { toFun := Quotient.lift sSplitExtToVAut fun _ _ h ↦ sSplitExtToVAut_respects_iso h
      invFun ψ := SSplExtObj.mk (vAutToSSplitExt ψ)
      left_inv x := by
        induction x using SSplExtObj.ind with | h E =>
        change SSplExtObj.mk (vAutToSSplitExt (sSplitExtToVAut E)) = SSplExtObj.mk E
        rw [SSplExtObj.mk_eq_mk_iff]
        let e := E.toSplitExtOverCat
        let ψ := sSplitExtToVAut E
        let E' := (vAutToSSplitExt ψ).toSplitExtOverCat
        let φ := splitExtAction e.w e.isKernel e.sec
        let φ' : Y →* MulAut X :=
          (VAut.toMulAutHom V X).comp ((VAutObj.equiv X).toMonoidHom.comp ψ.toMonoidHom)
        have hφ : φ' = φ := MonoidHom.ext fun y ↦ MulEquiv.ext fun _ ↦ rfl
        let liftFun : X ⋊[φ'] Y →* e.A :=
          SemidirectProduct.lift e.k.toMonoidHom e.β.toMonoidHom fun y ↦ MonoidHom.ext fun x ↦ by
            change e.k (φ' y x) = e.β y * e.k x * (e.β y)⁻¹
            rw [hφ, splitExtAction_spec]
        have hk_inj : Function.Injective e.k :=
          (VGroupCat.mono_iff_injective e.k).mp (Limits.mono_of_isLimit_fork e.isKernel)
        have hbij : Function.Bijective liftFun := by
          refine ⟨fun p q hpq ↦ ?_, fun a ↦ ?_⟩
          · have hα1 : e.α (liftFun p) = p.right := by
              change e.α (e.k p.left * e.β p.right) = p.right
              have hk0 : e.α (e.k p.left) = 1 := by
                have h := congrArg (fun m : X ⟶ Y ↦ m p.left) e.w
                rwa [VGroupCat.comp_apply, VGroupCat.zero_apply] at h
              have hs0 : e.α (e.β p.right) = p.right := congrArg (fun m : Y ⟶ Y ↦ m p.right) e.sec
              rw [map_mul, hk0, one_mul, hs0]
            have hα2 : e.α (liftFun q) = q.right := by
              change e.α (e.k q.left * e.β q.right) = q.right
              have hk0 : e.α (e.k q.left) = 1 := by
                have h := congrArg (fun m : X ⟶ Y ↦ m q.left) e.w
                rwa [VGroupCat.comp_apply, VGroupCat.zero_apply] at h
              have hs0 : e.α (e.β q.right) = q.right := congrArg (fun m : Y ⟶ Y ↦ m q.right) e.sec
              rw [map_mul, hk0, one_mul, hs0]
            have hright : p.right = q.right := by rw [← hα1, ← hα2, hpq]
            have hleft : p.left = q.left := hk_inj (by
              have he : e.k p.left * e.β p.right = e.k q.left * e.β q.right := hpq
              rw [hright] at he
              exact mul_right_cancel he)
            exact SemidirectProduct.ext hleft hright
          · have hker : e.α (a * (e.β (e.α a))⁻¹) = 1 := by
              have hs0 : e.α (e.β (e.α a)) = e.α a :=
                congrArg (fun m : Y ⟶ Y ↦ m (e.α a)) e.sec
              rw [map_mul, map_inv, hs0, mul_inv_cancel]
            obtain ⟨x₀, hx₀⟩ := VGroupCat.exists_kernel_lift e.isKernel hker
            refine ⟨⟨x₀, e.α a⟩, ?_⟩
            change e.k x₀ * e.β (e.α a) = a
            rw [hx₀, inv_mul_cancel_right]
        let eGrp : X ⋊[φ'] Y ≃* e.A := MulEquiv.ofBijective liftFun hbij
        have heGrp_inv : ∀ x y, eGrp ⟨x, y⟩ = e.k x * e.β y := fun _ _ ↦ rfl
        let θInv : E'.A ⟶ e.A :=
          ⟨eGrp.toMonoidHom, fun p q ↦ by
            change (p.left ⟶[V] q.left) * (p.right ⟶[V] q.right) ≤
              ((e.k p.left * e.β p.right) ⟶[V] (e.k q.left * e.β q.right))
            exact cm_prop_7_6 e.β e.isKernel p.left q.left p.right q.right⟩
        let θHom : e.A ⟶ E'.A :=
          ⟨eGrp.symm.toMonoidHom, fun a a' ↦ by
            let p : X ⋊[φ'] Y := eGrp.symm a
            let q : X ⋊[φ'] Y := eGrp.symm a'
            have hap : e.k p.left * e.β p.right = a := by
              simpa [heGrp_inv] using eGrp.apply_symm_apply a
            have haq : e.k q.left * e.β q.right = a' := by
              simpa [heGrp_inv] using eGrp.apply_symm_apply a'
            have hαp : e.α a = p.right := by
              have hk0 : e.α (e.k p.left) = 1 := by
                have h := congrArg (fun m : X ⟶ Y ↦ m p.left) e.w
                rwa [VGroupCat.comp_apply, VGroupCat.zero_apply] at h
              have hs0 : e.α (e.β p.right) = p.right := congrArg (fun m : Y ⟶ Y ↦ m p.right) e.sec
              rw [← hap, map_mul, hk0, one_mul, hs0]
            have hαq : e.α a' = q.right := by
              have hk0 : e.α (e.k q.left) = 1 := by
                have h := congrArg (fun m : X ⟶ Y ↦ m q.left) e.w
                rwa [VGroupCat.comp_apply, VGroupCat.zero_apply] at h
              have hs0 : e.α (e.β q.right) = q.right := congrArg (fun m : Y ⟶ Y ↦ m q.right) e.sec
              rw [← haq, map_mul, hk0, one_mul, hs0]
            have hkp : e.k p.left = a * (e.β (e.α a))⁻¹ := by
              rw [hαp, ← hap, mul_inv_cancel_right]
            have hkq : e.k q.left = a' * (e.β (e.α a'))⁻¹ := by
              rw [hαq, ← haq, mul_inv_cancel_right]
            have hmem : (a ⟶[V] a') ≤ ((a * (e.β (e.α a))⁻¹) ⟶[V] (a' * (e.β (e.α a'))⁻¹)) :=
              (productPointClass_mem_iff e.toPtCat).mp E.mem_S a a'
            have hleft : (a ⟶[V] a') ≤ (p.left ⟶[V] q.left) := by
              calc (a ⟶[V] a')
                _ ≤ ((a * (e.β (e.α a))⁻¹) ⟶[V] (a' * (e.β (e.α a'))⁻¹)) := hmem
                _ = (e.k p.left ⟶[V] e.k q.left) := by rw [hkp, hkq]
                _ = (p.left ⟶[V] q.left) := VGroupCat.kernel_reflects_eHom e.isKernel _ _
            have hright : (a ⟶[V] a') ≤ (p.right ⟶[V] q.right) := by
              rw [← hαp, ← hαq]
              exact VGroupCat.map_le e.α a a'
            change (a ⟶[V] a') ≤ (p.left ⟶[V] q.left) * (p.right ⟶[V] q.right)
            rw [IsCartesianQuantale.mul_eq_inf]
            exact le_inf hleft hright⟩
        have hIso : E' ≅ e := SplitExtOverCat.isoMk
          ⟨θInv, θHom, VGroupCat.hom_ext fun p ↦ eGrp.symm_apply_apply p,
            VGroupCat.hom_ext fun a ↦ eGrp.apply_symm_apply a⟩
          (VGroupCat.hom_ext fun x ↦ by
            change e.k x * e.β (1 : Y) = e.k x
            rw [map_one, mul_one])
          (VGroupCat.hom_ext fun p ↦ by
            have hk0 : e.α (e.k p.left) = 1 := by
              have h := congrArg (fun m : X ⟶ Y ↦ m p.left) e.w
              rwa [VGroupCat.comp_apply, VGroupCat.zero_apply] at h
            have hs0 : e.α (e.β p.right) = p.right := congrArg (fun m : Y ⟶ Y ↦ m p.right) e.sec
            change e.α (e.k p.left * e.β p.right) = p.right
            rw [map_mul, hk0, one_mul, hs0])
          (VGroupCat.hom_ext fun y ↦ by
            change e.k (1 : X) * e.β y = e.β y
            rw [map_one, one_mul])
        exact ⟨hIso⟩
      right_inv ψ := by
        change sSplitExtToVAut (vAutToSSplitExt ψ) = ψ
        refine VGroupCat.hom_ext fun y ↦ VAutObj.ext fun x ↦ ?_
        let φ : Y →* MulAut X :=
          (VAut.toMulAutHom V X).comp ((VAutObj.equiv X).toMonoidHom.comp ψ.toMonoidHom)
        let E := vAutToSSplitExt ψ
        let e := E.toSplitExtOverCat
        have hk_inj : Function.Injective e.k :=
          (VGroupCat.mono_iff_injective e.k).mp (Limits.mono_of_isLimit_fork e.isKernel)
        apply hk_inj
        change e.k (splitExtAction e.w e.isKernel e.sec y x) = e.k (VAutObj.equiv X (ψ y) x)
        have hspec := splitExtAction_spec e.w e.isKernel e.sec y x
        have hsemi : (SemidirectProduct.inr y : X ⋊[φ] Y) * SemidirectProduct.inl x *
            (SemidirectProduct.inr y)⁻¹ = SemidirectProduct.inl (φ y x) := by
          ext <;> simp
        have hconj : e.β y * e.k x * (e.β y)⁻¹ = e.k (VAutObj.equiv X (ψ y) x) := hsemi
        exact hspec.trans hconj }
  equiv_pullback f x := by
    induction x using SSplExtObj.ind with | h E =>
    change sSplitExtToVAut (SSplitExtOverCat.pullbackObj f E) = f ≫ sSplitExtToVAut E
    refine VGroupCat.hom_ext fun y' ↦ VAutObj.ext fun x₀ ↦ ?_
    let E' := SSplitExtOverCat.pullbackObj f E
    let e := E.toSplitExtOverCat
    let e' := E'.toSplitExtOverCat
    have hk_inj : Function.Injective e.k :=
      (VGroupCat.mono_iff_injective e.k).mp (Limits.mono_of_isLimit_fork e.isKernel)
    apply hk_inj
    let π₁ : e'.A ⟶ e.A := Limits.pullback.fst e.α f
    have hfst_k : e'.k ≫ π₁ = e.k := Limits.pullback.lift_fst _ _ _
    have hfst_β : e'.β ≫ π₁ = f ≫ e.β := Limits.pullback.lift_fst _ _ _
    have hk' (z : X) : π₁ (e'.k z) = e.k z :=
      congrArg (fun m : X ⟶ e.A ↦ m z) hfst_k
    have hβ' (z : _) : π₁ (e'.β z) = e.β (f z) :=
      congrArg (fun m ↦ m z) hfst_β
    change e.k (splitExtAction e'.w e'.isKernel e'.sec y' x₀) =
      e.k (splitExtAction e.w e.isKernel e.sec (f y') x₀)
    rw [← hk', splitExtAction_spec, splitExtAction_spec, map_mul, map_mul, map_inv, hβ', hk']

@[simp]
lemma vAutSActorRep_actor (X : VGroupCat.{w, u} V) :
    (vAutSActorRep X).actor = VAutObj X := by
  unfold vAutSActorRep
  rfl

/-- For any cartesian quantale `V`, `VGroupCat V` is $S$-action representable with respect to
`productPointClass V`, with actor `VAutObj X` for each `V`-group `X`. -/
theorem isSActionRepresentable_VGroupCat :
    IsSActionRepresentable (VGroupCat.{w, u} V) (productPointClass V) :=
  (isSActionRepresentable_iff (productPointClass V)).mpr
    ⟨isSProtomodular_VGroupCat, fun X ↦ (hasSActorObj_iff (productPointClass V) X).mpr
      ⟨vAutSActorRep X⟩⟩

/-- Combined statement of the Section 4 Theorem (`VGp_SLacc_submitted.tex`, L307--309):
`VGroupCat V` is $S$-action representable with respect to `productPointClass V`, and for each
`X : VGroupCat V` the functor `sSplExtFunctor (productPointClass V) X` is represented by
`VAutObj X`. -/
theorem isSActionRepresentable_VGroupCat_with_vAut :
    IsSActionRepresentable (VGroupCat.{w, u} V) (productPointClass V) ∧
      ∀ X : VGroupCat.{w, u} V,
        ∃ R : SActorRep (productPointClass V) X, R.actor = VAutObj X :=
  ⟨isSActionRepresentable_VGroupCat, fun X ↦ ⟨vAutSActorRep X, vAutSActorRep_actor X⟩⟩

end SActionRepresentabilityTheorem

end SProtomodularity

end Papers.arxiv_2602_09241
