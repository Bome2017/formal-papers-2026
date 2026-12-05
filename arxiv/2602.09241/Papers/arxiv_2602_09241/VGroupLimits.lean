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

public import Papers.arxiv_2602_09241.CategoricalPrelims
public import Papers.arxiv_2602_09241.VCategoryAndGroup

import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Finite Limits, Pointedness, and Split Semidirect Extensions in `VGroupCat V`

This module develops the finite-limit and pointedness infrastructure for the category
`VGroupCat V` of $V$-groups (Section 4 of Clementino--Montoli, *Algebraic exponentiation and
action representability for $V$-groups*, `arXiv:2602.09241v1`), together with complete internal
proofs of the cited `[CM]` prerequisites (Lemma 7.1, Theorem 7.2 `\label{t:tensor}`, and
Proposition 7.6) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_09241.VGroupCat.subgroupObj`,
  `Papers.arxiv_2602_09241.VGroupCat.prodObj`,
  `Papers.arxiv_2602_09241.VGroupCat.equalizerObj`,
  `Papers.arxiv_2602_09241.VGroupCat.pullbackObj`,
  `Papers.arxiv_2602_09241.VGroupCat.instHasFiniteLimits`: explicit subgroups, products,
  equalizers, pullbacks, and finite completeness of `VGroupCat V`.
- `Papers.arxiv_2602_09241.VGroupCat.instHasZeroMorphisms`,
  `Papers.arxiv_2602_09241.VGroupCat.instHasZeroObject`,
  `Papers.arxiv_2602_09241.VGroupCat.kernelObj`,
  `Papers.arxiv_2602_09241.VGroupCat.mono_iff_injective`: pointedness, kernels, isometric
  kernel/equalizer embeddings, and characterization of monomorphisms when `V` is integral.
- `Papers.arxiv_2602_09241.cm_lemma_7_1`,
  `Papers.arxiv_2602_09241.cm_prop_7_6`,
  `Papers.arxiv_2602_09241.cm_theorem_7_2`,
  `Papers.arxiv_2602_09241.tensorSemidirectSplitExt`: internal proofs of `[CM]` Lemma 7.1,
  Proposition 7.6, and Theorem 7.2.

## Source correspondence

- `VGp_SLacc_submitted.tex`, Section 4 (pointedness of `VGrp`, `[CM]` Lemma 7.1, Proposition 7.6,
  and Theorem 7.2 `\label{t:tensor}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_09241

open CategoryTheory CategoryTheory.Limits MultiplicativeLattice ZeroObject
open scoped Papers.arxiv_2602_09241.QuantaleMonoidal

universe w u

section LimitsAndPointedness

namespace VGroupCat

variable {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-! ### Induced `V`-Group Structure on Subgroups, Products, Equalizers, and Pullbacks -/

/-- Equip a subgroup `H ≤ X` of a `V`-group `X` with the induced `V`-category structure
`(x ⟶[V] y) := ((x : X) ⟶[V] (y : X))`. -/
@[expose, instance_reducible]
def subgroupEnrichedCategory (X : Type u) [Group X] [EnrichedCategory V X] (H : Subgroup X) :
    EnrichedCategory V H :=
  enrichedCategoryOfQuantaleRel (fun x y : H ↦ ((x : X) ⟶[V] (y : X)))
    (fun x ↦ eHom_refl (x : X))
    (fun x y z ↦ eHom_trans (x : X) (y : X) (z : X))

lemma subgroup_isVGroup (X : Type u) [Group X] [EnrichedCategory V X] [IsVGroup V X]
    (H : Subgroup X) :
    @IsVGroup V _ _ _ H _ (subgroupEnrichedCategory (V := V) X H) :=
  let instEC : EnrichedCategory V H := subgroupEnrichedCategory (V := V) X H
  @IsVGroup.mk V _ _ _ H _ instEC fun x₁ x₂ y₁ y₂ ↦
    IsVGroup.mul_functor (V := V) (x₁ : X) (x₂ : X) (y₁ : X) (y₂ : X)

/-- Bundled subgroup of `X : VGroupCat V` with the induced `V`-category structure. -/
@[expose]
def subgroupObj (X : VGroupCat.{w, u} V) (H : Subgroup X) : VGroupCat.{w, u} V :=
  @VGroupCat.mk V _ _ _ H inferInstance (subgroupEnrichedCategory (V := V) X H)
    (subgroup_isVGroup (V := V) X H)

/-- The inclusion morphism `subgroupObj X H ⟶ X` in `VGroupCat V`. -/
@[expose]
def subgroupSubtype (X : VGroupCat.{w, u} V) (H : Subgroup X) : subgroupObj X H ⟶ X :=
  ⟨H.subtype, fun _ _ ↦ le_rfl⟩

@[simp]
lemma subgroupObj_eHom {X : VGroupCat.{w, u} V} (H : Subgroup X) (x y : subgroupObj X H) :
    (x ⟶[V] y) = (subgroupSubtype X H x ⟶[V] subgroupSubtype X H y) := rfl

lemma subgroupSubtype_injective {X : VGroupCat.{w, u} V} (H : Subgroup X) :
    Function.Injective (subgroupSubtype X H) :=
  H.subtype_injective

/-- Carrier wrapper for the categorical binary product in `VGroupCat V`, avoiding instance
clashes with `TauCeti.tensorEnrichedCategory` on `X × Y`. -/
structure ProdCarrier (X Y : Type u) where
  /-- First coordinate. -/
  fst : X
  /-- Second coordinate. -/
  snd : Y

namespace ProdCarrier

variable {X Y : Type u}

@[ext]
lemma ext {a b : ProdCarrier X Y} (h₁ : a.fst = b.fst) (h₂ : a.snd = b.snd) : a = b := by
  cases a
  cases b
  congr

instance [Group X] [Group Y] : Group (ProdCarrier X Y) where
  mul a b := ⟨a.fst * b.fst, a.snd * b.snd⟩
  one := ⟨1, 1⟩
  inv a := ⟨a.fst⁻¹, a.snd⁻¹⟩
  mul_assoc a b c := ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul a := ext (one_mul _) (one_mul _)
  mul_one a := ext (mul_one _) (mul_one _)
  inv_mul_cancel a := ext (inv_mul_cancel _) (inv_mul_cancel _)

/-- First coordinate projection `ProdCarrier X Y →* X`. -/
@[expose]
def fstHom (X Y : Type u) [Group X] [Group Y] : ProdCarrier X Y →* X where
  toFun p := p.fst
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Second coordinate projection `ProdCarrier X Y →* Y`. -/
@[expose]
def sndHom (X Y : Type u) [Group X] [Group Y] : ProdCarrier X Y →* Y where
  toFun p := p.snd
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
lemma mul_fst [Group X] [Group Y] (a b : ProdCarrier X Y) : (a * b).fst = a.fst * b.fst := rfl

@[simp]
lemma mul_snd [Group X] [Group Y] (a b : ProdCarrier X Y) : (a * b).snd = a.snd * b.snd := rfl

@[simp]
lemma one_fst [Group X] [Group Y] : (1 : ProdCarrier X Y).fst = 1 := rfl

@[simp]
lemma one_snd [Group X] [Group Y] : (1 : ProdCarrier X Y).snd = 1 := rfl

@[simp]
lemma inv_fst [Group X] [Group Y] (a : ProdCarrier X Y) : a⁻¹.fst = a.fst⁻¹ := rfl

@[simp]
lemma inv_snd [Group X] [Group Y] (a : ProdCarrier X Y) : a⁻¹.snd = a.snd⁻¹ := rfl

end ProdCarrier

/-- Binary product `V`-category structure on `ProdCarrier X Y` with
`(p ⟶[V] q) := (p.fst ⟶[V] q.fst) ⊓ (p.snd ⟶[V] q.snd)`. -/
@[expose, instance_reducible]
def prodEnrichedCategory (X Y : Type u) [EnrichedCategory V X] [EnrichedCategory V Y] :
    EnrichedCategory V (ProdCarrier X Y) :=
  enrichedCategoryOfQuantaleRel
    (fun p q : ProdCarrier X Y ↦ (p.fst ⟶[V] q.fst) ⊓ (p.snd ⟶[V] q.snd))
    (fun p ↦ le_inf (eHom_refl p.fst) (eHom_refl p.snd))
    (fun p q r ↦ le_inf
      ((mul_le_mul' inf_le_left inf_le_left).trans (eHom_trans p.fst q.fst r.fst))
      ((mul_le_mul' inf_le_right inf_le_right).trans (eHom_trans p.snd q.snd r.snd)))

lemma prod_isVGroup (X Y : Type u) [Group X] [EnrichedCategory V X] [IsVGroup V X]
    [Group Y] [EnrichedCategory V Y] [IsVGroup V Y] :
    @IsVGroup V _ _ _ (ProdCarrier X Y) _ (prodEnrichedCategory (V := V) X Y) :=
  let instEC : EnrichedCategory V (ProdCarrier X Y) := prodEnrichedCategory (V := V) X Y
  @IsVGroup.mk V _ _ _ (ProdCarrier X Y) _ instEC fun p₁ p₂ q₁ q₂ ↦ le_inf
    ((mul_le_mul' inf_le_left inf_le_left).trans (IsVGroup.mul_functor p₁.fst p₂.fst q₁.fst q₂.fst))
    ((mul_le_mul' inf_le_right inf_le_right).trans
      (IsVGroup.mul_functor p₁.snd p₂.snd q₁.snd q₂.snd))

/-- Explicit binary product object `X × Y` in `VGroupCat V`. -/
@[expose]
def prodObj (X Y : VGroupCat.{w, u} V) : VGroupCat.{w, u} V :=
  @VGroupCat.mk V _ _ _ (ProdCarrier X Y) inferInstance (prodEnrichedCategory (V := V) X Y)
    (prod_isVGroup (V := V) X Y)

/-- First projection `prodObj X Y ⟶ X` in `VGroupCat V`. -/
@[expose]
def prodFst (X Y : VGroupCat.{w, u} V) : prodObj X Y ⟶ X :=
  ⟨ProdCarrier.fstHom X Y, fun _ _ ↦ inf_le_left⟩

/-- Second projection `prodObj X Y ⟶ Y` in `VGroupCat V`. -/
@[expose]
def prodSnd (X Y : VGroupCat.{w, u} V) : prodObj X Y ⟶ Y :=
  ⟨ProdCarrier.sndHom X Y, fun _ _ ↦ inf_le_right⟩

@[simp]
lemma prodObj_eHom {X Y : VGroupCat.{w, u} V} (p q : prodObj X Y) :
    (p ⟶[V] q) = (prodFst X Y p ⟶[V] prodFst X Y q) ⊓ (prodSnd X Y p ⟶[V] prodSnd X Y q) :=
  rfl

/-- Pairing morphism `W ⟶ prodObj X Y` in `VGroupCat V`. -/
@[expose]
def prodLift {W X Y : VGroupCat.{w, u} V} (f : W ⟶ X) (g : W ⟶ Y) : W ⟶ prodObj X Y :=
  ⟨({ toFun := fun w ↦ ⟨f w, g w⟩
      map_one' := ProdCarrier.ext (map_one f) (map_one g)
      map_mul' := fun a b ↦ ProdCarrier.ext (map_mul f a b) (map_mul g a b) } :
      W →* ProdCarrier X Y),
   fun w w' ↦ le_inf (map_le f w w') (map_le g w w')⟩

@[simp]
lemma prodLift_fst_apply {W X Y : VGroupCat.{w, u} V} (f : W ⟶ X) (g : W ⟶ Y) (w : W) :
    prodFst X Y (prodLift f g w) = f w := rfl

@[simp]
lemma prodLift_snd_apply {W X Y : VGroupCat.{w, u} V} (f : W ⟶ X) (g : W ⟶ Y) (w : W) :
    prodSnd X Y (prodLift f g w) = g w := rfl

/-- The binary product fan `(prodFst X Y, prodSnd X Y)` is a limit cone in `VGroupCat V`. -/
@[expose]
def prodIsLimit (X Y : VGroupCat.{w, u} V) :
    IsLimit (BinaryFan.mk (prodFst X Y) (prodSnd X Y)) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ prodLift f g)
    (fun _ _ ↦ hom_ext fun _ ↦ rfl)
    (fun _ _ ↦ hom_ext fun _ ↦ rfl)
    (fun _ _ _ hm₁ hm₂ ↦ hom_ext fun w ↦ by
      change (⟨_, _⟩ : ProdCarrier X Y) = ⟨_, _⟩
      exact ProdCarrier.ext (congrArg (fun k ↦ k w) hm₁) (congrArg (fun k ↦ k w) hm₂))

instance hasBinaryProduct (X Y : VGroupCat.{w, u} V) : HasBinaryProduct X Y :=
  HasLimit.mk ⟨BinaryFan.mk (prodFst X Y) (prodSnd X Y), prodIsLimit X Y⟩

instance instHasBinaryProducts : HasBinaryProducts (VGroupCat.{w, u} V) :=
  hasBinaryProducts_of_hasLimit_pair (VGroupCat.{w, u} V)

/-- Equalizer subgroup `{x : X // f x = g x}` of two parallel morphisms in `VGroupCat V`. -/
@[expose]
def eqSubgroup {X Y : VGroupCat.{w, u} V} (f g : X ⟶ Y) : Subgroup X :=
  MonoidHom.eqLocus f.toMonoidHom g.toMonoidHom

/-- Explicit equalizer object of `f, g : X ⟶ Y` in `VGroupCat V`. -/
@[expose]
def equalizerObj {X Y : VGroupCat.{w, u} V} (f g : X ⟶ Y) : VGroupCat.{w, u} V :=
  subgroupObj X (eqSubgroup f g)

/-- Equalizer inclusion `equalizerObj f g ⟶ X` in `VGroupCat V`. -/
@[expose]
def equalizerι {X Y : VGroupCat.{w, u} V} (f g : X ⟶ Y) : equalizerObj f g ⟶ X :=
  subgroupSubtype X (eqSubgroup f g)

lemma equalizer_cond {X Y : VGroupCat.{w, u} V} (f g : X ⟶ Y) :
    equalizerι f g ≫ f = equalizerι f g ≫ g :=
  hom_ext fun x ↦ x.2

/-- The equalizer fork `(equalizerι f g, equalizer_cond f g)` is a limit cone in `VGroupCat V`. -/
@[expose]
def equalizerIsLimit {X Y : VGroupCat.{w, u} V} (f g : X ⟶ Y) :
    IsLimit (Fork.ofι (equalizerι f g) (equalizer_cond f g)) :=
  Fork.IsLimit.mk _
    (fun s ↦
      ⟨MonoidHom.codRestrict s.ι.toMonoidHom (eqSubgroup f g) fun w ↦
        congrArg (fun k : s.pt ⟶ Y ↦ k w) s.condition,
       fun w w' ↦ map_le s.ι w w'⟩)
    (fun _ ↦ hom_ext fun _ ↦ rfl)
    (fun _ _ hm ↦ hom_ext fun w ↦ Subtype.ext (congrArg (fun k ↦ k w) hm))

instance hasEqualizer {X Y : VGroupCat.{w, u} V} (f g : X ⟶ Y) : HasLimit (parallelPair f g) :=
  HasLimit.mk ⟨Fork.ofι (equalizerι f g) (equalizer_cond f g), equalizerIsLimit f g⟩

instance instHasEqualizers : HasEqualizers (VGroupCat.{w, u} V) :=
  hasEqualizers_of_hasLimit_parallelPair (VGroupCat.{w, u} V)

/-- Any equalizer morphism `i : K ⟶ A` of `f, g : A ⟶ B` in `VGroupCat V` embeds
`(K, · ⟶[V] ·)` isometrically into `(A, · ⟶[V] ·)`. -/
lemma equalizer_reflects_eHom {K A B : VGroupCat.{w, u} V} {i : K ⟶ A} {f g : A ⟶ B}
    {w : i ≫ f = i ≫ g} (hi : IsLimit (Fork.ofι i w)) (x x' : K) :
    (i x ⟶[V] i x') = (x ⟶[V] x') := by
  refine le_antisymm ?_ (map_le i x x')
  let e : K ≅ equalizerObj f g := IsLimit.conePointUniqueUpToIso hi (equalizerIsLimit f g)
  have hi_fac : e.hom ≫ equalizerι f g = i :=
    IsLimit.conePointUniqueUpToIso_hom_comp hi (equalizerIsLimit f g) .zero
  have hix : i x = equalizerι f g (e.hom x) := (congrArg (fun m : K ⟶ A ↦ m x) hi_fac).symm
  have hix' : i x' = equalizerι f g (e.hom x') := (congrArg (fun m : K ⟶ A ↦ m x') hi_fac).symm
  have hle : (e.hom x ⟶[V] e.hom x') ≤ (x ⟶[V] x') := by
    have hx : e.inv (e.hom x) = x := congrArg (fun m : K ⟶ K ↦ m x) e.hom_inv_id
    have hx' : e.inv (e.hom x') = x' := congrArg (fun m : K ⟶ K ↦ m x') e.hom_inv_id
    simpa [hx, hx'] using map_le e.inv (e.hom x) (e.hom x')
  rw [hix, hix']
  exact hle

/-- Pullback subgroup `{p : prodObj X Y // f p.fst = g p.snd}` inside `prodObj X Y`. -/
@[expose]
def pullbackSubgroup {X Y Z : VGroupCat.{w, u} V} (f : X ⟶ Z) (g : Y ⟶ Z) :
    Subgroup (prodObj X Y) :=
  MonoidHom.eqLocus (prodFst X Y ≫ f).toMonoidHom (prodSnd X Y ≫ g).toMonoidHom

/-- Explicit pullback object of `f : X ⟶ Z` and `g : Y ⟶ Z` in `VGroupCat V`. -/
@[expose]
def pullbackObj {X Y Z : VGroupCat.{w, u} V} (f : X ⟶ Z) (g : Y ⟶ Z) : VGroupCat.{w, u} V :=
  subgroupObj (prodObj X Y) (pullbackSubgroup f g)

/-- First projection from `pullbackObj f g` to `X`. -/
@[expose]
def pullbackFst {X Y Z : VGroupCat.{w, u} V} (f : X ⟶ Z) (g : Y ⟶ Z) : pullbackObj f g ⟶ X :=
  subgroupSubtype (prodObj X Y) (pullbackSubgroup f g) ≫ prodFst X Y

/-- Second projection from `pullbackObj f g` to `Y`. -/
@[expose]
def pullbackSnd {X Y Z : VGroupCat.{w, u} V} (f : X ⟶ Z) (g : Y ⟶ Z) : pullbackObj f g ⟶ Y :=
  subgroupSubtype (prodObj X Y) (pullbackSubgroup f g) ≫ prodSnd X Y

lemma pullback_cond {X Y Z : VGroupCat.{w, u} V} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullbackFst f g ≫ f = pullbackSnd f g ≫ g :=
  hom_ext fun p ↦ p.2

@[simp]
lemma pullbackObj_eHom {X Y Z : VGroupCat.{w, u} V} {f : X ⟶ Z} {g : Y ⟶ Z}
    (p q : pullbackObj f g) :
    (p ⟶[V] q) = (pullbackFst f g p ⟶[V] pullbackFst f g q) ⊓
      (pullbackSnd f g p ⟶[V] pullbackSnd f g q) := rfl

/-- Construct an element of `pullbackObj f g` from components `(x, y)` satisfying `f x = g y`. -/
@[expose]
def pullbackMk {X Y Z : VGroupCat.{w, u} V} {f : X ⟶ Z} {g : Y ⟶ Z} (x : X) (y : Y)
    (h : f x = g y) : pullbackObj f g :=
  (⟨(⟨x, y⟩ : ProdCarrier X Y), h⟩ : ↥(pullbackSubgroup f g))

@[simp]
lemma pullbackFst_mk {X Y Z : VGroupCat.{w, u} V} {f : X ⟶ Z} {g : Y ⟶ Z} (x : X) (y : Y)
    (h : f x = g y) : pullbackFst f g (pullbackMk x y h) = x := rfl

@[simp]
lemma pullbackSnd_mk {X Y Z : VGroupCat.{w, u} V} {f : X ⟶ Z} {g : Y ⟶ Z} (x : X) (y : Y)
    (h : f x = g y) : pullbackSnd f g (pullbackMk x y h) = y := rfl

lemma pullbackObj_ext {X Y Z : VGroupCat.{w, u} V} {f : X ⟶ Z} {g : Y ⟶ Z}
    {p q : pullbackObj f g} (h₁ : pullbackFst f g p = pullbackFst f g q)
    (h₂ : pullbackSnd f g p = pullbackSnd f g q) : p = q :=
  Subtype.ext (ProdCarrier.ext h₁ h₂)

/-- Universal lift into `pullbackObj f g` in `VGroupCat V`. -/
@[expose]
def pullbackLift {W X Y Z : VGroupCat.{w, u} V} {f : X ⟶ Z} {g : Y ⟶ Z}
    (u : W ⟶ X) (v : W ⟶ Y) (w : u ≫ f = v ≫ g) : W ⟶ pullbackObj f g :=
  ⟨MonoidHom.codRestrict (prodLift u v).toMonoidHom (pullbackSubgroup f g) fun a ↦ by
    change f (u a) = g (v a)
    exact congrArg (fun k : W ⟶ Z ↦ k a) w,
   fun a a' ↦ le_inf (map_le u a a') (map_le v a a')⟩

@[simp]
lemma pullbackLift_fst {W X Y Z : VGroupCat.{w, u} V} {f : X ⟶ Z} {g : Y ⟶ Z}
    (u : W ⟶ X) (v : W ⟶ Y) (w : u ≫ f = v ≫ g) :
    pullbackLift u v w ≫ pullbackFst f g = u :=
  hom_ext fun _ ↦ rfl

@[simp]
lemma pullbackLift_snd {W X Y Z : VGroupCat.{w, u} V} {f : X ⟶ Z} {g : Y ⟶ Z}
    (u : W ⟶ X) (v : W ⟶ Y) (w : u ≫ f = v ≫ g) :
    pullbackLift u v w ≫ pullbackSnd f g = v :=
  hom_ext fun _ ↦ rfl

/-- The pullback square `(pullbackFst f g, pullbackSnd f g)` is a limit cone in `VGroupCat V`. -/
@[expose]
def pullbackIsLimit {X Y Z : VGroupCat.{w, u} V} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsLimit (PullbackCone.mk (pullbackFst f g) (pullbackSnd f g) (pullback_cond f g)) :=
  PullbackCone.IsLimit.mk _
    (fun s ↦ pullbackLift s.fst s.snd s.condition)
    (fun s ↦ pullbackLift_fst s.fst s.snd s.condition)
    (fun s ↦ pullbackLift_snd s.fst s.snd s.condition)
    (fun _ _ hm₁ hm₂ ↦ hom_ext fun a ↦ pullbackObj_ext
      (congrArg (fun k ↦ k a) hm₁) (congrArg (fun k ↦ k a) hm₂))

instance hasPullback {X Y Z : VGroupCat.{w, u} V} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasPullback f g :=
  HasLimit.mk ⟨PullbackCone.mk (pullbackFst f g) (pullbackSnd f g) (pullback_cond f g),
    pullbackIsLimit f g⟩

instance instHasPullbacks : HasPullbacks (VGroupCat.{w, u} V) :=
  hasPullbacks_of_hasLimit_cospan (VGroupCat.{w, u} V)

/-- Canonical isomorphism `Limits.pullback f g ≅ pullbackObj f g` in `VGroupCat V`. -/
@[expose]
noncomputable def pullbackIsoPullbackObj {X Y Z : VGroupCat.{w, u} V} (f : X ⟶ Z) (g : Y ⟶ Z) :
    Limits.pullback f g ≅ pullbackObj f g :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit (cospan f g)) (pullbackIsLimit f g)

@[simp]
lemma pullbackIsoPullbackObj_hom_fst {X Y Z : VGroupCat.{w, u} V} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (pullbackIsoPullbackObj f g).hom ≫ pullbackFst f g = Limits.pullback.fst f g :=
  IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit (cospan f g)) (pullbackIsLimit f g) .left

@[simp]
lemma pullbackIsoPullbackObj_hom_snd {X Y Z : VGroupCat.{w, u} V} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (pullbackIsoPullbackObj f g).hom ≫ pullbackSnd f g = Limits.pullback.snd f g :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (limit.isLimit (cospan f g)) (pullbackIsLimit f g) .right

lemma punit_isVGroup :
    @IsVGroup V _ _ _ PUnit.{u + 1} _ (QuantaleMonoidal.instEnrichedCategoryPUnit V) :=
  let instEC : EnrichedCategory V PUnit.{u + 1} := QuantaleMonoidal.instEnrichedCategoryPUnit V
  @IsVGroup.mk V _ _ _ PUnit.{u + 1} _ instEC fun _ _ _ _ ↦ by
    change (1 : V) * 1 ≤ 1
    rw [mul_one]

/-- The trivial one-element `V`-group `PUnit.{u + 1}` (zero object when `V` is integral). -/
@[expose]
def unitObj : VGroupCat.{w, u} V :=
  @VGroupCat.mk V _ _ _ PUnit.{u + 1} inferInstance
    (QuantaleMonoidal.instEnrichedCategoryPUnit V) (punit_isVGroup (V := V))

lemma unitObj_subsingleton : Subsingleton (unitObj.{w, u} (V := V)) :=
  inferInstanceAs (Subsingleton PUnit.{u + 1})

/-! ### Pointedness, Terminal Object, Finite Limits, Kernels, Monomorphisms (`[IsIntegral V]`) -/

section Integral

variable [IsIntegral V]

/-- `unitObj` is terminal in `VGroupCat V` whenever `V` is integral (`1 = ⊤`). -/
@[expose]
def unitObjIsTerminal : IsTerminal (unitObj.{w, u} (V := V)) :=
  IsTerminal.ofUniqueHom
    (fun X ↦ ⟨(1 : X →* unitObj.{w, u} (V := V)), fun x x' ↦ by
      have h1 : ((1 : X →* unitObj.{w, u} (V := V)) x ⟶[V]
          (1 : X →* unitObj.{w, u} (V := V)) x') = (1 : V) := rfl
      change (x ⟶[V] x') ≤ ((1 : X →* unitObj.{w, u} (V := V)) x ⟶[V]
        (1 : X →* unitObj.{w, u} (V := V)) x')
      rw [h1, one_eq_top]
      exact le_top⟩)
    (fun _ _ ↦ hom_ext fun _ ↦ unitObj_subsingleton.elim _ _)

instance instHasTerminal : HasTerminal (VGroupCat.{w, u} V) :=
  unitObjIsTerminal.hasTerminal

instance instHasFiniteProducts : HasFiniteProducts (VGroupCat.{w, u} V) :=
  hasFiniteProducts_of_has_binary_and_terminal

instance instHasFiniteLimits : HasFiniteLimits (VGroupCat.{w, u} V) :=
  hasFiniteLimits_of_hasEqualizers_and_finite_products

/-- When `V` is integral (`1 = ⊤`), `VGroupCat V` has zero morphisms given by the trivial
homomorphism `1`. -/
instance instHasZeroMorphisms : HasZeroMorphisms (VGroupCat.{w, u} V) where
  zero X Y := ⟨(1 : X →* Y), fun _ _ ↦ by
    change (_ ⟶[V] _) ≤ ((1 : Y) ⟶[V] (1 : Y))
    exact le_top.trans (by rw [← one_eq_top]; exact eHom_refl (1 : Y))⟩
  zero_comp _ _ _ f := hom_ext fun _ ↦ map_one f
  comp_zero _ _ := rfl

lemma zero_apply {X Y : VGroupCat.{w, u} V} (x : X) : (0 : X ⟶ Y) x = 1 := rfl

/-- `unitObj` is initial in `VGroupCat V` when `V` is integral. -/
@[expose]
def unitObjIsInitial : IsInitial (unitObj.{w, u} (V := V)) :=
  IsInitial.ofUniqueHom (fun _ ↦ 0) (fun _ f ↦ hom_ext fun x ↦ by
    have hx : x = (1 : unitObj.{w, u} (V := V)) := unitObj_subsingleton.elim _ _
    rw [hx, map_one, zero_apply])

/-- When `V` is integral, `VGroupCat V` has a zero object (`unitObj`). -/
instance instHasZeroObject : HasZeroObject (VGroupCat.{w, u} V) where
  zero := ⟨unitObj, ⟨fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ unitObjIsInitial.hom_ext f 0⟩⟩,
    fun Z ↦ ⟨⟨⟨unitObjIsTerminal.from Z⟩, fun f ↦ unitObjIsTerminal.hom_ext f _⟩⟩⟩⟩

/-- Explicit kernel subgroup `f.toMonoidHom.ker` equipped with the induced `V`-category
structure. -/
@[expose]
def kernelObj {X Y : VGroupCat.{w, u} V} (f : X ⟶ Y) : VGroupCat.{w, u} V :=
  subgroupObj X f.toMonoidHom.ker

/-- Kernel inclusion `kernelObj f ⟶ X` in `VGroupCat V`. -/
@[expose]
def kernelι {X Y : VGroupCat.{w, u} V} (f : X ⟶ Y) : kernelObj f ⟶ X :=
  subgroupSubtype X f.toMonoidHom.ker

lemma kernel_w {X Y : VGroupCat.{w, u} V} (f : X ⟶ Y) : kernelι f ≫ f = 0 :=
  hom_ext fun x ↦ by
    rw [comp_apply, zero_apply]
    exact x.2

/-- The kernel fork `(kernelι f, kernel_w f)` is a limit cone in `VGroupCat V`. -/
@[expose]
def kernelIsLimit {X Y : VGroupCat.{w, u} V} (f : X ⟶ Y) :
    IsLimit (KernelFork.ofι (kernelι f) (kernel_w f)) :=
  KernelFork.IsLimit.ofι _ _
    (fun u hu ↦
      ⟨MonoidHom.codRestrict u.toMonoidHom f.toMonoidHom.ker fun w ↦ by
        change f (u w) = 1
        rw [← zero_apply (X := _) (Y := Y) w, ← hu]
        rfl,
       fun w w' ↦ map_le u w w'⟩)
    (fun _ _ ↦ hom_ext fun _ ↦ rfl)
    (fun _ _ _ hm ↦ hom_ext fun w ↦ Subtype.ext (congrArg (fun k ↦ k w) hm))

/-- Any kernel morphism `k : K ⟶ A` of `p : A ⟶ B` in `VGroupCat V` embeds `(K, · ⟶[V] ·)`
isometrically into `(A, · ⟶[V] ·)`. -/
lemma kernel_reflects_eHom {K A B : VGroupCat.{w, u} V} {k : K ⟶ A} {p : A ⟶ B} {w : k ≫ p = 0}
    (hk : IsLimit (KernelFork.ofι k w)) (x x' : K) :
    (k x ⟶[V] k x') = (x ⟶[V] x') := by
  refine le_antisymm ?_ (map_le k x x')
  let e : K ≅ kernelObj p := IsLimit.conePointUniqueUpToIso hk (kernelIsLimit p)
  have hk_fac : e.hom ≫ kernelι p = k :=
    IsLimit.conePointUniqueUpToIso_hom_comp hk (kernelIsLimit p) .zero
  have hkx : k x = kernelι p (e.hom x) := (congrArg (fun m : K ⟶ A ↦ m x) hk_fac).symm
  have hkx' : k x' = kernelι p (e.hom x') := (congrArg (fun m : K ⟶ A ↦ m x') hk_fac).symm
  have hle : (e.hom x ⟶[V] e.hom x') ≤ (x ⟶[V] x') := by
    have hx : e.inv (e.hom x) = x := congrArg (fun m : K ⟶ K ↦ m x) e.hom_inv_id
    have hx' : e.inv (e.hom x') = x' := congrArg (fun m : K ⟶ K ↦ m x') e.hom_inv_id
    simpa [hx, hx'] using map_le e.inv (e.hom x) (e.hom x')
  rw [hkx, hkx']
  exact hle

/-- Every element in the kernel of `p` lies in the image of any kernel morphism `k` of `p`. -/
lemma exists_kernel_lift {K A B : VGroupCat.{w, u} V} {k : K ⟶ A} {p : A ⟶ B} {w : k ≫ p = 0}
    (hk : IsLimit (KernelFork.ofι k w)) {a : A} (ha : p a = 1) : ∃ x : K, k x = a := by
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hk (kernelι p) (kernel_w p)
  exact ⟨l ⟨a, ha⟩, congrArg (fun m : kernelObj p ⟶ A ↦ m ⟨a, ha⟩) hl⟩

/-- A morphism `f : X ⟶ Y` in `VGroupCat V` is a monomorphism iff its underlying map is
injective. -/
lemma mono_iff_injective {X Y : VGroupCat.{w, u} V} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f := by
  constructor
  · intro _
    have hk_eq : kernelι f = 0 :=
      (cancel_mono f).mp (by rw [kernel_w, zero_comp])
    refine (MonoidHom.ker_eq_bot_iff f.toMonoidHom).mp (eq_bot_iff.mpr fun x hx ↦ ?_)
    let kx : kernelObj f := (⟨x, hx⟩ : ↥f.toMonoidHom.ker)
    have h0 : kernelι f kx = (0 : kernelObj f ⟶ X) kx :=
      congrArg (fun m ↦ m kx) hk_eq
    rw [zero_apply] at h0
    exact h0
  · intro hinj
    exact ⟨fun {Z} g₁ g₂ hg ↦ hom_ext fun z ↦ hinj (congrArg (fun m : Z ⟶ Y ↦ m z) hg)⟩

end Integral

end VGroupCat

end LimitsAndPointedness

section CMPrerequisites

variable {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- Semidirect product `X ⋊[φ] Y` equipped with the tensor `V`-category structure `a ⊗ b`, i.e.,
`(p ⟶[V] q) = (p.left ⟶[V] q.left) * (p.right ⟶[V] q.right)`. -/
@[expose, instance_reducible]
def tensorSemidirectEnrichedCategory {X Y : Type u} [Group X] [Group Y]
    [EnrichedCategory V X] [EnrichedCategory V Y] (φ : Y →* MulAut X) :
    EnrichedCategory V (X ⋊[φ] Y) :=
  enrichedCategoryOfQuantaleRel
    (fun p q : X ⋊[φ] Y ↦ (p.left ⟶[V] q.left) * (p.right ⟶[V] q.right))
    (fun p ↦ by
      have h1 : (1 : V) * 1 ≤ (p.left ⟶[V] p.left) * (p.right ⟶[V] p.right) :=
        mul_le_mul' (eHom_refl p.left) (eHom_refl p.right)
      simpa using h1)
    (fun p q r ↦ by
      calc ((p.left ⟶[V] q.left) * (p.right ⟶[V] q.right)) *
            ((q.left ⟶[V] r.left) * (q.right ⟶[V] r.right))
        _ = ((p.left ⟶[V] q.left) * (q.left ⟶[V] r.left)) *
            ((p.right ⟶[V] q.right) * (q.right ⟶[V] r.right)) := by ac_rfl
        _ ≤ (p.left ⟶[V] r.left) * (p.right ⟶[V] r.right) :=
            mul_le_mul' (eHom_trans p.left q.left r.left) (eHom_trans p.right q.right r.right))

/-- In any split epimorphism `(A, p, s)` in `VGroupCat V`,
`((a * (s (p a))⁻¹) ⟶[V] (a' * (s (p a'))⁻¹)) * (p a ⟶[V] p a') ≤ (a ⟶[V] a')`. -/
theorem cm_prop_7_6_kerProj {A B : VGroupCat.{w, u} V} (p : A ⟶ B) (s : B ⟶ A) (a a' : A) :
    ((a * (s (p a))⁻¹) ⟶[V] (a' * (s (p a'))⁻¹)) * (p a ⟶[V] p a') ≤ (a ⟶[V] a') := by
  have h1 := IsVGroup.mul_functor (V := V) (a * (s (p a))⁻¹) (a' * (s (p a'))⁻¹)
    (s (p a)) (s (p a'))
  have ha : (a * (s (p a))⁻¹) * s (p a) = a := inv_mul_cancel_right a (s (p a))
  have ha' : (a' * (s (p a'))⁻¹) * s (p a') = a' := inv_mul_cancel_right a' (s (p a'))
  rw [ha, ha'] at h1
  exact (mul_le_mul_left' (VGroupCat.map_le s (p a) (p a')) _).trans h1

section IntegralCM

variable [IsIntegral V]

/-- Given any split short exact sequence `1 → K →[k] A ⇄[p, s] B → 1` in `VGroupCat V`, extract
the conjugation action `B →* MulAut K` satisfying `k (φ b x) = s b * k x * (s b)⁻¹`. -/
@[expose]
noncomputable def splitExtAction {K A B : VGroupCat.{w, u} V} {k : K ⟶ A} {p : A ⟶ B} {s : B ⟶ A}
    (hk_w : k ≫ p = 0) (hk : IsLimit (KernelFork.ofι k hk_w)) (hsec : s ≫ p = 𝟙 B) :
    B →* MulAut K :=
  let hk_inj : Function.Injective k :=
    (VGroupCat.mono_iff_injective k).mp (Limits.mono_of_isLimit_fork hk)
  let hconj (b : B) (x : K) : ∃ y : K, k y = s b * k x * (s b)⁻¹ := by
    refine VGroupCat.exists_kernel_lift hk ?_
    have hps : p (s b) = b := congrArg (fun m : B ⟶ B ↦ m b) hsec
    have hpk : p (k x) = 1 := by
      have h := congrArg (fun m : K ⟶ B ↦ m x) hk_w
      rwa [VGroupCat.comp_apply, VGroupCat.zero_apply] at h
    rw [map_mul, map_mul, map_inv, hps, hpk, mul_one, mul_inv_cancel]
  let actFun (b : B) (x : K) : K := (hconj b x).choose
  have hspec (b : B) (x : K) : k (actFun b x) = s b * k x * (s b)⁻¹ :=
    (hconj b x).choose_spec
  { toFun b :=
      { toFun := actFun b
        invFun := actFun b⁻¹
        left_inv x := hk_inj (by
          rw [hspec b⁻¹, hspec b, map_inv, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel,
            one_mul, inv_mul_cancel_right])
        right_inv x := hk_inj (by
          rw [hspec b, hspec b⁻¹, map_inv, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel,
            one_mul, mul_inv_cancel_right])
        map_mul' x y := hk_inj (by
          rw [hspec b (x * y), map_mul, map_mul, hspec b x, hspec b y]
          simp only [mul_assoc, inv_mul_cancel_left]) }
    map_one' := MulEquiv.ext fun x ↦ hk_inj (by
      change k (actFun 1 x) = k x
      rw [hspec 1 x, map_one, one_mul, inv_one, mul_one])
    map_mul' b₁ b₂ := MulEquiv.ext fun x ↦ hk_inj (by
      change k (actFun (b₁ * b₂) x) = k (actFun b₁ (actFun b₂ x))
      rw [hspec (b₁ * b₂) x, hspec b₁ (actFun b₂ x), hspec b₂ x, map_mul, mul_inv_rev]
      simp only [mul_assoc]) }

lemma splitExtAction_spec {K A B : VGroupCat.{w, u} V} {k : K ⟶ A} {p : A ⟶ B} {s : B ⟶ A}
    (hk_w : k ≫ p = 0) (hk : IsLimit (KernelFork.ofι k hk_w)) (hsec : s ≫ p = 𝟙 B)
    (b : B) (x : K) :
    k (splitExtAction hk_w hk hsec b x) = s b * k x * (s b)⁻¹ :=
  Exists.choose_spec (VGroupCat.exists_kernel_lift hk (by
    have hps : p (s b) = b := congrArg (fun m : B ⟶ B ↦ m b) hsec
    have hpk : p (k x) = 1 := by
      have h := congrArg (fun m : K ⟶ B ↦ m x) hk_w
      rwa [VGroupCat.comp_apply, VGroupCat.zero_apply] at h
    rw [map_mul, map_mul, map_inv, hps, hpk, mul_one, mul_inv_cancel]))

/-- In any split extension `1 → K → A ⇄ B → 1` in `VGroupCat V`, the conjugation action
`φ_b : K → K` of every `b : B` preserves `V`-category homs. -/
theorem cm_lemma_7_1 {K A B : VGroupCat.{w, u} V} {k : K ⟶ A} {p : A ⟶ B} {s : B ⟶ A}
    (hk_w : k ≫ p = 0) (hk : IsLimit (KernelFork.ofι k hk_w)) (hsec : s ≫ p = 𝟙 B) (b : B) :
    ∀ x x' : K, (x ⟶[V] x') = (splitExtAction hk_w hk hsec b x ⟶[V]
      splitExtAction hk_w hk hsec b x') := by
  intro x x'
  calc (x ⟶[V] x') = (k x ⟶[V] k x') := (VGroupCat.kernel_reflects_eHom hk x x').symm
    _ = ((s b * k x * (s b)⁻¹) ⟶[V] (s b * k x' * (s b)⁻¹)) :=
        (IsVGroup.conj_eq (V := V) (s b) (k x) (k x')).symm
    _ = (k (splitExtAction hk_w hk hsec b x) ⟶[V] k (splitExtAction hk_w hk hsec b x')) := by
        rw [splitExtAction_spec, splitExtAction_spec]
    _ = (splitExtAction hk_w hk hsec b x ⟶[V] splitExtAction hk_w hk hsec b x') :=
        VGroupCat.kernel_reflects_eHom hk _ _

/-- In any split extension `1 → K →[k] A ⇄[p, s] B → 1` in `VGroupCat V`,
`(x ⟶[V] x') * (b ⟶[V] b') ≤ (k x * s b ⟶[V] k x' * s b')`. -/
theorem cm_prop_7_6 {K A B : VGroupCat.{w, u} V} {k : K ⟶ A} {p : A ⟶ B} (s : B ⟶ A)
    {hk_w : k ≫ p = 0} (hk : IsLimit (KernelFork.ofι k hk_w))
    (x x' : K) (b b' : B) :
    (x ⟶[V] x') * (b ⟶[V] b') ≤ ((k x * s b) ⟶[V] (k x' * s b')) := by
  have hk_eq : (x ⟶[V] x') = (k x ⟶[V] k x') := (VGroupCat.kernel_reflects_eHom hk x x').symm
  rw [hk_eq]
  exact (mul_le_mul_left' (VGroupCat.map_le s b b') _).trans (IsVGroup.mul_functor _ _ _ _)

/-- For $V$-groups `(X, a)` and `(Y, b)` over an integral quantale `V` and a group action
`φ : Y →* MulAut X`, the tensor structure `a ⊗ b` makes `X ⋊[φ] Y` a $V$-group iff
`(x, y) ↦ (φ y x, y)` is a `V`-functor `(X ⊗ Y, a ⊗ b) → (X ⊗ Y, a ⊗ b)`. -/
theorem cm_theorem_7_2 (X Y : VGroupCat.{w, u} V) (φ : Y →* MulAut X) :
    @IsVGroup V _ _ _ (X ⋊[φ] Y) _ (tensorSemidirectEnrichedCategory (V := V) φ) ↔
      ∀ x₁ x₂ : X, ∀ y₁ y₂ : Y,
        (x₁ ⟶[V] x₂) * (y₁ ⟶[V] y₂) ≤ (φ y₁ x₁ ⟶[V] φ y₂ x₂) * (y₁ ⟶[V] y₂) := by
  let instEC : EnrichedCategory V (X ⋊[φ] Y) := tensorSemidirectEnrichedCategory (V := V) φ
  constructor
  · intro hvg x₁ x₂ y₁ y₂
    have hmul := @IsVGroup.mul_functor V _ _ _ (X ⋊[φ] Y) _ instEC hvg
      (SemidirectProduct.inr y₁) (SemidirectProduct.inr y₂)
      (SemidirectProduct.inl x₁) (SemidirectProduct.inl x₂)
    have hL₁ : ((SemidirectProduct.inr y₁ : X ⋊[φ] Y) ⟶[V] SemidirectProduct.inr y₂) =
        (y₁ ⟶[V] y₂) := by
      change (1 ⟶[V] (1 : X)) * (y₁ ⟶[V] y₂) = (y₁ ⟶[V] y₂)
      exact le_antisymm (mul_le_right _ _) (by
        calc (y₁ ⟶[V] y₂) = (1 : V) * (y₁ ⟶[V] y₂) := (one_mul _).symm
          _ ≤ (1 ⟶[V] (1 : X)) * (y₁ ⟶[V] y₂) := mul_le_mul_right' (eHom_refl (1 : X)) _)
    have hL₂ : ((SemidirectProduct.inl x₁ : X ⋊[φ] Y) ⟶[V] SemidirectProduct.inl x₂) =
        (x₁ ⟶[V] x₂) := by
      change (x₁ ⟶[V] x₂) * (1 ⟶[V] (1 : Y)) = (x₁ ⟶[V] x₂)
      exact le_antisymm (mul_le_left _ _) (by
        calc (x₁ ⟶[V] x₂) = (x₁ ⟶[V] x₂) * (1 : V) := (mul_one _).symm
          _ ≤ (x₁ ⟶[V] x₂) * (1 ⟶[V] (1 : Y)) := mul_le_mul_left' (eHom_refl (1 : Y)) _)
    have hleft : ∀ y x, (SemidirectProduct.inr y * SemidirectProduct.inl x : X ⋊[φ] Y).left =
        φ y x := fun y x ↦ by simp
    have hright : ∀ y x, (SemidirectProduct.inr y * SemidirectProduct.inl x : X ⋊[φ] Y).right =
        y := fun y x ↦ by simp
    have hR : ((SemidirectProduct.inr y₁ * SemidirectProduct.inl x₁ : X ⋊[φ] Y) ⟶[V]
        (SemidirectProduct.inr y₂ * SemidirectProduct.inl x₂)) =
        (φ y₁ x₁ ⟶[V] φ y₂ x₂) * (y₁ ⟶[V] y₂) := by
      change (((SemidirectProduct.inr y₁ * SemidirectProduct.inl x₁ : X ⋊[φ] Y).left ⟶[V]
            (SemidirectProduct.inr y₂ * SemidirectProduct.inl x₂ : X ⋊[φ] Y).left) *
          ((SemidirectProduct.inr y₁ * SemidirectProduct.inl x₁ : X ⋊[φ] Y).right ⟶[V]
            (SemidirectProduct.inr y₂ * SemidirectProduct.inl x₂ : X ⋊[φ] Y).right)) = _
      rw [hleft, hleft, hright, hright]
    rw [hL₁, hL₂, hR, mul_comm (y₁ ⟶[V] y₂)] at hmul
    exact hmul
  · intro hbar
    refine @IsVGroup.mk V _ _ _ (X ⋊[φ] Y) _ instEC fun p₁ p₂ q₁ q₂ ↦ ?_
    change ((p₁.left ⟶[V] p₂.left) * (p₁.right ⟶[V] p₂.right)) *
        ((q₁.left ⟶[V] q₂.left) * (q₁.right ⟶[V] q₂.right)) ≤
      ((p₁.left * φ p₁.right q₁.left) ⟶[V] (p₂.left * φ p₂.right q₂.left)) *
        ((p₁.right * q₁.right) ⟶[V] (p₂.right * q₂.right))
    calc ((p₁.left ⟶[V] p₂.left) * (p₁.right ⟶[V] p₂.right)) *
          ((q₁.left ⟶[V] q₂.left) * (q₁.right ⟶[V] q₂.right))
      _ = (p₁.left ⟶[V] p₂.left) * ((q₁.left ⟶[V] q₂.left) * (p₁.right ⟶[V] p₂.right)) *
          (q₁.right ⟶[V] q₂.right) := by ac_rfl
      _ ≤ (p₁.left ⟶[V] p₂.left) * ((φ p₁.right q₁.left ⟶[V] φ p₂.right q₂.left) *
          (p₁.right ⟶[V] p₂.right)) * (q₁.right ⟶[V] q₂.right) :=
          mul_le_mul_right' (mul_le_mul_left' (hbar q₁.left q₂.left p₁.right p₂.right) _) _
      _ = ((p₁.left ⟶[V] p₂.left) * (φ p₁.right q₁.left ⟶[V] φ p₂.right q₂.left)) *
          ((p₁.right ⟶[V] p₂.right) * (q₁.right ⟶[V] q₂.right)) := by ac_rfl
      _ ≤ ((p₁.left * φ p₁.right q₁.left) ⟶[V] (p₂.left * φ p₂.right q₂.left)) *
          ((p₁.right * q₁.right) ⟶[V] (p₂.right * q₂.right)) :=
          mul_le_mul' (IsVGroup.mul_functor _ _ _ _) (IsVGroup.mul_functor _ _ _ _)

/-- Bundled split extension `1 → X → X ⋊[φ] Y ⇄ Y → 1` in `VGroupCat V` given an explicit
`IsVGroup` witness for `tensorSemidirectEnrichedCategory φ`. -/
@[expose]
def tensorSemidirectSplitExtOfVGroup (X Y : VGroupCat.{w, u} V) (φ : Y →* MulAut X)
    (hvg : @IsVGroup V _ _ _ (X ⋊[φ] Y) _ (tensorSemidirectEnrichedCategory (V := V) φ)) :
    SplitExtOverCat Y X :=
  let A : VGroupCat.{w, u} V :=
    @VGroupCat.mk V _ _ _ (X ⋊[φ] Y) inferInstance (tensorSemidirectEnrichedCategory (V := V) φ) hvg
  let k : X ⟶ A := ⟨SemidirectProduct.inl, fun x₁ x₂ ↦ by
    change (x₁ ⟶[V] x₂) ≤ (x₁ ⟶[V] x₂) * (1 ⟶[V] (1 : Y))
    calc (x₁ ⟶[V] x₂) = (x₁ ⟶[V] x₂) * 1 := (mul_one _).symm
      _ ≤ (x₁ ⟶[V] x₂) * (1 ⟶[V] (1 : Y)) := mul_le_mul_left' (eHom_refl (1 : Y)) _⟩
  let α : A ⟶ Y := ⟨SemidirectProduct.rightHom, fun p₁ p₂ ↦ by
    change (p₁.left ⟶[V] p₂.left) * (p₁.right ⟶[V] p₂.right) ≤ (p₁.right ⟶[V] p₂.right)
    exact mul_le_right _ _⟩
  let β : Y ⟶ A := ⟨SemidirectProduct.inr, fun y₁ y₂ ↦ by
    change (y₁ ⟶[V] y₂) ≤ (1 ⟶[V] (1 : X)) * (y₁ ⟶[V] y₂)
    calc (y₁ ⟶[V] y₂) = 1 * (y₁ ⟶[V] y₂) := (one_mul _).symm
      _ ≤ (1 ⟶[V] (1 : X)) * (y₁ ⟶[V] y₂) := mul_le_mul_right' (eHom_refl (1 : X)) _⟩
  { A := A
    k := k
    α := α
    β := β
    w := VGroupCat.hom_ext fun _ ↦ rfl
    isKernel := KernelFork.IsLimit.ofι k (VGroupCat.hom_ext fun _ ↦ rfl)
      (fun {W} u hu ↦
        let hright (w : W) : (u w).right = 1 := by
          have huw : (u ≫ α) w = (0 : W ⟶ Y) w := congrArg (fun m : W ⟶ Y ↦ m w) hu
          rw [VGroupCat.comp_apply, VGroupCat.zero_apply] at huw
          exact huw
        ⟨⟨⟨fun w ↦ (u w).left, by simp⟩, fun a b ↦ by
          have ha : (u a).right = 1 := hright a
          change (u (a * b)).left = (u a).left * (u b).left
          rw [map_mul, SemidirectProduct.mul_left, ha, map_one, MulAut.one_apply]⟩,
         fun w₁ w₂ ↦ by
           have hw₁ : (u w₁).right = 1 := hright w₁
           have hw₂ : (u w₂).right = 1 := hright w₂
           have hle : (w₁ ⟶[V] w₂) ≤ ((u w₁).left ⟶[V] (u w₂).left) *
               ((u w₁).right ⟶[V] (u w₂).right) := VGroupCat.map_le u w₁ w₂
           rw [hw₁, hw₂] at hle
           exact hle.trans (mul_le_left _ _)⟩)
      (fun {W} u hu ↦ VGroupCat.hom_ext fun w ↦ by
        have hw : (u w).right = 1 := by
          have huw : (u ≫ α) w = (0 : W ⟶ Y) w := congrArg (fun m : W ⟶ Y ↦ m w) hu
          rw [VGroupCat.comp_apply, VGroupCat.zero_apply] at huw
          exact huw
        exact SemidirectProduct.ext rfl hw.symm)
      (fun {W} _ _ _ hm ↦ VGroupCat.hom_ext fun w ↦
        congrArg SemidirectProduct.left (congrArg (fun q : W ⟶ A ↦ q w) hm))
    sec := VGroupCat.hom_ext fun _ ↦ rfl }

/-- Bundled split extension `1 → X → X ⋊[φ] Y ⇄ Y → 1` in `VGroupCat V` associated to an
action `φ : Y →* MulAut X` for which `(x, y) ↦ (φ y x, y)` is a `V`-functor on `X ⊗ Y`. -/
@[expose]
def tensorSemidirectSplitExt (X Y : VGroupCat.{w, u} V) (φ : Y →* MulAut X)
    (hbar : ∀ x₁ x₂ : X, ∀ y₁ y₂ : Y,
      (x₁ ⟶[V] x₂) * (y₁ ⟶[V] y₂) ≤ (φ y₁ x₁ ⟶[V] φ y₂ x₂) * (y₁ ⟶[V] y₂)) :
    SplitExtOverCat Y X :=
  tensorSemidirectSplitExtOfVGroup X Y φ ((cm_theorem_7_2 X Y φ).mpr hbar)

end IntegralCM

end CMPrerequisites

end Papers.arxiv_2602_09241
