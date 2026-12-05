module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eigil Fjeldgren Rischel, "Convex Duality
   Made Difficult", arXiv:2603.09429, https://arxiv.org/abs/2603.09429, DOI:
   https://doi.org/10.4204/EPTCS.442.1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09429.ConvexSpaces

import Mathlib.Tactic.Linarith

/-!
# Tensor Product of Convex Spaces

This module formalizes the tensor product `ConvexTensor X Y` of real convex spaces and its
universal property for biaffine maps (bihomomorphisms), following Section 3 of Eigil Fjeldgren
Rischel, *Convex Duality Made Difficult* (`arXiv:2603.09429v1`, `convex.tex`, lines 99–101), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.09429».IsBiaffineMap`: Biaffine maps (bihomomorphisms) `X × Y → Z`.
* `Papers.«arxiv-2603.09429».ConvexTensor`: Quotient of `StdSimplex ℝ (X × Y)` by the smallest
  convex-space congruence identifying coordinatewise simplex combinations with pure tensors.
* `Papers.«arxiv-2603.09429».ConvexTensor.pure`,
  `Papers.«arxiv-2603.09429».isBiaffineMap_pure`: Canonical biaffine map `(x, y) ↦ pure x y`.
* `Papers.«arxiv-2603.09429».ConvexTensor.lift`,
  `Papers.«arxiv-2603.09429».ConvexTensor.lift_pure`,
  `Papers.«arxiv-2603.09429».ConvexTensor.ext`,
  `Papers.«arxiv-2603.09429».ConvexTensor.affineMapEquiv`: Universal property and equivalence
  between affine maps `ConvexTensor X Y → Z` and biaffine maps `X × Y → Z`.
* `Papers.«arxiv-2603.09429».ConvexTensor.map`: Functoriality on affine maps.
* `Papers.«arxiv-2603.09429».ConvexTensor.toProd`,
  `Papers.«arxiv-2603.09429».ConvexTensor.toProd_surjective`,
  `Papers.«arxiv-2603.09429».convexTensor_toProd_not_injective`: Canonical affine surjection
  `ConvexTensor X Y → X × Y` (`convex.tex`, line 100) and non-injectivity counterexample on
  `[0, 1] × [0, 1]`.

## Source correspondence & formalization notes

* Section 3 (`convex.tex`, lines 99–101): `IsBiaffineMap`, `ConvexTensor`, `ConvexTensor.lift`,
  `ConvexTensor.affineMapEquiv`, `ConvexTensor.toProd`, and `convexTensor_toProd_not_injective`.
* Formalization notes: None in this module; see `Papers/arxiv-2603.09429/README.md`
  (`## Formalization Notes`).
-/

public section

open Convexity

namespace Papers.arxiv_2603_09429

section Biaffine

variable {X Y Z W X' Y' : Type*}
  [ConvexSpace ℝ X] [ConvexSpace ℝ Y] [ConvexSpace ℝ Z] [ConvexSpace ℝ W]
  [ConvexSpace ℝ X'] [ConvexSpace ℝ Y']

/-- A map `f : X × Y → Z` between real convex spaces is *biaffine* (a *bihomomorphism*) if it is
affine in each coordinate separately (`convex.tex`, line 99). -/
@[expose]
def IsBiaffineMap (f : X × Y → Z) : Prop :=
  (∀ y : Y, IsAffineMap ℝ (fun x ↦ f (x, y))) ∧
    (∀ x : X, IsAffineMap ℝ (fun y ↦ f (x, y)))

theorem isBiaffineMap_def (f : X × Y → Z) :
    IsBiaffineMap f =
      ((∀ y : Y, IsAffineMap ℝ (fun x ↦ f (x, y))) ∧
        (∀ x : X, IsAffineMap ℝ (fun y ↦ f (x, y)))) :=
  rfl

@[simp]
lemma isBiaffineMap_iff (f : X × Y → Z) :
    IsBiaffineMap f ↔
      (∀ y : Y, IsAffineMap ℝ (fun x ↦ f (x, y))) ∧
        (∀ x : X, IsAffineMap ℝ (fun y ↦ f (x, y))) :=
  Iff.rfl

lemma IsBiaffineMap.left {f : X × Y → Z} (hf : IsBiaffineMap f) (y : Y) :
    IsAffineMap ℝ (fun x ↦ f (x, y)) :=
  hf.1 y

lemma IsBiaffineMap.right {f : X × Y → Z} (hf : IsBiaffineMap f) (x : X) :
    IsAffineMap ℝ (fun y ↦ f (x, y)) :=
  hf.2 x

lemma IsBiaffineMap.map_sConvexComb_left {f : X × Y → Z} (hf : IsBiaffineMap f)
    (u : StdSimplex ℝ X) (y : Y) :
    f (u.sConvexComb, y) = (u.map (fun x ↦ f (x, y))).sConvexComb :=
  (hf.1 y).map_sConvexComb u

lemma IsBiaffineMap.map_sConvexComb_right {f : X × Y → Z} (hf : IsBiaffineMap f)
    (x : X) (v : StdSimplex ℝ Y) :
    f (x, v.sConvexComb) = (v.map (fun y ↦ f (x, y))).sConvexComb :=
  (hf.2 x).map_sConvexComb v

lemma IsBiaffineMap.map_convexCombPair_left {f : X × Y → Z} (hf : IsBiaffineMap f)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (x₁ x₂ : X) (y : Y) :
    f (convexCombPair s t hs ht hst x₁ x₂, y) =
      convexCombPair s t hs ht hst (f (x₁, y)) (f (x₂, y)) :=
  (hf.1 y).map_convexCombPair hs ht hst x₁ x₂

lemma IsBiaffineMap.map_convexCombPair_right {f : X × Y → Z} (hf : IsBiaffineMap f)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (x : X) (y₁ y₂ : Y) :
    f (x, convexCombPair s t hs ht hst y₁ y₂) =
      convexCombPair s t hs ht hst (f (x, y₁)) (f (x, y₂)) :=
  (hf.2 x).map_convexCombPair hs ht hst y₁ y₂

lemma isBiaffineMap_const (z : Z) : IsBiaffineMap (fun _ : X × Y ↦ z) :=
  ⟨fun _ ↦ IsAffineMap.const z, fun _ ↦ IsAffineMap.const z⟩

lemma IsBiaffineMap.comp {f : X × Y → Z} (hf : IsBiaffineMap f) {g : Z → W}
    (hg : IsAffineMap ℝ g) : IsBiaffineMap (g ∘ f) :=
  ⟨fun y ↦ hg.comp (hf.1 y), fun x ↦ hg.comp (hf.2 x)⟩

lemma IsBiaffineMap.comp_prod {f : X' × Y' → Z} (hf : IsBiaffineMap f) {φ : X → X'}
    {ψ : Y → Y'} (hφ : IsAffineMap ℝ φ) (hψ : IsAffineMap ℝ ψ) :
    IsBiaffineMap (fun p : X × Y ↦ f (φ p.1, ψ p.2)) :=
  ⟨fun y ↦ (hf.1 (ψ y)).comp hφ, fun x ↦ (hf.2 (φ x)).comp hψ⟩

/-- Every affine map `X × Y → Z` is biaffine (`convex.tex`, line 100). -/
lemma IsBiaffineMap.of_isAffineMap {f : X × Y → Z} (hf : IsAffineMap ℝ f) :
    IsBiaffineMap f :=
  ⟨fun y ↦ hf.comp (IsAffineMap.prodMk IsAffineMap.id (IsAffineMap.const y)),
   fun x ↦ hf.comp (IsAffineMap.prodMk (IsAffineMap.const x) IsAffineMap.id)⟩

/-- The identity map on `X × Y` is biaffine (`convex.tex`, line 100). -/
lemma isBiaffineMap_id : IsBiaffineMap (id : X × Y → X × Y) :=
  IsBiaffineMap.of_isAffineMap IsAffineMap.id

/-- The coordinate projections `X × Y → X` and `X × Y → Y` are biaffine. -/
lemma isBiaffineMap_fst : IsBiaffineMap (Prod.fst : X × Y → X) :=
  IsBiaffineMap.of_isAffineMap Prod.isAffineMap_fst

lemma isBiaffineMap_snd : IsBiaffineMap (Prod.snd : X × Y → Y) :=
  IsBiaffineMap.of_isAffineMap Prod.isAffineMap_snd

end Biaffine

section TensorConstruction

private def ConvexTensorRel (X Y : Type*) [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (s t : StdSimplex ℝ (X × Y)) : Prop :=
  ∀ (R : StdSimplex ℝ (X × Y) → StdSimplex ℝ (X × Y) → Prop),
    Equivalence R →
    (∀ (u : StdSimplex ℝ X) (y : Y),
      R (u.map (·, y)) (StdSimplex.single (u.sConvexComb, y))) →
    (∀ (x : X) (v : StdSimplex ℝ Y),
      R (v.map (x, ·)) (StdSimplex.single (x, v.sConvexComb))) →
    (∀ (w₁ w₂ : StdSimplex ℝ (StdSimplex ℝ (X × Y))),
      w₁.map (Quot.mk R) = w₂.map (Quot.mk R) → R w₁.sConvexComb w₂.sConvexComb) →
    R s t

private lemma convexTensorRel_equivalence (X Y : Type*) [ConvexSpace ℝ X] [ConvexSpace ℝ Y] :
    Equivalence (ConvexTensorRel X Y) where
  refl s _ hR _ _ _ := hR.refl s
  symm h R hR h1 h2 h3 := hR.symm (h R hR h1 h2 h3)
  trans hst htu R hR h1 h2 h3 := hR.trans (hst R hR h1 h2 h3) (htu R hR h1 h2 h3)

private lemma convexTensorRel_left {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (u : StdSimplex ℝ X) (y : Y) :
    ConvexTensorRel X Y (u.map (·, y)) (StdSimplex.single (u.sConvexComb, y)) :=
  fun _ _ h1 _ _ ↦ h1 u y

private lemma convexTensorRel_right {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (x : X) (v : StdSimplex ℝ Y) :
    ConvexTensorRel X Y (v.map (x, ·)) (StdSimplex.single (x, v.sConvexComb)) :=
  fun _ _ _ h2 _ ↦ h2 x v

private lemma convexTensorRel_cong {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (w₁ w₂ : StdSimplex ℝ (StdSimplex ℝ (X × Y)))
    (hw : w₁.map (Quot.mk (ConvexTensorRel X Y)) = w₂.map (Quot.mk (ConvexTensorRel X Y))) :
    ConvexTensorRel X Y w₁.sConvexComb w₂.sConvexComb := by
  intro R hR h1 h2 h3
  refine h3 w₁ w₂ ?_
  let π : Quot (ConvexTensorRel X Y) → Quot R :=
    Quot.lift (Quot.mk R) fun _ _ hab ↦ Quot.sound (hab R hR h1 h2 h3)
  have hπ : π ∘ Quot.mk (ConvexTensorRel X Y) = Quot.mk R := rfl
  rw [← hπ, StdSimplex.map_comp, StdSimplex.map_comp, hw]

/-- The tensor product `X ⊗ Y` of two real convex spaces, constructed as the quotient of
`StdSimplex ℝ (X × Y)` by the smallest convex-space congruence making `(x, y) ↦ pure x y`
biaffine (`convex.tex`, Section 3). -/
def ConvexTensor (X Y : Type*) [ConvexSpace ℝ X] [ConvexSpace ℝ Y] : Type _ :=
  Quot (ConvexTensorRel X Y)

private noncomputable def mkTensor {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y] :
    StdSimplex ℝ (X × Y) → ConvexTensor X Y :=
  Quot.mk (ConvexTensorRel X Y)

private noncomputable def convexTensorRep {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y] :
    ConvexTensor X Y → StdSimplex ℝ (X × Y) :=
  Function.surjInv Quot.exists_rep

private lemma convexTensorRep_spec {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (q : ConvexTensor X Y) :
    mkTensor (convexTensorRep q) = q :=
  Function.surjInv_eq Quot.exists_rep q

private lemma mkTensor_sound {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    {s t : StdSimplex ℝ (X × Y)} (h : ConvexTensorRel X Y s t) :
    mkTensor s = mkTensor t :=
  Quot.sound h

/-- Convex combination operation on `ConvexTensor X Y`, lifted from `StdSimplex ℝ (X × Y)`. -/
noncomputable def ConvexTensor.sConvexCombImpl {X Y : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ Y] (w : StdSimplex ℝ (ConvexTensor X Y)) : ConvexTensor X Y :=
  mkTensor (w.map convexTensorRep).sConvexComb

private lemma sConvexCombImpl_eq {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (w : StdSimplex ℝ (ConvexTensor X Y)) :
    ConvexTensor.sConvexCombImpl w = mkTensor (w.map convexTensorRep).sConvexComb :=
  rfl

lemma ConvexTensor.sConvexCombImpl_single {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (q : ConvexTensor X Y) :
    ConvexTensor.sConvexCombImpl (StdSimplex.single q) = q := by
  rw [sConvexCombImpl_eq, StdSimplex.map_single, sConvexComb_single, convexTensorRep_spec]

lemma ConvexTensor.sConvexCombImpl_assoc {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (w : StdSimplex ℝ (StdSimplex ℝ (ConvexTensor X Y))) :
    ConvexTensor.sConvexCombImpl (w.map ConvexTensor.sConvexCombImpl) =
      ConvexTensor.sConvexCombImpl w.sConvexComb := by
  rw [sConvexCombImpl_eq, sConvexCombImpl_eq]
  let A : StdSimplex ℝ (StdSimplex ℝ (X × Y)) :=
    (w.map ConvexTensor.sConvexCombImpl).map convexTensorRep
  let B : StdSimplex ℝ (StdSimplex ℝ (X × Y)) :=
    (w.map (StdSimplex.map convexTensorRep)).map StdSimplex.sConvexComb
  have hAB : A.map (Quot.mk (ConvexTensorRel X Y)) =
      B.map (Quot.mk (ConvexTensorRel X Y)) := by
    dsimp only [A, B]
    simp only [StdSimplex.map_map]
    refine congrArg (fun φ ↦ w.map φ) (funext fun u ↦ ?_)
    have h1 : mkTensor (convexTensorRep (ConvexTensor.sConvexCombImpl u)) =
        ConvexTensor.sConvexCombImpl u := convexTensorRep_spec _
    exact h1.trans (sConvexCombImpl_eq u)
  have hrel := convexTensorRel_cong A B hAB
  have hB : B.sConvexComb = (w.sConvexComb.map convexTensorRep).sConvexComb := by
    dsimp only [B]
    rw [← sConvexComb_sConvexComb, ← StdSimplex.map_sConvexComb]
  change mkTensor A.sConvexComb = mkTensor (w.sConvexComb.map convexTensorRep).sConvexComb
  rw [← hB]
  exact mkTensor_sound hrel

noncomputable instance instConvexSpaceConvexTensor (X Y : Type*) [ConvexSpace ℝ X]
    [ConvexSpace ℝ Y] : ConvexSpace ℝ (ConvexTensor X Y) :=
  ConvexSpace.mk
    ConvexTensor.sConvexCombImpl
    ConvexTensor.sConvexCombImpl_single
    ConvexTensor.sConvexCombImpl_assoc

private lemma sConvexComb_tensor_eq {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (w : StdSimplex ℝ (ConvexTensor X Y)) :
    w.sConvexComb = mkTensor (w.map convexTensorRep).sConvexComb :=
  rfl

private lemma isAffineMap_mkTensor {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y] :
    IsAffineMap ℝ (mkTensor (X := X) (Y := Y)) where
  map_sConvexComb s := by
    rw [sConvexComb_tensor_eq]
    symm
    refine mkTensor_sound (convexTensorRel_cong _ _ ?_)
    rw [← StdSimplex.map_comp, ← StdSimplex.map_comp]
    refine congrArg (fun φ ↦ s.map φ) (funext fun a ↦ ?_)
    exact convexTensorRep_spec (mkTensor a)

/-- The pure tensor `x ⊗ y : ConvexTensor X Y` associated to `x : X` and `y : Y`. -/
noncomputable def ConvexTensor.pure {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (x : X) (y : Y) : ConvexTensor X Y :=
  mkTensor (StdSimplex.single (x, y))

private lemma pure_eq_mkTensor {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (x : X) (y : Y) :
    ConvexTensor.pure x y = mkTensor (StdSimplex.single (x, y)) :=
  rfl

/-- Every element of `ConvexTensor X Y` can be written as a convex combination of pure tensors. -/
theorem ConvexTensor.exists_iConvexComb_pure {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (q : ConvexTensor X Y) :
    ∃ s : StdSimplex ℝ (X × Y), q = s.iConvexComb (fun p ↦ ConvexTensor.pure p.1 p.2) := by
  obtain ⟨s, rfl⟩ := Quot.exists_rep q
  refine ⟨s, ?_⟩
  change mkTensor s = _
  conv_lhs => rw [← StdSimplex.iConvexComb_single s]
  rw [isAffineMap_mkTensor.map_iConvexComb]
  simp only [iConvexComb, Function.comp_def, pure_eq_mkTensor]

/-- The canonical map `(x, y) ↦ ConvexTensor.pure x y` is biaffine. -/
theorem isBiaffineMap_pure {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y] :
    IsBiaffineMap (fun p : X × Y ↦ ConvexTensor.pure p.1 p.2) := by
  constructor
  · intro y
    refine ⟨fun u ↦ ?_⟩
    dsimp only
    have h1 : ConvexTensor.pure u.sConvexComb y = mkTensor (u.map (·, y)) :=
      (mkTensor_sound (convexTensorRel_left u y)).symm
    rw [h1]
    conv_lhs => rw [← StdSimplex.iConvexComb_single (u.map (·, y))]
    rw [isAffineMap_mkTensor.map_iConvexComb]
    simp only [iConvexComb, StdSimplex.map_map, Function.comp_def, pure_eq_mkTensor]
  · intro x
    refine ⟨fun v ↦ ?_⟩
    dsimp only
    have h1 : ConvexTensor.pure x v.sConvexComb = mkTensor (v.map (x, ·)) :=
      (mkTensor_sound (convexTensorRel_right x v)).symm
    rw [h1]
    conv_lhs => rw [← StdSimplex.iConvexComb_single (v.map (x, ·))]
    rw [isAffineMap_mkTensor.map_iConvexComb]
    simp only [iConvexComb, StdSimplex.map_map, Function.comp_def, pure_eq_mkTensor]

lemma ConvexTensor.pure_sConvexComb_left {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (u : StdSimplex ℝ X) (y : Y) :
    ConvexTensor.pure u.sConvexComb y = (u.map (fun x ↦ ConvexTensor.pure x y)).sConvexComb :=
  (isBiaffineMap_pure.1 y).map_sConvexComb u

lemma ConvexTensor.pure_sConvexComb_right {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (x : X) (v : StdSimplex ℝ Y) :
    ConvexTensor.pure x v.sConvexComb = (v.map (fun y ↦ ConvexTensor.pure x y)).sConvexComb :=
  (isBiaffineMap_pure.2 x).map_sConvexComb v

end TensorConstruction

section UniversalProperty

private def liftRel {X Y Z : Type*} [ConvexSpace ℝ Z]
    (f : X × Y → Z) (s t : StdSimplex ℝ (X × Y)) : Prop :=
  (s.map f).sConvexComb = (t.map f).sConvexComb

private lemma convexTensorRel_le_liftRel {X Y Z : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ Z] {f : X × Y → Z} (hf : IsBiaffineMap f) {s t : StdSimplex ℝ (X × Y)}
    (hst : ConvexTensorRel X Y s t) :
    (s.map f).sConvexComb = (t.map f).sConvexComb := by
  refine hst (liftRel f) ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ ?_ ?_ ?_
  · intro u y
    change ((u.map (·, y)).map f).sConvexComb =
      ((StdSimplex.single (u.sConvexComb, y)).map f).sConvexComb
    rw [← StdSimplex.map_comp, StdSimplex.map_single, sConvexComb_single]
    exact ((hf.1 y).map_sConvexComb u).symm
  · intro x v
    change ((v.map (x, ·)).map f).sConvexComb =
      ((StdSimplex.single (x, v.sConvexComb)).map f).sConvexComb
    rw [← StdSimplex.map_comp, StdSimplex.map_single, sConvexComb_single]
    exact ((hf.2 x).map_sConvexComb v).symm
  · intro w₁ w₂ hw
    change (w₁.sConvexComb.map f).sConvexComb = (w₂.sConvexComb.map f).sConvexComb
    let φ : Quot (liftRel f) → Z := Quot.lift (fun s ↦ (s.map f).sConvexComb) fun _ _ h ↦ h
    have hφ : ∀ w : StdSimplex ℝ (StdSimplex ℝ (X × Y)),
        (w.sConvexComb.map f).sConvexComb =
          ((w.map (Quot.mk (liftRel f))).map φ).sConvexComb := by
      intro w
      rw [StdSimplex.map_sConvexComb, sConvexComb_sConvexComb, ← StdSimplex.map_comp,
        ← StdSimplex.map_comp]
      rfl
    rw [hφ w₁, hφ w₂, hw]

/-- Universal property of `ConvexTensor X Y`: any biaffine map `f : X × Y → Z` factors through a
unique affine map `ConvexTensor X Y → Z`. -/
noncomputable def ConvexTensor.lift {X Y Z : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ Z] (f : X × Y → Z) (hf : IsBiaffineMap f) :
    ConvexSpace.AffineMap ℝ (ConvexTensor X Y) Z where
  toFun := Quot.lift (fun s ↦ (s.map f).sConvexComb) fun _ _ h ↦ convexTensorRel_le_liftRel hf h
  isAffineMap_toFun := by
    refine ⟨fun w ↦ ?_⟩
    let g : ConvexTensor X Y → Z :=
      Quot.lift (fun s ↦ (s.map f).sConvexComb) fun _ _ h ↦ convexTensorRel_le_liftRel hf h
    change g w.sConvexComb = (w.map g).sConvexComb
    rw [sConvexComb_tensor_eq]
    change (((w.map convexTensorRep).sConvexComb).map f).sConvexComb = (w.map g).sConvexComb
    rw [StdSimplex.map_sConvexComb, sConvexComb_sConvexComb, ← StdSimplex.map_comp,
      ← StdSimplex.map_comp]
    refine congrArg sConvexComb (congrArg (fun φ ↦ w.map φ) (funext fun q ↦ ?_))
    change ((convexTensorRep q).map f).sConvexComb = g q
    have hq : g q = g (mkTensor (convexTensorRep q)) := by
      rw [convexTensorRep_spec]
    rw [hq]
    rfl

private lemma lift_mkTensor {X Y Z : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ Z] (f : X × Y → Z) (hf : IsBiaffineMap f) (s : StdSimplex ℝ (X × Y)) :
    ConvexTensor.lift f hf (mkTensor s) = (s.map f).sConvexComb :=
  rfl

@[simp]
lemma ConvexTensor.lift_pure {X Y Z : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ Z] (f : X × Y → Z) (hf : IsBiaffineMap f) (x : X) (y : Y) :
    ConvexTensor.lift f hf (ConvexTensor.pure x y) = f (x, y) := by
  rw [pure_eq_mkTensor, lift_mkTensor, StdSimplex.map_single, sConvexComb_single]

/-- Two affine maps out of `ConvexTensor X Y` that agree on all pure tensors are equal. -/
theorem ConvexTensor.ext {X Y Z : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y] [ConvexSpace ℝ Z]
    {φ ψ : ConvexSpace.AffineMap ℝ (ConvexTensor X Y) Z}
    (h : ∀ x y, φ (ConvexTensor.pure x y) = ψ (ConvexTensor.pure x y)) :
    φ = ψ := by
  ext q
  obtain ⟨s, rfl⟩ := ConvexTensor.exists_iConvexComb_pure q
  rw [φ.isAffineMap.map_iConvexComb, ψ.isAffineMap.map_iConvexComb]
  exact iConvexComb_congr fun p _ ↦ h p.1 p.2

/-- The natural equivalence between affine maps `ConvexTensor X Y → Z` and biaffine maps
`X × Y → Z` (`convex.tex`, line 99). -/
@[expose]
noncomputable def ConvexTensor.affineMapEquiv {X Y Z : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ Y] [ConvexSpace ℝ Z] :
    ConvexSpace.AffineMap ℝ (ConvexTensor X Y) Z ≃ {f : X × Y → Z // IsBiaffineMap f} where
  toFun φ := ⟨fun p ↦ φ (ConvexTensor.pure p.1 p.2), isBiaffineMap_pure.comp φ.isAffineMap⟩
  invFun f := ConvexTensor.lift f.1 f.2
  left_inv φ := ConvexTensor.ext fun _ _ ↦ by simp
  right_inv f := Subtype.ext <| funext fun ⟨_, _⟩ ↦ by simp

@[simp]
lemma ConvexTensor.affineMapEquiv_apply {X Y Z : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ Z] (φ : ConvexSpace.AffineMap ℝ (ConvexTensor X Y) Z) (p : X × Y) :
    (ConvexTensor.affineMapEquiv φ).1 p = φ (ConvexTensor.pure p.1 p.2) :=
  rfl

@[simp]
lemma ConvexTensor.affineMapEquiv_symm_apply {X Y Z : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ Z] (f : {f : X × Y → Z // IsBiaffineMap f}) :
    ConvexTensor.affineMapEquiv.symm f = ConvexTensor.lift f.1 f.2 :=
  rfl

end UniversalProperty

section FunctorialityAndProd

variable {X Y X' Y' X'' Y'' : Type*}
  [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
  [ConvexSpace ℝ X'] [ConvexSpace ℝ Y']
  [ConvexSpace ℝ X''] [ConvexSpace ℝ Y'']

/-- Functoriality of `ConvexTensor` on affine maps `X → X'` and `Y → Y'`. -/
@[expose]
noncomputable def ConvexTensor.map
    (f : ConvexSpace.AffineMap ℝ X X') (g : ConvexSpace.AffineMap ℝ Y Y') :
    ConvexSpace.AffineMap ℝ (ConvexTensor X Y) (ConvexTensor X' Y') :=
  ConvexTensor.lift (fun p ↦ ConvexTensor.pure (f p.1) (g p.2))
    (isBiaffineMap_pure.comp_prod f.isAffineMap g.isAffineMap)

@[simp]
lemma ConvexTensor.map_pure
    (f : ConvexSpace.AffineMap ℝ X X') (g : ConvexSpace.AffineMap ℝ Y Y') (x : X) (y : Y) :
    ConvexTensor.map f g (ConvexTensor.pure x y) = ConvexTensor.pure (f x) (g y) := by
  simp [ConvexTensor.map]

@[simp]
lemma ConvexTensor.map_id :
    ConvexTensor.map (ConvexSpace.AffineMap.id X) (ConvexSpace.AffineMap.id Y) =
      ConvexSpace.AffineMap.id (ConvexTensor X Y) :=
  ConvexTensor.ext fun x y ↦ by simp

lemma ConvexTensor.map_comp
    (f₂ : ConvexSpace.AffineMap ℝ X' X'') (g₂ : ConvexSpace.AffineMap ℝ Y' Y'')
    (f₁ : ConvexSpace.AffineMap ℝ X X') (g₁ : ConvexSpace.AffineMap ℝ Y Y') :
    (ConvexTensor.map f₂ g₂).comp (ConvexTensor.map f₁ g₁) =
      ConvexTensor.map (f₂.comp f₁) (g₂.comp g₁) :=
  ConvexTensor.ext fun x y ↦ by simp

/-- The canonical affine map `ConvexTensor X Y → X × Y` induced by the biaffine identity map
`X × Y → X × Y` (`convex.tex`, line 100). -/
@[expose]
noncomputable def ConvexTensor.toProd :
    ConvexSpace.AffineMap ℝ (ConvexTensor X Y) (X × Y) :=
  ConvexTensor.lift id isBiaffineMap_id

@[simp]
lemma ConvexTensor.toProd_pure (x : X) (y : Y) :
    ConvexTensor.toProd (ConvexTensor.pure x y) = (x, y) :=
  ConvexTensor.lift_pure id isBiaffineMap_id x y

/-- The canonical map `ConvexTensor X Y → X × Y` is surjective. -/
theorem ConvexTensor.toProd_surjective :
    Function.Surjective (ConvexTensor.toProd (X := X) (Y := Y)) :=
  fun p ↦ ⟨ConvexTensor.pure p.1 p.2, ConvexTensor.toProd_pure p.1 p.2⟩

end FunctorialityAndProd

section Counterexample

open scoped Papers.arxiv_2603_09429

private lemma isAffineMap_unitInterval_val :
    IsAffineMap ℝ (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
  isAffineMap_subtypeVal (Set.Icc (0 : ℝ) 1)
    (IsConvexSet.of_convexCombPair_mem fun a b ha hb hab x hx y hy ↦ by
      rw [convexCombPair_eq_sum]
      exact convex_Icc (0 : ℝ) 1 hx hy ha hb hab)

/-- The canonical affine surjection `ConvexTensor X Y → X × Y` is not injective in general:
for `X = Y = Set.Icc (0 : ℝ) 1`, both `1/2 • (0 ⊗ 0) + 1/2 • (1 ⊗ 1)` and
`1/2 • (0 ⊗ 1) + 1/2 • (1 ⊗ 0)` project to `(1/2, 1/2)` in `[0, 1] × [0, 1]`, yet they are
separated by the biaffine multiplication `(x, y) ↦ x.1 * y.1`. -/
theorem convexTensor_toProd_not_injective :
    ¬ Function.Injective
      (ConvexTensor.toProd (X := Set.Icc (0 : ℝ) 1) (Y := Set.Icc (0 : ℝ) 1)) := by
  intro hinj
  have hhalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hnonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
  let z₀ : Set.Icc (0 : ℝ) 1 := 0
  let z₁ : Set.Icc (0 : ℝ) 1 := 1
  let q₁ : ConvexTensor (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
    convexCombPair (1 / 2 : ℝ) (1 / 2 : ℝ) hnonneg hnonneg hhalf
      (ConvexTensor.pure z₀ z₀) (ConvexTensor.pure z₁ z₁)
  let q₂ : ConvexTensor (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
    convexCombPair (1 / 2 : ℝ) (1 / 2 : ℝ) hnonneg hnonneg hhalf
      (ConvexTensor.pure z₀ z₁) (ConvexTensor.pure z₁ z₀)
  have hproj : ConvexTensor.toProd q₁ = ConvexTensor.toProd q₂ := by
    apply Prod.ext
    · simp only [q₁, q₂, ConvexTensor.toProd.isAffineMap.map_convexCombPair,
        ConvexTensor.toProd_pure, Prod.fst_convexCombPair]
    · simp only [q₁, q₂, ConvexTensor.toProd.isAffineMap.map_convexCombPair,
        ConvexTensor.toProd_pure, Prod.snd_convexCombPair]
      exact convexCombPair_symm _ _ _
  have hq : q₁ = q₂ := hinj hproj
  let mulFn : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ := fun p ↦ p.1.1 * p.2.1
  have hmul : IsBiaffineMap mulFn := by
    constructor
    · intro y
      have hfun : (fun x : Set.Icc (0 : ℝ) 1 ↦ mulFn (x, y)) =
          (fun r : ℝ ↦ y.1 • r) ∘ Subtype.val := by
        ext x
        simp [mulFn, mul_comm]
      rw [hfun]
      exact isAffineMap_const_smul.comp isAffineMap_unitInterval_val
    · intro x
      have hfun : (fun y : Set.Icc (0 : ℝ) 1 ↦ mulFn (x, y)) =
          (fun r : ℝ ↦ x.1 • r) ∘ Subtype.val := by
        ext y
        simp [mulFn]
      rw [hfun]
      exact isAffineMap_const_smul.comp isAffineMap_unitInterval_val
  let φ := ConvexTensor.lift mulFn hmul
  have hφ := congr_arg φ hq
  have h1 : φ q₁ = 1 / 2 := by
    simp only [φ, q₁, φ.isAffineMap.map_convexCombPair, ConvexTensor.lift_pure,
      convexCombPair_eq_sum, mulFn, z₀, z₁]
    norm_num
  have h2 : φ q₂ = 0 := by
    simp only [φ, q₂, φ.isAffineMap.map_convexCombPair, ConvexTensor.lift_pure,
      convexCombPair_eq_sum, mulFn, z₀, z₁]
    norm_num
  linarith

end Counterexample

end Papers.arxiv_2603_09429
