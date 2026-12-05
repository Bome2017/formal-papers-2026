module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eigil Fjeldgren Rischel, "Convex Duality
   Made Difficult", arXiv:2603.09429 (v1), https://arxiv.org/abs/2603.09429, DOI:
   https://doi.org/10.4204/EPTCS.442.1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Papers.arxiv_2603_09429.MinmaxOperators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bifibration Structure on the Category of Minmax Problems

This module formalizes the Cartesian and coCartesian lift characterizations over
$\mathsf{Set}^\Delta \times \mathsf{Set}^{\Delta,\mathrm{op}}$ from Section 4
(Proposition `efr-0023`) of Eigil Fjeldgren Rischel, *Convex Duality Made Difficult*
(`arXiv:2603.09429v1`).

## Source correspondence

* Proposition `efr-0023` (`convex.tex`, line 132): `MinmaxProblem.reparamLeft`,
  `MinmaxObj.reparamLeft`, `MinmaxProblem.reparamRight`, `MinmaxObj.reparamRight`,
  `MinmaxProblem.isCartesian_forwards`, `MinmaxProblem.isCoCartesian_forwards_iff_of_surjective`,
  `MinmaxProblem.isCartesian_backwards_iff_of_surjective`, `MinmaxProblem.isCoCartesian_backwards`,
  `isStronglyCartesian_reparamLeftHom`, `isCartesian_reparamLeftHom`,
  `isStronglyCocartesian_reparamRightHom`, `isCocartesian_reparamRightHom`,
  `MinmaxObj.cocartesianForwards`, `MinmaxObj.cocartesianForwardsHom`,
  `MinmaxObj.minmaxForget_map_cocartesianForwardsHom`,
  `isStronglyCocartesian_cocartesianForwardsHom`, `isCocartesian_cocartesianForwardsHom`,
  `MinmaxObj.cartesianBackwards`, `MinmaxObj.cartesianBackwardsHom`,
  `MinmaxObj.minmaxForget_map_cartesianBackwardsHom`,
  `isStronglyCartesian_cartesianBackwardsHom`, `isCartesian_cartesianBackwardsHom`, and
  `minmaxBifibration_nondegenerate_witness`.

## Formalization notes

* In Proposition `efr-0023` (3) (`convex.tex`, line 135), the source states that backwards Cartesian
  lifts take the infimum over fibers rather than the supremum; `MinmaxProblem.reparamRight`,
  `MinmaxProblem.isCartesian_backwards`, and
  `MinmaxProblem.isCartesian_backwards_iff_of_surjective` formalize the supremum characterization
  (see `README.md` (`## Formalization Notes`)).
-/

@[expose] public section

open CategoryTheory Convexity
open Prod (isAffineMap_snd)
open scoped Pointwise

namespace Papers.arxiv_2603_09429

open scoped Papers.arxiv_2603_09429

universe u v u₁ u₂ u₃

section BifibrationLifts

/-- Reindexing along a forward affine map $\phi : X \to Y$ constructs the Cartesian lift
$(X, A, (x, a) \mapsto L'(\phi(x), a))$ (Proposition `efr-0023` (1)). -/
@[simps]
def MinmaxProblem.reparamLeft {X Y A : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y) (L' : MinmaxProblem Y A) :
    MinmaxProblem X A where
  payoff p := L'.payoff (φ p.1, p.2)
  convex_left a := (L'.convex_left a).comp_affine φ.isAffineMap
  concave_right x := L'.concave_right (φ x)

/-- Canonical Cartesian lift morphism $(\phi, \mathrm{id}_A) : \phi^* L' \to L'$
(Proposition `efr-0023` (1)). -/
@[simps]
def MinmaxProblem.reparamLeftHom {X Y A : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y) (L' : MinmaxProblem Y A) :
    MinmaxHom (L'.reparamLeft φ) L' where
  fwd := φ
  bwd := ConvexSpace.AffineMap.id A
  payoff_le _ _ := le_rfl

/-- Universal Cartesian property of $(\phi, \mathrm{id}_A) : (X, A, L) \to (Y, A, L')$ when
$L(x, a) = L'(\phi(x), a)$ (Proposition `efr-0023` (1)). -/
theorem MinmaxProblem.isCartesian_forwards {X Y A : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y)
    (L : MinmaxProblem X A) (L' : MinmaxProblem Y A)
    (hL : ∀ (x : X) (a : A), L.payoff (x, a) = L'.payoff (φ x, a)) :
    ∀ {Z B : Type*} [ConvexSpace ℝ Z] [ConvexSpace ℝ B]
      {K : MinmaxProblem Z B} (ψ : MinmaxHom K L')
      (h : ConvexSpace.AffineMap ℝ Z X) (g : ConvexSpace.AffineMap ℝ A B),
      φ.comp h = ψ.fwd → g = ψ.bwd →
      ∃! ψ' : MinmaxHom K L, ψ'.fwd = h ∧ ψ'.bwd = g := by
  intro Z B _ _ K ψ h g hfwd hbwd
  refine ⟨⟨h, g, fun z a ↦ ?_⟩, ⟨rfl, rfl⟩, fun ψ'' ⟨hf'', hb''⟩ ↦ by ext z <;> simp [hf'', hb'']⟩
  have h1 := DFunLike.congr_fun hfwd z
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply] at h1
  rw [hL, h1, hbwd]
  exact ψ.payoff_le z a

/-- Full `iff` characterization of Cartesian forwards morphisms
$(\phi, \mathrm{id}_A) : (X, A, L) \to (Y, A, L')$ (Proposition `efr-0023` (1)). -/
theorem MinmaxProblem.isCartesian_forwards_iff {X : Type u₁} {Y : Type u₂} {A : Type u₃}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] [ConvexSpace ℝ A]
    (φ : ConvexSpace.AffineMap ℝ X Y) (L : MinmaxProblem X A) (L' : MinmaxProblem Y A)
    (hφ : ∀ (x : X) (a : A), L'.payoff (φ x, a) ≤ L.payoff (x, a)) :
    (∀ {Z : Type u₁} {B : Type u₃} [ConvexSpace ℝ Z] [ConvexSpace ℝ B]
      {K : MinmaxProblem Z B} (ψ : MinmaxHom K L')
      (h : ConvexSpace.AffineMap ℝ Z X) (g : ConvexSpace.AffineMap ℝ A B),
      φ.comp h = ψ.fwd → g = ψ.bwd →
      ∃! ψ' : MinmaxHom K L, ψ'.fwd = h ∧ ψ'.bwd = g) ↔
      ∀ (x : X) (a : A), L.payoff (x, a) = L'.payoff (φ x, a) := by
  refine ⟨fun hcart x a ↦ ?_, MinmaxProblem.isCartesian_forwards φ L L'⟩
  obtain ⟨ψ', ⟨hf', hb'⟩, _⟩ := hcart (L'.reparamLeftHom φ)
    (ConvexSpace.AffineMap.id X) (ConvexSpace.AffineMap.id A) rfl rfl
  exact le_antisymm (by have hp := ψ'.payoff_le x a; rwa [hf', hb'] at hp) (hφ x a)

/-- Universal coCartesian property of $(\phi, \mathrm{id}_A) : (X, A, L) \to (Y, A, L')$ when
$L'(y, a) = \inf_{\phi(x) = y} L(x, a)$ (Proposition `efr-0023` (2)). -/
theorem MinmaxProblem.isCoCartesian_forwards {X Y A : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y)
    (L : MinmaxProblem X A) (L' : MinmaxProblem Y A)
    (hL' : ∀ (y : Y) (a : A),
      IsGLB {r : ℝ | ∃ x : X, φ x = y ∧ L.payoff (x, a) = r} (L'.payoff (y, a))) :
    ∀ {Z B : Type*} [ConvexSpace ℝ Z] [ConvexSpace ℝ B]
      {K : MinmaxProblem Z B} (ψ : MinmaxHom L K)
      (h : ConvexSpace.AffineMap ℝ Y Z) (g : ConvexSpace.AffineMap ℝ B A),
      h.comp φ = ψ.fwd → g = ψ.bwd →
      ∃! ψ' : MinmaxHom L' K, ψ'.fwd = h ∧ ψ'.bwd = g := by
  intro Z B _ _ K ψ h g hfwd hbwd
  refine ⟨⟨h, g, fun y b ↦ (hL' y (g b)).2 ?_⟩, ⟨rfl, rfl⟩,
    fun ψ'' ⟨hf'', hb''⟩ ↦ by ext y <;> simp [hf'', hb'']⟩
  rintro r ⟨x, rfl, rfl⟩
  have h1 := DFunLike.congr_fun hfwd x
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply] at h1
  rw [h1, hbwd]
  exact ψ.payoff_le x b

/-- Full `iff` characterization of coCartesian forwards morphisms
$(\phi, \mathrm{id}_A) : (X, A, L) \to (Y, A, L')$ when $\phi$ is surjective
(Proposition `efr-0023` (2)). -/
theorem MinmaxProblem.isCoCartesian_forwards_iff_of_surjective {X : Type u₁} {Y : Type u₂}
    {A : Type u₃} [ConvexSpace ℝ X] [ConvexSpace ℝ Y] [ConvexSpace ℝ A]
    (φ : ConvexSpace.AffineMap ℝ X Y) (hsurj : Function.Surjective φ)
    (L : MinmaxProblem X A) (L' : MinmaxProblem Y A)
    (hφ : ∀ (x : X) (a : A), L'.payoff (φ x, a) ≤ L.payoff (x, a)) :
    (∀ {Z : Type u₂} {B : Type u₃} [ConvexSpace ℝ Z] [ConvexSpace ℝ B]
      {K : MinmaxProblem Z B} (ψ : MinmaxHom L K)
      (h : ConvexSpace.AffineMap ℝ Y Z) (g : ConvexSpace.AffineMap ℝ B A),
      h.comp φ = ψ.fwd → g = ψ.bwd →
      ∃! ψ' : MinmaxHom L' K, ψ'.fwd = h ∧ ψ'.bwd = g) ↔
      ∀ (y : Y) (a : A),
        IsGLB {r : ℝ | ∃ x : X, φ x = y ∧ L.payoff (x, a) = r} (L'.payoff (y, a)) := by
  refine ⟨fun hcocart ↦ ?_, MinmaxProblem.isCoCartesian_forwards φ L L'⟩
  let fInf : Y → A → EReal := fun y a ↦ ⨅ p : {x : X // φ x = y}, (L.payoff (p.1, a) : EReal)
  have hf_ge : ∀ y a, (L'.payoff (y, a) : EReal) ≤ fInf y a := fun y a ↦
    le_iInf fun ⟨x, hx⟩ ↦ EReal.coe_le_coe_iff.mpr (hx ▸ hφ x a)
  have hf_le : ∀ y a {x : X}, φ x = y → fInf y a ≤ (L.payoff (x, a) : EReal) :=
    fun y a x hx ↦ iInf_le (fun p : {x : X // φ x = y} ↦ (L.payoff (p.1, a) : EReal)) ⟨x, hx⟩
  have hf_coe : ∀ y a, ((fInf y a).toReal : EReal) = fInf y a := fun y a ↦
    let ⟨_, hx₀⟩ := hsurj y
    EReal.coe_toReal (ne_of_lt (lt_of_le_of_lt (hf_le y a hx₀) (EReal.coe_lt_top _)))
      (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (hf_ge y a)))
  let Gr : Set (Y × X) := {p : Y × X | p.1 = φ p.2}
  have hGr : IsConvexSet ℝ Gr :=
    IsConvexSet.of_convexCombPair_mem fun s t hs ht hst p hp q hq ↦ by
      change (convexCombPair s t hs ht hst p q).1 = φ (convexCombPair s t hs ht hst p q).2
      rw [Prod.fst_convexCombPair, Prod.snd_convexCombPair,
        φ.isAffineMap.map_convexCombPair, hp, hq]
  let L_inf : MinmaxProblem Y A :=
    { payoff := fun p ↦ (fInf p.1 p.2).toReal
      convex_left := fun a y₁ y₂ θ h0 h1 ↦ by
        let _ : ConvexSpace ℝ Gr := ConvexSpace.subtype Gr hGr
        have heconv := isEConvexFn_iInf_fiber hGr
          ((L.convex_left a).comp_affine (isAffineMap_snd.comp (isAffineMap_subtypeVal Gr hGr)))
        dsimp only [Function.comp_apply] at heconv
        have hfib : ∀ y, (⨅ p : {x : X // (y, x) ∈ Gr}, (L.payoff (p.1, a) : EReal)) =
            fInf y a := fun y ↦
          Equiv.iInf_congr ⟨fun p ↦ ⟨p.1, p.2.symm⟩, fun p ↦ ⟨p.1, p.2.symm⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl
        have hE := heconv y₁ y₂ θ h0 h1
          (fun h ↦ by
            have h1' : (⨅ p : {x : X // (y₁, x) ∈ Gr}, (L.payoff (p.1, a) : EReal)) = ⊥ := h.1
            rw [hfib, ← hf_coe y₁ a] at h1'
            exact EReal.coe_ne_bot _ h1')
          (fun h ↦ by
            have h1' : (⨅ p : {x : X // (y₁, x) ∈ Gr}, (L.payoff (p.1, a) : EReal)) = ⊤ := h.1
            rw [hfib, ← hf_coe y₁ a] at h1'
            exact EReal.coe_ne_top _ h1')
        dsimp only at hE
        rw [hfib, hfib, hfib, ← hf_coe _ a, ← hf_coe y₁ a, ← hf_coe y₂ a] at hE
        exact EReal.coe_le_coe_iff.mp (by simpa using hE)
      concave_right := fun y ↦ by
        have heconc := isEConcaveFn_iInf (fun p : {x : X // φ x = y} ↦
          (L.concave_right p.1).toEConcaveFn) fun _ _ ↦ EReal.coe_ne_top _
        rw [isConcaveFn_iff]
        intro a₁ a₂ θ h0 h1
        have hE := heconc a₁ a₂ θ h0 h1
          (fun h ↦ by
            have h1' : -(fInf y a₁) = ⊥ := h.1
            rw [← hf_coe y a₁, ← EReal.coe_neg] at h1'
            exact EReal.coe_ne_bot _ h1')
          (fun h ↦ by
            have h1' : -(fInf y a₁) = ⊤ := h.1
            rw [← hf_coe y a₁, ← EReal.coe_neg] at h1'
            exact EReal.coe_ne_top _ h1')
        dsimp [Pi.neg_apply] at hE
        change -(fInf y _) ≤ ↑θ * -(fInf y a₁) + (1 - ↑θ) * -(fInf y a₂) at hE
        rw [← hf_coe y _, ← hf_coe y a₁, ← hf_coe y a₂] at hE
        have hE' : ((-(fInf y (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1)
            (add_sub_cancel θ 1) a₁ a₂)).toReal : ℝ) : EReal) ≤
            ((θ * (-(fInf y a₁).toReal) + (1 - θ) * (-(fInf y a₂).toReal) : ℝ) : EReal) := by
          simpa using hE
        linarith [EReal.coe_le_coe_iff.mp hE'] }
  let ψ0 : MinmaxHom L L_inf :=
    { fwd := φ
      bwd := ConvexSpace.AffineMap.id A
      payoff_le := fun x a ↦ EReal.coe_le_coe_iff.mp ((hf_coe (φ x) a).symm ▸ hf_le _ a rfl) }
  obtain ⟨ψ', ⟨hf', hb'⟩, _⟩ := hcocart ψ0
    (ConvexSpace.AffineMap.id Y) (ConvexSpace.AffineMap.id A) rfl rfl
  intro y a
  have heq_y : L'.payoff (y, a) = (fInf y a).toReal := le_antisymm
    (EReal.coe_le_coe_iff.mp ((hf_coe y a).symm ▸ hf_ge y a))
    (by have hp := ψ'.payoff_le y a; rwa [hf', hb'] at hp)
  rw [heq_y]
  refine ⟨fun r ⟨x, hx, hr⟩ ↦ hr ▸ EReal.coe_le_coe_iff.mp ((hf_coe y a).symm ▸ hf_le y a hx),
    fun m hm ↦ EReal.coe_le_coe_iff.mp
      ((hf_coe y a).symm ▸ le_iInf fun p ↦ EReal.coe_le_coe_iff.mpr (hm ⟨p.1, p.2, rfl⟩))⟩

/-- Pushforward along a surjective forward affine map $\phi : X \to Y$ constructs the
coCartesian lift $(Y, A, (y, a) \mapsto \inf_{\phi(x) = y} L(x, a))$
(Proposition `efr-0023` (2)). -/
noncomputable def MinmaxProblem.cocartesianForwards {X Y A : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ Y] [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y)
    (hsurj : Function.Surjective φ) (L : MinmaxProblem X A)
    (hbdd : ∀ (y : Y) (a : A), BddBelow {r : ℝ | ∃ x : X, φ x = y ∧ L.payoff (x, a) = r}) :
    MinmaxProblem Y A where
  payoff p := sInf {r : ℝ | ∃ x : X, φ x = p.1 ∧ L.payoff (x, p.2) = r}
  convex_left a := by
    let fInf : Y → EReal := fun y ↦ ⨅ p : {x : X // φ x = y}, (L.payoff (p.1, a) : EReal)
    have hf_glb : ∀ y,
        IsGLB {r : ℝ | ∃ x : X, φ x = y ∧ L.payoff (x, a) = r}
          (sInf {r : ℝ | ∃ x : X, φ x = y ∧ L.payoff (x, a) = r}) := fun y ↦
      let ⟨x₀, hx₀⟩ := hsurj y
      Real.isGLB_sInf ⟨L.payoff (x₀, a), x₀, hx₀, rfl⟩ (hbdd y a)
    have hf_coe : ∀ y, ((sInf {r : ℝ | ∃ x : X, φ x = y ∧ L.payoff (x, a) = r} : ℝ) : EReal) =
        fInf y := fun y ↦ by
      refine le_antisymm ?_ ?_
      · refine le_iInf fun ⟨x, hx⟩ ↦ EReal.coe_le_coe_iff.mpr ((hf_glb y).1 ⟨x, hx, rfl⟩)
      · have hbot : fInf y ≠ ⊥ := by
          obtain ⟨m, hm⟩ := hbdd y a
          exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe m)
            (le_iInf fun p ↦ EReal.coe_le_coe_iff.mpr (hm ⟨p.1, p.2, rfl⟩)))
        have htop : fInf y ≠ ⊤ :=
          let ⟨x₀, hx₀⟩ := hsurj y
          ne_of_lt (lt_of_le_of_lt (iInf_le (fun p : {x : X // φ x = y} ↦
            (L.payoff (p.1, a) : EReal)) ⟨x₀, hx₀⟩) (EReal.coe_lt_top _))
        change fInf y ≤ _
        rw [← EReal.coe_toReal htop hbot]
        refine EReal.coe_le_coe_iff.mpr ((hf_glb y).2 ?_)
        rintro r ⟨x, hx, rfl⟩
        exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal htop hbot).symm ▸
          iInf_le (fun p : {x : X // φ x = y} ↦ (L.payoff (p.1, a) : EReal)) ⟨x, hx⟩)
    let Gr : Set (Y × X) := {p : Y × X | p.1 = φ p.2}
    have hGr : IsConvexSet ℝ Gr :=
      IsConvexSet.of_convexCombPair_mem fun s t hs ht hst p hp q hq ↦ by
        change (convexCombPair s t hs ht hst p q).1 = φ (convexCombPair s t hs ht hst p q).2
        rw [Prod.fst_convexCombPair, Prod.snd_convexCombPair,
          φ.isAffineMap.map_convexCombPair, hp, hq]
    intro y₁ y₂ θ h0 h1
    let _ : ConvexSpace ℝ Gr := ConvexSpace.subtype Gr hGr
    have heconv := isEConvexFn_iInf_fiber hGr
      ((L.convex_left a).comp_affine (isAffineMap_snd.comp (isAffineMap_subtypeVal Gr hGr)))
    dsimp only [Function.comp_apply] at heconv
    have hfib : ∀ y, (⨅ p : {x : X // (y, x) ∈ Gr}, (L.payoff (p.1, a) : EReal)) =
        fInf y := fun y ↦
      Equiv.iInf_congr ⟨fun p ↦ ⟨p.1, p.2.symm⟩, fun p ↦ ⟨p.1, p.2.symm⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl
    have hE := heconv y₁ y₂ θ h0 h1
      (fun h ↦ by
        have h1' : (⨅ p : {x : X // (y₁, x) ∈ Gr}, (L.payoff (p.1, a) : EReal)) = ⊥ := h.1
        rw [hfib, ← hf_coe y₁] at h1'
        exact EReal.coe_ne_bot _ h1')
      (fun h ↦ by
        have h1' : (⨅ p : {x : X // (y₁, x) ∈ Gr}, (L.payoff (p.1, a) : EReal)) = ⊤ := h.1
        rw [hfib, ← hf_coe y₁] at h1'
        exact EReal.coe_ne_top _ h1')
    dsimp only at hE
    rw [hfib, hfib, hfib, ← hf_coe _, ← hf_coe y₁, ← hf_coe y₂] at hE
    exact EReal.coe_le_coe_iff.mp (by simpa using hE)
  concave_right y := by
    let fInf : A → EReal := fun a ↦ ⨅ p : {x : X // φ x = y}, (L.payoff (p.1, a) : EReal)
    have hf_glb : ∀ a,
        IsGLB {r : ℝ | ∃ x : X, φ x = y ∧ L.payoff (x, a) = r}
          (sInf {r : ℝ | ∃ x : X, φ x = y ∧ L.payoff (x, a) = r}) := fun a ↦
      let ⟨x₀, hx₀⟩ := hsurj y
      Real.isGLB_sInf ⟨L.payoff (x₀, a), x₀, hx₀, rfl⟩ (hbdd y a)
    have hf_coe : ∀ a, ((sInf {r : ℝ | ∃ x : X, φ x = y ∧ L.payoff (x, a) = r} : ℝ) : EReal) =
        fInf a := fun a ↦ by
      refine le_antisymm ?_ ?_
      · refine le_iInf fun ⟨x, hx⟩ ↦ EReal.coe_le_coe_iff.mpr ((hf_glb a).1 ⟨x, hx, rfl⟩)
      · have hbot : fInf a ≠ ⊥ := by
          obtain ⟨m, hm⟩ := hbdd y a
          exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe m)
            (le_iInf fun p ↦ EReal.coe_le_coe_iff.mpr (hm ⟨p.1, p.2, rfl⟩)))
        have htop : fInf a ≠ ⊤ :=
          let ⟨x₀, hx₀⟩ := hsurj y
          ne_of_lt (lt_of_le_of_lt (iInf_le (fun p : {x : X // φ x = y} ↦
            (L.payoff (p.1, a) : EReal)) ⟨x₀, hx₀⟩) (EReal.coe_lt_top _))
        change fInf a ≤ _
        rw [← EReal.coe_toReal htop hbot]
        refine EReal.coe_le_coe_iff.mpr ((hf_glb a).2 ?_)
        rintro r ⟨x, hx, rfl⟩
        exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal htop hbot).symm ▸
          iInf_le (fun p : {x : X // φ x = y} ↦ (L.payoff (p.1, a) : EReal)) ⟨x, hx⟩)
    have heconc := isEConcaveFn_iInf (fun p : {x : X // φ x = y} ↦
      (L.concave_right p.1).toEConcaveFn) fun _ _ ↦ EReal.coe_ne_top _
    rw [isConcaveFn_iff]
    intro a₁ a₂ θ h0 h1
    have hE := heconc a₁ a₂ θ h0 h1
      (fun h ↦ by
        have h1' : -(fInf a₁) = ⊥ := h.1
        rw [← hf_coe a₁, ← EReal.coe_neg] at h1'
        exact EReal.coe_ne_bot _ h1')
      (fun h ↦ by
        have h1' : -(fInf a₁) = ⊤ := h.1
        rw [← hf_coe a₁, ← EReal.coe_neg] at h1'
        exact EReal.coe_ne_top _ h1')
    dsimp [Pi.neg_apply] at hE
    change -(fInf _) ≤ ↑θ * -(fInf a₁) + (1 - ↑θ) * -(fInf a₂) at hE
    rw [← hf_coe _, ← hf_coe a₁, ← hf_coe a₂] at hE
    have hE' : ((-(sInf {r : ℝ | ∃ x : X, φ x = y ∧ L.payoff (x, convexCombPair θ (1 - θ) h0
          (sub_nonneg.mpr h1) (add_sub_cancel θ 1) a₁ a₂) = r} : ℝ) : EReal)) ≤
        ((θ * (-sInf {r : ℝ | ∃ x : X, φ x = y ∧ L.payoff (x, a₁) = r}) +
          (1 - θ) * (-sInf {r : ℝ | ∃ x : X, φ x = y ∧ L.payoff (x, a₂) = r}) : ℝ) : EReal) := by
      simpa using hE
    linarith [EReal.coe_le_coe_iff.mp hE']

@[simp]
lemma MinmaxProblem.cocartesianForwards_payoff {X Y A : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ Y] [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y)
    (hsurj : Function.Surjective φ) (L : MinmaxProblem X A)
    (hbdd : ∀ (y : Y) (a : A), BddBelow {r : ℝ | ∃ x : X, φ x = y ∧ L.payoff (x, a) = r})
    (p : Y × A) :
    (MinmaxProblem.cocartesianForwards φ hsurj L hbdd).payoff p =
      sInf {r : ℝ | ∃ x : X, φ x = p.1 ∧ L.payoff (x, p.2) = r} := rfl

/-- Canonical coCartesian lift morphism $(\phi, \mathrm{id}_A) : L \to \phi_* L$ for a surjective
forward affine map $\phi : X \to Y$ (Proposition `efr-0023` (2)). -/
@[simps]
noncomputable def MinmaxProblem.cocartesianForwardsHom {X Y A : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ Y] [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y)
    (hsurj : Function.Surjective φ) (L : MinmaxProblem X A)
    (hbdd : ∀ (y : Y) (a : A), BddBelow {r : ℝ | ∃ x : X, φ x = y ∧ L.payoff (x, a) = r}) :
    MinmaxHom L (MinmaxProblem.cocartesianForwards φ hsurj L hbdd) where
  fwd := φ
  bwd := ConvexSpace.AffineMap.id A
  payoff_le x a := by
    rw [MinmaxProblem.cocartesianForwards_payoff]
    exact csInf_le (hbdd (φ x) a) ⟨x, rfl, rfl⟩

/-- `MinmaxProblem.cocartesianForwardsHom` satisfies the universal coCartesian property
(Proposition `efr-0023` (2)). -/
theorem MinmaxProblem.isCoCartesian_cocartesianForwardsHom {X Y A : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ Y] [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y)
    (hsurj : Function.Surjective φ) (L : MinmaxProblem X A)
    (hbdd : ∀ (y : Y) (a : A), BddBelow {r : ℝ | ∃ x : X, φ x = y ∧ L.payoff (x, a) = r}) :
    ∀ {Z B : Type*} [ConvexSpace ℝ Z] [ConvexSpace ℝ B]
      {K : MinmaxProblem Z B} (ψ : MinmaxHom L K)
      (h : ConvexSpace.AffineMap ℝ Y Z) (g : ConvexSpace.AffineMap ℝ B A),
      h.comp φ = ψ.fwd → g = ψ.bwd →
      ∃! ψ' : MinmaxHom (MinmaxProblem.cocartesianForwards φ hsurj L hbdd) K,
        ψ'.fwd = h ∧ ψ'.bwd = g :=
  MinmaxProblem.isCoCartesian_forwards φ L (MinmaxProblem.cocartesianForwards φ hsurj L hbdd)
    fun y a ↦
      let ⟨x₀, hx₀⟩ := hsurj y
      Real.isGLB_sInf ⟨L.payoff (x₀, a), x₀, hx₀, rfl⟩ (hbdd y a)

/-- Reindexing along a backward affine map $\phi : B \to A$ constructs the coCartesian lift
$(X, B, (x, b) \mapsto L(x, \phi(b)))$ (Proposition `efr-0023` (4)). -/
@[simps]
def MinmaxProblem.reparamRight {X A B : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ A]
    [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ B A) (L : MinmaxProblem X A) :
    MinmaxProblem X B where
  payoff p := L.payoff (p.1, φ p.2)
  convex_left b := L.convex_left (φ b)
  concave_right x := (L.concave_right x).comp_affine φ.isAffineMap

/-- Canonical coCartesian lift morphism $(\mathrm{id}_X, \phi) : L \to \phi_* L$
(Proposition `efr-0023` (4)). -/
@[simps]
def MinmaxProblem.reparamRightHom {X A B : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ A]
    [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ B A) (L : MinmaxProblem X A) :
    MinmaxHom L (L.reparamRight φ) where
  fwd := ConvexSpace.AffineMap.id X
  bwd := φ
  payoff_le _ _ := le_rfl

/-- Universal coCartesian property of $(\mathrm{id}_X, \phi) : (X, A, L) \to (X, B, L')$ when
$L'(x, b) = L(x, \phi(b))$ (Proposition `efr-0023` (4)). -/
theorem MinmaxProblem.isCoCartesian_backwards {X A B : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ A]
    [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ B A)
    (L : MinmaxProblem X A) (L' : MinmaxProblem X B)
    (hL' : ∀ (x : X) (b : B), L'.payoff (x, b) = L.payoff (x, φ b)) :
    ∀ {Z C : Type*} [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
      {K : MinmaxProblem Z C} (ψ : MinmaxHom L K)
      (h : ConvexSpace.AffineMap ℝ X Z) (g : ConvexSpace.AffineMap ℝ C B),
      h = ψ.fwd → φ.comp g = ψ.bwd →
      ∃! ψ' : MinmaxHom L' K, ψ'.fwd = h ∧ ψ'.bwd = g := by
  intro Z C _ _ K ψ h g hfwd hbwd
  refine ⟨⟨h, g, fun x c ↦ ?_⟩, ⟨rfl, rfl⟩, fun ψ'' ⟨hf'', hb''⟩ ↦ by ext x <;> simp [hf'', hb'']⟩
  have h1 := DFunLike.congr_fun hbwd c
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply] at h1
  rw [hL', hfwd, h1]
  exact ψ.payoff_le x c

/-- Full `iff` characterization of coCartesian backwards morphisms
$(\mathrm{id}_X, \phi) : (X, A, L) \to (X, B, L')$ (Proposition `efr-0023` (4)). -/
theorem MinmaxProblem.isCoCartesian_backwards_iff {X : Type u₁} {A : Type u₂} {B : Type u₃}
    [ConvexSpace ℝ X] [ConvexSpace ℝ A] [ConvexSpace ℝ B]
    (φ : ConvexSpace.AffineMap ℝ B A) (L : MinmaxProblem X A) (L' : MinmaxProblem X B)
    (hφ : ∀ (x : X) (b : B), L'.payoff (x, b) ≤ L.payoff (x, φ b)) :
    (∀ {Z : Type u₁} {C : Type u₃} [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
      {K : MinmaxProblem Z C} (ψ : MinmaxHom L K)
      (h : ConvexSpace.AffineMap ℝ X Z) (g : ConvexSpace.AffineMap ℝ C B),
      h = ψ.fwd → φ.comp g = ψ.bwd →
      ∃! ψ' : MinmaxHom L' K, ψ'.fwd = h ∧ ψ'.bwd = g) ↔
      ∀ (x : X) (b : B), L'.payoff (x, b) = L.payoff (x, φ b) := by
  refine ⟨fun hcocart x b ↦ ?_, MinmaxProblem.isCoCartesian_backwards φ L L'⟩
  obtain ⟨ψ', ⟨hf', hb'⟩, _⟩ := hcocart (L.reparamRightHom φ)
    (ConvexSpace.AffineMap.id X) (ConvexSpace.AffineMap.id B) rfl rfl
  exact le_antisymm (hφ x b) (by have hp := ψ'.payoff_le x b; rwa [hf', hb'] at hp)

/-- Universal Cartesian property of $(\mathrm{id}_X, \phi) : (X, A, L) \to (X, B, L')$ when
$L(x, a) = \sup_{\phi(b) = a} L'(x, b)$ (Proposition `efr-0023` (3)). -/
theorem MinmaxProblem.isCartesian_backwards {X A B : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ A]
    [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ B A)
    (L : MinmaxProblem X A) (L' : MinmaxProblem X B)
    (hL : ∀ (x : X) (a : A),
      IsLUB {r : ℝ | ∃ b : B, φ b = a ∧ L'.payoff (x, b) = r} (L.payoff (x, a))) :
    ∀ {Z C : Type*} [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
      {K : MinmaxProblem Z C} (ψ : MinmaxHom K L')
      (h : ConvexSpace.AffineMap ℝ Z X) (g : ConvexSpace.AffineMap ℝ A C),
      h = ψ.fwd → g.comp φ = ψ.bwd →
      ∃! ψ' : MinmaxHom K L, ψ'.fwd = h ∧ ψ'.bwd = g := by
  intro Z C _ _ K ψ h g hfwd hbwd
  refine ⟨⟨h, g, fun z a ↦ (hL (h z) a).2 ?_⟩, ⟨rfl, rfl⟩,
    fun ψ'' ⟨hf'', hb''⟩ ↦ MinmaxHom.ext hf'' hb''⟩
  rintro r ⟨b, rfl, rfl⟩
  have h1 := DFunLike.congr_fun hbwd b
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply] at h1
  rw [hfwd, h1]
  exact ψ.payoff_le z b

/-- Full `iff` characterization of Cartesian backwards morphisms
$(\mathrm{id}_X, \phi) : (X, A, L) \to (X, B, L')$ when $\phi$ is surjective
(Proposition `efr-0023` (3), supremum repair via `flipDual`). -/
theorem MinmaxProblem.isCartesian_backwards_iff_of_surjective {X : Type u₁} {A : Type u₂}
    {B : Type u₃} [ConvexSpace ℝ X] [ConvexSpace ℝ A] [ConvexSpace ℝ B]
    (φ : ConvexSpace.AffineMap ℝ B A) (hsurj : Function.Surjective φ)
    (L : MinmaxProblem X A) (L' : MinmaxProblem X B)
    (hφ : ∀ (x : X) (b : B), L'.payoff (x, b) ≤ L.payoff (x, φ b)) :
    (∀ {Z : Type u₁} {C : Type u₂} [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
      {K : MinmaxProblem Z C} (ψ : MinmaxHom K L')
      (h : ConvexSpace.AffineMap ℝ Z X) (g : ConvexSpace.AffineMap ℝ A C),
      h = ψ.fwd → g.comp φ = ψ.bwd →
      ∃! ψ' : MinmaxHom K L, ψ'.fwd = h ∧ ψ'.bwd = g) ↔
      ∀ (x : X) (a : A),
        IsLUB {r : ℝ | ∃ b : B, φ b = a ∧ L'.payoff (x, b) = r} (L.payoff (x, a)) := by
  have hiff := MinmaxProblem.isCoCartesian_forwards_iff_of_surjective φ hsurj
    L'.flipDual L.flipDual (fun b x ↦ neg_le_neg (hφ x b))
  have hL_univ :
      (∀ {Z : Type u₁} {C : Type u₂} [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
        {K : MinmaxProblem Z C} (ψ : MinmaxHom K L')
        (h : ConvexSpace.AffineMap ℝ Z X) (g : ConvexSpace.AffineMap ℝ A C),
        h = ψ.fwd → g.comp φ = ψ.bwd → ∃! ψ' : MinmaxHom K L, ψ'.fwd = h ∧ ψ'.bwd = g) ↔
      (∀ {Z : Type u₂} {C : Type u₁} [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
        {K : MinmaxProblem Z C} (ψ : MinmaxHom L'.flipDual K)
        (h : ConvexSpace.AffineMap ℝ A Z) (g : ConvexSpace.AffineMap ℝ C X),
        h.comp φ = ψ.fwd → g = ψ.bwd →
        ∃! ψ' : MinmaxHom L.flipDual K, ψ'.fwd = h ∧ ψ'.bwd = g) := by
    constructor
    · intro hcart Z C _ _ K ψ h g hfwd hbwd
      let ψd : MinmaxHom K.flipDual L' :=
        ⟨ψ.bwd, ψ.fwd, fun c b ↦ by simpa using neg_le_neg (ψ.payoff_le b c)⟩
      obtain ⟨ψ', ⟨hf', hb'⟩, huniq⟩ := hcart ψd g h hbwd hfwd
      refine ⟨⟨ψ'.bwd, ψ'.fwd, fun a c ↦ by simpa using neg_le_neg (ψ'.payoff_le c a)⟩,
        ⟨hb', hf'⟩, fun ψ'' ⟨hf'', hb''⟩ ↦ ?_⟩
      have heq := huniq ⟨ψ''.bwd, ψ''.fwd, fun c a ↦ by simpa using neg_le_neg (ψ''.payoff_le a c)⟩
        ⟨hb'', hf''⟩
      exact MinmaxHom.ext (congrArg MinmaxHom.bwd heq) (congrArg MinmaxHom.fwd heq)
    · intro hcocart Z C _ _ K ψ h g hfwd hbwd
      let ψd : MinmaxHom L'.flipDual K.flipDual :=
        ⟨ψ.bwd, ψ.fwd, fun b c ↦ by simpa using neg_le_neg (ψ.payoff_le c b)⟩
      obtain ⟨ψ', ⟨hf', hb'⟩, huniq⟩ := hcocart ψd g h hbwd hfwd
      refine ⟨⟨ψ'.bwd, ψ'.fwd, fun z a ↦ by simpa using neg_le_neg (ψ'.payoff_le a z)⟩,
        ⟨hb', hf'⟩, fun ψ'' ⟨hf'', hb''⟩ ↦ ?_⟩
      have heq := huniq ⟨ψ''.bwd, ψ''.fwd, fun a z ↦ by simpa using neg_le_neg (ψ''.payoff_le z a)⟩
        ⟨hb'', hf''⟩
      exact MinmaxHom.ext (congrArg MinmaxHom.bwd heq) (congrArg MinmaxHom.fwd heq)
  rw [hL_univ, hiff]
  exact ⟨fun h x a ↦ ⟨fun r ⟨b, hb, hr⟩ ↦ hr ▸ neg_le_neg_iff.mp ((h a x).1 ⟨b, hb, rfl⟩),
      fun m hm ↦ neg_le_neg_iff.mp ((h a x).2 fun _ ⟨b, hb, hr⟩ ↦
        hr ▸ neg_le_neg (hm ⟨b, hb, rfl⟩))⟩,
    fun h a x ↦ ⟨fun r ⟨b, hb, hr⟩ ↦ hr ▸ neg_le_neg ((h x a).1 ⟨b, hb, rfl⟩),
      fun m hm ↦ by
        rw [MinmaxProblem.flipDual_payoff]
        exact le_neg.mp ((h x a).2 fun _ ⟨b, hb, hr⟩ ↦ by
          have h0 : m ≤ -L'.payoff (x, b) := hm ⟨b, hb, rfl⟩
          exact hr ▸ le_neg.mp h0)⟩⟩

/-- Pullback along a surjective backward affine map $\phi : B \to A$ constructs the supremum
Cartesian lift $(X, A, (x, a) \mapsto \sup_{\phi(b) = a} L'(x, b))$
(Proposition `efr-0023` (3), supremum repair). -/
noncomputable def MinmaxProblem.cartesianBackwards {X A B : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ A] [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ B A)
    (hsurj : Function.Surjective φ) (L' : MinmaxProblem X B)
    (hbdd : ∀ (x : X) (a : A), BddAbove {r : ℝ | ∃ b : B, φ b = a ∧ L'.payoff (x, b) = r}) :
    MinmaxProblem X A :=
  let hbdd_dual : ∀ (a : A) (x : X),
      BddBelow {r : ℝ | ∃ b : B, φ b = a ∧ L'.flipDual.payoff (b, x) = r} := by
    intro a x
    obtain ⟨M, hM⟩ := hbdd x a
    refine ⟨-M, ?_⟩
    rintro r ⟨b, hb, rfl⟩
    rw [MinmaxProblem.flipDual_payoff]
    exact neg_le_neg (hM ⟨b, hb, rfl⟩)
  (MinmaxProblem.cocartesianForwards φ hsurj L'.flipDual hbdd_dual).flipDual

@[simp]
lemma MinmaxProblem.cartesianBackwards_payoff {X A B : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ A] [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ B A)
    (hsurj : Function.Surjective φ) (L' : MinmaxProblem X B)
    (hbdd : ∀ (x : X) (a : A), BddAbove {r : ℝ | ∃ b : B, φ b = a ∧ L'.payoff (x, b) = r})
    (p : X × A) :
    (MinmaxProblem.cartesianBackwards φ hsurj L' hbdd).payoff p =
      sSup {r : ℝ | ∃ b : B, φ b = p.2 ∧ L'.payoff (p.1, b) = r} := by
  rw [MinmaxProblem.cartesianBackwards, MinmaxProblem.flipDual_payoff,
    MinmaxProblem.cocartesianForwards_payoff]
  let S : Set ℝ := {r : ℝ | ∃ b : B, φ b = p.2 ∧ L'.payoff (p.1, b) = r}
  have hS_eq : {r : ℝ | ∃ b : B, φ b = p.2 ∧ L'.flipDual.payoff (b, p.1) = r} = -S := by
    ext r
    simp only [S, Set.mem_ofPred_eq, Set.mem_neg, MinmaxProblem.flipDual_payoff]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, (neg_neg _).symm⟩
    · rintro ⟨b, hb, h⟩
      exact ⟨b, hb, by linarith⟩
  rw [hS_eq, Real.sInf_neg]
  exact neg_neg (sSup S)

/-- Canonical Cartesian lift morphism $(\mathrm{id}_X, \phi) : \phi_* L' \to L'$ for a surjective
backward affine map $\phi : B \to A$ (Proposition `efr-0023` (3), supremum repair). -/
@[simps]
noncomputable def MinmaxProblem.cartesianBackwardsHom {X A B : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ A] [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ B A)
    (hsurj : Function.Surjective φ) (L' : MinmaxProblem X B)
    (hbdd : ∀ (x : X) (a : A), BddAbove {r : ℝ | ∃ b : B, φ b = a ∧ L'.payoff (x, b) = r}) :
    MinmaxHom (MinmaxProblem.cartesianBackwards φ hsurj L' hbdd) L' where
  fwd := ConvexSpace.AffineMap.id X
  bwd := φ
  payoff_le x b := by
    rw [MinmaxProblem.cartesianBackwards_payoff]
    exact le_csSup (hbdd x (φ b)) ⟨b, rfl, rfl⟩

/-- `MinmaxProblem.cartesianBackwardsHom` satisfies the universal Cartesian property
(Proposition `efr-0023` (3), supremum repair). -/
theorem MinmaxProblem.isCartesian_cartesianBackwardsHom {X A B : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ A] [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ B A)
    (hsurj : Function.Surjective φ) (L' : MinmaxProblem X B)
    (hbdd : ∀ (x : X) (a : A), BddAbove {r : ℝ | ∃ b : B, φ b = a ∧ L'.payoff (x, b) = r}) :
    ∀ {Z C : Type*} [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
      {K : MinmaxProblem Z C} (ψ : MinmaxHom K L')
      (h : ConvexSpace.AffineMap ℝ Z X) (g : ConvexSpace.AffineMap ℝ A C),
      h = ψ.fwd → g.comp φ = ψ.bwd →
      ∃! ψ' : MinmaxHom K (MinmaxProblem.cartesianBackwards φ hsurj L' hbdd),
        ψ'.fwd = h ∧ ψ'.bwd = g :=
  MinmaxProblem.isCartesian_backwards φ (MinmaxProblem.cartesianBackwards φ hsurj L' hbdd) L'
    fun x a ↦ by
      rw [MinmaxProblem.cartesianBackwards_payoff]
      let ⟨b₀, hb₀⟩ := hsurj a
      exact Real.isLUB_sSup ⟨L'.payoff (x, b₀), b₀, hb₀, rfl⟩ (hbdd x a)

/-- Bundled Cartesian lift of `M : MinmaxObj` along a forward morphism
`φ : X ⟶ ⟨M.primal, M.instPrimal⟩` (Proposition `efr-0023` (1)). -/
def MinmaxObj.reparamLeft (X : ConvexSpaceObj.{u}) (M : MinmaxObj.{u, v})
    (φ : X ⟶ ⟨M.primal, M.instPrimal⟩) : MinmaxObj.{u, v} where
  primal := X.carrier
  dual := M.dual
  instPrimal := X.instConvex
  instDual := M.instDual
  problem := M.problem.reparamLeft (ConvexSpaceObj.toAffineMap φ)

/-- Canonical Cartesian lift morphism `reparamLeft X M φ ⟶ M` over `(φ, 𝟙 _)`
(Proposition `efr-0023` (1)). -/
def MinmaxObj.reparamLeftHom (X : ConvexSpaceObj.{u}) (M : MinmaxObj.{u, v})
    (φ : X ⟶ ⟨M.primal, M.instPrimal⟩) : MinmaxObj.reparamLeft X M φ ⟶ M :=
  M.problem.reparamLeftHom (ConvexSpaceObj.toAffineMap φ)

@[simp]
lemma MinmaxObj.minmaxForget_map_reparamLeftHom (X : ConvexSpaceObj.{u}) (M : MinmaxObj.{u, u})
    (φ : X ⟶ ⟨M.primal, M.instPrimal⟩) :
    minmaxForget.map (MinmaxObj.reparamLeftHom X M φ) =
      (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u}))) := rfl

scoped instance (X : ConvexSpaceObj.{u}) (M : MinmaxObj.{u, u})
    (φ : X ⟶ ⟨M.primal, M.instPrimal⟩) :
    minmaxForget.IsHomLift
      (R := (X, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (MinmaxObj.reparamLeftHom X M φ) :=
  Functor.IsHomLift.map (MinmaxObj.reparamLeftHom X M φ)

/-- `MinmaxObj.reparamLeftHom` is strongly Cartesian over `minmaxForget`
(Proposition `efr-0023` (1)). -/
theorem isStronglyCartesian_reparamLeftHom (X : ConvexSpaceObj.{u}) (M : MinmaxObj.{u, u})
    (φ : X ⟶ ⟨M.primal, M.instPrimal⟩) :
    minmaxForget.IsStronglyCartesian
      (R := (X, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (MinmaxObj.reparamLeftHom X M φ) where
  universal_property' {a'} g ψ' hlift := by
    have hcomp :
        g ≫ (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u}))) =
          minmaxForget.map ψ' :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ minmaxForget _ _ _ ψ' hlift
    have hfwd : (ConvexSpaceObj.toAffineMap φ).comp (ConvexSpaceObj.toAffineMap g.1) = ψ'.fwd :=
      ConvexSpace.AffineMap.ext (funext fun z ↦ DFunLike.congr_fun
        (congr_arg (fun m : minmaxForget.obj a' ⟶ minmaxForget.obj M ↦
          ConvexSpaceObj.toAffineMap m.1) hcomp) z)
    have hbwd : ConvexSpaceObj.toAffineMap g.2.unop = ψ'.bwd :=
      ConvexSpace.AffineMap.ext (funext fun y ↦ DFunLike.congr_fun
        (congr_arg (fun m : minmaxForget.obj a' ⟶ minmaxForget.obj M ↦
          ConvexSpaceObj.toAffineMap m.2.unop) hcomp) y)
    obtain ⟨χ, ⟨hχ1, hχ2⟩, huniq⟩ := MinmaxProblem.isCartesian_forwards
      (ConvexSpaceObj.toAffineMap φ) (MinmaxObj.reparamLeft X M φ).problem M.problem
      (fun _ _ ↦ rfl) ψ' (ConvexSpaceObj.toAffineMap g.1) (ConvexSpaceObj.toAffineMap g.2.unop)
      hfwd hbwd
    let χ₀ : a' ⟶ MinmaxObj.reparamLeft X M φ := χ
    have hmap : minmaxForget.map χ₀ = g :=
      Prod.ext (ConvexSpaceObj.hom_ext fun z ↦ DFunLike.congr_fun hχ1 z)
        (Quiver.Hom.unop_inj (ConvexSpaceObj.hom_ext fun y ↦ DFunLike.congr_fun hχ2 y))
    refine ⟨χ₀, ⟨hmap ▸ Functor.IsHomLift.map χ₀, MinmaxHom.ext
      (ConvexSpace.AffineMap.ext (funext fun z ↦
        (congr_arg (ConvexSpaceObj.toAffineMap φ) (DFunLike.congr_fun hχ1 z)).trans
          (DFunLike.congr_fun hfwd z)))
      (ConvexSpace.AffineMap.ext (funext fun y ↦
        (DFunLike.congr_fun hχ2 y).trans (DFunLike.congr_fun hbwd y)))⟩,
      fun χ' ⟨hlift', _⟩ ↦ ?_⟩
    have heq' := @IsHomLift.eq_of_isHomLift _ _ _ _ minmaxForget _ _ _ χ' hlift'
    refine huniq χ'
      ⟨ConvexSpace.AffineMap.ext (funext fun z ↦ DFunLike.congr_fun
          (congr_arg (fun m : minmaxForget.obj a' ⟶ minmaxForget.obj (MinmaxObj.reparamLeft X M φ) ↦
            ConvexSpaceObj.toAffineMap m.1) heq'.symm) z),
        ConvexSpace.AffineMap.ext (funext fun y ↦ DFunLike.congr_fun
          (congr_arg (fun m : minmaxForget.obj a' ⟶ minmaxForget.obj (MinmaxObj.reparamLeft X M φ) ↦
            ConvexSpaceObj.toAffineMap m.2.unop) heq'.symm) y)⟩

/-- `MinmaxObj.reparamLeftHom` is Cartesian over `minmaxForget` (Proposition `efr-0023` (1)). -/
theorem isCartesian_reparamLeftHom (X : ConvexSpaceObj.{u}) (M : MinmaxObj.{u, u})
    (φ : X ⟶ ⟨M.primal, M.instPrimal⟩) :
    minmaxForget.IsCartesian
      (R := (X, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (MinmaxObj.reparamLeftHom X M φ) :=
  let _ := isStronglyCartesian_reparamLeftHom X M φ
  inferInstance

/-- Bundled coCartesian lift of `M : MinmaxObj` along a backward morphism
`φ : B ⟶ ⟨M.dual, M.instDual⟩` (Proposition `efr-0023` (4)). -/
def MinmaxObj.reparamRight (M : MinmaxObj.{u, v}) (B : ConvexSpaceObj.{v})
    (φ : B ⟶ ⟨M.dual, M.instDual⟩) : MinmaxObj.{u, v} where
  primal := M.primal
  dual := B.carrier
  instPrimal := M.instPrimal
  instDual := B.instConvex
  problem := M.problem.reparamRight (ConvexSpaceObj.toAffineMap φ)

/-- Canonical coCartesian lift morphism `M ⟶ reparamRight M B φ` over `(𝟙 _, Opposite.op φ)`
(Proposition `efr-0023` (4)). -/
def MinmaxObj.reparamRightHom (M : MinmaxObj.{u, v}) (B : ConvexSpaceObj.{v})
    (φ : B ⟶ ⟨M.dual, M.instDual⟩) : M ⟶ MinmaxObj.reparamRight M B φ :=
  M.problem.reparamRightHom (ConvexSpaceObj.toAffineMap φ)

@[simp]
lemma MinmaxObj.minmaxForget_map_reparamRightHom (M : MinmaxObj.{u, u}) (B : ConvexSpaceObj.{u})
    (φ : B ⟶ ⟨M.dual, M.instDual⟩) :
    minmaxForget.map (MinmaxObj.reparamRightHom M B φ) =
      (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}), Opposite.op φ) := rfl

scoped instance (M : MinmaxObj.{u, u}) (B : ConvexSpaceObj.{u})
    (φ : B ⟶ ⟨M.dual, M.instDual⟩) :
    minmaxForget.IsHomLift
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op B))
      (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}), Opposite.op φ)
      (MinmaxObj.reparamRightHom M B φ) :=
  Functor.IsHomLift.map (MinmaxObj.reparamRightHom M B φ)

/-- `MinmaxObj.reparamRightHom` is strongly coCartesian over `minmaxForget`
(Proposition `efr-0023` (4)). -/
theorem isStronglyCocartesian_reparamRightHom (M : MinmaxObj.{u, u}) (B : ConvexSpaceObj.{u})
    (φ : B ⟶ ⟨M.dual, M.instDual⟩) :
    minmaxForget.IsStronglyCocartesian
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op B))
      (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}), Opposite.op φ)
      (MinmaxObj.reparamRightHom M B φ) where
  universal_property' {b'} g ψ' hlift := by
    have hcomp :
        (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}), Opposite.op φ) ≫ g =
          minmaxForget.map ψ' :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ minmaxForget _ _ _ ψ' hlift
    have hfwd : ConvexSpaceObj.toAffineMap g.1 = ψ'.fwd :=
      ConvexSpace.AffineMap.ext (funext fun x ↦ DFunLike.congr_fun
        (congr_arg (fun m : minmaxForget.obj M ⟶ minmaxForget.obj b' ↦
          ConvexSpaceObj.toAffineMap m.1) hcomp) x)
    have hbwd : (ConvexSpaceObj.toAffineMap φ).comp (ConvexSpaceObj.toAffineMap g.2.unop) =
        ψ'.bwd :=
      ConvexSpace.AffineMap.ext (funext fun z ↦ DFunLike.congr_fun
        (congr_arg (fun m : minmaxForget.obj M ⟶ minmaxForget.obj b' ↦
          ConvexSpaceObj.toAffineMap m.2.unop) hcomp) z)
    obtain ⟨χ, ⟨hχ1, hχ2⟩, huniq⟩ := MinmaxProblem.isCoCartesian_backwards
      (ConvexSpaceObj.toAffineMap φ) M.problem (M.reparamRight B φ).problem
      (fun _ _ ↦ rfl) ψ' (ConvexSpaceObj.toAffineMap g.1) (ConvexSpaceObj.toAffineMap g.2.unop)
      hfwd hbwd
    let χ₀ : M.reparamRight B φ ⟶ b' := χ
    have hmap : minmaxForget.map χ₀ = g :=
      Prod.ext (ConvexSpaceObj.hom_ext fun x ↦ DFunLike.congr_fun hχ1 x)
        (Quiver.Hom.unop_inj (ConvexSpaceObj.hom_ext fun c ↦ DFunLike.congr_fun hχ2 c))
    refine ⟨χ₀, ⟨hmap ▸ Functor.IsHomLift.map χ₀, MinmaxHom.ext
      (ConvexSpace.AffineMap.ext (funext fun x ↦
        (DFunLike.congr_fun hχ1 x).trans (DFunLike.congr_fun hfwd x)))
      (ConvexSpace.AffineMap.ext (funext fun c ↦
        (congr_arg (ConvexSpaceObj.toAffineMap φ) (DFunLike.congr_fun hχ2 c)).trans
          (DFunLike.congr_fun hbwd c)))⟩,
      fun χ' ⟨hlift', _⟩ ↦ ?_⟩
    have heq' := @IsHomLift.eq_of_isHomLift _ _ _ _ minmaxForget _ _ _ χ' hlift'
    refine huniq χ'
      ⟨ConvexSpace.AffineMap.ext (funext fun x ↦ DFunLike.congr_fun
          (congr_arg (fun m : minmaxForget.obj (M.reparamRight B φ) ⟶ minmaxForget.obj b' ↦
            ConvexSpaceObj.toAffineMap m.1) heq'.symm) x),
        ConvexSpace.AffineMap.ext (funext fun c ↦ DFunLike.congr_fun
          (congr_arg (fun m : minmaxForget.obj (M.reparamRight B φ) ⟶ minmaxForget.obj b' ↦
            ConvexSpaceObj.toAffineMap m.2.unop) heq'.symm) c)⟩

/-- `MinmaxObj.reparamRightHom` is coCartesian over `minmaxForget`
(Proposition `efr-0023` (4)). -/
theorem isCocartesian_reparamRightHom (M : MinmaxObj.{u, u}) (B : ConvexSpaceObj.{u})
    (φ : B ⟶ ⟨M.dual, M.instDual⟩) :
    minmaxForget.IsCocartesian
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op B))
      (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}), Opposite.op φ)
      (MinmaxObj.reparamRightHom M B φ) :=
  let _ := isStronglyCocartesian_reparamRightHom M B φ
  inferInstance

/-- Bundled coCartesian lift of `M : MinmaxObj` along a surjective forward morphism
`φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y` (Proposition `efr-0023` (2)). -/
noncomputable def MinmaxObj.cocartesianForwards (M : MinmaxObj.{u, v}) (Y : ConvexSpaceObj.{u})
    (φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y)
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hbdd : ∀ (y : Y.carrier) (a : M.dual),
      BddBelow {r : ℝ | ∃ x : M.primal, ConvexSpaceObj.toAffineMap φ x = y ∧
        M.problem.payoff (x, a) = r}) :
    MinmaxObj.{u, v} where
  primal := Y.carrier
  dual := M.dual
  instPrimal := Y.instConvex
  instDual := M.instDual
  problem := M.problem.cocartesianForwards (ConvexSpaceObj.toAffineMap φ) hsurj hbdd

/-- Canonical coCartesian lift morphism `M ⟶ cocartesianForwards M Y φ hsurj hbdd` over
`(φ, 𝟙 _)` (Proposition `efr-0023` (2)). -/
noncomputable def MinmaxObj.cocartesianForwardsHom (M : MinmaxObj.{u, v})
    (Y : ConvexSpaceObj.{u}) (φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y)
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hbdd : ∀ (y : Y.carrier) (a : M.dual),
      BddBelow {r : ℝ | ∃ x : M.primal, ConvexSpaceObj.toAffineMap φ x = y ∧
        M.problem.payoff (x, a) = r}) :
    M ⟶ MinmaxObj.cocartesianForwards M Y φ hsurj hbdd :=
  M.problem.cocartesianForwardsHom (ConvexSpaceObj.toAffineMap φ) hsurj hbdd

@[simp]
lemma MinmaxObj.minmaxForget_map_cocartesianForwardsHom (M : MinmaxObj.{u, u})
    (Y : ConvexSpaceObj.{u}) (φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y)
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hbdd : ∀ (y : Y.carrier) (a : M.dual),
      BddBelow {r : ℝ | ∃ x : M.primal, ConvexSpaceObj.toAffineMap φ x = y ∧
        M.problem.payoff (x, a) = r}) :
    minmaxForget.map (MinmaxObj.cocartesianForwardsHom M Y φ hsurj hbdd) =
      (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u}))) := rfl

scoped instance (M : MinmaxObj.{u, u}) (Y : ConvexSpaceObj.{u})
    (φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y)
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hbdd : ∀ (y : Y.carrier) (a : M.dual),
      BddBelow {r : ℝ | ∃ x : M.primal, ConvexSpaceObj.toAffineMap φ x = y ∧
        M.problem.payoff (x, a) = r}) :
    minmaxForget.IsHomLift
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (Y, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (MinmaxObj.cocartesianForwardsHom M Y φ hsurj hbdd) :=
  Functor.IsHomLift.map (MinmaxObj.cocartesianForwardsHom M Y φ hsurj hbdd)

/-- `MinmaxObj.cocartesianForwardsHom` is strongly coCartesian over `minmaxForget`
(Proposition `efr-0023` (2)). -/
theorem isStronglyCocartesian_cocartesianForwardsHom (M : MinmaxObj.{u, u})
    (Y : ConvexSpaceObj.{u}) (φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y)
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hbdd : ∀ (y : Y.carrier) (a : M.dual),
      BddBelow {r : ℝ | ∃ x : M.primal, ConvexSpaceObj.toAffineMap φ x = y ∧
        M.problem.payoff (x, a) = r}) :
    minmaxForget.IsStronglyCocartesian
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (Y, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (MinmaxObj.cocartesianForwardsHom M Y φ hsurj hbdd) where
  universal_property' {b'} g ψ' hlift := by
    have hcomp :
        (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u}))) ≫ g =
          minmaxForget.map ψ' :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ minmaxForget _ _ _ ψ' hlift
    have hfwd : (ConvexSpaceObj.toAffineMap g.1).comp (ConvexSpaceObj.toAffineMap φ) = ψ'.fwd :=
      ConvexSpace.AffineMap.ext (funext fun x ↦ DFunLike.congr_fun
        (congr_arg (fun m : minmaxForget.obj M ⟶ minmaxForget.obj b' ↦
          ConvexSpaceObj.toAffineMap m.1) hcomp) x)
    have hbwd : ConvexSpaceObj.toAffineMap g.2.unop = ψ'.bwd :=
      ConvexSpace.AffineMap.ext (funext fun c ↦ DFunLike.congr_fun
        (congr_arg (fun m : minmaxForget.obj M ⟶ minmaxForget.obj b' ↦
          ConvexSpaceObj.toAffineMap m.2.unop) hcomp) c)
    obtain ⟨χ, ⟨hχ1, hχ2⟩, huniq⟩ := MinmaxProblem.isCoCartesian_cocartesianForwardsHom
      (ConvexSpaceObj.toAffineMap φ) hsurj M.problem hbdd ψ'
      (ConvexSpaceObj.toAffineMap g.1) (ConvexSpaceObj.toAffineMap g.2.unop) hfwd hbwd
    let χ₀ : MinmaxObj.cocartesianForwards M Y φ hsurj hbdd ⟶ b' := χ
    have hmap : minmaxForget.map χ₀ = g :=
      Prod.ext (ConvexSpaceObj.hom_ext fun y ↦ DFunLike.congr_fun hχ1 y)
        (Quiver.Hom.unop_inj (ConvexSpaceObj.hom_ext fun c ↦ DFunLike.congr_fun hχ2 c))
    refine ⟨χ₀, ⟨hmap ▸ Functor.IsHomLift.map χ₀, MinmaxHom.ext
      (ConvexSpace.AffineMap.ext (funext fun x ↦
        (DFunLike.congr_fun hχ1 (ConvexSpaceObj.toAffineMap φ x)).trans
          (DFunLike.congr_fun hfwd x)))
      (ConvexSpace.AffineMap.ext (funext fun c ↦
        (DFunLike.congr_fun hχ2 c).trans (DFunLike.congr_fun hbwd c)))⟩,
      fun χ' ⟨hlift', _⟩ ↦ ?_⟩
    have heq' := @IsHomLift.eq_of_isHomLift _ _ _ _ minmaxForget _ _ _ χ' hlift'
    refine huniq χ'
      ⟨ConvexSpace.AffineMap.ext (funext fun y ↦ DFunLike.congr_fun
          (congr_arg (fun m : minmaxForget.obj
            (MinmaxObj.cocartesianForwards M Y φ hsurj hbdd) ⟶ minmaxForget.obj b' ↦
            ConvexSpaceObj.toAffineMap m.1) heq'.symm) y),
        ConvexSpace.AffineMap.ext (funext fun c ↦ DFunLike.congr_fun
          (congr_arg (fun m : minmaxForget.obj
            (MinmaxObj.cocartesianForwards M Y φ hsurj hbdd) ⟶ minmaxForget.obj b' ↦
            ConvexSpaceObj.toAffineMap m.2.unop) heq'.symm) c)⟩

/-- `MinmaxObj.cocartesianForwardsHom` is coCartesian over `minmaxForget`
(Proposition `efr-0023` (2)). -/
theorem isCocartesian_cocartesianForwardsHom (M : MinmaxObj.{u, u}) (Y : ConvexSpaceObj.{u})
    (φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y)
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hbdd : ∀ (y : Y.carrier) (a : M.dual),
      BddBelow {r : ℝ | ∃ x : M.primal, ConvexSpaceObj.toAffineMap φ x = y ∧
        M.problem.payoff (x, a) = r}) :
    minmaxForget.IsCocartesian
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (Y, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (MinmaxObj.cocartesianForwardsHom M Y φ hsurj hbdd) :=
  let _ := isStronglyCocartesian_cocartesianForwardsHom M Y φ hsurj hbdd
  inferInstance

/-- Bundled Cartesian lift of `M : MinmaxObj` along a surjective backward morphism
`φ : ⟨M.dual, M.instDual⟩ ⟶ A` (Proposition `efr-0023` (3), supremum repair). -/
noncomputable def MinmaxObj.cartesianBackwards (A : ConvexSpaceObj.{v}) (M : MinmaxObj.{u, v})
    (φ : ⟨M.dual, M.instDual⟩ ⟶ A)
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hbdd : ∀ (x : M.primal) (a : A.carrier),
      BddAbove {r : ℝ | ∃ b : M.dual, ConvexSpaceObj.toAffineMap φ b = a ∧
        M.problem.payoff (x, b) = r}) :
    MinmaxObj.{u, v} where
  primal := M.primal
  dual := A.carrier
  instPrimal := M.instPrimal
  instDual := A.instConvex
  problem := M.problem.cartesianBackwards (ConvexSpaceObj.toAffineMap φ) hsurj hbdd

/-- Canonical Cartesian lift morphism `cartesianBackwards A M φ hsurj hbdd ⟶ M` over
`(𝟙 _, Opposite.op φ)` (Proposition `efr-0023` (3), supremum repair). -/
noncomputable def MinmaxObj.cartesianBackwardsHom (A : ConvexSpaceObj.{v}) (M : MinmaxObj.{u, v})
    (φ : ⟨M.dual, M.instDual⟩ ⟶ A)
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hbdd : ∀ (x : M.primal) (a : A.carrier),
      BddAbove {r : ℝ | ∃ b : M.dual, ConvexSpaceObj.toAffineMap φ b = a ∧
        M.problem.payoff (x, b) = r}) :
    MinmaxObj.cartesianBackwards A M φ hsurj hbdd ⟶ M :=
  M.problem.cartesianBackwardsHom (ConvexSpaceObj.toAffineMap φ) hsurj hbdd

@[simp]
lemma MinmaxObj.minmaxForget_map_cartesianBackwardsHom (A : ConvexSpaceObj.{u})
    (M : MinmaxObj.{u, u}) (φ : ⟨M.dual, M.instDual⟩ ⟶ A)
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hbdd : ∀ (x : M.primal) (a : A.carrier),
      BddAbove {r : ℝ | ∃ b : M.dual, ConvexSpaceObj.toAffineMap φ b = a ∧
        M.problem.payoff (x, b) = r}) :
    minmaxForget.map (MinmaxObj.cartesianBackwardsHom A M φ hsurj hbdd) =
      (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}),
        (Opposite.op φ : Opposite.op A ⟶ Opposite.op (⟨M.dual,
          M.instDual⟩ : ConvexSpaceObj.{u}))) :=
  rfl

scoped instance (A : ConvexSpaceObj.{u}) (M : MinmaxObj.{u, u})
    (φ : ⟨M.dual, M.instDual⟩ ⟶ A)
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hbdd : ∀ (x : M.primal) (a : A.carrier),
      BddAbove {r : ℝ | ∃ b : M.dual, ConvexSpaceObj.toAffineMap φ b = a ∧
        M.problem.payoff (x, b) = r}) :
    minmaxForget.IsHomLift
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op A))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}), Opposite.op φ)
      (MinmaxObj.cartesianBackwardsHom A M φ hsurj hbdd) :=
  Functor.IsHomLift.map (MinmaxObj.cartesianBackwardsHom A M φ hsurj hbdd)

/-- `MinmaxObj.cartesianBackwardsHom` is strongly Cartesian over `minmaxForget`
(Proposition `efr-0023` (3), supremum repair). -/
theorem isStronglyCartesian_cartesianBackwardsHom (A : ConvexSpaceObj.{u}) (M : MinmaxObj.{u, u})
    (φ : ⟨M.dual, M.instDual⟩ ⟶ A)
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hbdd : ∀ (x : M.primal) (a : A.carrier),
      BddAbove {r : ℝ | ∃ b : M.dual, ConvexSpaceObj.toAffineMap φ b = a ∧
        M.problem.payoff (x, b) = r}) :
    minmaxForget.IsStronglyCartesian
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op A))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}), Opposite.op φ)
      (MinmaxObj.cartesianBackwardsHom A M φ hsurj hbdd) where
  universal_property' {a'} g ψ' hlift := by
    have hcomp :
        g ≫ (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}), Opposite.op φ) =
          minmaxForget.map ψ' :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ minmaxForget _ _ _ ψ' hlift
    have hfwd : ConvexSpaceObj.toAffineMap g.1 = ψ'.fwd :=
      ConvexSpace.AffineMap.ext (funext fun z ↦ DFunLike.congr_fun
        (congr_arg (fun m : minmaxForget.obj a' ⟶ minmaxForget.obj M ↦
          ConvexSpaceObj.toAffineMap m.1) hcomp) z)
    have hbwd : (ConvexSpaceObj.toAffineMap g.2.unop).comp (ConvexSpaceObj.toAffineMap φ) =
        ψ'.bwd :=
      ConvexSpace.AffineMap.ext (funext fun b ↦ DFunLike.congr_fun
        (congr_arg (fun m : minmaxForget.obj a' ⟶ minmaxForget.obj M ↦
          ConvexSpaceObj.toAffineMap m.2.unop) hcomp) b)
    obtain ⟨χ, ⟨hχ1, hχ2⟩, huniq⟩ := MinmaxProblem.isCartesian_cartesianBackwardsHom
      (ConvexSpaceObj.toAffineMap φ) hsurj M.problem hbdd ψ'
      (ConvexSpaceObj.toAffineMap g.1) (ConvexSpaceObj.toAffineMap g.2.unop) hfwd hbwd
    let χ₀ : a' ⟶ MinmaxObj.cartesianBackwards A M φ hsurj hbdd := χ
    have hmap : minmaxForget.map χ₀ = g :=
      Prod.ext (ConvexSpaceObj.hom_ext fun z ↦ DFunLike.congr_fun hχ1 z)
        (Quiver.Hom.unop_inj (ConvexSpaceObj.hom_ext fun a ↦ DFunLike.congr_fun hχ2 a))
    refine ⟨χ₀, ⟨hmap ▸ Functor.IsHomLift.map χ₀, MinmaxHom.ext
      (ConvexSpace.AffineMap.ext (funext fun z ↦
        (DFunLike.congr_fun hχ1 z).trans (DFunLike.congr_fun hfwd z)))
      (ConvexSpace.AffineMap.ext (funext fun b ↦
        (DFunLike.congr_fun hχ2 (ConvexSpaceObj.toAffineMap φ b)).trans
          (DFunLike.congr_fun hbwd b)))⟩,
      fun χ' ⟨hlift', _⟩ ↦ ?_⟩
    have heq' := @IsHomLift.eq_of_isHomLift _ _ _ _ minmaxForget _ _ _ χ' hlift'
    refine huniq χ'
      ⟨ConvexSpace.AffineMap.ext (funext fun z ↦ DFunLike.congr_fun
          (congr_arg (fun m : minmaxForget.obj a' ⟶
            minmaxForget.obj (MinmaxObj.cartesianBackwards A M φ hsurj hbdd) ↦
            ConvexSpaceObj.toAffineMap m.1) heq'.symm) z),
        ConvexSpace.AffineMap.ext (funext fun a ↦ DFunLike.congr_fun
          (congr_arg (fun m : minmaxForget.obj a' ⟶
            minmaxForget.obj (MinmaxObj.cartesianBackwards A M φ hsurj hbdd) ↦
            ConvexSpaceObj.toAffineMap m.2.unop) heq'.symm) a)⟩

/-- `MinmaxObj.cartesianBackwardsHom` is Cartesian over `minmaxForget`
(Proposition `efr-0023` (3), supremum repair). -/
theorem isCartesian_cartesianBackwardsHom (A : ConvexSpaceObj.{u}) (M : MinmaxObj.{u, u})
    (φ : ⟨M.dual, M.instDual⟩ ⟶ A)
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hbdd : ∀ (x : M.primal) (a : A.carrier),
      BddAbove {r : ℝ | ∃ b : M.dual, ConvexSpaceObj.toAffineMap φ b = a ∧
        M.problem.payoff (x, b) = r}) :
    minmaxForget.IsCartesian
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op A))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}), Opposite.op φ)
      (MinmaxObj.cartesianBackwardsHom A M φ hsurj hbdd) :=
  let _ := isStronglyCartesian_cartesianBackwardsHom A M φ hsurj hbdd
  inferInstance

/-- Non-degenerate witness exhibiting concrete nontrivial coCartesian forwards and Cartesian
backwards lifts on `MinmaxProblem (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)` along the nontrivial
affine involution $t \mapsto 1 - t$ and along the multi-fiber projection
$\mathrm{fst} : [0, 1] \times [0, 1] \to [0, 1]$, verifying that both lifted problems are
non-constant and strictly witness the fiber infimum/supremum bounds. -/
theorem minmaxBifibration_nondegenerate_witness :
    let X : ConvexSpaceObj.{0} := ⟨Set.Icc (0 : ℝ) 1, instConvexSpaceUnitInterval⟩
    ∃ (L : MinmaxProblem (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
      (φ : X ⟶ X) (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
      (hbdd_fwd : ∀ (y : X.carrier) (a : Set.Icc (0 : ℝ) 1),
        BddBelow {r : ℝ | ∃ x : Set.Icc (0 : ℝ) 1, ConvexSpaceObj.toAffineMap φ x = y ∧
          L.payoff (x, a) = r})
      (hbdd_bwd : ∀ (x : Set.Icc (0 : ℝ) 1) (a : X.carrier),
        BddAbove {r : ℝ | ∃ b : Set.Icc (0 : ℝ) 1, ConvexSpaceObj.toAffineMap φ b = a ∧
          L.payoff (x, b) = r})
      (M_fwd : MinmaxObj.{0, 0}) (π_fwd : ⟨M_fwd.primal, M_fwd.instPrimal⟩ ⟶ X)
      (hπ_fwd : Function.Surjective (ConvexSpaceObj.toAffineMap π_fwd))
      (hbdd_π_fwd : ∀ (y : X.carrier) (a : M_fwd.dual),
        BddBelow {r : ℝ | ∃ p : M_fwd.primal, ConvexSpaceObj.toAffineMap π_fwd p = y ∧
          M_fwd.problem.payoff (p, a) = r})
      (M_bwd : MinmaxObj.{0, 0}) (π_bwd : ⟨M_bwd.dual, M_bwd.instDual⟩ ⟶ X)
      (hπ_bwd : Function.Surjective (ConvexSpaceObj.toAffineMap π_bwd))
      (hbdd_π_bwd : ∀ (x : M_bwd.primal) (a : X.carrier),
        BddAbove {r : ℝ | ∃ q : M_bwd.dual, ConvexSpaceObj.toAffineMap π_bwd q = a ∧
          M_bwd.problem.payoff (x, q) = r}),
      let M : MinmaxObj.{0, 0} :=
        ⟨_, _, instConvexSpaceUnitInterval, instConvexSpaceUnitInterval, L⟩
      (∃ x : Set.Icc (0 : ℝ) 1, ConvexSpaceObj.toAffineMap φ x ≠ x) ∧
      minmaxForget.IsCocartesian
        (R := (X, Opposite.op X)) (S := (X, Opposite.op X)) (φ, 𝟙 (Opposite.op X))
        (MinmaxObj.cocartesianForwardsHom M X φ hsurj hbdd_fwd) ∧
      minmaxForget.IsCartesian
        (R := (X, Opposite.op X)) (S := (X, Opposite.op X)) (𝟙 X, Opposite.op φ)
        (MinmaxObj.cartesianBackwardsHom X M φ hsurj hbdd_bwd) ∧
      (MinmaxObj.cocartesianForwards M X φ hsurj hbdd_fwd).problem.payoff
          (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩) ≠
        (MinmaxObj.cocartesianForwards M X φ hsurj hbdd_fwd).problem.payoff
          (⟨1, zero_le_one, le_rfl⟩, ⟨0, le_rfl, zero_le_one⟩) ∧
      (MinmaxObj.cartesianBackwards X M φ hsurj hbdd_bwd).problem.payoff
          (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩) ≠
        (MinmaxObj.cartesianBackwards X M φ hsurj hbdd_bwd).problem.payoff
          (⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩) ∧
      (∃ p₁ p₂ : M_fwd.primal, p₁ ≠ p₂ ∧
        ConvexSpaceObj.toAffineMap π_fwd p₁ = ConvexSpaceObj.toAffineMap π_fwd p₂) ∧
      minmaxForget.IsCocartesian
        (R := (⟨M_fwd.primal, M_fwd.instPrimal⟩,
          Opposite.op (⟨M_fwd.dual, M_fwd.instDual⟩ : ConvexSpaceObj.{0})))
        (S := (X, Opposite.op (⟨M_fwd.dual, M_fwd.instDual⟩ : ConvexSpaceObj.{0})))
        (π_fwd, 𝟙 (Opposite.op (⟨M_fwd.dual, M_fwd.instDual⟩ : ConvexSpaceObj.{0})))
        (MinmaxObj.cocartesianForwardsHom M_fwd X π_fwd hπ_fwd hbdd_π_fwd) ∧
      (∃ p : M_fwd.primal, ∃ a : M_fwd.dual,
        (MinmaxObj.cocartesianForwards M_fwd X π_fwd hπ_fwd hbdd_π_fwd).problem.payoff
            (ConvexSpaceObj.toAffineMap π_fwd p, a) <
          M_fwd.problem.payoff (p, a)) ∧
      (∃ q₁ q₂ : M_bwd.dual, q₁ ≠ q₂ ∧
        ConvexSpaceObj.toAffineMap π_bwd q₁ = ConvexSpaceObj.toAffineMap π_bwd q₂) ∧
      minmaxForget.IsCartesian
        (R := (⟨M_bwd.primal, M_bwd.instPrimal⟩, Opposite.op X))
        (S := (⟨M_bwd.primal, M_bwd.instPrimal⟩,
          Opposite.op (⟨M_bwd.dual, M_bwd.instDual⟩ : ConvexSpaceObj.{0})))
        (𝟙 (⟨M_bwd.primal, M_bwd.instPrimal⟩ : ConvexSpaceObj.{0}), Opposite.op π_bwd)
        (MinmaxObj.cartesianBackwardsHom X M_bwd π_bwd hπ_bwd hbdd_π_bwd) ∧
      (∃ x : M_bwd.primal, ∃ q : M_bwd.dual,
        M_bwd.problem.payoff (x, q) <
          (MinmaxObj.cartesianBackwards X M_bwd π_bwd hπ_bwd hbdd_π_bwd).problem.payoff
            (x, ConvexSpaceObj.toAffineMap π_bwd q)) := by
  let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
  let _ : IsModuleConvexSpace ℝ ℝ := IsModuleConvexSpace.of_module
  have hIcc : IsConvexSet ℝ (Set.Icc (0 : ℝ) 1) :=
    IsConvexSet.of_convexCombPair_mem (K := ℝ) fun c d hc hd hcd u hu w hw ↦ by
      rw [convexCombPair_eq_sum]
      exact convex_Icc (0 : ℝ) 1 hu hw hc hd hcd
  have hval : IsAffineMap ℝ (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    isAffineMap_subtypeVal (Set.Icc (0 : ℝ) 1) hIcc
  have hcombI : ∀ (u v : Set.Icc (0 : ℝ) 1) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1),
      ((convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) u v :
        Set.Icc (0 : ℝ) 1) : ℝ) = θ * u.1 + (1 - θ) * v.1 := by
    intro u v θ h0 h1
    rw [hval.map_convexCombPair, convexCombPair_eq_sum (x := (u : ℝ))]
    rfl
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let L : MinmaxProblem (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
    { payoff := fun p ↦ p.1.1 ^ 2 - p.2.1 ^ 2
      convex_left := fun a u₁ u₂ θ h0 h1 ↦ by
        dsimp only
        rw [hcombI u₁ u₂ θ h0 h1]
        have hsq : 0 ≤ θ * (1 - θ) * (u₁.1 - u₂.1) ^ 2 :=
          mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg _)
        linarith
      concave_right := fun u ↦ by
        rw [isConcaveFn_iff]
        intro a₁ a₂ θ h0 h1
        dsimp only
        rw [hcombI a₁ a₂ θ h0 h1]
        have hsq : 0 ≤ θ * (1 - θ) * (a₁.1 - a₂.1) ^ 2 :=
          mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg _)
        linarith }
  let revFun : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun t ↦ ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩
  have hrev_aff : IsAffineMap ℝ revFun := ⟨fun w ↦ by
    apply Subtype.ext
    have hlin : IsAffineMap ℝ (fun t : ℝ ↦ 1 - t) :=
      (isVectorAffine_iff_isAffineMap (fun t : ℝ ↦ 1 - t)).mp fun n u v hu ↦ by
        simp only [smul_eq_mul]
        calc
          1 - ∑ i, u i * v i = (∑ i, u i) - ∑ i, u i * v i := by rw [hu]
          _ = ∑ i, u i * (1 - v i) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hc := (hlin.comp hval).map_sConvexComb w
    change 1 - (w.sConvexComb : ℝ) = (w.map (fun t : Set.Icc (0 : ℝ) 1 ↦ 1 - t.1)).sConvexComb
      at hc
    change (1 - (w.sConvexComb : ℝ)) = ((w.map revFun).sConvexComb : ℝ)
    rw [hc, hval.map_sConvexComb, StdSimplex.map_map]⟩
  let X : ConvexSpaceObj.{0} := ⟨Set.Icc (0 : ℝ) 1, instConvexSpaceUnitInterval⟩
  let φ : X ⟶ X := ⟨revFun, hrev_aff⟩
  have hrev_invol : ∀ t : Set.Icc (0 : ℝ) 1, revFun (revFun t) = t := fun t ↦ by
    ext
    dsimp [revFun]
    ring
  have hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ) :=
    fun y ↦ ⟨revFun y, hrev_invol y⟩
  have hbdd_fwd : ∀ (y : X.carrier) (a : Set.Icc (0 : ℝ) 1),
      BddBelow {r : ℝ | ∃ x : Set.Icc (0 : ℝ) 1, ConvexSpaceObj.toAffineMap φ x = y ∧
        L.payoff (x, a) = r} := fun y a ↦ by
    refine ⟨-1, ?_⟩
    rintro r ⟨x, _, rfl⟩
    dsimp [L]
    nlinarith [x.2.1, x.2.2, a.2.1, a.2.2]
  have hbdd_bwd : ∀ (x : Set.Icc (0 : ℝ) 1) (a : X.carrier),
      BddAbove {r : ℝ | ∃ b : Set.Icc (0 : ℝ) 1, ConvexSpaceObj.toAffineMap φ b = a ∧
        L.payoff (x, b) = r} := fun x a ↦ by
    refine ⟨1, ?_⟩
    rintro r ⟨b, _, rfl⟩
    dsimp [L]
    nlinarith [x.2.1, x.2.2, b.2.1, b.2.2]
  let M_fwd : MinmaxObj.{0, 0} :=
    { primal := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1
      dual := Set.Icc (0 : ℝ) 1
      instPrimal := inferInstance
      instDual := instConvexSpaceUnitInterval
      problem :=
        { payoff := fun p ↦ p.1.1.1 ^ 2 + p.1.2.1 - p.2.1 ^ 2
          convex_left := fun a u₁ u₂ θ h0 h1 ↦ by
            dsimp only
            rw [Prod.fst_convexCombPair, Prod.snd_convexCombPair,
              hcombI u₁.1 u₂.1 θ h0 h1, hcombI u₁.2 u₂.2 θ h0 h1]
            have hsq : 0 ≤ θ * (1 - θ) * (u₁.1.1 - u₂.1.1) ^ 2 :=
              mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg _)
            linarith
          concave_right := fun u ↦ by
            rw [isConcaveFn_iff]
            intro a₁ a₂ θ h0 h1
            dsimp only
            rw [hcombI a₁ a₂ θ h0 h1]
            have hsq : 0 ≤ θ * (1 - θ) * (a₁.1 - a₂.1) ^ 2 :=
              mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg _)
            linarith } }
  let π_fwd : ⟨M_fwd.primal, M_fwd.instPrimal⟩ ⟶ X := ⟨Prod.fst, Prod.isAffineMap_fst⟩
  have hπ_fwd : Function.Surjective (ConvexSpaceObj.toAffineMap π_fwd) :=
    fun y ↦ ⟨(y, x₀), rfl⟩
  have hbdd_π_fwd : ∀ (y : X.carrier) (a : M_fwd.dual),
      BddBelow {r : ℝ | ∃ p : M_fwd.primal, ConvexSpaceObj.toAffineMap π_fwd p = y ∧
        M_fwd.problem.payoff (p, a) = r} := fun y a ↦ by
    refine ⟨y.1 ^ 2 - a.1 ^ 2, ?_⟩
    rintro r ⟨p, hp, rfl⟩
    change p.1 = y at hp
    dsimp [M_fwd]
    rw [hp]
    linarith [p.2.2.1]
  let M_bwd : MinmaxObj.{0, 0} :=
    { primal := Set.Icc (0 : ℝ) 1
      dual := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1
      instPrimal := instConvexSpaceUnitInterval
      instDual := inferInstance
      problem :=
        { payoff := fun p ↦ p.1.1 ^ 2 - p.2.1.1 ^ 2 + p.2.2.1
          convex_left := fun a u₁ u₂ θ h0 h1 ↦ by
            dsimp only
            rw [hcombI u₁ u₂ θ h0 h1]
            have hsq : 0 ≤ θ * (1 - θ) * (u₁.1 - u₂.1) ^ 2 :=
              mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg _)
            linarith
          concave_right := fun u ↦ by
            rw [isConcaveFn_iff]
            intro a₁ a₂ θ h0 h1
            dsimp only
            rw [Prod.fst_convexCombPair, Prod.snd_convexCombPair,
              hcombI a₁.1 a₂.1 θ h0 h1, hcombI a₁.2 a₂.2 θ h0 h1]
            have hsq : 0 ≤ θ * (1 - θ) * (a₁.1.1 - a₂.1.1) ^ 2 :=
              mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg _)
            linarith } }
  let π_bwd : ⟨M_bwd.dual, M_bwd.instDual⟩ ⟶ X := ⟨Prod.fst, Prod.isAffineMap_fst⟩
  have hπ_bwd : Function.Surjective (ConvexSpaceObj.toAffineMap π_bwd) :=
    fun a ↦ ⟨(a, x₀), rfl⟩
  have hbdd_π_bwd : ∀ (x : M_bwd.primal) (a : X.carrier),
      BddAbove {r : ℝ | ∃ q : M_bwd.dual, ConvexSpaceObj.toAffineMap π_bwd q = a ∧
        M_bwd.problem.payoff (x, q) = r} := fun x a ↦ by
    refine ⟨x.1 ^ 2 - a.1 ^ 2 + 1, ?_⟩
    rintro r ⟨q, hq, rfl⟩
    change q.1 = a at hq
    dsimp [M_bwd]
    rw [hq]
    linarith [q.2.2.2]
  let M : MinmaxObj.{0, 0} :=
    ⟨_, _, instConvexSpaceUnitInterval, instConvexSpaceUnitInterval, L⟩
  refine ⟨L, φ, hsurj, hbdd_fwd, hbdd_bwd, M_fwd, π_fwd, hπ_fwd, hbdd_π_fwd,
    M_bwd, π_bwd, hπ_bwd, hbdd_π_bwd, ?_⟩
  have hφ_val : ∀ t : Set.Icc (0 : ℝ) 1, (ConvexSpaceObj.toAffineMap φ t).1 = 1 - t.1 :=
    fun _ ↦ rfl
  have hφ_ne : ConvexSpaceObj.toAffineMap φ x₀ ≠ x₀ := by
    intro h
    have hv := congr_arg Subtype.val h
    rw [hφ_val] at hv
    dsimp [x₀] at hv
    norm_num at hv
  have hφ_x₁ : ConvexSpaceObj.toAffineMap φ x₁ = x₀ :=
    Subtype.ext (by rw [hφ_val]; dsimp [x₁, x₀]; norm_num)
  have hφ_x₀ : ConvexSpaceObj.toAffineMap φ x₀ = x₁ :=
    Subtype.ext (by rw [hφ_val]; dsimp [x₀, x₁]; norm_num)
  have hfwd_00 : (MinmaxObj.cocartesianForwards M X φ hsurj hbdd_fwd).problem.payoff
      (x₀, x₀) = 1 := by
    dsimp [MinmaxObj.cocartesianForwards]
    refine le_antisymm ?_ (le_csInf ⟨1, x₁, hφ_x₁,
        by dsimp [M, L, x₁, x₀]; norm_num⟩ ?_)
    · exact csInf_le (hbdd_fwd x₀ x₀)
        ⟨x₁, hφ_x₁, by dsimp [M, L, x₁, x₀]; norm_num⟩
    · rintro r ⟨x, hx, rfl⟩
      have hx1 : x.1 = 1 := by
        have hv := congr_arg Subtype.val hx
        rw [hφ_val] at hv
        dsimp [x₀] at hv
        linarith
      dsimp [M, L, x₀]
      rw [hx1]
      norm_num
  have hfwd_10 : (MinmaxObj.cocartesianForwards M X φ hsurj hbdd_fwd).problem.payoff
      (x₁, x₀) = 0 := by
    dsimp [MinmaxObj.cocartesianForwards]
    refine le_antisymm ?_ (le_csInf ⟨0, x₀, hφ_x₀,
        by dsimp [M, L, x₀]; norm_num⟩ ?_)
    · exact csInf_le (hbdd_fwd x₁ x₀)
        ⟨x₀, hφ_x₀, by dsimp [M, L, x₀]; norm_num⟩
    · rintro r ⟨x, hx, rfl⟩
      have hx0 : x.1 = 0 := by
        have hv := congr_arg Subtype.val hx
        rw [hφ_val] at hv
        dsimp [x₁] at hv
        linarith
      dsimp [M, L, x₀]
      rw [hx0]
      norm_num
  have hbwd_00 : (MinmaxObj.cartesianBackwards X M φ hsurj hbdd_bwd).problem.payoff
      (x₀, x₀) = -1 := by
    dsimp [MinmaxObj.cartesianBackwards]
    rw [MinmaxProblem.cartesianBackwards_payoff]
    refine le_antisymm (csSup_le ⟨-1, x₁, hφ_x₁,
        by dsimp [M, L, x₀, x₁]; norm_num⟩ ?_) ?_
    · rintro r ⟨b, hb, rfl⟩
      have hb1 : b.1 = 1 := by
        have hv := congr_arg Subtype.val hb
        rw [hφ_val] at hv
        dsimp [x₀] at hv
        linarith
      dsimp [M, L, x₀]
      rw [hb1]
      norm_num
    · exact le_csSup (hbdd_bwd x₀ x₀)
        ⟨x₁, hφ_x₁, by dsimp [M, L, x₀, x₁]; norm_num⟩
  have hbwd_01 : (MinmaxObj.cartesianBackwards X M φ hsurj hbdd_bwd).problem.payoff
      (x₀, x₁) = 0 := by
    dsimp [MinmaxObj.cartesianBackwards]
    rw [MinmaxProblem.cartesianBackwards_payoff]
    refine le_antisymm (csSup_le ⟨0, x₀, hφ_x₀,
        by dsimp [M, L, x₀]; norm_num⟩ ?_) ?_
    · rintro r ⟨b, hb, rfl⟩
      have hb0 : b.1 = 0 := by
        have hv := congr_arg Subtype.val hb
        rw [hφ_val] at hv
        dsimp [x₁] at hv
        linarith
      dsimp [M, L, x₀]
      rw [hb0]
      norm_num
    · exact le_csSup (hbdd_bwd x₀ x₁)
        ⟨x₀, hφ_x₀, by dsimp [M, L, x₀]; norm_num⟩
  have hp_ne : (x₀, x₀) ≠ (x₀, x₁) := fun h ↦ by
    have hv := congr_arg (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ p.2.1) h
    dsimp [x₀, x₁] at hv
    norm_num at hv
  have hlift_fwd_lt :
      (MinmaxObj.cocartesianForwards M_fwd X π_fwd hπ_fwd hbdd_π_fwd).problem.payoff
          (ConvexSpaceObj.toAffineMap π_fwd (x₀, x₁), x₀) <
        M_fwd.problem.payoff ((x₀, x₁), x₀) := by
    dsimp [MinmaxObj.cocartesianForwards]
    have hle : sInf {r : ℝ | ∃ p : M_fwd.primal, ConvexSpaceObj.toAffineMap π_fwd p =
        ConvexSpaceObj.toAffineMap π_fwd (x₀, x₁) ∧ M_fwd.problem.payoff (p, x₀) = r} ≤ 0 :=
      csInf_le (hbdd_π_fwd (ConvexSpaceObj.toAffineMap π_fwd (x₀, x₁)) x₀)
        ⟨(x₀, x₀), rfl, by dsimp [M_fwd, x₀]; norm_num⟩
    have hval1 : M_fwd.problem.payoff ((x₀, x₁), x₀) = 1 := by
      dsimp [M_fwd, x₀, x₁]
      norm_num
    linarith
  have hlift_bwd_lt :
      M_bwd.problem.payoff (x₀, (x₀, x₀)) <
        (MinmaxObj.cartesianBackwards X M_bwd π_bwd hπ_bwd hbdd_π_bwd).problem.payoff
          (x₀, ConvexSpaceObj.toAffineMap π_bwd (x₀, x₀)) := by
    dsimp [MinmaxObj.cartesianBackwards]
    rw [MinmaxProblem.cartesianBackwards_payoff]
    have hle : 1 ≤ sSup {r : ℝ | ∃ q : M_bwd.dual, ConvexSpaceObj.toAffineMap π_bwd q =
        ConvexSpaceObj.toAffineMap π_bwd (x₀, x₀) ∧ M_bwd.problem.payoff (x₀, q) = r} :=
      le_csSup (hbdd_π_bwd x₀ (ConvexSpaceObj.toAffineMap π_bwd (x₀, x₀)))
        ⟨(x₀, x₁), rfl, by dsimp [M_bwd, x₀, x₁]; norm_num⟩
    have hval0 : M_bwd.problem.payoff (x₀, (x₀, x₀)) = 0 := by
      dsimp [M_bwd, x₀]
      norm_num
    linarith
  refine ⟨⟨x₀, hφ_ne⟩,
    isCocartesian_cocartesianForwardsHom M X φ hsurj hbdd_fwd,
    isCartesian_cartesianBackwardsHom X M φ hsurj hbdd_bwd,
    by rw [hfwd_00, hfwd_10]; norm_num,
    by rw [hbwd_00, hbwd_01]; norm_num,
    ⟨(x₀, x₀), (x₀, x₁), hp_ne, rfl⟩,
    isCocartesian_cocartesianForwardsHom M_fwd X π_fwd hπ_fwd hbdd_π_fwd,
    ⟨(x₀, x₁), x₀, hlift_fwd_lt⟩,
    ⟨(x₀, x₀), (x₀, x₁), hp_ne, rfl⟩,
    isCartesian_cartesianBackwardsHom X M_bwd π_bwd hπ_bwd hbdd_π_bwd,
    ⟨x₀, (x₀, x₀), hlift_bwd_lt⟩⟩

end BifibrationLifts

end Papers.arxiv_2603_09429
