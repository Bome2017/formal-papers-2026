module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Teplinsky, "Linear-fractional
   rotational interval exchange transformations", arXiv:2609.40261,
   https://arxiv.org/abs/2609.40261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_40261.AllowedInduction
public import Papers.arxiv_2609_40261.NodalDuality
public import Papers.arxiv_2609_40261.PatchworkSurface

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Nodal Induction and Time-Reversing Symmetry for Commuting Collections

This module formalizes simultaneous positive natural extensions under allowed elementary induction
steps, the nodal induction operator $\mathbf{\Phi}' = \Pi \mathbf{\Phi}$ across `rb`, `re`, `lb`,
and `le`, corner renaming and node/patchwork preservation at surviving nodes, three-of-four corner
recovery, the time-reversing symmetry $\Pi^{-1} = \mathcal{I}\Pi^*\mathcal{I}$ (and forward forms
$\Pi^*\mathcal{I}\Pi\mathbf{\Phi} = \mathcal{I}\mathbf{\Phi}$ and
$\Pi^*\mathcal{I}\Pi\mathbf{F} = \mathcal{I}\mathbf{F}$), inverse commuting-collection induction,
and a concrete $N = 2$ (`Fin 4`) non-affine multi-break witness under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_40261.exists_positive_naturalExtension_of_isAllowedIRStep`
* `Papers.arxiv_2609_40261.stepNodalArray`, `Papers.arxiv_2609_40261.stepRenameCorner`,
  `Papers.arxiv_2609_40261.IsNodalArray.step`,
  `Papers.arxiv_2609_40261.nodalArray_stepCommutingCollection`
* `Papers.arxiv_2609_40261.IsNodalArray.eq_of_eq_three_corners`,
  `Papers.arxiv_2609_40261.stepNodalArray_dual_dualNodalArray_step`,
  `Papers.arxiv_2609_40261.stepCommutingCollection_dual_dualCommutingCollection_step`,
  `Papers.arxiv_2609_40261.invStepCommutingCollection_eq_dual_step_dual`,
  `Papers.arxiv_2609_40261.fin4Witness_timeReversal`

## Source correspondence

* `arXiv:2609.40261`, `LF_eng.tex`: Section 5
  (`\label{sect:symmetry}`, lines 908--1622), Subsections 5.1--5.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_40261

open Dynamics Matrix
open scoped MatrixGroups OnePoint

/-! ### 1. Simultaneous positive natural extensions under allowed steps -/
section NaturalExtension
variable {𝒜 : Type*}

private lemma dual_applyIRStep_eq_invApplyIRStep_dual (s : IRElemStep 𝒜) (σ : IRScheme 𝒜) :
    dualIRScheme (applyIRStep s σ) = invApplyIRStep s.dual (dualIRScheme σ) := by
  rw [invApplyIRStep_eq_dual_applyIRStep_dual, IRElemStep.dual_dual, dualIRScheme_dualIRScheme]
private lemma length_sub_of_add {f g : 𝒜 → ℝ} {a b : 𝒜} (hne : a ≠ b) (ξ : 𝒜)
    (h : ∀ γ, f γ = @ite _ (γ = a) (Classical.propDecidable _) (g a + g b) (g γ)) :
    g ξ = @ite _ (ξ = a) (Classical.propDecidable _) (f a - f b) (f ξ) := by
  rcases eq_or_ne ξ a with rfl | hξ
  · rw [ite_eq_left rfl, h ξ, h b, ite_eq_left rfl, ite_eq_right hne.symm]; ring
  · rw [ite_eq_right hξ, h ξ, ite_eq_right hξ]

/-- Horizontal width update for `u = invStepLinearEndpoints s (applyIRStep s σ) u'`. -/
theorem ireLength_applyIRStep_of_invStepLinearEndpoints {s : IRElemStep 𝒜} {σ : IRScheme 𝒜}
    {u' : IRLabel 𝒜 → ℝ} (hdef : IsDefinedIRStep s σ)
    (hu' : IsAllowedIREndpoints (applyIRStep s σ) u') (ξ : 𝒜) :
    let u := invStepLinearEndpoints s (applyIRStep s σ) u'
    ireLength (applyIRStep s σ) u' ξ = match s.kind with
      | .rb | .lb => @ite _ (ξ = s.α) (Classical.propDecidable _)
          (ireLength σ u s.α - ireLength σ u s.β) (ireLength σ u ξ)
      | .re | .le => @ite _ (ξ = s.β) (Classical.propDecidable _)
          (ireLength σ u s.β - ireLength σ u s.α) (ireLength σ u ξ) := by
  have hm (γ : 𝒜) := by simpa [invApplyIRStep_applyIRStep] using
    ireLength_invStepLinearEndpoints (isTargetIRStep_applyIRStep hdef) hu' γ
  rcases s with ⟨k, α, β, hne⟩; cases k <;>
    [exact length_sub_of_add hne ξ hm; exact length_sub_of_add hne.symm ξ hm;
     exact length_sub_of_add hne ξ hm; exact length_sub_of_add hne.symm ξ hm]

/-- Vertical height update for `y' = invStepLinearEndpoints s.dual (dualIRScheme σ) y`. -/
theorem ireLength_dual_applyIRStep_of_invStepLinearEndpoints {s : IRElemStep 𝒜} {σ : IRScheme 𝒜}
    {y : IRLabel 𝒜 → ℝ} (hdef : IsDefinedIRStep s σ)
    (hy : IsAllowedIREndpoints (dualIRScheme σ) y) (ξ : 𝒜) :
    ireLength (dualIRScheme (applyIRStep s σ))
        (invStepLinearEndpoints s.dual (dualIRScheme σ) y) ξ = match s.kind with
      | .rb | .lb => @ite _ (ξ = s.β) (Classical.propDecidable _)
          (ireLength (dualIRScheme σ) y s.β + ireLength (dualIRScheme σ) y s.α)
          (ireLength (dualIRScheme σ) y ξ)
      | .re | .le => @ite _ (ξ = s.α) (Classical.propDecidable _)
          (ireLength (dualIRScheme σ) y s.α + ireLength (dualIRScheme σ) y s.β)
          (ireLength (dualIRScheme σ) y ξ) := by
  rw [dual_applyIRStep_eq_invApplyIRStep_dual,
    ireLength_invStepLinearEndpoints ((isTargetIRStep_dual_dualIRScheme_iff s σ).mpr hdef) hy ξ]
  rcases s with ⟨k, _, _, _⟩; cases k <;> rfl

/-- Simultaneous positive natural-extension endpoints `u, u', y, y'` for an allowed step `s`. -/
theorem exists_positive_naturalExtension_of_isAllowedIRStep [Fintype 𝒜] {σ : IRScheme 𝒜}
    {stat : Set 𝒜} {s : IRElemStep 𝒜} (hspec : IsSpecialRotationalScheme σ stat)
    (hall : IsAllowedIRStep σ stat s) :
    ∃ u u' y y' : IRLabel 𝒜 → ℝ,
      IsPositiveIRE σ u ∧ IsPositiveIRE (applyIRStep s σ) u' ∧
      IsPositiveIRE (dualIRScheme σ) y ∧ IsPositiveIRE (dualIRScheme (applyIRStep s σ)) y' ∧
      IsApplicableIRStep s σ u ∧ IsApplicableIRStep s.dual (dualIRScheme (applyIRStep s σ)) y' ∧
      u = invStepLinearEndpoints s (applyIRStep s σ) u' ∧
      y' = invStepLinearEndpoints s.dual (dualIRScheme σ) y ∧
      (∀ ξ : 𝒜, ireLength (applyIRStep s σ) u' ξ = match s.kind with
        | .rb | .lb => @ite _ (ξ = s.α) (Classical.propDecidable _)
            (ireLength σ u s.α - ireLength σ u s.β) (ireLength σ u ξ)
        | .re | .le => @ite _ (ξ = s.β) (Classical.propDecidable _)
            (ireLength σ u s.β - ireLength σ u s.α) (ireLength σ u ξ)) ∧
      (∀ ξ : 𝒜, ireLength (dualIRScheme (applyIRStep s σ)) y' ξ = match s.kind with
        | .rb | .lb => @ite _ (ξ = s.β) (Classical.propDecidable _)
            (ireLength (dualIRScheme σ) y s.β + ireLength (dualIRScheme σ) y s.α)
            (ireLength (dualIRScheme σ) y ξ)
        | .re | .le => @ite _ (ξ = s.α) (Classical.propDecidable _)
            (ireLength (dualIRScheme σ) y s.α + ireLength (dualIRScheme σ) y s.β)
            (ireLength (dualIRScheme σ) y ξ)) := by
  obtain ⟨u', hu'⟩ := hall.isPositiveIRScheme_apply; obtain ⟨y, hy⟩ := hspec.rotational.2.1
  have ht_s := isTargetIRStep_applyIRStep hall.defined
  have ht_d := (isTargetIRStep_dual_dualIRScheme_iff s σ).mpr hall.defined
  have hdu := dual_applyIRStep_eq_invApplyIRStep_dual s σ
  exact ⟨invStepLinearEndpoints s (applyIRStep s σ) u', u', y,
    invStepLinearEndpoints s.dual (dualIRScheme σ) y,
    by simpa [invApplyIRStep_applyIRStep] using IsPositiveIRE.invStepLinearEndpoints ht_s hu',
    hu', hy, hdu ▸ IsPositiveIRE.invStepLinearEndpoints ht_d hy,
    by simpa [invApplyIRStep_applyIRStep] using isApplicableIRStep_invStepLinearEndpoints ht_s hu',
    hdu ▸ isApplicableIRStep_invStepLinearEndpoints ht_d hy, rfl, rfl,
    ireLength_applyIRStep_of_invStepLinearEndpoints hall.defined hu'.1,
    ireLength_dual_applyIRStep_of_invStepLinearEndpoints hall.defined hy.1⟩
end NaturalExtension

/-! ### 2. Nodal induction, corner renaming, and preservation of Nodal Rules 1)–3) -/
section NodalInduction
variable {𝒜 : Type*}

/-- Elementary step action $\mathbf{\Phi}' = \Pi\mathbf{\Phi}$ on arrays of nodal functions. -/
@[expose] noncomputable def stepNodalArray (s : IRElemStep 𝒜) (F : 𝒜 → PSL(2, ℝ))
    (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) (ξ : 𝒜) (p : RectCorner) : PSL(2, ℝ) :=
  let d : ∀ P : Prop, Decidable P := Classical.propDecidable
  match s.kind with
  | .rb => @ite _ ((ξ, p) = (s.β, .c4) ∨ (ξ, p) = (s.α, .c3)) (d _) (F s.α * Φ s.β .c4)
      (@ite _ ((ξ, p) = (s.β, .c3)) (d _) (Φ s.α .c3)
        (@ite _ ((ξ, p) = (s.α, .c2)) (d _) (Φ s.β .c4) (Φ ξ p)))
  | .re => @ite _ ((ξ, p) = (s.β, .c2) ∨ (ξ, p) = (s.α, .c1)) (d _) ((F s.β)⁻¹ * Φ s.α .c1)
      (@ite _ ((ξ, p) = (s.α, .c2)) (d _) (Φ s.β .c2)
        (@ite _ ((ξ, p) = (s.β, .c3)) (d _) (Φ s.α .c1) (Φ ξ p)))
  | .lb => @ite _ ((ξ, p) = (s.β, .c3) ∨ (ξ, p) = (s.α, .c4)) (d _) (F s.α * Φ s.β .c3)
      (@ite _ ((ξ, p) = (s.β, .c4)) (d _) (Φ s.α .c4)
        (@ite _ ((ξ, p) = (s.α, .c1)) (d _) (Φ s.β .c3) (Φ ξ p)))
  | .le => @ite _ ((ξ, p) = (s.β, .c1) ∨ (ξ, p) = (s.α, .c2)) (d _) ((F s.β)⁻¹ * Φ s.α .c2)
      (@ite _ ((ξ, p) = (s.α, .c1)) (d _) (Φ s.β .c1)
        (@ite _ ((ξ, p) = (s.β, .c4)) (d _) (Φ s.α .c2) (Φ ξ p)))

/-- Pure nodal-array form of `stepNodalArray` via `collectionOfNodalArray Φ`. -/
@[expose] noncomputable def stepNodalArrayPure (s : IRElemStep 𝒜)
    (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) : 𝒜 → RectCorner → PSL(2, ℝ) :=
  stepNodalArray s (collectionOfNodalArray Φ) Φ
theorem stepNodalArrayPure_def (s : IRElemStep 𝒜) (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) :
    stepNodalArrayPure s Φ = stepNodalArray s (collectionOfNodalArray Φ) Φ := rfl
/-- On `IsNodalArray σ stat ν F Φ`, `stepNodalArrayPure s Φ` equals `stepNodalArray s F Φ`. -/
theorem IsNodalArray.stepNodalArrayPure_eq {σ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ}
    {F : 𝒜 → PSL(2, ℝ)} {Φ : 𝒜 → RectCorner → PSL(2, ℝ)} (hΦ : IsNodalArray σ stat ν F Φ)
    (s : IRElemStep 𝒜) : stepNodalArrayPure s Φ = stepNodalArray s F Φ := by
  rw [stepNodalArrayPure_def, hΦ.collectionOfNodalArray_eq]

/-- Predicate identifying the two rectangle corners meeting at the disappearing node under `s`. -/
@[expose] def IsDisappearingCorner (s : IRElemStep 𝒜) (k : 𝒜 × RectCorner) : Prop :=
  match s.kind with
  | .rb | .re => k = (s.α, .c2) ∨ k = (s.β, .c3) | .lb | .le => k = (s.β, .c4) ∨ k = (s.α, .c1)
/-- Predicate identifying the two rectangle corners meeting at the newly born node after `s`. -/
@[expose] def IsBornCorner (s : IRElemStep 𝒜) (k : 𝒜 × RectCorner) : Prop :=
  match s.kind with
  | .rb => k = (s.β, .c4) ∨ k = (s.α, .c3) | .re => k = (s.β, .c2) ∨ k = (s.α, .c1)
  | .lb => k = (s.β, .c3) ∨ k = (s.α, .c4) | .le => k = (s.β, .c1) ∨ k = (s.α, .c2)
/-- Involutive corner-renaming permutation carrying surviving corners to post-step corners. -/
noncomputable def stepRenameCorner (s : IRElemStep 𝒜) (k : 𝒜 × RectCorner) : 𝒜 × RectCorner :=
  let inst := Classical.typeDecidableEq (𝒜 × RectCorner)
  match s.kind with
  | .rb => @Equiv.swap _ inst (s.α, .c3) (s.β, .c3) (@Equiv.swap _ inst (s.β, .c4) (s.α, .c2) k)
  | .re => @Equiv.swap _ inst (s.β, .c2) (s.α, .c2) (@Equiv.swap _ inst (s.α, .c1) (s.β, .c3) k)
  | .lb => @Equiv.swap _ inst (s.α, .c4) (s.β, .c4) (@Equiv.swap _ inst (s.β, .c3) (s.α, .c1) k)
  | .le => @Equiv.swap _ inst (s.β, .c1) (s.α, .c1) (@Equiv.swap _ inst (s.α, .c2) (s.β, .c4) k)
/-- Endpoint label transposition induced on surviving node labels by an elementary step `s`. -/
noncomputable def stepNodePerm (s : IRElemStep 𝒜) : Equiv.Perm (IRLabel 𝒜) :=
  let inst := Classical.typeDecidableEq (IRLabel 𝒜)
  match s.kind with
  | .rb => @Equiv.swap _ inst (s.β, .e) (s.α, .e) | .re => @Equiv.swap _ inst (s.β, .e) (s.α, .b)
  | .lb => @Equiv.swap _ inst (s.α, .b) (s.β, .e) | .le => @Equiv.swap _ inst (s.α, .b) (s.β, .b)
private lemma cswap_eq_swap {X : Type*} [DecidableEq X] (a b : X) :
    @Equiv.swap X (Classical.typeDecidableEq X) a b = Equiv.swap a b := by
  ext x; simp only [Equiv.swap_apply_def]; split_ifs <;> rfl

/-- `stepRenameCorner s` is an involution on `𝒜 × RectCorner`. -/
@[simp] theorem stepRenameCorner_stepRenameCorner (s : IRElemStep 𝒜) (k : 𝒜 × RectCorner) :
    stepRenameCorner s (stepRenameCorner s k) = k := by
  classical
  rcases s with ⟨kind, α, β, hne⟩; rcases k with ⟨ξ, p⟩
  (rcases eq_or_ne ξ α with rfl | h1 <;> [skip; rcases eq_or_ne ξ β with rfl | h2]) <;>
    cases kind <;> cases p <;>
    simp [stepRenameCorner, cswap_eq_swap, Equiv.swap_apply_def, hne.symm, *]
theorem stepRenameCorner_involutive (s : IRElemStep 𝒜) :
    Function.Involutive (stepRenameCorner s) := stepRenameCorner_stepRenameCorner s
@[simp] theorem isBornCorner_stepRenameCorner_iff (s : IRElemStep 𝒜) (k : 𝒜 × RectCorner) :
    IsBornCorner s (stepRenameCorner s k) ↔ IsDisappearingCorner s k := by
  classical
  rcases s with ⟨kind, α, β, hne⟩; rcases k with ⟨ξ, p⟩
  (rcases eq_or_ne ξ α with rfl | h1 <;> [skip; rcases eq_or_ne ξ β with rfl | h2]) <;>
    cases kind <;> cases p <;> simp [stepRenameCorner, cswap_eq_swap, IsBornCorner,
      IsDisappearingCorner, Equiv.swap_apply_def, hne.symm, *]
@[simp] theorem isDisappearingCorner_stepRenameCorner_iff (s : IRElemStep 𝒜) (k : 𝒜 × RectCorner) :
    IsDisappearingCorner s (stepRenameCorner s k) ↔ IsBornCorner s k := by
  rw [← isBornCorner_stepRenameCorner_iff, stepRenameCorner_stepRenameCorner]

/-- Nodal-function preservation at surviving corners under `stepNodalArray`. -/
theorem stepNodalArray_stepRenameCorner (s : IRElemStep 𝒜) (F : 𝒜 → PSL(2, ℝ))
    (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) {k : 𝒜 × RectCorner} (hk : ¬ IsDisappearingCorner s k) :
    stepNodalArray s F Φ (stepRenameCorner s k).1 (stepRenameCorner s k).2 = Φ k.1 k.2 := by
  classical
  rcases s with ⟨kind, α, β, hne⟩; rcases k with ⟨ξ, p⟩; revert hk
  (rcases eq_or_ne ξ α with rfl | h1 <;> [skip; rcases eq_or_ne ξ β with rfl | h2]) <;>
    cases kind <;> cases p <;> simp [IsDisappearingCorner, stepRenameCorner, cswap_eq_swap,
      stepNodalArray, Equiv.swap_apply_def, hne.symm, *]
/-- Explicit nodal-function preservation on the two renamed corners for `rb`, `re`, `lb`, `le`. -/
theorem stepNodalArray_renamed_pairs {α β : 𝒜} (hne : α ≠ β) (F : 𝒜 → PSL(2, ℝ))
    (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) :
    (stepNodalArray ⟨.rb, α, β, hne⟩ F Φ β .c3 = Φ α .c3 ∧
      stepNodalArray ⟨.rb, α, β, hne⟩ F Φ α .c2 = Φ β .c4) ∧
    (stepNodalArray ⟨.re, α, β, hne⟩ F Φ α .c2 = Φ β .c2 ∧
      stepNodalArray ⟨.re, α, β, hne⟩ F Φ β .c3 = Φ α .c1) ∧
    (stepNodalArray ⟨.lb, α, β, hne⟩ F Φ β .c4 = Φ α .c4 ∧
      stepNodalArray ⟨.lb, α, β, hne⟩ F Φ α .c1 = Φ β .c3) ∧
    (stepNodalArray ⟨.le, α, β, hne⟩ F Φ α .c1 = Φ β .c1 ∧
      stepNodalArray ⟨.le, α, β, hne⟩ F Φ β .c4 = Φ α .c2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [stepNodalArray, hne, hne.symm]

/-- Node-label preservation up to `stepNodePerm s` at surviving corners under `applyIRStep`. -/
theorem nodeOfCorner_applyIRStep_stepRenameCorner (s : IRElemStep 𝒜) (σ : IRScheme 𝒜)
    {k : 𝒜 × RectCorner} (hk : ¬ IsDisappearingCorner s k) :
    nodeOfCorner (applyIRStep s σ) (stepRenameCorner s k) = stepNodePerm s (nodeOfCorner σ k) := by
  classical
  rcases s with ⟨kind, α, β, hne⟩; rcases k with ⟨ξ, p⟩; revert hk
  (rcases eq_or_ne ξ α with rfl | h1 <;> [skip; rcases eq_or_ne ξ β with rfl | h2]) <;>
    (cases kind <;>
      [rw [applyIRStep_rb_eq_swap_mul_swap]; rw [applyIRStep_re_eq_swap_mul_swap];
       rw [applyIRStep_lb_eq_swap_mul_swap]; rw [applyIRStep_le_eq_swap_mul_swap]] <;>
      cases p <;> simp [IsDisappearingCorner, stepRenameCorner, stepNodePerm, cswap_eq_swap,
        Equiv.Perm.mul_apply, Equiv.swap_apply_def, hne.symm, *])
private lemma isDisappearingCorner_adjCorner_iff {s : IRElemStep 𝒜} {σ : IRScheme 𝒜}
    (hdef : IsDefinedIRStep s σ) (k : 𝒜 × RectCorner) :
    IsDisappearingCorner s (adjCorner σ k) ↔ IsDisappearingCorner s k := by
  have hadj {m} (hm : IsDisappearingCorner s m) : IsDisappearingCorner s (adjCorner σ m) := by
    rcases s with ⟨kind, α, β, _⟩; cases kind <;> rcases hm with rfl | rfl <;>
      first | exact Or.inr (adjCorner_c2_of_apply_eq_e hdef)
            | exact Or.inl (adjCorner_c3_of_symm_eq_b (Equiv.Perm.inv_eq_iff_eq.mpr hdef.symm))
            | exact Or.inr (adjCorner_c4_of_apply_eq_b hdef)
            | exact Or.inl (adjCorner_c1_of_symm_eq_e (Equiv.Perm.inv_eq_iff_eq.mpr hdef.symm))
  exact ⟨fun h ↦ adjCorner_adjCorner σ k ▸ hadj h, hadj⟩
/-- Corner adjacency commutes with `stepRenameCorner s` on surviving corners when `s` is defined. -/
theorem adjCorner_applyIRStep_stepRenameCorner {s : IRElemStep 𝒜} {σ : IRScheme 𝒜}
    (hdef : IsDefinedIRStep s σ) {k : 𝒜 × RectCorner} (hk : ¬ IsDisappearingCorner s k) :
    adjCorner (applyIRStep s σ) (stepRenameCorner s k) = stepRenameCorner s (adjCorner σ k) := by
  have hk' := mt (isDisappearingCorner_adjCorner_iff hdef k).mp hk
  have hnode : nodeOfCorner (applyIRStep s σ) (stepRenameCorner s (adjCorner σ k)) =
      nodeOfCorner (applyIRStep s σ) (stepRenameCorner s k) := by
    rw [nodeOfCorner_applyIRStep_stepRenameCorner s σ hk',
      nodeOfCorner_applyIRStep_stepRenameCorner s σ hk, nodeOfCorner_adjCorner]
  exact ((nodeOfCorner_eq_iff (applyIRStep s σ) _ _).mp hnode).elim
    (fun heq ↦ absurd ((stepRenameCorner_involutive s).injective heq) (adjCorner_ne_self σ k))
    Eq.symm
/-- Adjacent surviving corners glue to the same point on `PatchworkSurface (applyIRStep s σ)`. -/
theorem patchworkCorner_applyIRStep_stepRenameCorner_adjCorner {s : IRElemStep 𝒜} {σ : IRScheme 𝒜}
    (hdef : IsDefinedIRStep s σ) (u' y' : IRLabel 𝒜 → ℝ) (hu' : IsPositiveIRE (applyIRStep s σ) u')
    (hy' : IsPositiveIRE (dualIRScheme (applyIRStep s σ)) y') {k : 𝒜 × RectCorner}
    (hk : ¬ IsDisappearingCorner s k) :
    patchworkCorner (applyIRStep s σ) u' y' hu' hy' (stepRenameCorner s (adjCorner σ k)) =
      patchworkCorner (applyIRStep s σ) u' y' hu' hy' (stepRenameCorner s k) := by
  rw [← adjCorner_applyIRStep_stepRenameCorner hdef hk, patchworkCorner_adjCorner]

private lemma stationary_c1_props {stat : Set 𝒜} {s : IRElemStep 𝒜}
    (hnproh : ¬ IsProhibitedStep stat s) {ω : 𝒜} (hω : ω ∈ stat) :
    stepNodePerm s (ω, .b) = (ω, .b) ∧ ¬ IsDisappearingCorner s (ω, .c1) ∧
      stepRenameCorner s (ω, .c1) = (ω, .c1) := by
  classical
  rcases s with ⟨kind, α, β, _⟩
  cases kind <;> simp only [stepNodePerm, IsDisappearingCorner, stepRenameCorner, cswap_eq_swap]
  · simp [Equiv.swap_apply_def]
  · simp [Equiv.swap_apply_def, show ω ≠ α from fun h ↦ hnproh (h ▸ hω)]
  · simp [Equiv.swap_apply_def, show ω ≠ α from fun h ↦ hnproh (h ▸ hω)]
  · simp [Equiv.swap_apply_def, show ω ≠ α from fun h ↦ hnproh (Or.inl (h ▸ hω)),
      show ω ≠ β from fun h ↦ hnproh (Or.inr (h ▸ hω))]
/-- Stationary-node status is preserved by `stepRenameCorner s` on surviving corners. -/
theorem isStationaryNode_applyIRStep_stepRenameCorner {σ : IRScheme 𝒜} {stat : Set 𝒜}
    {s : IRElemStep 𝒜} (hnproh : ¬ IsProhibitedStep stat s) {k : 𝒜 × RectCorner}
    (hk : ¬ IsDisappearingCorner s k) :
    IsStationaryNode (applyIRStep s σ) stat (stepRenameCorner s k) ↔ IsStationaryNode σ stat k := by
  simp only [isStationaryNode_iff, nodeOfCorner_applyIRStep_stepRenameCorner s σ hk]
  refine exists_congr fun ω ↦ and_congr_right fun hω ↦ ?_
  nth_rw 1 [← (stationary_c1_props hnproh hω).1]; exact (stepNodePerm s).injective.eq_iff

private lemma adj_symm {σ : IRScheme 𝒜} {a b : 𝒜 × RectCorner} (h : adjCorner σ a = b) :
    adjCorner σ b = a := by rw [← h, adjCorner_adjCorner]
private lemma stepNodalArray_rule2_born {σ : IRScheme 𝒜} {s : IRElemStep 𝒜}
    (hdef : IsDefinedIRStep s σ) (F : 𝒜 → PSL(2, ℝ)) (Φ : 𝒜 → RectCorner → PSL(2, ℝ))
    {k' : 𝒜 × RectCorner} (hborn : IsBornCorner s k') :
    stepNodalArray s F Φ (adjCorner (applyIRStep s σ) k').1 (adjCorner (applyIRStep s σ) k').2 =
      stepNodalArray s F Φ k'.1 k'.2 := by
  rcases s with ⟨kind, α, β, hne⟩; dsimp only [IsBornCorner] at hborn; cases kind <;>
    have htgt := isTargetIRStep_applyIRStep hdef
  · have h1 := adjCorner_c4_of_apply_eq_e htgt
    rcases hborn with rfl | rfl <;> [rw [h1]; rw [adj_symm h1]] <;> simp [stepNodalArray]
  · have h1 := adjCorner_c2_of_apply_eq_b htgt
    rcases hborn with rfl | rfl <;> [rw [h1]; rw [adj_symm h1]] <;> simp [stepNodalArray]
  · have h1 := adjCorner_c4_of_apply_eq_e htgt
    rcases hborn with rfl | rfl <;> [rw [adj_symm h1]; rw [h1]] <;> simp [stepNodalArray]
  · have h1 := adjCorner_c2_of_apply_eq_b htgt
    rcases hborn with rfl | rfl <;> [rw [adj_symm h1]; rw [h1]] <;> simp [stepNodalArray]
private lemma isNodalArray_step_of_defined_not_prohibited {σ : IRScheme 𝒜} {stat : Set 𝒜}
    {ν : 𝒜 → ℝ} {s : IRElemStep 𝒜} {F : 𝒜 → PSL(2, ℝ)} {Φ : 𝒜 → RectCorner → PSL(2, ℝ)}
    (hdef : IsDefinedIRStep s σ) (hnproh : ¬ IsProhibitedStep stat s)
    (hΦ : IsNodalArray σ stat ν F Φ) :
    IsNodalArray (applyIRStep s σ) stat ν (stepCommutingCollection s F)
      (stepNodalArray s F Φ) := by
  refine ⟨hΦ.positiveBreakSizes, fun ω hω hpos ↦ ?_, fun ω hω ↦ ?_, fun k' hk' ↦ ?_, fun ξ ↦ ?_⟩
  · obtain ⟨-, hnd, hfix⟩ := stationary_c1_props hnproh hω
    have hval := stepNodalArray_stepRenameCorner s F Φ hnd
    rw [hfix] at hval; exact hval.trans (hΦ.2.1 ω hω hpos)
  · obtain ⟨-, hnd, hfix⟩ := stationary_c1_props hnproh hω
    have hnd_adj := mt (isDisappearingCorner_adjCorner_iff hdef (ω, .c1)).mp hnd
    have hadj : adjCorner (applyIRStep s σ) (ω, .c1) = stepRenameCorner s (adjCorner σ (ω, .c1)) :=
      by rw [← hfix, adjCorner_applyIRStep_stepRenameCorner hdef hnd, hfix]
    rw [hadj, stepNodalArray_stepRenameCorner s F Φ hnd_adj, hΦ.rule1_adj hω]
  · by_cases hborn : IsBornCorner s k'
    · exact stepNodalArray_rule2_born hdef F Φ hborn
    · let k := stepRenameCorner s k'
      have hk := mt (isDisappearingCorner_stepRenameCorner_iff s k').mp hborn
      have hk_adj := mt (isDisappearingCorner_adjCorner_iff hdef k).mp hk
      have hk'_eq : k' = stepRenameCorner s k := (stepRenameCorner_stepRenameCorner s k').symm
      have hnstat_k : ¬ IsStationaryNode σ stat k := by
        rw [← isStationaryNode_applyIRStep_stepRenameCorner hnproh hk, ← hk'_eq]; exact hk'
      rw [hk'_eq, adjCorner_applyIRStep_stepRenameCorner hdef hk,
        stepNodalArray_stepRenameCorner s F Φ hk_adj,
        stepNodalArray_stepRenameCorner s F Φ hk, hΦ.rule2 hnstat_k]
  · have hc2_eq {α β : 𝒜} (hd : σ (α, .b) = (β, .e)) : Φ α .c2 = Φ β .c3 := by
      have h := hΦ.rule2 (not_isStationaryNode_c3 σ stat β)
      rwa [adjCorner_c3_of_symm_eq_b (Equiv.Perm.inv_eq_iff_eq.mpr hd.symm)] at h
    have hc4_eq {α β : 𝒜} (hd : σ (β, .e) = (α, .b)) (hα : α ∉ stat) : Φ β .c4 = Φ α .c1 := by
      have h := hΦ.rule2 (k := (α, .c1)) (mt (isStationaryNode_c1 σ stat α).mp hα)
      rwa [adjCorner_c1_of_symm_eq_e (Equiv.Perm.inv_eq_iff_eq.mpr hd.symm)] at h
    rcases s with ⟨kind, α, β, hne⟩; cases kind
    · simp_rw [stepCommutingCollection_rb]
      (rcases eq_or_ne ξ α with rfl | h1 <;> [skip; rcases eq_or_ne ξ β with rfl | h2]) <;>
        simp [stepNodalArray, hne.symm, hΦ.rule3_c4, hΦ.rule3_c3, hc2_eq hdef, mul_assoc, *]
    · simp_rw [stepCommutingCollection_re]
      (rcases eq_or_ne ξ α with rfl | h1 <;> [skip; rcases eq_or_ne ξ β with rfl | h2]) <;>
        simp [stepNodalArray, hne.symm, hΦ.rule3_c4, hΦ.rule3_c3, hc2_eq hdef, mul_assoc, *]
    · simp_rw [stepCommutingCollection_lb]
      (rcases eq_or_ne ξ α with rfl | h1 <;> [skip; rcases eq_or_ne ξ β with rfl | h2]) <;>
        simp [stepNodalArray, hne.symm, ← hc4_eq hdef hnproh, hΦ.rule3_c4, hΦ.rule3_c3, mul_assoc,
          *]
    · simp_rw [stepCommutingCollection_le]; have hα : α ∉ stat := fun h ↦ hnproh (Or.inl h)
      (rcases eq_or_ne ξ α with rfl | h1 <;> [skip; rcases eq_or_ne ξ β with rfl | h2]) <;>
        simp [stepNodalArray, hne.symm, ← hc4_eq hdef hα, hΦ.rule3_c4, hΦ.rule3_c3, mul_assoc, *]

/-- Allowed elementary step `s` preserves `IsNodalArray`. -/
theorem IsNodalArray.step {σ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ} {s : IRElemStep 𝒜}
    {F : 𝒜 → PSL(2, ℝ)} {Φ : 𝒜 → RectCorner → PSL(2, ℝ)} (hall : IsAllowedIRStep σ stat s)
    (hΦ : IsNodalArray σ stat ν F Φ) :
    IsNodalArray (applyIRStep s σ) stat ν (stepCommutingCollection s F) (stepNodalArray s F Φ) :=
  isNodalArray_step_of_defined_not_prohibited hall.defined hall.not_prohibited hΦ
/-- `nodalArray` of `stepCommutingCollection s F` equals `stepNodalArray s F (nodalArray ...)`. -/
theorem nodalArray_stepCommutingCollection [Fintype 𝒜] {σ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ}
    {s : IRElemStep 𝒜} {F : 𝒜 → PSL(2, ℝ)} (hspec : IsSpecialRotationalScheme σ stat)
    (hall : IsAllowedIRStep σ stat s) (hcomm : IsCommutingCollection σ stat ν F) :
    nodalArray (applyIRStep s σ) stat ν (stepCommutingCollection s F) =
      stepNodalArray s F (nodalArray σ stat ν F) :=
  (((isNodalArray_nodalArray hspec hcomm).step hall).eq_nodalArray (hspec.applyIRStep hall)).symm
end NodalInduction

/-! ### 3. Three-of-four corner recovery and time-reversing symmetry -/
section TimeReversal
variable {𝒜 : Type*}

/-- Three-corner determination of `Ψ ξ .c1` from `.c2`, `.c3`, and `.c4`. -/
theorem IsNodalArray.c1_eq {τ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ} {G : 𝒜 → PSL(2, ℝ)}
    {Ψ : 𝒜 → RectCorner → PSL(2, ℝ)} (hΨ : IsNodalArray τ stat ν G Ψ) (ξ : 𝒜) :
    Ψ ξ .c1 = (Ψ ξ .c3 * (Ψ ξ .c2)⁻¹)⁻¹ * Ψ ξ .c4 := by
  rw [← hΨ.collection_eq_c3_mul_inv_c2 ξ, hΨ.rule3_c4 ξ, inv_mul_cancel_left]
/-- Three-corner determination of `Ψ ξ .c2` from `.c1`, `.c3`, and `.c4`. -/
theorem IsNodalArray.c2_eq {τ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ} {G : 𝒜 → PSL(2, ℝ)}
    {Ψ : 𝒜 → RectCorner → PSL(2, ℝ)} (hΨ : IsNodalArray τ stat ν G Ψ) (ξ : 𝒜) :
    Ψ ξ .c2 = (Ψ ξ .c4 * (Ψ ξ .c1)⁻¹)⁻¹ * Ψ ξ .c3 := by
  rw [← hΨ.collection_eq_c4_mul_inv_c1 ξ, hΨ.rule3_c3 ξ, inv_mul_cancel_left]
/-- Two nodal arrays agreeing on three corners of rectangle `ξ` agree on all four corners of `ξ`. -/
theorem IsNodalArray.eq_of_eq_three_corners {τ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ}
    {G₁ G₂ : 𝒜 → PSL(2, ℝ)} {Ψ₁ Ψ₂ : 𝒜 → RectCorner → PSL(2, ℝ)}
    (hΨ₁ : IsNodalArray τ stat ν G₁ Ψ₁) (hΨ₂ : IsNodalArray τ stat ν G₂ Ψ₂) {ξ : 𝒜}
    {q : RectCorner} (h : ∀ p : RectCorner, p ≠ q → Ψ₁ ξ p = Ψ₂ ξ p) (p : RectCorner) :
    Ψ₁ ξ p = Ψ₂ ξ p := by
  rcases eq_or_ne p q with rfl | hpq; swap; · exact h p hpq
  cases p
  · rw [hΨ₁.c1_eq, hΨ₂.c1_eq, h .c2 (by decide), h .c3 (by decide), h .c4 (by decide)]
  · rw [hΨ₁.c2_eq, hΨ₂.c2_eq, h .c1 (by decide), h .c3 (by decide), h .c4 (by decide)]
  · rw [hΨ₁.c3_eq, hΨ₂.c3_eq, h .c1 (by decide), h .c2 (by decide), h .c4 (by decide)]
  · rw [hΨ₁.c4_eq, hΨ₂.c4_eq, h .c1 (by decide), h .c2 (by decide), h .c3 (by decide)]

private def dualCornerPair (k : 𝒜 × RectCorner) : 𝒜 × RectCorner := (k.1, k.2.dual)
private lemma dualCornerPair_stepRenameCorner_dual (s : IRElemStep 𝒜) (k : 𝒜 × RectCorner) :
    dualCornerPair (stepRenameCorner s.dual k) = stepRenameCorner s (dualCornerPair k) := by
  classical
  rcases s with ⟨kind, α, β, hne⟩; rcases k with ⟨ξ, p⟩
  (rcases eq_or_ne ξ α with rfl | h1 <;> [skip; rcases eq_or_ne ξ β with rfl | h2]) <;>
    cases kind <;> cases p <;> simp [stepRenameCorner, cswap_eq_swap, dualCornerPair,
      Equiv.swap_apply_def, hne.symm, *]
private lemma isBornCorner_dual_iff_isDisappearingCorner (s : IRElemStep 𝒜) (k : 𝒜 × RectCorner) :
    IsBornCorner s.dual k ↔ IsDisappearingCorner s (dualCornerPair k) := by
  rcases s with ⟨kind, _, _, _⟩; rcases k with ⟨_, p⟩
  cases kind <;> cases p <;> simp [IsBornCorner, IsDisappearingCorner, dualCornerPair, or_comm]
private lemma exists_omitted_corner_of_not_born (s : IRElemStep 𝒜) (ξ : 𝒜) :
    ∃ q : RectCorner, ∀ p : RectCorner, p ≠ q → ¬ IsBornCorner s (ξ, p) := by
  rcases s with ⟨kind, α, β, hne⟩; rcases eq_or_ne ξ β with rfl | hβ <;> cases kind
  · exact ⟨.c4, fun p hp ↦ by cases p <;> simp_all [IsBornCorner, hne.symm]⟩
  · exact ⟨.c2, fun p hp ↦ by cases p <;> simp_all [IsBornCorner, hne.symm]⟩
  · exact ⟨.c3, fun p hp ↦ by cases p <;> simp_all [IsBornCorner, hne.symm]⟩
  · exact ⟨.c1, fun p hp ↦ by cases p <;> simp_all [IsBornCorner, hne.symm]⟩
  · exact ⟨.c3, fun p hp ↦ by cases p <;> simp_all [IsBornCorner]⟩
  · exact ⟨.c1, fun p hp ↦ by cases p <;> simp_all [IsBornCorner]⟩
  · exact ⟨.c4, fun p hp ↦ by cases p <;> simp_all [IsBornCorner]⟩
  · exact ⟨.c2, fun p hp ↦ by cases p <;> simp_all [IsBornCorner]⟩

/-- Time-reversing nodal symmetry $\Pi^*\mathcal{I}\Pi\mathbf{\Phi} = \mathcal{I}\mathbf{\Phi}$. -/
theorem stepNodalArray_dual_dualNodalArray_step {σ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ}
    {s : IRElemStep 𝒜} {F : 𝒜 → PSL(2, ℝ)} {Φ : 𝒜 → RectCorner → PSL(2, ℝ)}
    (hall : IsAllowedIRStep σ stat s) (hΦ : IsNodalArray σ stat ν F Φ) :
    stepNodalArray s.dual (collectionOfNodalArray (dualNodalArray (stepNodalArray s F Φ)))
      (dualNodalArray (stepNodalArray s F Φ)) = dualNodalArray Φ := by
  let Φ'd := dualNodalArray (stepNodalArray s F Φ)
  let Ψ₁ := stepNodalArray s.dual (collectionOfNodalArray Φ'd) Φ'd
  have hΨ₁ : IsNodalArray (dualIRScheme σ) stat ν
      (stepCommutingCollection s.dual (collectionOfNodalArray Φ'd)) Ψ₁ := by
    have hstep := isNodalArray_step_of_defined_not_prohibited
      (isDefinedIRStep_dual_iff.mp hall.defined)
      (mt (isProhibitedStep_dual_iff stat s).mp hall.not_prohibited) (hΦ.step hall).dual
    rwa [applyIRStep_dual_dualIRScheme_applyIRStep] at hstep
  have hagree {k : 𝒜 × RectCorner} (hnb : ¬ IsBornCorner s.dual k) :
      Ψ₁ k.1 k.2 = dualNodalArray Φ k.1 k.2 := by
    let m := stepRenameCorner s.dual k
    have hm := mt (isDisappearingCorner_stepRenameCorner_iff s.dual k).mp hnb
    have hdk := mt (isBornCorner_dual_iff_isDisappearingCorner s k).mpr hnb
    calc Ψ₁ k.1 k.2 = Ψ₁ (stepRenameCorner s.dual m).1 (stepRenameCorner s.dual m).2 := by
            rw [stepRenameCorner_stepRenameCorner]
      _ = (stepNodalArray s F Φ (dualCornerPair m).1 (dualCornerPair m).2).transpose :=
            stepNodalArray_stepRenameCorner s.dual _ Φ'd hm
      _ = dualNodalArray Φ k.1 k.2 := by
            rw [dualCornerPair_stepRenameCorner_dual, stepNodalArray_stepRenameCorner s F Φ hdk]
            rfl
  funext ξ p; obtain ⟨q, hq⟩ := exists_omitted_corner_of_not_born s.dual ξ
  exact hΨ₁.eq_of_eq_three_corners hΦ.dual (fun p' hp' ↦ hagree (hq p' hp')) p
/-- Pure-nodal form of $\Pi^*\mathcal{I}\Pi\mathbf{\Phi} = \mathcal{I}\mathbf{\Phi}$. -/
theorem stepNodalArrayPure_dual_dualNodalArray_step {σ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ}
    {s : IRElemStep 𝒜} {F : 𝒜 → PSL(2, ℝ)} {Φ : 𝒜 → RectCorner → PSL(2, ℝ)}
    (hall : IsAllowedIRStep σ stat s) (hΦ : IsNodalArray σ stat ν F Φ) :
    stepNodalArrayPure s.dual (dualNodalArray (stepNodalArrayPure s Φ)) = dualNodalArray Φ := by
  rw [hΦ.stepNodalArrayPure_eq s, stepNodalArrayPure_def]
  exact stepNodalArray_dual_dualNodalArray_step hall hΦ

section CommutingTheorems
variable [Fintype 𝒜] {σ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ} {s : IRElemStep 𝒜}

/-- Constructive `nodalArray` corollary of time-reversing nodal symmetry. -/
theorem stepNodalArray_dual_dualNodalArray_nodalArray_step {F : 𝒜 → PSL(2, ℝ)}
    (hspec : IsSpecialRotationalScheme σ stat) (hall : IsAllowedIRStep σ stat s)
    (hcomm : IsCommutingCollection σ stat ν F) :
    stepNodalArray s.dual
      (dualCommutingCollection (applyIRStep s σ) stat ν (stepCommutingCollection s F))
      (dualNodalArray (nodalArray (applyIRStep s σ) stat ν (stepCommutingCollection s F))) =
      dualNodalArray (nodalArray σ stat ν F) := by
  have hΦ := isNodalArray_nodalArray hspec hcomm
  rw [nodalArray_stepCommutingCollection hspec hall hcomm,
    dualCommutingCollection_eq_of_isNodalArray (hspec.applyIRStep hall) (hΦ.step hall)]
  exact stepNodalArray_dual_dualNodalArray_step hall hΦ
/-- Forward symmetry $\Pi^*\mathcal{I}\Pi\mathbf{F} = \mathcal{I}\mathbf{F}$ on commuting
collections. -/
theorem stepCommutingCollection_dual_dualCommutingCollection_step {F : 𝒜 → PSL(2, ℝ)}
    (hspec : IsSpecialRotationalScheme σ stat) (hall : IsAllowedIRStep σ stat s)
    (hcomm : IsCommutingCollection σ stat ν F) :
    stepCommutingCollection s.dual
      (dualCommutingCollection (applyIRStep s σ) stat ν (stepCommutingCollection s F)) =
      dualCommutingCollection σ stat ν F := by
  let σ' := applyIRStep s σ; let F' := stepCommutingCollection s F
  have hΦ := isNodalArray_nodalArray hspec hcomm; have hΦ' := hΦ.step hall
  have hdu := dualCommutingCollection_eq_of_isNodalArray (hspec.applyIRStep hall) hΦ'
  have hΨ₁ : IsNodalArray (dualIRScheme σ) stat ν
      (stepCommutingCollection s.dual (dualCommutingCollection σ' stat ν F'))
      (stepNodalArray s.dual (dualCommutingCollection σ' stat ν F')
        (dualNodalArray (stepNodalArray s F (nodalArray σ stat ν F)))) := by
    rw [hdu]; have hstep := hΦ'.dual.step (hall.dual_dualIRScheme_applyIRStep hspec)
    rwa [applyIRStep_dual_dualIRScheme_applyIRStep] at hstep
  rw [← hΨ₁.collectionOfNodalArray_eq, hdu, stepNodalArray_dual_dualNodalArray_step hall hΦ,
    dualCommutingCollection_def]
/-- Two-step-allowedness form of $\Pi^*\mathcal{I}\Pi\mathbf{F} = \mathcal{I}\mathbf{F}$. -/
theorem stepCommutingCollection_dual_dualCommutingCollection_step_of_allowed_and_dual
    {F : 𝒜 → PSL(2, ℝ)} (hspec : IsSpecialRotationalScheme σ stat)
    (hall : IsAllowedIRStep σ stat s ∧ IsAllowedIRStep (dualIRScheme (applyIRStep s σ)) stat s.dual)
    (hcomm : IsCommutingCollection σ stat ν F) :
    stepCommutingCollection s.dual
      (dualCommutingCollection (applyIRStep s σ) stat ν (stepCommutingCollection s F)) =
      dualCommutingCollection σ stat ν F :=
  stepCommutingCollection_dual_dualCommutingCollection_step hspec hall.1 hcomm

private lemma invStepCommutingCollection_commuting_and_eq_dual {F' : 𝒜 → PSL(2, ℝ)}
    (hspec : IsSpecialRotationalScheme σ stat) (hall : IsAllowedIRStep σ stat s)
    (hcomm' : IsCommutingCollection (applyIRStep s σ) stat ν F') :
    IsCommutingCollection σ stat ν (invStepCommutingCollection s F') ∧
      invStepCommutingCollection s F' = dualCommutingCollection (dualIRScheme σ) stat ν
        (stepCommutingCollection s.dual (dualCommutingCollection (applyIRStep s σ) stat ν F')) := by
  let σ' := applyIRStep s σ; have hspec' := hspec.applyIRStep hall
  let F'd := dualCommutingCollection σ' stat ν F'; let Gd := stepCommutingCollection s.dual F'd
  have hGd : IsCommutingCollection (dualIRScheme σ) stat ν Gd := by
    have h := (isCommutingCollection_dualCommutingCollection hspec' hcomm').step hspec'.dual
      (hall.dual_dualIRScheme_applyIRStep hspec)
    rwa [applyIRStep_dual_dualIRScheme_applyIRStep] at h
  let F₀ := dualCommutingCollection (dualIRScheme σ) stat ν Gd
  have hF₀ : IsCommutingCollection σ stat ν F₀ := by
    simpa [dualIRScheme_dualIRScheme] using
      isCommutingCollection_dualCommutingCollection hspec.dual hGd
  have hdual_F₀ : dualCommutingCollection σ stat ν F₀ = Gd := by
    simpa [dualIRScheme_dualIRScheme] using
      dualCommutingCollection_dualCommutingCollection hspec.dual hGd
  have hfwd := stepCommutingCollection_dual_dualCommutingCollection_step hspec hall hF₀
  rw [hdual_F₀] at hfwd
  have heq_dual : dualCommutingCollection σ' stat ν (stepCommutingCollection s F₀) = F'd := by
    simpa [Gd] using congrArg (invStepCommutingCollection s.dual) hfwd
  have heq_step : stepCommutingCollection s F₀ = F' := by
    have h := congrArg (dualCommutingCollection (dualIRScheme σ') stat ν) heq_dual
    rwa [dualCommutingCollection_dualCommutingCollection hspec' (hF₀.step hspec hall),
      dualCommutingCollection_dualCommutingCollection hspec' hcomm'] at h
  have hF₀_eq : invStepCommutingCollection s F' = F₀ := by
    rw [← heq_step, invStepCommutingCollection_stepCommutingCollection]
  exact ⟨hF₀_eq ▸ hF₀, hF₀_eq⟩

/-- Inverse commuting-collection induction along an allowed step `s`. -/
theorem isCommutingCollection_invStepCommutingCollection {F' : 𝒜 → PSL(2, ℝ)}
    (hspec : IsSpecialRotationalScheme σ stat) (hall : IsAllowedIRStep σ stat s)
    (hcomm' : IsCommutingCollection (applyIRStep s σ) stat ν F') :
    IsCommutingCollection σ stat ν (invStepCommutingCollection s F') :=
  (invStepCommutingCollection_commuting_and_eq_dual hspec hall hcomm').1
/-- `F'` commutes on `applyIRStep s σ` iff `invStepCommutingCollection s F'` commutes on `σ`. -/
theorem isCommutingCollection_applyIRStep_iff {F' : 𝒜 → PSL(2, ℝ)}
    (hspec : IsSpecialRotationalScheme σ stat) (hall : IsAllowedIRStep σ stat s) :
    IsCommutingCollection (applyIRStep s σ) stat ν F' ↔
      IsCommutingCollection σ stat ν (invStepCommutingCollection s F') :=
  ⟨isCommutingCollection_invStepCommutingCollection hspec hall,
    fun h ↦ by simpa using h.step hspec hall⟩
/-- Bijective equivalence on commuting collections induced by an allowed step `s`. -/
@[expose] noncomputable def commutingCollectionStepEquiv
    (hspec : IsSpecialRotationalScheme σ stat) (hall : IsAllowedIRStep σ stat s) (ν : 𝒜 → ℝ) :
    { F : 𝒜 → PSL(2, ℝ) // IsCommutingCollection σ stat ν F } ≃
      { F' : 𝒜 → PSL(2, ℝ) // IsCommutingCollection (applyIRStep s σ) stat ν F' } where
  toFun F := ⟨stepCommutingCollection s F.1, F.2.step hspec hall⟩
  invFun F' := ⟨invStepCommutingCollection s F'.1,
    isCommutingCollection_invStepCommutingCollection hspec hall F'.2⟩
  left_inv F := Subtype.ext (invStepCommutingCollection_stepCommutingCollection s F.1)
  right_inv F' := Subtype.ext (stepCommutingCollection_invStepCommutingCollection s F'.1)

/-- Inverse symmetry $\Pi^{-1} = \mathcal{I}\Pi^*\mathcal{I}$ on commuting collections. -/
theorem invStepCommutingCollection_eq_dual_step_dual {F' : 𝒜 → PSL(2, ℝ)}
    (hspec : IsSpecialRotationalScheme σ stat) (hall : IsAllowedIRStep σ stat s)
    (hcomm' : IsCommutingCollection (applyIRStep s σ) stat ν F') :
    invStepCommutingCollection s F' = dualCommutingCollection (dualIRScheme σ) stat ν
      (stepCommutingCollection s.dual (dualCommutingCollection (applyIRStep s σ) stat ν F')) :=
  (invStepCommutingCollection_commuting_and_eq_dual hspec hall hcomm').2
/-- Inverse `rb` time-reversing symmetry on commuting collections. -/
theorem invStepCommutingCollection_rb_eq_dual {α β : 𝒜} (hne : α ≠ β) {F' : 𝒜 → PSL(2, ℝ)}
    (hspec : IsSpecialRotationalScheme σ stat) (hall : IsAllowedIRStep σ stat ⟨.rb, α, β, hne⟩)
    (hcomm' : IsCommutingCollection (applyIRStep ⟨.rb, α, β, hne⟩ σ) stat ν F') :
    invStepCommutingCollection ⟨.rb, α, β, hne⟩ F' = dualCommutingCollection (dualIRScheme σ) stat ν
      (stepCommutingCollection ⟨.rb, β, α, hne.symm⟩
        (dualCommutingCollection (applyIRStep ⟨.rb, α, β, hne⟩ σ) stat ν F')) :=
  invStepCommutingCollection_eq_dual_step_dual hspec hall hcomm'
/-- Inverse `re` time-reversing symmetry on commuting collections. -/
theorem invStepCommutingCollection_re_eq_dual {α β : 𝒜} (hne : α ≠ β) {F' : 𝒜 → PSL(2, ℝ)}
    (hspec : IsSpecialRotationalScheme σ stat) (hall : IsAllowedIRStep σ stat ⟨.re, α, β, hne⟩)
    (hcomm' : IsCommutingCollection (applyIRStep ⟨.re, α, β, hne⟩ σ) stat ν F') :
    invStepCommutingCollection ⟨.re, α, β, hne⟩ F' = dualCommutingCollection (dualIRScheme σ) stat ν
      (stepCommutingCollection ⟨.lb, α, β, hne⟩
        (dualCommutingCollection (applyIRStep ⟨.re, α, β, hne⟩ σ) stat ν F')) :=
  invStepCommutingCollection_eq_dual_step_dual hspec hall hcomm'
/-- Inverse `lb` time-reversing symmetry on commuting collections. -/
theorem invStepCommutingCollection_lb_eq_dual {α β : 𝒜} (hne : α ≠ β) {F' : 𝒜 → PSL(2, ℝ)}
    (hspec : IsSpecialRotationalScheme σ stat) (hall : IsAllowedIRStep σ stat ⟨.lb, α, β, hne⟩)
    (hcomm' : IsCommutingCollection (applyIRStep ⟨.lb, α, β, hne⟩ σ) stat ν F') :
    invStepCommutingCollection ⟨.lb, α, β, hne⟩ F' = dualCommutingCollection (dualIRScheme σ) stat ν
      (stepCommutingCollection ⟨.re, α, β, hne⟩
        (dualCommutingCollection (applyIRStep ⟨.lb, α, β, hne⟩ σ) stat ν F')) :=
  invStepCommutingCollection_eq_dual_step_dual hspec hall hcomm'
/-- Inverse `le` time-reversing symmetry on commuting collections. -/
theorem invStepCommutingCollection_le_eq_dual {α β : 𝒜} (hne : α ≠ β) {F' : 𝒜 → PSL(2, ℝ)}
    (hspec : IsSpecialRotationalScheme σ stat) (hall : IsAllowedIRStep σ stat ⟨.le, α, β, hne⟩)
    (hcomm' : IsCommutingCollection (applyIRStep ⟨.le, α, β, hne⟩ σ) stat ν F') :
    invStepCommutingCollection ⟨.le, α, β, hne⟩ F' = dualCommutingCollection (dualIRScheme σ) stat ν
      (stepCommutingCollection ⟨.le, β, α, hne.symm⟩
        (dualCommutingCollection (applyIRStep ⟨.le, α, β, hne⟩ σ) stat ν F')) :=
  invStepCommutingCollection_eq_dual_step_dual hspec hall hcomm'
end CommutingTheorems
end TimeReversal

/-! ### 4. Concrete $N = 2$ multi-break non-affine non-vacuity witness -/
section Witness
/-- Concrete right-beginning cropping step $\Pi_{0,3}^{\mathrm{rb}}$ on `Fin 4`. -/
@[expose] def fin4WitnessRBStep : IRElemStep (Fin 4) := ⟨.rb, 0, 3, by decide⟩
private def fin4WitnessSteppedEndpoints : IRLabel (Fin 4) → ℝ
  | (0, .b) | (1, .b) | (0, .e) => 0 | (2, .b) => -1 | (3, .b) => -2
  | (1, .e) | (3, .e) => 2 | (2, .e) => 3

/-- `fin4WitnessRBStep` moves `fin4SpecialScheme` nontrivially (`applyIRStep s σ ≠ σ`). -/
theorem applyIRStep_fin4WitnessRBStep_ne :
    applyIRStep fin4WitnessRBStep fin4SpecialScheme ≠ fin4SpecialScheme := by
  have hdef : IsDefinedIRStep fin4WitnessRBStep fin4SpecialScheme := rfl
  rw [ne_eq, applyIRStep_eq_self_iff hdef]; decide
/-- `fin4WitnessRBStep` is an allowed elementary step for `(fin4SpecialScheme, {0, 1})`. -/
theorem isAllowedIRStep_fin4WitnessRBStep :
    IsAllowedIRStep fin4SpecialScheme ({0, 1} : Set (Fin 4)) fin4WitnessRBStep := by
  refine ⟨rfl, isProhibitedStep_rb _ (by decide), ?_⟩; rw [isRuiningPositivityStep_iff, not_not]
  refine ⟨fin4WitnessSteppedEndpoints, fun α ↦ ?_, fun α ↦ ?_⟩ <;>
    simp only [fin4WitnessRBStep, applyIRStep_rb_eq_swap_mul_swap, ireLength_def] <;> fin_cases α
  · change (2 : ℝ) - 0 = 0 - -2; norm_num
  · change (3 : ℝ) - 0 = 2 - -1; norm_num
  · change (0 : ℝ) - -1 = 3 - 2; norm_num
  · change (0 : ℝ) - -2 = 2 - 0; norm_num
  · change (0 : ℝ) < 2 - 0; norm_num
  · change (0 : ℝ) < 3 - 0; norm_num
  · change (0 : ℝ) < 0 - -1; norm_num
  · change (0 : ℝ) < 0 - -2; norm_num
/-- Joint non-affine multi-break $N = 2$ instantiation of nodal induction and time-reversal. -/
theorem fin4Witness_timeReversal :
    IsSpecialRotationalScheme fin4SpecialScheme ({0, 1} : Set (Fin 4)) ∧
    IsAllowedIRStep fin4SpecialScheme ({0, 1} : Set (Fin 4)) fin4WitnessRBStep ∧
    applyIRStep fin4WitnessRBStep fin4SpecialScheme ≠ fin4SpecialScheme ∧
    (∀ i : Fin 4, fin4WitnessCollection i • (∞ : OnePoint ℝ) ≠ ∞) ∧
    fin4WitnessBreaks 0 ≠ fin4WitnessBreaks 1 ∧
    stepCommutingCollection fin4WitnessRBStep.dual
      (dualCommutingCollection (applyIRStep fin4WitnessRBStep fin4SpecialScheme)
        ({0, 1} : Set (Fin 4)) fin4WitnessBreaks
        (stepCommutingCollection fin4WitnessRBStep fin4WitnessCollection)) =
      dualCommutingCollection fin4SpecialScheme ({0, 1} : Set (Fin 4)) fin4WitnessBreaks
        fin4WitnessCollection ∧
    invStepCommutingCollection fin4WitnessRBStep
      (stepCommutingCollection fin4WitnessRBStep fin4WitnessCollection) =
      dualCommutingCollection (dualIRScheme fin4SpecialScheme) ({0, 1} : Set (Fin 4))
        fin4WitnessBreaks
        (stepCommutingCollection ⟨.rb, 3, 0, by decide⟩
          (dualCommutingCollection (applyIRStep fin4WitnessRBStep fin4SpecialScheme)
            ({0, 1} : Set (Fin 4)) fin4WitnessBreaks
            (stepCommutingCollection fin4WitnessRBStep fin4WitnessCollection))) := by
  have hspec := isSpecialRotationalScheme_fin4SpecialScheme
  have hall := isAllowedIRStep_fin4WitnessRBStep
  have hcomm := isCommutingCollection_fin4WitnessCollection
  exact ⟨hspec, hall, applyIRStep_fin4WitnessRBStep_ne, fin4WitnessCollection_nonAffine,
    by change (2 : ℝ) ≠ 8; norm_num,
    stepCommutingCollection_dual_dualCommutingCollection_step hspec hall hcomm,
    invStepCommutingCollection_rb_eq_dual (by decide) hspec hall (hcomm.step hspec hall)⟩
end Witness
end Papers.arxiv_2609_40261
end
