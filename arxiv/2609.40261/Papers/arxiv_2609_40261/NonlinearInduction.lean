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

public import Papers.arxiv_2609_40261.NonlinearIRE

import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Perm.Basic

/-!
# Elementary Induction Steps on Nonlinear Positive IREs

This module formalizes the endpoint and branch updates of elementary Rauzy--Veech--Teplinsky
induction steps on nonlinear positive interval rearrangement ensembles and proves preservation of
nonlinear positivity and two-arc cycle structure under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_40261.stepNonlinearEndpoints`,
  `Papers.arxiv_2609_40261.stepNonlinearFuncs`,
  `Papers.arxiv_2609_40261.IsNonlinearPositiveIRE.step`
* `Papers.arxiv_2609_40261.movedIRLabel`, `Papers.arxiv_2609_40261.stepCycleEquiv`,
  `Papers.arxiv_2609_40261.isTwoArcIRScheme_applyIRStep_of_isApplicable`

## Source correspondence

* `arXiv:2609.40261`, `LF_eng.tex`: Subsection 2.3
  (`\label{subsect:induction}`, lines 236--276).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_40261

open Dynamics

private lemma bijOn_crop_left {g : ℝ → ℝ} {u v c d m : ℝ} (hmono : StrictMonoOn g (Set.Ico u v))
    (hbij : Set.BijOn g (Set.Ico u v) (Set.Ico c d)) (hm : m ∈ Set.Ioo u v) :
    Set.BijOn g (Set.Ico u m) (Set.Ico c (g m)) :=
  have hm' : m ∈ Set.Ico u v := ⟨hm.1.le, hm.2⟩
  ⟨fun _ ht ↦ ⟨(hbij.mapsTo ⟨ht.1, lt_trans ht.2 hm.2⟩).1,
      hmono ⟨ht.1, lt_trans ht.2 hm.2⟩ hm' ht.2⟩,
    (hmono.mono (Set.Ico_subset_Ico_right hm.2.le)).injOn, fun _ hy ↦
      let ⟨t, ht, hgt⟩ := hbij.surjOn ⟨hy.1, lt_trans hy.2 (hbij.mapsTo hm').2⟩
      ⟨t, ⟨ht.1, lt_of_not_ge fun hmt ↦ not_le_of_gt hy.2
        (hgt ▸ hmono.monotoneOn hm' ht hmt)⟩, hgt⟩⟩

private lemma bijOn_crop_right {g : ℝ → ℝ} {u v c d m : ℝ} (hmono : StrictMonoOn g (Set.Ico u v))
    (hbij : Set.BijOn g (Set.Ico u v) (Set.Ico c d)) (hm : m ∈ Set.Ioo u v) :
    Set.BijOn g (Set.Ico m v) (Set.Ico (g m) d) :=
  have hm' : m ∈ Set.Ico u v := ⟨hm.1.le, hm.2⟩
  ⟨fun _ ht ↦ ⟨hmono.monotoneOn hm' ⟨(lt_of_lt_of_le hm.1 ht.1).le, ht.2⟩ ht.1,
      (hbij.mapsTo ⟨(lt_of_lt_of_le hm.1 ht.1).le, ht.2⟩).2⟩,
    (hmono.mono (Set.Ico_subset_Ico_left hm.1.le)).injOn, fun _ hy ↦
      let ⟨t, ht, hgt⟩ := hbij.surjOn ⟨le_trans (hbij.mapsTo hm').1 hy.1, hy.2⟩
      ⟨t, ⟨le_of_not_gt fun htm ↦ not_lt_of_ge hy.1 (hgt ▸ hmono ht hm' htm), ht.2⟩, hgt⟩⟩


/-! ### 3. Elementary induction steps on nonlinear positive IREs -/

section NonlinearInduction
variable {𝒜 : Type*}

/-- Updated endpoint vector `x'` after applying an elementary induction step `s` to `(σ, x, f)`. -/
@[expose] noncomputable def stepNonlinearEndpoints (s : IRElemStep 𝒜) (σ : IRScheme 𝒜)
    (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) (ξ : IRLabel 𝒜) : ℝ :=
  match s.kind with
  | .rb => @ite _ (ξ = (s.β, .e)) (Classical.propDecidable _) (x (s.α, .e))
      (@ite _ (ξ = (s.α, .e)) (Classical.propDecidable _) (f s.α (x (σ (s.β, .e)))) (x ξ))
  | .re => @ite _ (ξ = (s.β, .e)) (Classical.propDecidable _) (x (s.α, .b))
      (@ite _ (ξ = (s.α, .b)) (Classical.propDecidable _)
        (invBranchOn σ x f s.β (x (s.α, .b))) (x ξ))
  | .lb => @ite _ (ξ = (s.α, .b)) (Classical.propDecidable _) (x (s.β, .e))
      (@ite _ (ξ = (s.β, .e)) (Classical.propDecidable _) (f s.α (x (s.β, .e))) (x ξ))
  | .le => @ite _ (ξ = (s.α, .b)) (Classical.propDecidable _) (x (s.β, .b))
      (@ite _ (ξ = (s.β, .b)) (Classical.propDecidable _)
        (invBranchOn σ x f s.β (x (σ (s.α, .b)))) (x ξ))
theorem stepNonlinearEndpoints_rb {α β : 𝒜} (hne : α ≠ β) (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ)
    (f : 𝒜 → ℝ → ℝ) (ξ : IRLabel 𝒜) : stepNonlinearEndpoints ⟨.rb, α, β, hne⟩ σ x f ξ =
      @ite _ (ξ = (β, .e)) (Classical.propDecidable _) (x (α, .e))
        (@ite _ (ξ = (α, .e)) (Classical.propDecidable _) (f α (x (σ (β, .e)))) (x ξ)) := rfl
theorem stepNonlinearEndpoints_re {α β : 𝒜} (hne : α ≠ β) (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ)
    (f : 𝒜 → ℝ → ℝ) (ξ : IRLabel 𝒜) : stepNonlinearEndpoints ⟨.re, α, β, hne⟩ σ x f ξ =
      @ite _ (ξ = (β, .e)) (Classical.propDecidable _) (x (α, .b))
        (@ite _ (ξ = (α, .b)) (Classical.propDecidable _)
          (invBranchOn σ x f β (x (α, .b))) (x ξ)) := rfl
theorem stepNonlinearEndpoints_lb {α β : 𝒜} (hne : α ≠ β) (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ)
    (f : 𝒜 → ℝ → ℝ) (ξ : IRLabel 𝒜) : stepNonlinearEndpoints ⟨.lb, α, β, hne⟩ σ x f ξ =
      @ite _ (ξ = (α, .b)) (Classical.propDecidable _) (x (β, .e))
        (@ite _ (ξ = (β, .e)) (Classical.propDecidable _) (f α (x (β, .e))) (x ξ)) := rfl
theorem stepNonlinearEndpoints_le {α β : 𝒜} (hne : α ≠ β) (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ)
    (f : 𝒜 → ℝ → ℝ) (ξ : IRLabel 𝒜) : stepNonlinearEndpoints ⟨.le, α, β, hne⟩ σ x f ξ =
      @ite _ (ξ = (α, .b)) (Classical.propDecidable _) (x (β, .b))
        (@ite _ (ξ = (β, .b)) (Classical.propDecidable _)
          (invBranchOn σ x f β (x (σ (α, .b)))) (x ξ)) := rfl

/-- Updated branch functions `f'` after applying an elementary induction step `s` to `f`. -/
@[expose] noncomputable def stepNonlinearFuncs (s : IRElemStep 𝒜) (f : 𝒜 → ℝ → ℝ) (ξ : 𝒜) :
    ℝ → ℝ :=
  match s.kind with
  | .rb | .lb => @ite _ (ξ = s.β) (Classical.propDecidable _) (f s.α ∘ f s.β) (f ξ)
  | .re | .le => @ite _ (ξ = s.α) (Classical.propDecidable _) (f s.α ∘ f s.β) (f ξ)
theorem stepNonlinearFuncs_rb {α β : 𝒜} (hne : α ≠ β) (f : 𝒜 → ℝ → ℝ) (ξ : 𝒜) :
    stepNonlinearFuncs ⟨.rb, α, β, hne⟩ f ξ =
      @ite _ (ξ = β) (Classical.propDecidable _) (f α ∘ f β) (f ξ) := rfl
theorem stepNonlinearFuncs_re {α β : 𝒜} (hne : α ≠ β) (f : 𝒜 → ℝ → ℝ) (ξ : 𝒜) :
    stepNonlinearFuncs ⟨.re, α, β, hne⟩ f ξ =
      @ite _ (ξ = α) (Classical.propDecidable _) (f α ∘ f β) (f ξ) := rfl
theorem stepNonlinearFuncs_lb {α β : 𝒜} (hne : α ≠ β) (f : 𝒜 → ℝ → ℝ) (ξ : 𝒜) :
    stepNonlinearFuncs ⟨.lb, α, β, hne⟩ f ξ =
      @ite _ (ξ = β) (Classical.propDecidable _) (f α ∘ f β) (f ξ) := rfl
theorem stepNonlinearFuncs_le {α β : 𝒜} (hne : α ≠ β) (f : 𝒜 → ℝ → ℝ) (ξ : 𝒜) :
    stepNonlinearFuncs ⟨.le, α, β, hne⟩ f ξ =
      @ite _ (ξ = α) (Classical.propDecidable _) (f α ∘ f β) (f ξ) := rfl

private lemma branch_crop_left {g : ℝ → ℝ} {u v c d m : ℝ}
    (h : ContinuousOn g (Set.Ico u v) ∧ StrictMonoOn g (Set.Ico u v) ∧
      Set.BijOn g (Set.Ico u v) (Set.Ico c d)) (hm : m ∈ Set.Ioo u v) :
    ContinuousOn g (Set.Ico u m) ∧ StrictMonoOn g (Set.Ico u m) ∧
      Set.BijOn g (Set.Ico u m) (Set.Ico c (g m)) :=
  ⟨h.1.mono (Set.Ico_subset_Ico_right hm.2.le), h.2.1.mono (Set.Ico_subset_Ico_right hm.2.le),
    bijOn_crop_left h.2.1 h.2.2 hm⟩
private lemma branch_crop_right {g : ℝ → ℝ} {u v c d m : ℝ}
    (h : ContinuousOn g (Set.Ico u v) ∧ StrictMonoOn g (Set.Ico u v) ∧
      Set.BijOn g (Set.Ico u v) (Set.Ico c d)) (hm : m ∈ Set.Ioo u v) :
    ContinuousOn g (Set.Ico m v) ∧ StrictMonoOn g (Set.Ico m v) ∧
      Set.BijOn g (Set.Ico m v) (Set.Ico (g m) d) :=
  ⟨h.1.mono (Set.Ico_subset_Ico_left hm.1.le), h.2.1.mono (Set.Ico_subset_Ico_left hm.1.le),
    bijOn_crop_right h.2.1 h.2.2 hm⟩
private lemma step_comp_branch {g₁ g₂ : ℝ → ℝ} {u₁ v₁ u₂ v₂ u₃ v₃ : ℝ}
    (h₁ : ContinuousOn g₁ (Set.Ico u₁ v₁) ∧ StrictMonoOn g₁ (Set.Ico u₁ v₁) ∧
      Set.BijOn g₁ (Set.Ico u₁ v₁) (Set.Ico u₂ v₂))
    (h₂ : ContinuousOn g₂ (Set.Ico u₂ v₂) ∧ StrictMonoOn g₂ (Set.Ico u₂ v₂) ∧
      Set.BijOn g₂ (Set.Ico u₂ v₂) (Set.Ico u₃ v₃)) :
    ContinuousOn (g₂ ∘ g₁) (Set.Ico u₁ v₁) ∧ StrictMonoOn (g₂ ∘ g₁) (Set.Ico u₁ v₁) ∧
      Set.BijOn (g₂ ∘ g₁) (Set.Ico u₁ v₁) (Set.Ico u₃ v₃) :=
  ⟨h₂.1.comp h₁.1 h₁.2.2.mapsTo, h₂.2.1.comp h₁.2.1 h₁.2.2.mapsTo, h₂.2.2.comp h₁.2.2⟩

private lemma stepEndpoints_apply_swap [DecidableEq 𝒜] {σ : IRScheme 𝒜} {x x' : IRLabel 𝒜 → ℝ}
    {src tgt srcImg tgtImg : IRLabel 𝒜} {mid : ℝ} (hsrc_ne : src ≠ tgt) (himg_ne : srcImg ≠ tgtImg)
    (hdef : σ src = srcImg) (hx'_srcImg : x' srcImg = x tgtImg) (hx'_tgtImg : x' tgtImg = mid)
    (hx'_other : ∀ η : IRLabel 𝒜, η ≠ srcImg → η ≠ tgtImg → x' η = x η) (ξ : IRLabel 𝒜) :
    x' ((Equiv.swap srcImg tgtImg * σ * Equiv.swap src tgt) ξ) =
      if ξ = tgt then mid else if ξ = src then x (σ tgt) else x (σ ξ) := by
  have hsL (η : IRLabel 𝒜) : x' (Equiv.swap srcImg tgtImg η) = if η = srcImg then mid else x η := by
    by_cases h1 : η = srcImg <;> [simp [h1, hx'_tgtImg]; skip]
    by_cases h2 : η = tgtImg <;> [simp [h2, himg_ne.symm, hx'_srcImg];
      simp [h1, Equiv.swap_apply_of_ne_of_ne h1 h2, hx'_other η h1 h2]]
  simp only [Equiv.Perm.mul_apply, hsL]; by_cases h1 : ξ = tgt <;> [simp [h1, hdef]; skip]
  by_cases h2 : ξ = src <;> [simp [h2, hsrc_ne,
    show σ tgt ≠ srcImg from fun hc ↦ hsrc_ne.symm (σ.injective (hc.trans hdef.symm))];
    simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h2 h1,
      show σ ξ ≠ srcImg from fun hc ↦ h2 (σ.injective (hc.trans hdef.symm))]]

/-- Coordinate evaluation of `stepNonlinearEndpoints` for `rb` steps. -/
theorem step_eval_rb [DecidableEq 𝒜] {α β : 𝒜} (hne : α ≠ β) {σ : IRScheme 𝒜}
    (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) (hdef : σ (α, .b) = (β, .e)) (γ : 𝒜) :
    let s : IRElemStep 𝒜 := ⟨.rb, α, β, hne⟩
    stepNonlinearEndpoints s σ x f (γ, .b) = x (γ, .b) ∧
      stepNonlinearEndpoints s σ x f (applyIRStep s σ (γ, .b)) =
        (if γ = α then x (σ (β, .e)) else x (σ (γ, .b))) ∧
      stepNonlinearEndpoints s σ x f (applyIRStep s σ (γ, .e)) =
        (if γ = β then f α (x (σ (β, .e))) else x (σ (γ, .e))) ∧
      stepNonlinearEndpoints s σ x f (γ, .e) =
        (if γ = β then x (α, .e) else if γ = α then f α (x (σ (β, .e))) else x (γ, .e)) := by
  dsimp only; rw [applyIRStep_rb_eq_swap_mul_swap]
  let x' := stepNonlinearEndpoints ⟨.rb, α, β, hne⟩ σ x f
  have hsw := stepEndpoints_apply_swap (x := x) (x' := x') (by simp : (α, IRSide.b) ≠ (β, .e))
    (by simp [hne.symm] : (β, IRSide.e) ≠ (α, .e)) hdef (by simp [x', stepNonlinearEndpoints_rb])
    (by simp [x', stepNonlinearEndpoints_rb, hne] : x' (α, .e) = f α (x (σ (β, .e))))
    fun η h1 h2 ↦ by simp [x', stepNonlinearEndpoints_rb, h1, h2]
  change x' _ = _ ∧ x' _ = _ ∧ x' _ = _ ∧ x' _ = _; rw [hsw (γ, .b), hsw (γ, .e)]
  by_cases h1 : γ = α <;> by_cases h2 : γ = β <;> simp [x', stepNonlinearEndpoints_rb, h1, h2]
/-- Coordinate evaluation of `stepNonlinearEndpoints` for `re` steps. -/
theorem step_eval_re [DecidableEq 𝒜] {α β : 𝒜} (hne : α ≠ β) {σ : IRScheme 𝒜}
    (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) (hdef : σ (α, .b) = (β, .e)) (γ : 𝒜) :
    let s : IRElemStep 𝒜 := ⟨.re, α, β, hne⟩
    stepNonlinearEndpoints s σ x f (γ, .b) =
        (if γ = α then invBranchOn σ x f β (x (α, .b)) else x (γ, .b)) ∧
      stepNonlinearEndpoints s σ x f (applyIRStep s σ (γ, .b)) =
        (if γ = β then invBranchOn σ x f β (x (α, .b))
          else if γ = α then x (σ (β, .b)) else x (σ (γ, .b))) ∧
      stepNonlinearEndpoints s σ x f (applyIRStep s σ (γ, .e)) = x (σ (γ, .e)) ∧
      stepNonlinearEndpoints s σ x f (γ, .e) = (if γ = β then x (α, .b) else x (γ, .e)) := by
  dsimp only; rw [applyIRStep_re_eq_swap_mul_swap]
  let x' := stepNonlinearEndpoints ⟨.re, α, β, hne⟩ σ x f
  have hsw := stepEndpoints_apply_swap (x := x) (x' := x') (by simp [hne] : (α, IRSide.b) ≠ (β, .b))
    (by simp : (β, IRSide.e) ≠ (α, .b)) hdef (by simp [x', stepNonlinearEndpoints_re])
    (by simp [x', stepNonlinearEndpoints_re] : x' (α, .b) = invBranchOn σ x f β (x (α, .b)))
    fun η h1 h2 ↦ by simp [x', stepNonlinearEndpoints_re, h1, h2]
  change x' _ = _ ∧ x' _ = _ ∧ x' _ = _ ∧ x' _ = _; rw [hsw (γ, .b), hsw (γ, .e)]
  by_cases h1 : γ = α <;> by_cases h2 : γ = β <;> simp [x', stepNonlinearEndpoints_re, h1, h2]
/-- Coordinate evaluation of `stepNonlinearEndpoints` for `lb` steps. -/
theorem step_eval_lb [DecidableEq 𝒜] {α β : 𝒜} (hne : α ≠ β) {σ : IRScheme 𝒜}
    (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) (hdef : σ (β, .e) = (α, .b)) (γ : 𝒜) :
    let s : IRElemStep 𝒜 := ⟨.lb, α, β, hne⟩
    stepNonlinearEndpoints s σ x f (γ, .b) = (if γ = α then x (β, .e) else x (γ, .b)) ∧
      stepNonlinearEndpoints s σ x f (applyIRStep s σ (γ, .b)) = x (σ (γ, .b)) ∧
      stepNonlinearEndpoints s σ x f (applyIRStep s σ (γ, .e)) =
        (if γ = α then f α (x (β, .e)) else if γ = β then x (σ (α, .e)) else x (σ (γ, .e))) ∧
      stepNonlinearEndpoints s σ x f (γ, .e) =
        (if γ = β then f α (x (β, .e)) else x (γ, .e)) := by
  dsimp only; rw [applyIRStep_lb_eq_swap_mul_swap]
  let x' := stepNonlinearEndpoints ⟨.lb, α, β, hne⟩ σ x f
  have hsw := stepEndpoints_apply_swap (x := x) (x' := x')
    (by simp [hne.symm] : (β, IRSide.e) ≠ (α, .e)) (by simp : (α, IRSide.b) ≠ (β, .e)) hdef
    (by simp [x', stepNonlinearEndpoints_lb])
    (by simp [x', stepNonlinearEndpoints_lb] : x' (β, .e) = f α (x (β, .e)))
    fun η h1 h2 ↦ by simp [x', stepNonlinearEndpoints_lb, h1, h2]
  change x' _ = _ ∧ x' _ = _ ∧ x' _ = _ ∧ x' _ = _; rw [hsw (γ, .b), hsw (γ, .e)]
  by_cases h1 : γ = α <;> by_cases h2 : γ = β <;> simp [x', stepNonlinearEndpoints_lb, h1, h2]
/-- Coordinate evaluation of `stepNonlinearEndpoints` for `le` steps. -/
theorem step_eval_le [DecidableEq 𝒜] {α β : 𝒜} (hne : α ≠ β) {σ : IRScheme 𝒜}
    (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) (hdef : σ (β, .e) = (α, .b)) (γ : 𝒜) :
    let s : IRElemStep 𝒜 := ⟨.le, α, β, hne⟩
    stepNonlinearEndpoints s σ x f (γ, .b) =
        (if γ = α then x (β, .b)
          else if γ = β then invBranchOn σ x f β (x (σ (α, .b))) else x (γ, .b)) ∧
      stepNonlinearEndpoints s σ x f (applyIRStep s σ (γ, .b)) =
        (if γ = α then invBranchOn σ x f β (x (σ (α, .b))) else x (σ (γ, .b))) ∧
      stepNonlinearEndpoints s σ x f (applyIRStep s σ (γ, .e)) =
        (if γ = β then x (σ (α, .b)) else x (σ (γ, .e))) ∧
      stepNonlinearEndpoints s σ x f (γ, .e) = x (γ, .e) := by
  dsimp only; rw [applyIRStep_le_eq_swap_mul_swap]
  let x' := stepNonlinearEndpoints ⟨.le, α, β, hne⟩ σ x f
  have hsw := stepEndpoints_apply_swap (x := x) (x' := x') (by simp : (β, IRSide.e) ≠ (α, .b))
    (by simp [hne] : (α, IRSide.b) ≠ (β, .b)) hdef (by simp [x', stepNonlinearEndpoints_le])
    (by simp [x', stepNonlinearEndpoints_le, hne.symm] :
      x' (β, .b) = invBranchOn σ x f β (x (σ (α, .b))))
    fun η h1 h2 ↦ by simp [x', stepNonlinearEndpoints_le, h1, h2]
  change x' _ = _ ∧ x' _ = _ ∧ x' _ = _ ∧ x' _ = _; rw [hsw (γ, .b), hsw (γ, .e)]
  by_cases h1 : γ = α <;> by_cases h2 : γ = β <;> simp [x', stepNonlinearEndpoints_le, h1, h2]

/-- **Preservation of nonlinear positive IREs under induction:** applying any applicable elementary
step `s` to `(σ, x, f)` yields a nonlinear positive IRE. -/
theorem IsNonlinearPositiveIRE.step {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ} {f : 𝒜 → ℝ → ℝ}
    {s : IRElemStep 𝒜} (h : IsNonlinearPositiveIRE σ x f) (happ : IsApplicableIRStep s σ x) :
    IsNonlinearPositiveIRE (applyIRStep s σ) (stepNonlinearEndpoints s σ x f)
      (stepNonlinearFuncs s f) := by
  classical
  rcases s with ⟨k, α, β, hne⟩; have hαp := h.endpointPositive α; have hβp := h.endpointPositive β
  cases k with
  | rb =>
    obtain ⟨hdef, hlt⟩ := isApplicableIRStep_rb_iff hne σ x |>.mp happ
    have hm : x (σ (β, .e)) ∈ Set.Ioo (x (α, .b)) (x (σ (α, .b))) := ⟨hlt, hdef ▸ hβp.2⟩
    have hfr : f α (x (σ (β, .e))) < x (α, .e) := ((h.bijOn α).mapsTo ⟨hm.1.le, hm.2⟩).2
    have hfl : x (σ (α, .e)) < f α (x (σ (β, .e))) :=
      h.apply_left_endpoint α ▸ h.strictMonoOn α ⟨le_rfl, hαp.1⟩ ⟨hm.1.le, hm.2⟩ hm.1
    refine ⟨fun γ ↦ ?_, fun γ ↦ ?_⟩ <;> rcases step_eval_rb hne x f hdef γ with ⟨hb, hσb, hσe, he⟩
      <;> rw [hb, hσb, hσe, he]
    · by_cases hγα : γ = α <;> [simp [hγα, hne, hm.1, hfl]; by_cases hγβ : γ = β <;>
        simp [hγα, hγβ, hne.symm, hβp.1, hfr, (h.endpointPositive γ).1, (h.endpointPositive γ).2]]
    · by_cases hγβ : γ = β
      · rw [hγβ]; simp only [stepNonlinearFuncs_rb, ite_true, hne.symm, ite_false]
        exact step_comp_branch (by simpa [hdef] using h.2 β) (branch_crop_right (h.2 α) hm)
      · by_cases hγα : γ = α <;> [rw [hγα]; simpa [stepNonlinearFuncs_rb, hγβ, hγα] using h.2 γ]
        simp only [stepNonlinearFuncs_rb, hne, ite_false, ite_true]
        exact branch_crop_left (h.2 α) hm
  | re =>
    obtain ⟨hdef, hlt⟩ := isApplicableIRStep_re_iff hne σ x |>.mp happ
    have hy : x (α, .b) ∈ Set.Ioo (x (σ (β, .e))) (x (β, .e)) := ⟨hlt, hdef ▸ hαp.1⟩
    have hm := h.invBranchOn_mem_Ioo hy; have hfm := h.apply_invBranchOn ⟨hy.1.le, hy.2⟩
    refine ⟨fun γ ↦ ?_, fun γ ↦ ?_⟩ <;> rcases step_eval_re hne x f hdef γ with ⟨hb, hσb, hσe, he⟩
      <;> rw [hb, hσb, hσe, he]
    · by_cases hγα : γ = α <;> [simp [hγα, hne, hm.2, hαp.2]; by_cases hγβ : γ = β <;>
        simp [hγα, hγβ, hne.symm, hm.1, hy.1, (h.endpointPositive γ).1, (h.endpointPositive γ).2]]
    · by_cases hγα : γ = α
      · rw [hγα]; simp only [stepNonlinearFuncs_re, ite_true, hne, ite_false]
        have hcβ := branch_crop_right (h.2 β) hm; rw [hfm, ← hdef] at hcβ
        exact step_comp_branch hcβ (h.2 α)
      · by_cases hγβ : γ = β <;> [rw [hγβ]; simpa [stepNonlinearFuncs_re, hγα, hγβ] using h.2 γ]
        simp only [stepNonlinearFuncs_re, hne.symm, ite_false, ite_true]
        have hcβ := branch_crop_left (h.2 β) hm; rwa [hfm] at hcβ
  | lb =>
    obtain ⟨hdef, hlt⟩ := isApplicableIRStep_lb_iff hne σ x |>.mp happ
    have hm : x (β, .e) ∈ Set.Ioo (x (α, .b)) (x (σ (α, .b))) := ⟨hdef ▸ hβp.2, hlt⟩
    have hfr : f α (x (β, .e)) < x (α, .e) := ((h.bijOn α).mapsTo ⟨hm.1.le, hm.2⟩).2
    have hfl : x (σ (α, .e)) < f α (x (β, .e)) :=
      h.apply_left_endpoint α ▸ h.strictMonoOn α ⟨le_rfl, hαp.1⟩ ⟨hm.1.le, hm.2⟩ hm.1
    refine ⟨fun γ ↦ ?_, fun γ ↦ ?_⟩ <;> rcases step_eval_lb hne x f hdef γ with ⟨hb, hσb, hσe, he⟩
      <;> rw [hb, hσb, hσe, he]
    · by_cases hγα : γ = α <;> [simp [hγα, hne, hm.2, hfr]; by_cases hγβ : γ = β <;>
        simp [hγα, hγβ, hne.symm, hβp.1, hfl, (h.endpointPositive γ).1, (h.endpointPositive γ).2]]
    · by_cases hγβ : γ = β
      · rw [hγβ]; simp only [stepNonlinearFuncs_lb, ite_true, hne.symm, ite_false]
        exact step_comp_branch (by simpa [hdef] using h.2 β) (branch_crop_left (h.2 α) hm)
      · by_cases hγα : γ = α <;> [rw [hγα]; simpa [stepNonlinearFuncs_lb, hγβ, hγα] using h.2 γ]
        simp only [stepNonlinearFuncs_lb, hne, ite_false, ite_true]
        exact branch_crop_right (h.2 α) hm
  | le =>
    obtain ⟨hdef, hlt⟩ := isApplicableIRStep_le_iff hne σ x |>.mp happ
    have hy : x (σ (α, .b)) ∈ Set.Ioo (x (σ (β, .e))) (x (β, .e)) := ⟨hdef ▸ hαp.1, hlt⟩
    have hm := h.invBranchOn_mem_Ioo hy; have hfm := h.apply_invBranchOn ⟨hy.1.le, hy.2⟩
    refine ⟨fun γ ↦ ?_, fun γ ↦ ?_⟩ <;> rcases step_eval_le hne x f hdef γ with ⟨hb, hσb, hσe, he⟩
      <;> rw [hb, hσb, hσe, he]
    · by_cases hγα : γ = α <;> [simp [hγα, hne, hm.1, hαp.2]; by_cases hγβ : γ = β <;>
        simp [hγα, hγβ, hne.symm, hm.2, hy.2, (h.endpointPositive γ).1, (h.endpointPositive γ).2]]
    · by_cases hγα : γ = α
      · rw [hγα]; simp only [stepNonlinearFuncs_le, ite_true, hne, ite_false]
        have hcβ := branch_crop_left (h.2 β) hm; rw [hfm, hdef] at hcβ
        exact step_comp_branch hcβ (h.2 α)
      · by_cases hγβ : γ = β <;> [rw [hγβ]; simpa [stepNonlinearFuncs_le, hγα, hγβ] using h.2 γ]
        simp only [stepNonlinearFuncs_le, hne.symm, ite_false, ite_true]
        have hcβ := branch_crop_right (h.2 β) hm; rwa [hfm] at hcβ

/-- The label spliced to a new position in `σ` by an elementary induction step `s`. -/
@[expose] def movedIRLabel (s : IRElemStep 𝒜) : IRLabel 𝒜 :=
  match s.kind with | .rb | .lb => (s.β, .e) | .re | .le => (s.α, .b)
theorem movedIRLabel_def (s : IRElemStep 𝒜) :
    movedIRLabel s = match s.kind with | .rb | .lb => (s.β, .e) | .re | .le => (s.α, .b) := rfl
@[simp] theorem movedIRLabel_rb {α β : 𝒜} (h : α ≠ β) : movedIRLabel ⟨.rb, α, β, h⟩ = (β, .e) := rfl
@[simp] theorem movedIRLabel_re {α β : 𝒜} (h : α ≠ β) : movedIRLabel ⟨.re, α, β, h⟩ = (α, .b) := rfl
@[simp] theorem movedIRLabel_lb {α β : 𝒜} (h : α ≠ β) : movedIRLabel ⟨.lb, α, β, h⟩ = (β, .e) := rfl
@[simp] theorem movedIRLabel_le {α β : 𝒜} (h : α ≠ β) : movedIRLabel ⟨.le, α, β, h⟩ = (α, .b) := rfl

private lemma mk_eq_of_apply {τ : IRScheme 𝒜} {u v : IRLabel 𝒜} (h : τ u = v) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid τ) u =
      Quotient.mk (Equiv.Perm.SameCycle.setoid τ) v := Quotient.sound ⟨1, by simpa using h⟩
private lemma apply_ne_self_of_endpointPositive {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    (hx : IREEndpointPositive σ x) (l : IRLabel 𝒜) : σ l ≠ l := by
  rcases l with ⟨α, side⟩; cases side <;>
    [exact fun heq ↦ lt_irrefl _ (heq ▸ (hx α).1); exact fun heq ↦ lt_irrefl _ (heq ▸ (hx α).2)]
private noncomputable def skipLabel (m : IRLabel 𝒜) (τ : IRScheme 𝒜) (u : IRLabel 𝒜) : IRLabel 𝒜 :=
  @ite _ (τ u = m) (Classical.propDecidable _) (τ m) (τ u)

private lemma sameCycle_iff_exists_skipLabel_pow [Finite 𝒜] {τ : IRScheme 𝒜} {m : IRLabel 𝒜}
    (hm : τ m ≠ m) {u w : IRLabel 𝒜} (hu : u ≠ m) (hw : w ≠ m) :
    τ.SameCycle u w ↔ ∃ r : ℕ, (skipLabel m τ)^[r] u = w := by
  classical refine ⟨fun hsc ↦ ?_, ?_⟩
  · obtain ⟨k, -, hk⟩ := hsc.exists_pos_pow_eq_of_mem_periodicPts (τ.injective.mem_periodicPts _)
    suffices ∀ n : ℕ, ∀ a : IRLabel 𝒜, a ≠ m → (τ ^ n) a = w →
        ∃ r : ℕ, (skipLabel m τ)^[r] a = w from this k u hu hk
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a ha hna; match n with
      | 0 => exact ⟨0, by simpa using hna⟩
      | 1 => have hτa : τ a = w := by simpa using hna
             exact ⟨1, by simp [skipLabel, hτa, hw]⟩
      | n + 2 =>
        by_cases hτa : τ a = m
        · obtain ⟨r, hr⟩ := ih n (by omega) (τ m) hm
            (by simpa [pow_succ, Equiv.Perm.mul_apply, hτa] using hna)
          exact ⟨r + 1, by simp [Function.iterate_succ_apply, skipLabel, hτa, hr]⟩
        · obtain ⟨r, hr⟩ := ih (n + 1) (by omega) (τ a) hτa
            (by simpa [pow_succ, Equiv.Perm.mul_apply] using hna)
          exact ⟨r + 1, by simp [Function.iterate_succ_apply, skipLabel, hτa, hr]⟩
  · rintro ⟨r, rfl⟩; clear hw hu; induction r generalizing u with
    | zero => exact Equiv.Perm.SameCycle.refl τ u
    | succ r ih =>
      rw [Function.iterate_succ_apply]; by_cases hτu : τ u = m <;> simp only [skipLabel, hτu,
        ite_true, ite_false]
      · exact Equiv.Perm.SameCycle.trans
          ⟨2, by rw [zpow_ofNat, pow_two, Equiv.Perm.mul_apply, hτu]⟩ ih
      · exact Equiv.Perm.SameCycle.trans ⟨1, by simp⟩ ih

private lemma skipLabel_of_splice {σ σ' : IRScheme 𝒜} {m p q : IRLabel 𝒜} (hm : σ m ≠ m)
    (hpm : σ p = m) (hqm : σ q ≠ m) (h1 : σ' p = σ m) (h2 : σ' m = σ q) (h3 : σ' q = m)
    (h4 : ∀ u, u ≠ p → u ≠ q → u ≠ m → σ' u = σ u) {u : IRLabel 𝒜} (hu : u ≠ m) :
    skipLabel m σ' u = skipLabel m σ u := by
  classical
  by_cases hup : u = p <;> [simp [hup, skipLabel, h1, hm, hpm]; by_cases huq : u = q <;>
    [simp [huq, skipLabel, h3, h2, hqm]; simp [skipLabel, h4 u hup huq hu,
      show σ u ≠ m from fun hc ↦ hup (σ.injective (hc.trans hpm.symm))]]]
private lemma skipLabel_applyIRStep_eq {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    (hx : IREEndpointPositive σ x) {s : IRElemStep 𝒜} (hdef : IsDefinedIRStep s σ)
    {u : IRLabel 𝒜} (hu : u ≠ movedIRLabel s) :
    skipLabel (movedIRLabel s) (applyIRStep s σ) u = skipLabel (movedIRLabel s) σ u := by
  have hnofix := apply_ne_self_of_endpointPositive hx
  by_cases htgt : IsTargetIRStep s σ
  · rw [(applyIRStep_eq_self_iff hdef).mpr htgt]
  · rcases s with ⟨k, α, β, hne⟩; cases k
    · obtain ⟨h1, h2, h3, h4⟩ := applyIRStep_rb_ne (hne := hne) hdef htgt
      exact skipLabel_of_splice (hnofix _) hdef (by simp [hne]) h1
        (h2.trans (σ.apply_symm_apply _).symm) h3 (fun w hp hq hm ↦ h4 w hp hm hq) hu
    · obtain ⟨h1, h2, h3, h4⟩ := applyIRStep_re_ne (hne := hne) hdef htgt
      exact skipLabel_of_splice (hnofix _) (σ.apply_symm_apply _) htgt (hdef ▸ h1) h3 h2 h4 hu
    · obtain ⟨h1, h2, h3, h4⟩ := applyIRStep_lb_ne (hne := hne) hdef htgt
      exact skipLabel_of_splice (hnofix _) (σ.apply_symm_apply _) htgt (hdef ▸ h1) h3 h2 h4 hu
    · obtain ⟨h1, h2, h3, h4⟩ := applyIRStep_le_ne (hne := hne) hdef htgt
      exact skipLabel_of_splice (hnofix _) hdef (by simp [hne.symm]) h1
        (h2.trans (σ.apply_symm_apply _).symm) h3 (fun w hp hq hm ↦ h4 w hp hm hq) hu

/-- Labels distinct from `movedIRLabel s` share a cycle in `applyIRStep s σ` iff they share one in
`σ`. -/
theorem sameCycle_applyIRStep_iff_of_ne [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} {s : IRElemStep 𝒜} (hnl : IsNonlinearPositiveIRE σ x f)
    (happ : IsApplicableIRStep s σ x) {u w : IRLabel 𝒜} (hu : u ≠ movedIRLabel s)
    (hw : w ≠ movedIRLabel s) : (applyIRStep s σ).SameCycle u w ↔ σ.SameCycle u w := by
  have hm := apply_ne_self_of_endpointPositive hnl.endpointPositive (movedIRLabel s)
  have hm' := apply_ne_self_of_endpointPositive (hnl.step happ).endpointPositive (movedIRLabel s)
  rw [sameCycle_iff_exists_skipLabel_pow hm' hu hw, sameCycle_iff_exists_skipLabel_pow hm hu hw]
  have hiter : ∀ r : ℕ, ∀ a : IRLabel 𝒜, a ≠ movedIRLabel s →
      (skipLabel (movedIRLabel s) (applyIRStep s σ))^[r] a =
        (skipLabel (movedIRLabel s) σ)^[r] a ∧
        (skipLabel (movedIRLabel s) σ)^[r] a ≠ movedIRLabel s := fun r ↦ by
    induction r with
    | zero => exact fun a ha ↦ ⟨rfl, ha⟩
    | succ r ih =>
      intro a ha; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        skipLabel_applyIRStep_eq hnl.endpointPositive happ.defined ha]
      exact ih _ (by dsimp [skipLabel]; split_ifs with h <;> [exact hm; exact h])
  exact exists_congr fun r ↦ by rw [(hiter r u hu).1]

private noncomputable def unmovedRep (m : IRLabel 𝒜) (τ : IRScheme 𝒜) (u : IRLabel 𝒜) : IRLabel 𝒜 :=
  @ite _ (u = m) (Classical.propDecidable _) (τ m) u
private lemma unmovedRep_spec {m : IRLabel 𝒜} {τ : IRScheme 𝒜} (hm : τ m ≠ m) (u : IRLabel 𝒜) :
    unmovedRep m τ u ≠ m ∧ τ.SameCycle u (unmovedRep m τ u) := by
  classical dsimp [unmovedRep]; split_ifs with h <;>
    [exact ⟨hm, h ▸ ⟨1, by simp⟩⟩; exact ⟨h, Equiv.Perm.SameCycle.refl _ _⟩]

/-- Canonical cycle bijection between `applyIRStep s σ` and `σ`. -/
noncomputable def stepCycleEquiv [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} {s : IRElemStep 𝒜} (hnl : IsNonlinearPositiveIRE σ x f)
    (happ : IsApplicableIRStep s σ x) :
    Quotient (Equiv.Perm.SameCycle.setoid (applyIRStep s σ)) ≃
      Quotient (Equiv.Perm.SameCycle.setoid σ) :=
  let m := movedIRLabel s; let σ' := applyIRStep s σ
  let hr := unmovedRep_spec (apply_ne_self_of_endpointPositive hnl.endpointPositive m)
  let hr' := unmovedRep_spec (apply_ne_self_of_endpointPositive (hnl.step happ).endpointPositive m)
  { toFun := Quotient.lift (fun u ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (unmovedRep m σ' u))
      fun u₁ u₂ h12 ↦ Quotient.sound <| (sameCycle_applyIRStep_iff_of_ne hnl happ
        (hr' u₁).1 (hr' u₂).1).mp ((hr' u₁).2.symm.trans (h12.trans (hr' u₂).2))
    invFun := Quotient.lift (fun u ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid σ')
      (unmovedRep m σ u)) fun u₁ u₂ h12 ↦ Quotient.sound <| (sameCycle_applyIRStep_iff_of_ne hnl
        happ (hr u₁).1 (hr u₂).1).mpr ((hr u₁).2.symm.trans (h12.trans (hr u₂).2))
    left_inv := Quotient.ind fun u ↦ (congrArg (Quotient.mk _)
      (@ite_eq_right _ (Classical.propDecidable _) (hr' u).1 _ (σ m) (unmovedRep m σ' u))).trans
        (Quotient.sound (hr' u).2.symm)
    right_inv := Quotient.ind fun u ↦ (congrArg (Quotient.mk _)
      (@ite_eq_right _ (Classical.propDecidable _) (hr u).1 _ (σ' m) (unmovedRep m σ u))).trans
        (Quotient.sound (hr u).2.symm) }

/-- `stepCycleEquiv` preserves cycle classes of labels distinct from `movedIRLabel s`. -/
theorem stepCycleEquiv_mk_of_ne [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} {s : IRElemStep 𝒜} (hnl : IsNonlinearPositiveIRE σ x f)
    (happ : IsApplicableIRStep s σ x) {u : IRLabel 𝒜} (hu : u ≠ movedIRLabel s) :
    stepCycleEquiv hnl happ (Quotient.mk (Equiv.Perm.SameCycle.setoid (applyIRStep s σ)) u) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) u := by
  change Quotient.mk _ (unmovedRep _ _ u) = _; simp only [unmovedRep, hu, ite_false]

private lemma strictMono_seq_lt {g : ℕ → ℝ} (hg : ∀ n, g n < g (n + 1)) :
    ∀ {k : ℕ}, 0 < k → g 0 < g k
  | 1, _ => hg 0
  | k + 2, _ => lt_trans (strictMono_seq_lt hg (Nat.succ_pos k)) (hg (k + 1))
private lemma exists_transition_of_endpointPositive [Finite 𝒜] {τ : IRScheme 𝒜}
    {y : IRLabel 𝒜 → ℝ} (hy : IREEndpointPositive τ y) :
    ∀ c : Quotient (Equiv.Perm.SameCycle.setoid τ), ∃ u : IRLabel 𝒜,
      Quotient.mk (Equiv.Perm.SameCycle.setoid τ) u = c ∧ u.2 = .b ∧ (τ u).2 = .e :=
  Quotient.ind fun l₀ ↦ by
    obtain ⟨k, hkpos, hpow_k⟩ := (Equiv.Perm.SameCycle.refl τ
      l₀).exists_pos_pow_eq_of_mem_periodicPts (τ.injective.mem_periodicPts l₀)
    have hnb : ¬ ∀ i : ℕ, ((τ ^ i) l₀).2 = .b := fun hall ↦
      (strictMono_seq_lt (g := fun i ↦ y ((τ ^ i) l₀)) (fun i ↦ by
        rcases hp : (τ ^ i) l₀ with ⟨α, side⟩; have hs := hall i; rw [hp] at hs; subst hs
        simpa [pow_succ', Equiv.Perm.mul_apply, hp] using (hy α).1) hkpos).ne (by simp [hpow_k])
    have hne : ¬ ∀ i : ℕ, ((τ ^ i) l₀).2 = .e := fun hall ↦
      (strictMono_seq_lt (g := fun i ↦ -y ((τ ^ i) l₀)) (fun i ↦ neg_lt_neg <| by
        rcases hp : (τ ^ i) l₀ with ⟨α, side⟩; have hs := hall i; rw [hp] at hs; subst hs
        simpa [pow_succ', Equiv.Perm.mul_apply, hp] using (hy α).2) hkpos).ne (by simp [hpow_k])
    push Not at hnb hne; obtain ⟨i₁, hi₁⟩ := hne; obtain ⟨i₂, hi₂⟩ := hnb
    have hb₁ : ((τ ^ i₁) l₀).2 = .b := by cases h : ((τ ^ i₁) l₀).2 <;> simp_all
    have he₂ : ((τ ^ i₂) l₀).2 = .e := by cases h : ((τ ^ i₂) l₀).2 <;> simp_all
    set b₀ := (τ ^ i₁) l₀; have hsc1 : τ.SameCycle l₀ b₀ := ⟨(i₁ : ℤ), by simp [b₀]⟩
    have hsc2 : τ.SameCycle l₀ ((τ ^ i₂) l₀) := ⟨(i₂ : ℤ), by simp⟩
    obtain ⟨j, -, hj⟩ := (hsc1.symm.trans hsc2).exists_pos_pow_eq_of_mem_periodicPts
      (τ.injective.mem_periodicPts _)
    have htr : ∀ m : ℕ, ((τ ^ m) b₀).2 = .e →
        ∃ r < m, ((τ ^ r) b₀).2 = .b ∧ ((τ ^ (r + 1)) b₀).2 = .e := fun m ↦ by
      induction m with
      | zero => intro h0; rw [pow_zero, Equiv.Perm.one_apply, hb₁] at h0; cases h0
      | succ m ih => intro hm1; cases hs : ((τ ^ m) b₀).2 <;>
        [exact ⟨m, Nat.lt_succ_self m, hs, hm1⟩;
         exact let ⟨r, hr, hrb, hre⟩ := ih hs; ⟨r, Nat.lt_succ_of_lt hr, hrb, hre⟩]
    obtain ⟨r, -, hrb, hre⟩ := htr j (hj.symm ▸ he₂)
    exact ⟨(τ ^ r) b₀, Quotient.sound (hsc1.trans ⟨(r : ℤ), by simp⟩).symm, hrb,
      by rwa [pow_succ', Equiv.Perm.mul_apply] at hre⟩

private lemma step_side_facts [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    (hx : IREEndpointPositive σ x) (htwo : IsTwoArcIRScheme σ) {s : IRElemStep 𝒜}
    (happ : IsApplicableIRStep s σ x) :
    match s.kind with
    | .rb => (σ (s.β, .e)).2 = .e | .re => (σ⁻¹ (s.α, .b)).2 = .b
    | .lb => (σ⁻¹ (s.β, .e)).2 = .e | .le => (σ (s.α, .b)).2 = .b := by
  rcases s with ⟨k, α, β, hne⟩
  set c₀ := Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b); have hc₀ := htwo c₀
  cases k with
  | rb =>
    obtain ⟨hdef, hlt⟩ := isApplicableIRStep_rb_iff hne σ x |>.mp happ
    cases hs : (σ (β, .e)).2 <;> [skip; rfl]
    linarith [(cycleFirstB_le_and_apply_le_cycleRightE_of_mk_b hx hc₀ (α := α) rfl).1, congrArg x
      (show σ (β, .e) = cycleFirstB σ c₀ by
        rw [← cycleLastE_eq hc₀ (mk_eq_of_apply hdef).symm rfl hs, apply_cycleLastE])]
  | re =>
    obtain ⟨hdef, hlt⟩ := isApplicableIRStep_re_iff hne σ x |>.mp happ
    cases hs : (σ⁻¹ (α, .b)).2 <;> [rfl; linarith [
      (cycleFirstB_le_apply_and_le_cycleRightE_of_mk_e hx hc₀ (mk_eq_of_apply hdef).symm).1,
      congrArg x (cycleFirstB_eq hc₀ rfl rfl hs)]]
  | lb =>
    obtain ⟨hdef, hlt⟩ := isApplicableIRStep_lb_iff hne σ x |>.mp happ
    cases hs : (σ⁻¹ (β, .e)).2 <;> [linarith [
      (cycleFirstB_le_and_apply_le_cycleRightE_of_mk_b hx hc₀ (α := α) rfl).2,
      congrArg x (cycleRightE_eq hc₀ (mk_eq_of_apply hdef) rfl hs)]; rfl]
  | le =>
    obtain ⟨hdef, hlt⟩ := isApplicableIRStep_le_iff hne σ x |>.mp happ
    cases hs : (σ (α, .b)).2 <;> [rfl; linarith [
      (cycleFirstB_le_apply_and_le_cycleRightE_of_mk_e hx hc₀ (mk_eq_of_apply hdef)).2,
      congrArg x (show σ (α, .b) = cycleRightE σ c₀ by
        rw [← cycleLastB_eq hc₀ rfl rfl hs, cycleRightE_def])]]
private lemma card_transitions_applyIRStep [Fintype 𝒜] {σ : IRScheme 𝒜}
    {x : IRLabel 𝒜 → ℝ} {s : IRElemStep 𝒜} (hx : IREEndpointPositive σ x)
    (htwo : IsTwoArcIRScheme σ) (happ : IsApplicableIRStep s σ x) :
    (Finset.univ.filter fun u : IRLabel 𝒜 ↦ u.2 = .b ∧ (applyIRStep s σ u).2 = .e).card =
      (Finset.univ.filter fun u : IRLabel 𝒜 ↦ u.2 = .b ∧ (σ u).2 = .e).card := by
  classical
  let T (τ : IRScheme 𝒜) := Finset.univ.filter fun u : IRLabel 𝒜 ↦ u.2 = .b ∧ (τ u).2 = .e
  let Te (τ : IRScheme 𝒜) := Finset.univ.filter fun u : IRLabel 𝒜 ↦ u.2 = .e ∧ (τ u).2 = .b
  have hTe_eq_T (τ : IRScheme 𝒜) : (Te τ).card = (T τ).card := by
    rw [show Te τ = Finset.univ.filter fun u : IRLabel 𝒜 ↦ ¬ u.2 = .b ∧ (τ u).2 = .b by
          ext u; simp only [Te, Finset.mem_filter, Finset.mem_univ, true_and]; cases u.2 <;> simp,
        show T τ = Finset.univ.filter fun u : IRLabel 𝒜 ↦ ¬ (τ u).2 = .b ∧ u.2 = .b by
          ext u; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          cases u.2 <;> cases (τ u).2 <;> simp]
    exact Equiv.Perm.card_filter_not_and_apply_eq τ (fun u : IRLabel 𝒜 ↦ u.2 = .b)
  have hside := step_side_facts hx htwo happ
  have hswap_snd {a b : 𝒜} (side : IRSide) (w : IRLabel 𝒜) :
      (Equiv.swap (a, side) (b, side) w).2 = w.2 := by
    by_cases h1 : w = (a, side) <;> [rw [h1, Equiv.swap_apply_left]; by_cases h2 : w = (b, side) <;>
      [rw [h2, Equiv.swap_apply_right]; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]]]
  change (T (applyIRStep s σ)).card = (T σ).card
  rcases s with ⟨k, α, β, hne⟩; cases k with
  | rb =>
    obtain ⟨hdef, -⟩ := isApplicableIRStep_rb_iff hne σ x |>.mp happ
    change (σ (β, .e)).2 = .e at hside
    congr 1; ext u; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun hub ↦ ?_
    rw [applyIRStep_rb_eq_swap_mul_swap, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hswap_snd .e]
    by_cases hu : u = (α, .b) <;> [rw [hu, Equiv.swap_apply_left, hdef, hside];
      rw [Equiv.swap_apply_of_ne_of_ne hu fun hc ↦ by rw [hc] at hub; cases hub]]
  | re =>
    obtain ⟨hdef, -⟩ := isApplicableIRStep_re_iff hne σ x |>.mp happ
    change (σ⁻¹ (α, .b)).2 = .b at hside; rw [← hTe_eq_T, ← hTe_eq_T]
    congr 1; ext u; simp only [Te, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun hue ↦ ?_
    rw [applyIRStep_re_eq_swap_mul_swap, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have hne_b (c : 𝒜) : u ≠ (c, .b) := fun hc ↦ by rw [hc] at hue; cases hue
    rw [Equiv.swap_apply_of_ne_of_ne (hne_b α) (hne_b β), Equiv.swap_apply_of_ne_of_ne
      (fun hc ↦ hne_b α (σ.injective (hc.trans hdef.symm)))
      (fun hc ↦ absurd ((show (σ⁻¹ (α, .b)).2 = .e by rw [← hc]; simpa using hue).symm.trans hside)
        (by decide))]
  | lb =>
    obtain ⟨hdef, -⟩ := isApplicableIRStep_lb_iff hne σ x |>.mp happ
    change (σ⁻¹ (β, .e)).2 = .e at hside
    congr 1; ext u; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun hub ↦ ?_
    rw [applyIRStep_lb_eq_swap_mul_swap, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have hne_e (c : 𝒜) : u ≠ (c, .e) := fun hc ↦ by rw [hc] at hub; cases hub
    rw [Equiv.swap_apply_of_ne_of_ne (hne_e β) (hne_e α), Equiv.swap_apply_of_ne_of_ne
      (fun hc ↦ hne_e β (σ.injective (hc.trans hdef.symm)))
      (fun hc ↦ absurd ((show (σ⁻¹ (β, .e)).2 = .b by rw [← hc]; simpa using hub).symm.trans hside)
        (by decide))]
  | le =>
    obtain ⟨hdef, -⟩ := isApplicableIRStep_le_iff hne σ x |>.mp happ
    change (σ (α, .b)).2 = .b at hside
    congr 1; ext u; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun hub ↦ ?_
    rw [applyIRStep_le_eq_swap_mul_swap, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hswap_snd .b]
    by_cases hu : u = (α, .b) <;> [rw [hu, Equiv.swap_apply_right, hdef, hside];
      rw [Equiv.swap_apply_of_ne_of_ne (fun hc ↦ by rw [hc] at hub; cases hub) hu]]

/-- **Two-arc preservation under applicable induction:** if `σ` is two-arc and `s` is applicable to
a nonlinear positive IRE `(σ, x, f)`, then `applyIRStep s σ` is also two-arc. -/
theorem isTwoArcIRScheme_applyIRStep_of_isApplicable [Finite 𝒜] {σ : IRScheme 𝒜}
    {x : IRLabel 𝒜 → ℝ} {f : 𝒜 → ℝ → ℝ} {s : IRElemStep 𝒜} (htwo : IsTwoArcIRScheme σ)
    (hnl : IsNonlinearPositiveIRE σ x f) (happ : IsApplicableIRStep s σ x) :
    IsTwoArcIRScheme (applyIRStep s σ) := by classical
  have _ : Fintype 𝒜 := Fintype.ofFinite 𝒜
  set σ' := applyIRStep s σ; have hnl' := hnl.step happ
  let T (τ : IRScheme 𝒜) := Finset.univ.filter fun u : IRLabel 𝒜 ↦ u.2 = .b ∧ (τ u).2 = .e
  have hcard_σ : (T σ).card = Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
    Finset.card_bij (fun u _ ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) u)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ hu₁ _ hu₂ heq ↦ by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        exact (cycleLastB_eq (htwo _) rfl hu₁.1 hu₁.2).symm.trans
          (cycleLastB_eq (htwo _) heq.symm hu₂.1 hu₂.2))
      fun c _ ↦ ⟨cycleLastB σ c, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, cycleLastB_snd (htwo c), apply_cycleLastB_snd (htwo c)⟩,
        cycleLastB_mk (htwo c)⟩
  let proj : { u : IRLabel 𝒜 // u ∈ T σ' } → Quotient (Equiv.Perm.SameCycle.setoid σ') :=
    fun u ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid σ') u.1
  have hbij : Function.Bijective proj := (Fintype.bijective_iff_surjective_and_card proj).mpr
    ⟨fun c' ↦ let ⟨u, hmk, hb, he⟩ := exists_transition_of_endpointPositive hnl'.endpointPositive c'
      ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, he⟩⟩, hmk⟩,
      by rw [Fintype.card_coe, card_transitions_applyIRStep hnl.endpointPositive htwo happ,
        hcard_σ, Fintype.card_congr (stepCycleEquiv hnl happ)]⟩
  intro c'; rw [isTwoArcIRCycle_iff_existsUnique_transition]
  obtain ⟨⟨u, hu⟩, hmk⟩ := hbij.surjective c'; have hu' := (Finset.mem_filter.mp hu).2
  refine ⟨u, ⟨hmk, hu'.1, hu'.2⟩, fun w ⟨hwmk, hwb, hwe⟩ ↦ ?_⟩
  let wu : { z : IRLabel 𝒜 // z ∈ T σ' } := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb, hwe⟩⟩
  have hproj : proj wu = proj ⟨u, hu⟩ := hwmk.trans hmk.symm
  exact congrArg Subtype.val (hbij.injective hproj)

end NonlinearInduction

end Papers.arxiv_2609_40261

end
