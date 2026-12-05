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

public import Papers.arxiv_2609_40261.NonlinearInduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.GroupTheory.Perm.Basic

/-!
# First-Return Dynamics for Nonlinear IET Induction and Proposition 1

This module proves that every applicable elementary induction step on a two-arc nonlinear positive
interval rearrangement ensemble induces the exact first-return map on the cropped disjoint union of
segments, establishes Proposition 1 whenever linear positivity of the stepped scheme holds (in
particular for single-cycle nonlinear IETs and all linear shift IETs), and provides a concrete
two-cycle `Fin 3` affine IET counterexample showing that multi-segment nonlinear IETs need not
preserve linear scheme positivity under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_40261.croppedInterval`, `Papers.arxiv_2609_40261.twoStepLetter`,
  `Papers.arxiv_2609_40261.croppedPhaseSpaceIncl`,
  `Papers.arxiv_2609_40261.injective_croppedPhaseSpaceIncl`,
  `Papers.arxiv_2609_40261.range_croppedPhaseSpaceIncl`,
  `Papers.arxiv_2609_40261.nonlinearIETMap_step_firstReturn`
* `Papers.arxiv_2609_40261.IsNonlinearIET.step_of_isPositiveIRScheme`,
  `Papers.arxiv_2609_40261.IsNonlinearIET.step_of_subsingleton_cycles`,
  `Papers.arxiv_2609_40261.IsPositiveIRE.step_shiftBranches`,
  `Papers.arxiv_2609_40261.prop1_multiSegment_counterexample`

## Source correspondence

* `arXiv:2609.40261`, `LF_eng.tex`: Subsection 2.3
  (`\label{subsect:induction}`, lines 277--292, Proposition 1).

## Formalization Notes

* `LF_eng.tex:279--281` (Proposition 1): see `README.md#formalization-notes` (Item 1) and
  `Papers.arxiv_2609_40261.prop1_multiSegment_counterexample`.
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

private lemma mk_eq_of_apply {𝒜 : Type*} {τ : IRScheme 𝒜} {u v : IRLabel 𝒜} (h : τ u = v) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid τ) u =
      Quotient.mk (Equiv.Perm.SameCycle.setoid τ) v := Quotient.sound ⟨1, by simpa using h⟩

/-! ### 4. First-return map theorem, repaired Proposition 1, and Erratum 1 counterexample -/

section FirstReturnAndProp1
variable {𝒜 : Type*}

/-- Phase-space interval cropped away by `s`: `ireEndInterval σ x s.β` for `rb` / `lb`, and
`ireBeginInterval σ x s.α` for `re` / `le`. -/
@[expose] def croppedInterval (s : IRElemStep 𝒜) (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) :
    Set (IRPhaseSpace σ x) :=
  match s.kind with | .rb | .lb => ireEndInterval σ x s.β | .re | .le => ireBeginInterval σ x s.α

/-- Letter whose beginning interval returns in two steps (`s.β` for `rb`/`lb`, `s.α` for `re`/`le`).
-/
@[expose] def twoStepLetter (s : IRElemStep 𝒜) : 𝒜 :=
  match s.kind with | .rb | .lb => s.β | .re | .le => s.α

private lemma stepNonlinearFuncs_eq_ite (s : IRElemStep 𝒜) (f : 𝒜 → ℝ → ℝ) (ξ : 𝒜) :
    stepNonlinearFuncs s f ξ =
      @ite _ (ξ = twoStepLetter s) (Classical.propDecidable _) (f s.α ∘ f s.β) (f ξ) := by
  rcases s with ⟨k, α, β, hne⟩; cases k <;> rfl
private lemma mem_ireCycleSegment_of_begin [Finite 𝒜] {τ : IRScheme 𝒜} {y : IRLabel 𝒜 → ℝ}
    (hy : IREEndpointPositive τ y) (htwo : IsTwoArcIRScheme τ) {γ : 𝒜} {t : ℝ}
    {c : Quotient (Equiv.Perm.SameCycle.setoid τ)}
    (hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (γ, .b) = c)
    (ht : t ∈ Set.Ico (y (γ, .b)) (y (τ (γ, .b)))) : t ∈ ireCycleSegment τ y c :=
  let hb := cycleFirstB_le_and_apply_le_cycleRightE_of_mk_b hy (htwo c) hmk
  ⟨le_trans hb.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩
private lemma step_begin_embed [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} {s : IRElemStep 𝒜} (htwo : IsTwoArcIRScheme σ)
    (hnl : IsNonlinearPositiveIRE σ x f) (happ : IsApplicableIRStep s σ x) {ξ : 𝒜} {t : ℝ}
    (ht : t ∈ Set.Ico (stepNonlinearEndpoints s σ x f (ξ, .b))
      (stepNonlinearEndpoints s σ x f (applyIRStep s σ (ξ, .b)))) :
    let γ := match s.kind with
      | .rb | .lb => ξ | .re | .le => @ite _ (ξ = s.α) (Classical.propDecidable _) s.β ξ
    let c := stepCycleEquiv hnl happ
      (Quotient.mk (Equiv.Perm.SameCycle.setoid (applyIRStep s σ)) (ξ, .b))
    c = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (γ, .b) ∧
      t ∈ Set.Ico (x (γ, .b)) (x (σ (γ, .b))) ∧
      ∀ hseg : t ∈ ireCycleSegment σ x c,
        (⟨c, ⟨t, hseg⟩⟩ : IRPhaseSpace σ x) ∉ croppedInterval s σ x := by
  classical
  have htgt := isTargetIRStep_applyIRStep happ.defined
  rcases s with ⟨k, α, β, hne⟩; cases k with
  | rb =>
    obtain ⟨hdef, hlt⟩ := isApplicableIRStep_rb_iff hne σ x |>.mp happ; dsimp only at ht ⊢
    rcases step_eval_rb hne x f hdef ξ with ⟨hb, hσb, -, -⟩; rw [hb, hσb] at ht
    have hc := stepCycleEquiv_mk_of_ne hnl happ (u := (ξ, .b)) (by simp)
    by_cases hξα : ξ = α <;> simp only [hξα, ite_true, ite_false] at ht
    · rw [hξα] at hc ⊢; exact ⟨hc, ⟨ht.1, lt_trans ht.2 (hdef ▸ (hnl.endpointPositive β).2)⟩,
        fun _ hcr ↦ not_lt_of_ge hcr.2.1 ht.2⟩
    · exact ⟨hc, ht, fun _ hcr ↦ hξα (mem_ireBeginInterval_unique hnl.endpointPositive htwo
        ⟨hc, ht⟩ ⟨hcr.1.trans (mk_eq_of_apply hdef).symm, (lt_of_lt_of_le hlt hcr.2.1).le,
          hdef.symm ▸ hcr.2.2⟩)⟩
  | lb =>
    obtain ⟨hdef, hlt⟩ := isApplicableIRStep_lb_iff hne σ x |>.mp happ; dsimp only at ht ⊢
    rcases step_eval_lb hne x f hdef ξ with ⟨hb, hσb, -, -⟩; rw [hb, hσb] at ht
    have hc := stepCycleEquiv_mk_of_ne hnl happ (u := (ξ, .b)) (by simp)
    by_cases hξα : ξ = α <;> simp only [hξα, ite_true, ite_false] at ht
    · rw [hξα] at hc ⊢; exact ⟨hc, ⟨le_trans (hdef ▸ (hnl.endpointPositive β).2.le) ht.1, ht.2⟩,
        fun _ hcr ↦ not_lt_of_ge ht.1 hcr.2.2⟩
    · exact ⟨hc, ht, fun _ hcr ↦ hξα (mem_ireBeginInterval_unique hnl.endpointPositive htwo
        ⟨hc, ht⟩ ⟨hcr.1.trans (mk_eq_of_apply hdef), hdef ▸ hcr.2.1, lt_trans hcr.2.2 hlt⟩)⟩
  | re =>
    obtain ⟨hdef, hlt⟩ := isApplicableIRStep_re_iff hne σ x |>.mp happ
    rw [isTargetIRStep_re] at htgt
    have hm := hnl.invBranchOn_mem_Ioo ⟨hlt, hdef ▸ (hnl.endpointPositive α).1⟩
    rcases step_eval_re hne x f hdef ξ with ⟨hb, hσb, -, -⟩; rw [hb, hσb] at ht
    by_cases hξα : ξ = α
    · rw [hξα] at ht ⊢; simp only [ite_true, hne, ite_false] at ht ⊢
      have hc := (congrArg (stepCycleEquiv hnl happ) (mk_eq_of_apply htgt).symm).trans
        (stepCycleEquiv_mk_of_ne hnl happ (by simp [hne.symm]))
      exact ⟨hc, ⟨le_trans hm.1.le ht.1, ht.2⟩, fun _ hcr ↦ hne.symm (mem_ireBeginInterval_unique
        hnl.endpointPositive htwo ⟨hc, le_trans hm.1.le ht.1, ht.2⟩ hcr)⟩
    · simp only [hξα, ite_false] at ht ⊢
      have hc := stepCycleEquiv_mk_of_ne hnl happ (u := (ξ, .b)) (by simp [hξα])
      have ht' : t ∈ Set.Ico (x (ξ, .b)) (x (σ (ξ, .b))) := by
        by_cases hξβ : ξ = β <;> simp only [hξβ, ite_true, ite_false] at ht <;>
          [exact hξβ ▸ ⟨ht.1, lt_trans ht.2 hm.2⟩; exact ht]
      exact ⟨hc, ht', fun _ hcr ↦ hξα (mem_ireBeginInterval_unique hnl.endpointPositive htwo
        ⟨hc, ht'⟩ hcr)⟩
  | le =>
    obtain ⟨hdef, hlt⟩ := isApplicableIRStep_le_iff hne σ x |>.mp happ
    rw [isTargetIRStep_le] at htgt
    have hm := hnl.invBranchOn_mem_Ioo ⟨hdef ▸ (hnl.endpointPositive α).1, hlt⟩
    rcases step_eval_le hne x f hdef ξ with ⟨hb, hσb, -, -⟩; rw [hb, hσb] at ht
    by_cases hξα : ξ = α
    · rw [hξα] at ht ⊢; simp only [ite_true] at ht ⊢
      have hc := (congrArg (stepCycleEquiv hnl happ) (mk_eq_of_apply htgt)).trans
        (stepCycleEquiv_mk_of_ne hnl happ (by simp [hne.symm]))
      exact ⟨hc, ⟨ht.1, lt_trans ht.2 hm.2⟩, fun _ hcr ↦ hne.symm (mem_ireBeginInterval_unique
        hnl.endpointPositive htwo ⟨hc, ht.1, lt_trans ht.2 hm.2⟩ hcr)⟩
    · simp only [hξα, ite_false] at ht ⊢
      have hc := stepCycleEquiv_mk_of_ne hnl happ (u := (ξ, .b)) (by simp [hξα])
      have ht' : t ∈ Set.Ico (x (ξ, .b)) (x (σ (ξ, .b))) := by
        by_cases hξβ : ξ = β <;> simp only [hξβ, ite_true, ite_false] at ht <;>
          [exact hξβ ▸ ⟨le_trans hm.1.le ht.1, ht.2⟩; exact ht]
      exact ⟨hc, ht', fun _ hcr ↦ hξα (mem_ireBeginInterval_unique hnl.endpointPositive htwo
        ⟨hc, ht'⟩ hcr)⟩

/-- Every stepped cycle segment $J'_{c'}$ embeds as a sub-interval of $J_{c}$. -/
theorem ireCycleSegment_step_subset [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} {s : IRElemStep 𝒜} (htwo : IsTwoArcIRScheme σ)
    (hnl : IsNonlinearPositiveIRE σ x f) (happ : IsApplicableIRStep s σ x)
    (c' : Quotient (Equiv.Perm.SameCycle.setoid (applyIRStep s σ))) :
    ireCycleSegment (applyIRStep s σ) (stepNonlinearEndpoints s σ x f) c' ⊆
      ireCycleSegment σ x (stepCycleEquiv hnl happ c') := fun t ht ↦ by
  have htwo' := isTwoArcIRScheme_applyIRStep_of_isApplicable htwo hnl happ
  let p' : IRPhaseSpace (applyIRStep s σ) (stepNonlinearEndpoints s σ x f) := ⟨c', ⟨t, ht⟩⟩
  obtain ⟨ξ, hξ, -⟩ := existsUnique_mem_ireBeginInterval (hnl.step happ).endpointPositive htwo' p'
  rcases mem_ireBeginInterval_iff.mp hξ with ⟨hξ1, hξ2⟩
  obtain ⟨hc, ht_orig, -⟩ := step_begin_embed htwo hnl happ hξ2
  exact mem_ireCycleSegment_of_begin hnl.endpointPositive htwo (hξ1.symm ▸ hc).symm ht_orig

/-- Canonical phase-space inclusion $\bigsqcup_{c'} J'_{c'} \hookrightarrow \bigsqcup_{c} J_c$. -/
@[expose] noncomputable def croppedPhaseSpaceIncl [Finite 𝒜] {σ : IRScheme 𝒜}
    {x : IRLabel 𝒜 → ℝ} {f : 𝒜 → ℝ → ℝ} {s : IRElemStep 𝒜} (htwo : IsTwoArcIRScheme σ)
    (hnl : IsNonlinearPositiveIRE σ x f) (happ : IsApplicableIRStep s σ x)
    (p' : IRPhaseSpace (applyIRStep s σ) (stepNonlinearEndpoints s σ x f)) : IRPhaseSpace σ x :=
  ⟨stepCycleEquiv hnl happ p'.1, ⟨p'.2.1, ireCycleSegment_step_subset htwo hnl happ p'.1 p'.2.2⟩⟩
@[simp] theorem croppedPhaseSpaceIncl_fst [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} {s : IRElemStep 𝒜} (htwo : IsTwoArcIRScheme σ)
    (hnl : IsNonlinearPositiveIRE σ x f) (happ : IsApplicableIRStep s σ x)
    (p' : IRPhaseSpace (applyIRStep s σ) (stepNonlinearEndpoints s σ x f)) :
    (croppedPhaseSpaceIncl htwo hnl happ p').1 = stepCycleEquiv hnl happ p'.1 := rfl
@[simp] theorem croppedPhaseSpaceIncl_val [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} {s : IRElemStep 𝒜} (htwo : IsTwoArcIRScheme σ)
    (hnl : IsNonlinearPositiveIRE σ x f) (happ : IsApplicableIRStep s σ x)
    (p' : IRPhaseSpace (applyIRStep s σ) (stepNonlinearEndpoints s σ x f)) :
    (croppedPhaseSpaceIncl htwo hnl happ p').2.1 = p'.2.1 := rfl

/-- `croppedPhaseSpaceIncl` is injective. -/
theorem injective_croppedPhaseSpaceIncl [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} {s : IRElemStep 𝒜} (htwo : IsTwoArcIRScheme σ)
    (hnl : IsNonlinearPositiveIRE σ x f) (happ : IsApplicableIRStep s σ x) :
    Function.Injective (croppedPhaseSpaceIncl htwo hnl happ) := fun _ _ h ↦
  irPhaseSpace_ext ((stepCycleEquiv hnl happ).injective (congrArg Sigma.fst h))
    (congrArg (fun q ↦ q.2.1) h)

/-- The image of `croppedPhaseSpaceIncl` is the exact complement `(croppedInterval s σ x)ᶜ`. -/
theorem range_croppedPhaseSpaceIncl [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} {s : IRElemStep 𝒜} (htwo : IsTwoArcIRScheme σ)
    (hnl : IsNonlinearPositiveIRE σ x f) (happ : IsApplicableIRStep s σ x) :
    Set.range (croppedPhaseSpaceIncl htwo hnl happ) = (croppedInterval s σ x)ᶜ := by
  classical
  have htwo' := isTwoArcIRScheme_applyIRStep_of_isApplicable htwo hnl happ
  have hnl' := hnl.step happ; have htgt := isTargetIRStep_applyIRStep happ.defined
  ext q; constructor
  · rintro ⟨⟨c', t, ht⟩, rfl⟩
    let p' : IRPhaseSpace (applyIRStep s σ) (stepNonlinearEndpoints s σ x f) := ⟨c', ⟨t, ht⟩⟩
    obtain ⟨ξ, hp', -⟩ := existsUnique_mem_ireBeginInterval hnl'.endpointPositive htwo' p'
    obtain ⟨hce, hte⟩ := mem_ireBeginInterval_iff.mp hp'
    dsimp [p'] at hce hte; subst hce; exact (step_begin_embed htwo hnl happ hte).2.2 _
  · intro hq; obtain ⟨δ, hδ, -⟩ := existsUnique_mem_ireBeginInterval hnl.endpointPositive htwo q
    rw [mem_ireBeginInterval_iff] at hδ
    suffices ∃ ξ : 𝒜, stepCycleEquiv hnl happ (Quotient.mk _ (ξ, .b)) = q.1 ∧
        q.2.1 ∈ Set.Ico (stepNonlinearEndpoints s σ x f (ξ, .b))
          (stepNonlinearEndpoints s σ x f (applyIRStep s σ (ξ, .b))) from
      let ⟨ξ, hc_eq, ht'⟩ := this
      ⟨⟨Quotient.mk _ (ξ, .b), ⟨q.2.1, mem_ireCycleSegment_of_begin hnl'.endpointPositive htwo'
        rfl ht'⟩⟩, irPhaseSpace_ext hc_eq rfl⟩
    rcases s with ⟨k, α, β, hne⟩; cases k with
    | rb =>
      obtain ⟨hdef, -⟩ := isApplicableIRStep_rb_iff hne σ x |>.mp happ
      refine ⟨δ, (stepCycleEquiv_mk_of_ne hnl happ (by simp)).trans hδ.1.symm, ?_⟩
      rcases step_eval_rb hne x f hdef δ with ⟨hb, hσb, -, -⟩; rw [hb, hσb]
      by_cases hδα : δ = α <;> simp only [hδα, ite_true, ite_false] <;> [skip; exact hδ.2]
      rw [hδα] at hδ; exact ⟨hδ.2.1, lt_of_not_ge fun hge ↦ hq
        ⟨hδ.1.trans (mk_eq_of_apply hdef), hge, hdef ▸ hδ.2.2⟩⟩
    | lb =>
      obtain ⟨hdef, -⟩ := isApplicableIRStep_lb_iff hne σ x |>.mp happ
      refine ⟨δ, (stepCycleEquiv_mk_of_ne hnl happ (by simp)).trans hδ.1.symm, ?_⟩
      rcases step_eval_lb hne x f hdef δ with ⟨hb, hσb, -, -⟩; rw [hb, hσb]
      by_cases hδα : δ = α <;> simp only [hδα, ite_true, ite_false] <;> [skip; exact hδ.2]
      rw [hδα] at hδ; exact ⟨le_of_not_gt fun hlt ↦ hq
        ⟨hδ.1.trans (mk_eq_of_apply hdef).symm, hdef.symm ▸ hδ.2.1, hlt⟩, hδ.2.2⟩
    | re =>
      obtain ⟨hdef, -⟩ := isApplicableIRStep_re_iff hne σ x |>.mp happ
      rw [isTargetIRStep_re] at htgt
      have hδα : δ ≠ α := fun h ↦ hq (by dsimp [croppedInterval]; rw [← h]; exact hδ)
      have hcβ := stepCycleEquiv_mk_of_ne hnl happ (u := (β, .b)) (by simp [hne.symm])
      by_cases hδβ : δ = β
      · rw [hδβ] at hδ; by_cases hlt_m : q.2.1 < invBranchOn σ x f β (x (α, .b))
        · rcases step_eval_re hne x f hdef β with ⟨hb, hσb, -, -⟩
          exact ⟨β, hcβ.trans hδ.1.symm,
            by rw [hb, hσb]; simpa [hne.symm] using (⟨hδ.2.1, hlt_m⟩ : q.2.1 ∈ Set.Ico _ _)⟩
        · rcases step_eval_re hne x f hdef α with ⟨hb, hσb, -, -⟩
          exact ⟨α, by rw [(mk_eq_of_apply htgt).symm, hcβ, hδ.1],
            by rw [hb, hσb]; simpa [hne] using (⟨le_of_not_gt hlt_m, hδ.2.2⟩ : q.2.1 ∈ Set.Ico _ _)⟩
      · rcases step_eval_re hne x f hdef δ with ⟨hb, hσb, -, -⟩
        exact ⟨δ, (stepCycleEquiv_mk_of_ne hnl happ (by simp [hδα])).trans
          hδ.1.symm, by rw [hb, hσb]; simpa [hδα, hδβ] using hδ.2⟩
    | le =>
      obtain ⟨hdef, -⟩ := isApplicableIRStep_le_iff hne σ x |>.mp happ
      rw [isTargetIRStep_le] at htgt
      have hδα : δ ≠ α := fun h ↦ hq (by dsimp [croppedInterval]; rw [← h]; exact hδ)
      have hcβ := stepCycleEquiv_mk_of_ne hnl happ (u := (β, .b)) (by simp [hne.symm])
      by_cases hδβ : δ = β
      · rw [hδβ] at hδ; by_cases hlt_m : q.2.1 < invBranchOn σ x f β (x (σ (α, .b)))
        · rcases step_eval_le hne x f hdef α with ⟨hb, hσb, -, -⟩
          exact ⟨α, by rw [mk_eq_of_apply htgt, hcβ, hδ.1],
            by rw [hb, hσb]; simpa using (⟨hδ.2.1, hlt_m⟩ : q.2.1 ∈ Set.Ico _ _)⟩
        · rcases step_eval_le hne x f hdef β with ⟨hb, hσb, -, -⟩
          exact ⟨β, hcβ.trans hδ.1.symm, by rw [hb, hσb]; simpa [hne.symm] using
            (⟨le_of_not_gt hlt_m, hδ.2.2⟩ : q.2.1 ∈ Set.Ico _ _)⟩
      · rcases step_eval_le hne x f hdef δ with ⟨hb, hσb, -, -⟩
        exact ⟨δ, (stepCycleEquiv_mk_of_ne hnl happ (by simp [hδα])).trans
          hδ.1.symm, by rw [hb, hσb]; simpa [hδα, hδβ] using hδ.2⟩

/-- Points on `ireBeginInterval σ' x' ξ` (`ξ ≠ twoStepLetter s`) return in one step. -/
theorem nonlinearIETMap_step_oneStep [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} {s : IRElemStep 𝒜} (htwo : IsTwoArcIRScheme σ)
    (hnl : IsNonlinearPositiveIRE σ x f) (happ : IsApplicableIRStep s σ x)
    {p' : IRPhaseSpace (applyIRStep s σ) (stepNonlinearEndpoints s σ x f)} {ξ : 𝒜}
    (hp' : p' ∈ ireBeginInterval (applyIRStep s σ) (stepNonlinearEndpoints s σ x f) ξ)
    (hξ : ξ ≠ twoStepLetter s) :
    let htwo' := isTwoArcIRScheme_applyIRStep_of_isApplicable htwo hnl happ
    let hnl' := hnl.step happ; let ι := croppedPhaseSpaceIncl htwo hnl happ
    nonlinearIETMap htwo hnl (ι p') ∈ Set.range ι ∧
      nonlinearIETMap htwo hnl (ι p') = ι (nonlinearIETMap htwo' hnl' p') := by classical
  dsimp only
  have htwo' := isTwoArcIRScheme_applyIRStep_of_isApplicable htwo hnl happ
  have hnl' := hnl.step happ
  obtain ⟨hf_p', hs_p', -⟩ := nonlinearIETMap_apply_of_mem_ireBeginInterval htwo' hnl' hp'
  rw [mem_ireBeginInterval_iff] at hp'
  obtain ⟨hc_emb, ht_emb, -⟩ := step_begin_embed htwo hnl happ hp'.2
  have hι : croppedPhaseSpaceIncl htwo hnl happ p' ∈ ireBeginInterval σ x ξ := by
    rcases s with ⟨k, α, β, hne⟩; cases k <;> dsimp [twoStepLetter] at hξ <;>
      simpa [hp'.1, hξ] using And.intro hc_emb ht_emb
  obtain ⟨hf1, hs1, hmem1⟩ := nonlinearIETMap_apply_of_mem_ireBeginInterval htwo hnl hι
  have hm_ne : (ξ, IRSide.e) ≠ movedIRLabel s := by
    rcases s with ⟨k, α, β, hne⟩; cases k <;> simp_all [twoStepLetter]
  refine ⟨?_, irPhaseSpace_ext
    (by rw [hf1, croppedPhaseSpaceIncl_fst, hf_p', stepCycleEquiv_mk_of_ne hnl happ hm_ne])
    (by rw [hs1, croppedPhaseSpaceIncl_val, croppedPhaseSpaceIncl_val, hs_p',
      stepNonlinearFuncs_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hξ])⟩
  rw [range_croppedPhaseSpaceIncl]; rcases s with ⟨k, α, β, hne⟩; cases k with
  | rb => exact fun hc ↦ hξ (mem_ireEndInterval_unique hnl.endpointPositive htwo hmem1 hc)
  | lb => exact fun hc ↦ hξ (mem_ireEndInterval_unique hnl.endpointPositive htwo hmem1 hc)
  | re =>
    obtain ⟨hdef, hlt⟩ := isApplicableIRStep_re_iff hne σ x |>.mp happ; intro hc
    have hξβ : ξ = β := mem_ireEndInterval_unique hnl.endpointPositive htwo hmem1
      ⟨hc.1.trans (mk_eq_of_apply hdef), (lt_of_lt_of_le hlt hc.2.1).le, hdef ▸ hc.2.2⟩
    have hy : x (α, .b) ∈ Set.Ioo (x (σ (β, .e))) (x (β, .e)) :=
      ⟨hlt, hdef ▸ (hnl.endpointPositive α).1⟩
    have hI := hp'.2; rw [hξβ] at hI hs1
    rcases step_eval_re hne x f hdef β with ⟨hb, hσb, -, -⟩; rw [hb, hσb] at hI
    simp only [hne.symm, ite_false, ite_true] at hI
    have hlt_f := (bijOn_crop_left (hnl.strictMonoOn β) (hnl.bijOn β)
      (hnl.invBranchOn_mem_Ioo hy)).mapsTo hI |>.2
    rw [hnl.apply_invBranchOn ⟨hy.1.le, hy.2⟩] at hlt_f; rw [croppedPhaseSpaceIncl_val] at hs1
    exact not_lt_of_ge (hs1 ▸ hc.2.1) hlt_f
  | le =>
    obtain ⟨hdef, hlt⟩ := isApplicableIRStep_le_iff hne σ x |>.mp happ; intro hc
    have hξβ : ξ = β := mem_ireEndInterval_unique hnl.endpointPositive htwo hmem1
      ⟨hc.1.trans (mk_eq_of_apply hdef).symm, hdef.symm ▸ hc.2.1, lt_trans hc.2.2 hlt⟩
    have hy : x (σ (α, .b)) ∈ Set.Ioo (x (σ (β, .e))) (x (β, .e)) :=
      ⟨hdef ▸ (hnl.endpointPositive α).1, hlt⟩
    have hI := hp'.2; rw [hξβ] at hI hs1
    rcases step_eval_le hne x f hdef β with ⟨hb, hσb, -, -⟩; rw [hb, hσb] at hI
    simp only [hne.symm, ite_false, ite_true] at hI
    have hge_f := (bijOn_crop_right (hnl.strictMonoOn β) (hnl.bijOn β)
      (hnl.invBranchOn_mem_Ioo hy)).mapsTo hI |>.1
    rw [hnl.apply_invBranchOn ⟨hy.1.le, hy.2⟩] at hge_f; rw [croppedPhaseSpaceIncl_val] at hs1
    exact not_le_of_gt (hs1 ▸ hc.2.2) hge_f

/-- Points on `ireBeginInterval σ' x' (twoStepLetter s)` visit `(Set.range ι)ᶜ` on step 1 and
return on step 2. -/
theorem nonlinearIETMap_step_twoStep [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} {s : IRElemStep 𝒜} (htwo : IsTwoArcIRScheme σ)
    (hnl : IsNonlinearPositiveIRE σ x f) (happ : IsApplicableIRStep s σ x)
    {p' : IRPhaseSpace (applyIRStep s σ) (stepNonlinearEndpoints s σ x f)}
    (hp' : p' ∈ ireBeginInterval (applyIRStep s σ) (stepNonlinearEndpoints s σ x f)
      (twoStepLetter s)) :
    let htwo' := isTwoArcIRScheme_applyIRStep_of_isApplicable htwo hnl happ
    let hnl' := hnl.step happ; let ι := croppedPhaseSpaceIncl htwo hnl happ
    nonlinearIETMap htwo hnl (ι p') ∉ Set.range ι ∧
      nonlinearIETMap htwo hnl (nonlinearIETMap htwo hnl (ι p')) =
        ι (nonlinearIETMap htwo' hnl' p') := by classical
  dsimp only
  have htwo' := isTwoArcIRScheme_applyIRStep_of_isApplicable htwo hnl happ
  have hnl' := hnl.step happ; have htgt := isTargetIRStep_applyIRStep happ.defined
  obtain ⟨hf_p', hs_p', -⟩ := nonlinearIETMap_apply_of_mem_ireBeginInterval htwo' hnl' hp'
  rw [mem_ireBeginInterval_iff] at hp'
  obtain ⟨hc_emb, ht_emb, -⟩ := step_begin_embed htwo hnl happ hp'.2
  have hι : croppedPhaseSpaceIncl htwo hnl happ p' ∈ ireBeginInterval σ x s.β := by
    rcases s with ⟨k, α, β, hne⟩; cases k <;>
      simpa [twoStepLetter, hp'.1] using And.intro hc_emb ht_emb
  let q1 := nonlinearIETMap htwo hnl (croppedPhaseSpaceIncl htwo hnl happ p')
  obtain ⟨hf1, hs1, hmem1⟩ := nonlinearIETMap_apply_of_mem_ireBeginInterval htwo hnl hι
  have hmid : q1 ∈ ireBeginInterval σ x s.α ∧
      q1 ∉ Set.range (croppedPhaseSpaceIncl htwo hnl happ) := by
    rw [range_croppedPhaseSpaceIncl]; rcases s with ⟨k, α, β, hne⟩; cases k with
    | rb =>
      obtain ⟨hdef, hlt⟩ := isApplicableIRStep_rb_iff hne σ x |>.mp happ
      exact ⟨⟨hmem1.1.trans (mk_eq_of_apply hdef).symm, (lt_of_lt_of_le hlt hmem1.2.1).le,
        hdef.symm ▸ hmem1.2.2⟩, fun hc ↦ hc hmem1⟩
    | lb =>
      obtain ⟨hdef, hlt⟩ := isApplicableIRStep_lb_iff hne σ x |>.mp happ
      exact ⟨⟨hmem1.1.trans (mk_eq_of_apply hdef), hdef ▸ hmem1.2.1, lt_trans hmem1.2.2 hlt⟩,
        fun hc ↦ hc hmem1⟩
    | re =>
      obtain ⟨hdef, hlt⟩ := isApplicableIRStep_re_iff hne σ x |>.mp happ
      have hy : x (α, .b) ∈ Set.Ioo (x (σ (β, .e))) (x (β, .e)) :=
        ⟨hlt, hdef ▸ (hnl.endpointPositive α).1⟩
      have hI := hp'.2; dsimp [twoStepLetter] at hI
      rcases step_eval_re hne x f hdef α with ⟨hb, hσb, -, -⟩; rw [hb, hσb] at hI
      simp only [hne, ite_false, ite_true] at hI
      have hmap := (bijOn_crop_right (hnl.strictMonoOn β) (hnl.bijOn β)
        (hnl.invBranchOn_mem_Ioo hy)).mapsTo hI
      rw [hnl.apply_invBranchOn ⟨hy.1.le, hy.2⟩, ← hdef] at hmap
      have hα : q1 ∈ ireBeginInterval σ x α :=
        ⟨hf1.trans (mk_eq_of_apply hdef).symm, by simpa [q1, hs1] using hmap⟩
      exact ⟨hα, fun hc ↦ hc hα⟩
    | le =>
      obtain ⟨hdef, hlt⟩ := isApplicableIRStep_le_iff hne σ x |>.mp happ
      have hy : x (σ (α, .b)) ∈ Set.Ioo (x (σ (β, .e))) (x (β, .e)) :=
        ⟨hdef ▸ (hnl.endpointPositive α).1, hlt⟩
      have hI := hp'.2; dsimp [twoStepLetter] at hI
      rcases step_eval_le hne x f hdef α with ⟨hb, hσb, -, -⟩; rw [hb, hσb] at hI
      simp only [ite_true] at hI
      have hmap := (bijOn_crop_left (hnl.strictMonoOn β) (hnl.bijOn β)
        (hnl.invBranchOn_mem_Ioo hy)).mapsTo hI
      rw [hnl.apply_invBranchOn ⟨hy.1.le, hy.2⟩, hdef] at hmap
      have hα : q1 ∈ ireBeginInterval σ x α :=
        ⟨hf1.trans (mk_eq_of_apply hdef), by simpa [q1, hs1] using hmap⟩
      exact ⟨hα, fun hc ↦ hc hα⟩
  obtain ⟨hf2, hs2, -⟩ := nonlinearIETMap_apply_of_mem_ireBeginInterval htwo hnl hmid.1
  refine ⟨hmid.2, irPhaseSpace_ext ?_ ?_⟩
  · rw [hf2, croppedPhaseSpaceIncl_fst, hf_p']; rcases s with ⟨k, α, β, hne⟩; cases k
    · rw [isTargetIRStep_rb] at htgt; rw [twoStepLetter, mk_eq_of_apply htgt,
        stepCycleEquiv_mk_of_ne hnl happ (by simp [hne])]
    · rw [twoStepLetter, stepCycleEquiv_mk_of_ne hnl happ (by simp)]
    · rw [isTargetIRStep_lb] at htgt; rw [twoStepLetter, (mk_eq_of_apply htgt).symm,
        stepCycleEquiv_mk_of_ne hnl happ (by simp [hne])]
    · rw [twoStepLetter, stepCycleEquiv_mk_of_ne hnl happ (by simp)]
  · rw [hs2, hs1, croppedPhaseSpaceIncl_val, croppedPhaseSpaceIncl_val, hs_p',
      stepNonlinearFuncs_eq_ite]; simp

/-- **First-return map theorem:** on every two-arc nonlinear positive IRE and applicable step `s`,
the stepped map `T'` is the exact first-return map (`1` or `2` steps) of `T` on `Set.range ι`. -/
theorem nonlinearIETMap_step_firstReturn [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} {s : IRElemStep 𝒜} (htwo : IsTwoArcIRScheme σ)
    (hnl : IsNonlinearPositiveIRE σ x f) (happ : IsApplicableIRStep s σ x)
    (p' : IRPhaseSpace (applyIRStep s σ) (stepNonlinearEndpoints s σ x f)) :
    let htwo' := isTwoArcIRScheme_applyIRStep_of_isApplicable htwo hnl happ
    let hnl' := hnl.step happ; let T := nonlinearIETMap htwo hnl
    let T' := nonlinearIETMap htwo' hnl'; let ι := croppedPhaseSpaceIncl htwo hnl happ
    (T (ι p') ∈ Set.range ι ∧ T (ι p') = ι (T' p')) ∨
      (T (ι p') ∉ Set.range ι ∧ T (T (ι p')) = ι (T' p')) := by
  intro htwo' hnl' _ _ _
  obtain ⟨ξ, hp', -⟩ := existsUnique_mem_ireBeginInterval hnl'.endpointPositive htwo' p'
  by_cases hξ : ξ = twoStepLetter s
  · rw [hξ] at hp'; exact Or.inr (nonlinearIETMap_step_twoStep htwo hnl happ hp')
  · exact Or.inl (nonlinearIETMap_step_oneStep htwo hnl happ hp' hξ)

/-- **Repaired nonlinear IET induction:** if `(σ, x, f)` is a nonlinear IET, `s` is applicable, and
`applyIRStep s σ` remains linearly positive, then `(applyIRStep s σ, x', f')` is a nonlinear IET. -/
theorem IsNonlinearIET.step_of_isPositiveIRScheme [Finite 𝒜] {σ : IRScheme 𝒜}
    {x : IRLabel 𝒜 → ℝ} {f : 𝒜 → ℝ → ℝ} {s : IRElemStep 𝒜} (hiet : IsNonlinearIET σ x f)
    (happ : IsApplicableIRStep s σ x) (hpos' : IsPositiveIRScheme (applyIRStep s σ)) :
    IsNonlinearIET (applyIRStep s σ) (stepNonlinearEndpoints s σ x f)
      (stepNonlinearFuncs s f) :=
  ⟨⟨hpos', isTwoArcIRScheme_applyIRStep_of_isApplicable hiet.isTwoArcIRScheme
    hiet.isNonlinearPositiveIRE happ⟩, hiet.isNonlinearPositiveIRE.step happ⟩

/-- Every single-cycle scheme over a finite alphabet is linearly positive. -/
theorem isPositiveIRScheme_of_subsingleton_cycles [Finite 𝒜] (τ : IRScheme 𝒜)
    (hsub : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid τ))) :
    IsPositiveIRScheme τ := by classical
  have _ : Fintype 𝒜 := Fintype.ofFinite 𝒜
  rw [isPositiveIRScheme_iff_exists_pos_cycle_balance]
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun c ↦ ?_⟩
  rw [show (Finset.univ.filter fun l : IRLabel 𝒜 ↦
        Quotient.mk (Equiv.Perm.SameCycle.setoid τ) l = c) = Finset.univ by
      ext l; simp [hsub.elim (Quotient.mk (Equiv.Perm.SameCycle.setoid τ) l) c],
    ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [show (Finset.univ : Finset IRSide) = {.b, .e} from rfl, Finset.sum_pair (by decide)]; norm_num

/-- **Unconditional single-segment nonlinear IET induction:** on a single-cycle nonlinear IET over
a finite alphabet, every applicable step preserves `IsNonlinearIET`. -/
theorem IsNonlinearIET.step_of_subsingleton_cycles [Finite 𝒜] {σ : IRScheme 𝒜}
    {x : IRLabel 𝒜 → ℝ} {f : 𝒜 → ℝ → ℝ} {s : IRElemStep 𝒜} (hiet : IsNonlinearIET σ x f)
    (happ : IsApplicableIRStep s σ x)
    (hsub : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid σ))) :
    IsNonlinearIET (applyIRStep s σ) (stepNonlinearEndpoints s σ x f)
      (stepNonlinearFuncs s f) :=
  hiet.step_of_isPositiveIRScheme happ <| isPositiveIRScheme_of_subsingleton_cycles _
    (stepCycleEquiv hiet.isNonlinearPositiveIRE happ).injective.subsingleton

/-- **Unconditional linear-shift positivity under induction:** on any positive IRE `(σ, x)`, every
applicable step with `shiftBranches σ x` yields a positive IRE. -/
theorem IsPositiveIRE.step_shiftBranches {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {s : IRElemStep 𝒜} (hpos : IsPositiveIRE σ x) (happ : IsApplicableIRStep s σ x) :
    IsPositiveIRE (applyIRStep s σ) (stepNonlinearEndpoints s σ x (shiftBranches σ x)) := by
  classical
  refine ((IsPositiveIRE.isNonlinearPositiveIRE_shiftBranches hpos).step
    happ).isPositiveIRE_of_shift fun ξ ↦ ?_
  rw [stepNonlinearFuncs_eq_ite]; by_cases h : ξ = twoStepLetter s
  · exact ⟨(x (σ (s.β, .e)) - x (s.β, .b)) + (x (σ (s.α, .e)) - x (s.α, .b)),
      fun t _ ↦ by simp [h]; ring⟩
  · exact ⟨x (σ (ξ, .e)) - x (ξ, .b), fun t _ ↦ by simp [h]⟩

/-- Two-cycle interval exchange scheme on `Fin 3` (`[0, 2; 0, 1]` and `[1; 2]`). -/
@[expose] def erratum1Scheme : IRScheme (Fin 3) where
  toFun
    | (0, .b) => (2, .b) | (2, .b) => (1, .e) | (1, .e) => (0, .e) | (0, .e) => (0, .b)
    | (1, .b) => (2, .e) | (2, .e) => (1, .b)
  invFun
    | (2, .b) => (0, .b) | (1, .e) => (2, .b) | (0, .e) => (1, .e) | (0, .b) => (0, .e)
    | (2, .e) => (1, .b) | (1, .b) => (2, .e)
  left_inv l := by rcases l with ⟨i, side⟩; fin_cases i <;> cases side <;> rfl
  right_inv l := by rcases l with ⟨i, side⟩; fin_cases i <;> cases side <;> rfl
/-- Nonlinear endpoint vector for `erratum1Scheme` (`J_1 = [0, 3)`, `J_2 = [0, 1)`). -/
@[expose] def erratum1Endpoints : IRLabel (Fin 3) → ℝ
  | (0, .b) => 0 | (2, .b) => 2 | (1, .e) => 3 | (0, .e) => 1 | (1, .b) => 0 | (2, .e) => 1
/-- Affine branches for `(erratum1Scheme, erratum1Endpoints)`: `t / 2`, `2 * t + 1`, `t - 2`. -/
@[expose] noncomputable def erratum1Branches : Fin 3 → ℝ → ℝ
  | 0 => fun t ↦ (1 / 2 : ℝ) * t + 0 | 1 => fun t ↦ (2 : ℝ) * t + 1
  | 2 => fun t ↦ (1 : ℝ) * t + (-2)
/-- Applicable right-ending step $\Pi_{2, 1}^{\mathrm{re}}$ on `erratum1Scheme`. -/
@[expose] def erratum1Step : IRElemStep (Fin 3) := ⟨.re, 2, 1, by decide⟩

private def erratum1CycleInv : IRLabel (Fin 3) → Bool
  | (0, .b) | (2, .b) | (1, .e) | (0, .e) => true | (1, .b) | (2, .e) => false
private lemma erratum1CycleInv_apply (l : IRLabel (Fin 3)) :
    erratum1CycleInv (erratum1Scheme l) = erratum1CycleInv l := by
  rcases l with ⟨i, side⟩; fin_cases i <;> cases side <;> rfl

/-- **Multi-segment counterexample to unconditional linear scheme positivity:**
`(erratum1Scheme, erratum1Endpoints, erratum1Branches)` is a two-segment affine nonlinear IET and
`erratum1Step` is applicable, yet `applyIRStep erratum1Step erratum1Scheme` violates
`IsPositiveIRScheme` and hence `IsNonlinearIET`. -/
theorem prop1_multiSegment_counterexample :
    IsNonlinearIET erratum1Scheme erratum1Endpoints erratum1Branches ∧
      IsAffinePositiveIRE erratum1Scheme erratum1Endpoints erratum1Branches ∧
      IsApplicableIRStep erratum1Step erratum1Scheme erratum1Endpoints ∧
      ¬ IsPositiveIRScheme (applyIRStep erratum1Step erratum1Scheme) ∧
      ¬ IsNonlinearIET (applyIRStep erratum1Step erratum1Scheme)
          (stepNonlinearEndpoints erratum1Step erratum1Scheme erratum1Endpoints erratum1Branches)
          (stepNonlinearFuncs erratum1Step erratum1Branches) := by
  have hpos_lin : IsPositiveIRScheme erratum1Scheme := by
    let x₀ : IRLabel (Fin 3) → ℝ := fun
      | (0, .b) => 0 | (2, .b) => 1 | (1, .e) => 2 | (0, .e) => 1 | (1, .b) => 0 | (2, .e) => 1
    refine ⟨x₀, fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;>
      norm_num [ireLength_def, erratum1Scheme, x₀]
  have htwo : IsTwoArcIRScheme erratum1Scheme := Quotient.ind fun l ↦ by
    have h02 : erratum1Scheme.SameCycle (0, .b) (2, .b) := ⟨1, rfl⟩
    have h21 : erratum1Scheme.SameCycle (2, .b) (1, .e) := ⟨1, rfl⟩
    have h10 : erratum1Scheme.SameCycle (1, .e) (0, .e) := ⟨1, rfl⟩
    have h12 : erratum1Scheme.SameCycle (1, .b) (2, .e) := ⟨1, rfl⟩
    have hcase : Quotient.mk (Equiv.Perm.SameCycle.setoid erratum1Scheme) l =
          Quotient.mk _ (0, .b) ∨
        Quotient.mk (Equiv.Perm.SameCycle.setoid erratum1Scheme) l = Quotient.mk _ (1, .b) := by
      rcases l with ⟨i, side⟩; fin_cases i <;> cases side <;>
        [exact Or.inl rfl; exact Or.inl (Quotient.sound (h02.trans (h21.trans h10)).symm);
         exact Or.inr rfl; exact Or.inl (Quotient.sound (h02.trans h21).symm);
         exact Or.inl (Quotient.sound h02.symm); exact Or.inr (Quotient.sound h12.symm)]
    rcases hcase with hc | hc <;> rw [hc, isTwoArcIRCycle_iff_existsUnique_transition] <;>
      [refine ⟨(2, .b), ⟨Quotient.sound h02.symm, rfl, rfl⟩, fun u ⟨hu, hub, hue⟩ ↦ ?_⟩;
       refine ⟨(1, .b), ⟨rfl, rfl, rfl⟩, fun u ⟨hu, hub, hue⟩ ↦ ?_⟩] <;>
      (have hbool := (Quotient.exact hu).apply_eq_of_apply_eq erratum1CycleInv_apply
       rcases u with ⟨i, side⟩; fin_cases i <;> cases side <;>
         simp_all [erratum1Scheme, erratum1CycleInv])
  have haff : IsAffinePositiveIRE erratum1Scheme erratum1Endpoints erratum1Branches := by
    let a : Fin 3 → ℝ := ![1 / 2, 2, 1]; let b : Fin 3 → ℝ := ![0, 1, -2]
    rw [show erratum1Branches = fun i t ↦ a i * t + b i by funext i t; fin_cases i <;> rfl]
    refine isAffinePositiveIRE_of_endpoints (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) <;>
      fin_cases i <;> norm_num [erratum1Scheme, erratum1Endpoints, a, b]
  have hnot_pos : ¬ IsPositiveIRScheme (applyIRStep erratum1Step erratum1Scheme) := by
    rintro ⟨y, hall, hpos⟩
    have h0 := hall 0; have h1 := hall 1; have hp1 := hpos 1; rw [ireLength_def] at hp1
    simp only [erratum1Step, applyIRStep_re_eq_swap_mul_swap, Equiv.Perm.mul_apply] at h0 h1 hp1
    let g := fun l ↦ Equiv.swap ((1 : Fin 3), IRSide.e) (2, .b)
      (erratum1Scheme (Equiv.swap (2, .b) (1, .b) l))
    rcases (by decide : g (0, .b) = (1, .e) ∧ g (0, .e) = (0, .b) ∧ g (1, .b) = (2, .b) ∧
      g (1, .e) = (0, .e)) with ⟨hs0b, hs0e, hs1b, hs1e⟩
    dsimp [g] at hs0b hs0e hs1b hs1e
    rw [hs0b, hs0e] at h0; rw [hs1b, hs1e] at h1; rw [hs1b] at hp1; linarith
  exact ⟨⟨⟨hpos_lin, htwo⟩, haff.1⟩, haff,
    ⟨rfl, by norm_num [erratum1Step, erratum1Scheme, erratum1Endpoints]⟩, hnot_pos,
    fun hiet' ↦ hnot_pos hiet'.isPositiveIRScheme⟩
end FirstReturnAndProp1
end Papers.arxiv_2609_40261
