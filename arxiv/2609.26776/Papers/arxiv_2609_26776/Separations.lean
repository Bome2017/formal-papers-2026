module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Enrique Lincovil Curivil, Alexandre
   Galvão Patriota, "Birnbaum's principles in Venn diagrams: Extended version with Lean
   verification", arXiv:2609.26776, https://arxiv.org/abs/2609.26776. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26776.StatisticalRelations

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Relation Separations, Non-Transitivity, and Reduced Stable Conditionality

Formalizes universal separation results for the statistical relations `L`, `S`, and `C` across
arbitrary nonempty finite parameter spaces `Θ` (including strict inclusions `C ⊂ L`, `S ⊂ L` iff
`Nontrivial Θ`, `S ⊈ C`, `L \ (S ∪ C) ≠ ∅` for `Nontrivial Θ`, and non-transitivity of `C`),
together with reduced stable conditionality `SC_red` (`arXiv:2609.26776`, Section 2.1 and
Appendix A).

## Main declarations

- `Papers.arxiv_2609_26776.fairCoinModel`, `Papers.arxiv_2609_26776.exists_relS_not_relC`,
  `Papers.arxiv_2609_26776.exists_relL_not_relC`: coded fair-coin witness showing `S ⊈ C` and
  `C ⊂ L` for every nonempty finite `Θ`.
- `Papers.arxiv_2609_26776.exists_relL_not_relS_not_relC_of_nontrivial`,
  `Papers.arxiv_2609_26776.relS_ssubset_relL_of_nontrivial`,
  `Papers.arxiv_2609_26776.relS_ssubset_relL_iff_nontrivial`: generalized `E_5 / E_6`
  separations and strictness criterion `S ⊂ L ↔ Nontrivial Θ`.
- `Papers.arxiv_2609_26776.exists_relC_relC_not_relC`,
  `Papers.arxiv_2609_26776.not_transitive_relC`: universal non-transitivity of `relC`.
- `Papers.arxiv_2609_26776.IsStableAncillary`, `Papers.arxiv_2609_26776.laminalCell`,
  `Papers.arxiv_2609_26776.laminalCondMass`, `Papers.arxiv_2609_26776.relSCRed`,
  `Papers.arxiv_2609_26776.relS_subset_relSCRed`,
  `Papers.arxiv_2609_26776.exists_relSCRed_not_relC`: reduced stable conditionality `SC_red`.

## Source correspondence

- Section 2.1 (`\label{statistical_relations}` & `main.tex`:690–715):
  `exists_relS_not_relC`, `exists_relL_not_relC`, `exists_relC_relC_not_relC`,
  `not_transitive_relC`, `exists_relL_not_relS_not_relC_of_nontrivial`,
  `relS_ssubset_relL_iff_nontrivial`.
- Appendix A (`\label{reduced-stable-proof}`): `IsStableAncillary`, `laminalCell`,
  `laminalCondMass`, `relSCRed`, `relS_subset_relSCRed`, `exists_relSCRed_not_relC`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2609_26776

universe u v w

section Separations

/-- Coded fair-coin statistical model on `ULift.{u} Bool` with probability `1 / 2` on both
outcomes regardless of `θ ∈ Θ`. -/
noncomputable def fairCoinModel (Θ : Type w) [Fintype Θ] [Nonempty Θ] :
    StatisticalModel.{u, w} Θ where
  X := ULift.{u} Bool
  fintypeX := inferInstance
  nonemptyX := ⟨ULift.up false⟩
  pmf _ := pmfOfReal (fun _ ↦ (1 : ℝ) / 2) (fun _ ↦ by norm_num) (by
    rw [Fintype.sum_equiv Equiv.ulift (fun _ : ULift.{u} Bool ↦ (1 : ℝ) / 2)
      (fun _ : Bool ↦ (1 : ℝ) / 2) (fun _ ↦ rfl)]
    norm_num)
  effective _ := ⟨Classical.arbitrary Θ, by rw [pmfOfReal_apply, ENNReal.ofReal_pos]; norm_num⟩
  code b := if b.down then 1 else 0
  code_injective := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ h <;> simp at h ⊢

private lemma fairCoinModel_mass (Θ : Type w) [Fintype Θ] [Nonempty Θ] (θ : Θ)
    (b : ULift.{u} Bool) :
    (fairCoinModel.{u, w} Θ).mass θ b = 1 / 2 := by
  let b' : (fairCoinModel.{u, w} Θ).X := b
  change (fairCoinModel.{u, w} Θ).mass θ b' = _
  rw [StatisticalModel.mass_def]
  dsimp only [fairCoinModel, b']
  exact pmfOfReal_toReal _ _ _ b

private lemma card_ulift_bool_not_inj_singleton {f : ULift.{u} Bool → ULift.{u} Bool}
    (hf : Function.Injective f) (b₀ : ULift.{u} Bool) (hconst : ∀ y, f y = b₀) : False := by
  have heq := hf ((hconst (ULift.up false)).trans (hconst (ULift.up true)).symm)
  exact Bool.false_ne_true (congrArg ULift.down heq)

private lemma fairCoin_not_relC (Θ : Type w) [Fintype Θ] [Nonempty Θ] :
    ¬ relC (⟨fairCoinModel.{u, w} Θ, ULift.up false⟩)
      (⟨fairCoinModel.{u, w} Θ, ULift.up true⟩) := by
  have hnot : ∀ b₁ b₂ : ULift.{u} Bool, b₁ ≠ b₂ →
      ¬ CondStep ⟨fairCoinModel.{u, w} Θ, b₁⟩ ⟨fairCoinModel.{u, w} Θ, b₂⟩ := by
    intro b₁ b₂ hne ⟨A₀, A, _, _, ι, hιinj, hιrange, hιobs, _, hbranch⟩
    rcases hbranch with hcode | ⟨hsurj, hnt⟩
    · have hid : ∀ y, ι y = y := fun y ↦ (fairCoinModel Θ).code_injective (hcode y)
      exact hne ((hid b₂).symm.trans hιobs).symm
    · obtain ⟨a₁, a₂, hane⟩ := exists_pair_ne A₀
      obtain ⟨x₁, hx₁⟩ := hsurj a₁
      obtain ⟨x₂, hx₂⟩ := hsurj a₂
      have hbad : ∃ z : ULift.{u} Bool, A z ≠ A b₁ := by
        by_cases h1 : A x₁ = A b₁
        · exact ⟨x₂, fun h2 ↦ hane (hx₁.symm.trans (h1.trans (h2.symm.trans hx₂)))⟩
        · exact ⟨x₁, h1⟩
      obtain ⟨z₀, hz₀⟩ := hbad
      have hconst : ∀ y : ULift.{u} Bool, ι y = b₁ := by
        intro y
        have hmem : A (ι y) = A b₁ := by
          have hr : ι y ∈ Set.range ι := ⟨y, rfl⟩
          rw [hιrange] at hr
          exact hr
        rcases hιy : ι y with ⟨_ | _⟩ <;> rcases b₁ with ⟨_ | _⟩ <;> rcases z₀ with ⟨_ | _⟩
        all_goals first | rfl | (rw [hιy] at hmem; exact absurd hmem hz₀) |
          exact absurd rfl hz₀
      exact card_ulift_bool_not_inj_singleton hιinj b₁ hconst
  rintro (h12 | h21)
  · exact hnot (ULift.up false) (ULift.up true) (by simp) h12
  · exact hnot (ULift.up true) (ULift.up false) (by simp) h21

/-- For every nonempty finite parameter space `Θ`, `S ⊈ C` via the coded fair-coin pair. -/
theorem exists_relS_not_relC (Θ : Type w) [Fintype Θ] [Nonempty Θ] :
    ∃ I₁ I₂ : InferenceBase.{u, w} Θ, relS I₁ I₂ ∧ ¬ relC I₁ I₂ := by
  let E := fairCoinModel.{u, w} Θ
  let I₁ : InferenceBase.{u, w} Θ := ⟨E, ULift.up false⟩
  let I₂ : InferenceBase.{u, w} Θ := ⟨E, ULift.up true⟩
  refine ⟨I₁, I₂, ?_, fairCoin_not_relC Θ⟩
  let T : E.X → PUnit.{u + 1} := fun _ ↦ PUnit.unit
  have hT : Function.Surjective T := fun ⟨⟩ ↦ ⟨ULift.up false, rfl⟩
  have hm : IsMinimalSufficient E T := by
    rw [isMinimalSufficient_iff_likProp]
    intro x y
    simp only [T, true_iff]
    refine ⟨1, zero_lt_one, fun θ ↦ ?_⟩
    have hx : E.mass θ x = 1 / 2 := fairCoinModel_mass Θ θ x
    have hy : E.mass θ y = 1 / 2 := fairCoinModel_mass Θ θ y
    rw [one_mul, hx, hy]
  exact relS_of_any_universe T hT T hT hm hm (Equiv.refl _) (fun _ _ ↦ rfl) rfl

/-- For every nonempty finite parameter space `Θ`, `C ⊂ L` strictly. -/
theorem exists_relL_not_relC (Θ : Type w) [Fintype Θ] [Nonempty Θ] :
    ∃ I₁ I₂ : InferenceBase.{u, w} Θ, relL I₁ I₂ ∧ ¬ relC I₁ I₂ := by
  obtain ⟨I₁, I₂, hS, hnotC⟩ := exists_relS_not_relC.{u, w} Θ
  exact ⟨I₁, I₂, relS_subset_relL hS, hnotC⟩

private noncomputable def twoColModel (Θ : Type w) [Fintype Θ] [Nonempty Θ] [DecidableEq Θ]
    (θ₀ : Θ) (p₀ p₁ : ℝ) (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1) : StatisticalModel.{u, w} Θ where
  X := ULift.{u} Bool
  fintypeX := inferInstance
  nonemptyX := ⟨ULift.up false⟩
  pmf θ := pmfOfReal
    (fun b ↦ if b.down then (if θ = θ₀ then 1 - p₀ else 1 - p₁)
      else (if θ = θ₀ then p₀ else p₁))
    (fun b ↦ by
      cases b with
      | up b =>
        cases b <;> dsimp only <;> split_ifs <;> linarith)
    (by
      rw [Fintype.sum_equiv Equiv.ulift
        (fun b : ULift.{u} Bool ↦ if b.down then (if θ = θ₀ then 1 - p₀ else 1 - p₁)
          else (if θ = θ₀ then p₀ else p₁))
        (fun b : Bool ↦ if b then (if θ = θ₀ then 1 - p₀ else 1 - p₁)
          else (if θ = θ₀ then p₀ else p₁)) (fun _ ↦ rfl)]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      split_ifs <;> ring)
  effective b := by
    refine ⟨θ₀, ?_⟩
    rw [pmfOfReal_apply, ENNReal.ofReal_pos]
    cases b with
    | up b =>
      cases b <;> dsimp only <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
  code b := if b.down then 1 else 0
  code_injective := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ h <;> simp at h ⊢

private lemma twoColModel_mass_false (Θ : Type w) [Fintype Θ] [Nonempty Θ] [DecidableEq Θ]
    (θ₀ : Θ) (p₀ p₁ : ℝ) (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (θ : Θ) :
    (twoColModel.{u, w} Θ θ₀ p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1).mass θ (ULift.up false) =
      if θ = θ₀ then p₀ else p₁ := by
  let z : (twoColModel.{u, w} Θ θ₀ p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1).X := ULift.up false
  change (twoColModel.{u, w} Θ θ₀ p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1).mass θ z = _
  rw [StatisticalModel.mass_def]
  dsimp only [twoColModel, z]
  exact (pmfOfReal_toReal _ _ _ (ULift.up false)).trans (by simp)

private lemma twoColModel_mass_true (Θ : Type w) [Fintype Θ] [Nonempty Θ] [DecidableEq Θ]
    (θ₀ : Θ) (p₀ p₁ : ℝ) (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (θ : Θ) :
    (twoColModel.{u, w} Θ θ₀ p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1).mass θ (ULift.up true) =
      if θ = θ₀ then 1 - p₀ else 1 - p₁ := by
  let z : (twoColModel.{u, w} Θ θ₀ p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1).X := ULift.up true
  change (twoColModel.{u, w} Θ θ₀ p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1).mass θ z = _
  rw [StatisticalModel.mass_def]
  dsimp only [twoColModel, z]
  exact (pmfOfReal_toReal _ _ _ (ULift.up true)).trans (by simp)

private lemma twoCol_not_likProp (Θ : Type w) [Fintype Θ] [Nonempty Θ] [DecidableEq Θ]
    (θ₀ θ₁ : Θ) (hne : θ₁ ≠ θ₀) (p₀ p₁ : ℝ)
    (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (hdiff : p₀ * (1 - p₁) ≠ p₁ * (1 - p₀)) :
    ¬ likPropRel (twoColModel.{u, w} Θ θ₀ p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1)
      (ULift.up false) (ULift.up true) := by
  rintro ⟨k, _, hk⟩
  have h0 := hk θ₀
  have h1 := hk θ₁
  rw [twoColModel_mass_false, twoColModel_mass_true] at h0 h1
  simp only [↓reduceIte, hne] at h0 h1
  apply hdiff
  linear_combination (1 - p₁) * h0 - (1 - p₀) * h1

private lemma twoCol_likClassStat_inj (Θ : Type w) [Fintype Θ] [Nonempty Θ] [DecidableEq Θ]
    (θ₀ θ₁ : Θ) (hne : θ₁ ≠ θ₀) (p₀ p₁ : ℝ)
    (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (hdiff : p₀ * (1 - p₁) ≠ p₁ * (1 - p₀)) :
    Function.Injective
      (likClassStat (twoColModel.{u, w} Θ θ₀ p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1)) := by
  have hnot := twoCol_not_likProp.{u, w} Θ θ₀ θ₁ hne p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1 hdiff
  rintro ⟨_ | _⟩ ⟨_ | _⟩ h
  · rfl
  · exact absurd ((likClassStat_eq_iff _ _ _).mp h) hnot
  · exact absurd ((equivalence_likPropRel _).symm ((likClassStat_eq_iff _ _ _).mp h)) hnot
  · rfl

private lemma twoCol_not_condStep (Θ : Type w) [Fintype Θ] [Nonempty Θ] [DecidableEq Θ]
    (θ₀ : Θ) (p₀ p₁ q₀ q₁ : ℝ) (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1) (hq₀0 : 0 < q₀) (hq₀1 : q₀ < 1)
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hpq : p₀ ≠ q₀) :
    ¬ CondStep
      ⟨twoColModel.{u, w} Θ θ₀ p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1, ULift.up false⟩
      ⟨twoColModel.{u, w} Θ θ₀ q₀ q₁ hq₀0 hq₀1 hq₁0 hq₁1, ULift.up false⟩ := by
  intro ⟨A₀, A, hA, _, ι, hιinj, hιrange, hιobs, hmass, _⟩
  by_cases heqA : A (ULift.up true) = A (ULift.up false)
  · have hind : ∀ θ, inducedMass (twoColModel.{u, w} Θ θ₀ p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1) A θ
        (A (ULift.up false)) = 1 := by
      classical
      intro θ
      let x₀ : (twoColModel.{u, w} Θ θ₀ p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1).X := ULift.up false
      change inducedMass (twoColModel.{u, w} Θ θ₀ p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1) A θ (A x₀) = 1
      rw [← (twoColModel.{u, w} Θ θ₀ p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1).sum_mass_eq_one θ,
        inducedMass_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases (x : ULift.{u} Bool) with ⟨_ | _⟩ <;> simp [x₀, heqA]
    have hm0 := hmass θ₀ (ULift.up false)
    change (twoColModel.{u, w} Θ θ₀ q₀ q₁ hq₀0 hq₀1 hq₁0 hq₁1).mass θ₀ (ULift.up false) = _ at hm0
    rw [hιobs, hind θ₀, div_one, twoColModel_mass_false, twoColModel_mass_false] at hm0
    simp only [↓reduceIte] at hm0
    exact hpq hm0.symm
  · have hconst : ∀ y : ULift.{u} Bool, ι y = ULift.up false := by
      intro y
      have hmem : A (ι y) = A (ULift.up false) := by
        have hr : ι y ∈ Set.range ι := ⟨y, rfl⟩
        rw [hιrange] at hr
        exact hr
      rcases hιy : ι y with ⟨_ | _⟩
      · rfl
      · rw [hιy] at hmem
        exact absurd hmem heqA
    exact card_ulift_bool_not_inj_singleton hιinj (ULift.up false) hconst

/-- Generalized `E_5/E_6` separation for any `Θ` with `|Θ| ≥ 2`: there exists a pair in
`L \ (S ∪ C)`. -/
theorem exists_relL_not_relS_not_relC_of_nontrivial (Θ : Type w) [Fintype Θ] [Nonempty Θ]
    [Nontrivial Θ] :
    ∃ I₁ I₂ : InferenceBase.{u, w} Θ, relL I₁ I₂ ∧ ¬ relS I₁ I₂ ∧ ¬ relC I₁ I₂ := by
  classical
  let θ₀ : Θ := Classical.arbitrary Θ
  obtain ⟨θ₁, hne⟩ := exists_ne θ₀
  let E₅ := twoColModel.{u, w} Θ θ₀ (1 / 10) (2 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let E₆ := twoColModel.{u, w} Θ θ₀ (2 / 10) (4 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let I₁ : InferenceBase.{u, w} Θ := ⟨E₅, ULift.up false⟩
  let I₂ : InferenceBase.{u, w} Θ := ⟨E₆, ULift.up false⟩
  refine ⟨I₁, I₂, ?_, ?_, ?_⟩
  · refine ⟨1 / 2, by norm_num, fun θ ↦ ?_⟩
    change E₅.mass θ (ULift.up false) = (1 / 2) * E₆.mass θ (ULift.up false)
    rw [twoColModel_mass_false, twoColModel_mass_false]
    split_ifs <;> norm_num
  · intro hS
    rcases (relS_iff_likClass I₁ I₂).mp hS with ⟨e, hmass, hobs⟩
    have hinj5 : Function.Injective (likClassStat E₅) :=
      twoCol_likClassStat_inj.{u, w} Θ θ₀ θ₁ hne (1 / 10) (2 / 10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hinj6 : Function.Injective (likClassStat E₆) :=
      twoCol_likClassStat_inj.{u, w} Θ θ₀ θ₁ hne (2 / 10) (4 / 10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcard5 : inducedMass E₅ (likClassStat E₅) θ₀ (likClassStat E₅ (ULift.up false)) =
        E₅.mass θ₀ (ULift.up false) := by
      let x₀ : E₅.X := ULift.up false
      change inducedMass E₅ (likClassStat E₅) θ₀ (likClassStat E₅ x₀) = E₅.mass θ₀ x₀
      rw [inducedMass_def]
      have hsum : (∑ x : E₅.X,
          if likClassStat E₅ x = likClassStat E₅ x₀ then E₅.mass θ₀ x else 0) =
          ∑ x : E₅.X, if x = x₀ then E₅.mass θ₀ x else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x = x₀ <;> simp [hx, hinj5.ne]
      rw [hsum, Finset.sum_ite_eq']
      simp
    have hcard6 : inducedMass E₆ (likClassStat E₆) θ₀ (likClassStat E₆ (ULift.up false)) =
        E₆.mass θ₀ (ULift.up false) := by
      let x₀ : E₆.X := ULift.up false
      change inducedMass E₆ (likClassStat E₆) θ₀ (likClassStat E₆ x₀) = E₆.mass θ₀ x₀
      rw [inducedMass_def]
      have hsum : (∑ x : E₆.X,
          if likClassStat E₆ x = likClassStat E₆ x₀ then E₆.mass θ₀ x else 0) =
          ∑ x : E₆.X, if x = x₀ then E₆.mass θ₀ x else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x = x₀ <;> simp [hx, hinj6.ne]
      rw [hsum, Finset.sum_ite_eq']
      simp
    have hmEq : inducedMass E₅ (likClassStat E₅) θ₀ (likClassStat E₅ (ULift.up false)) =
        inducedMass E₆ (likClassStat E₆) θ₀ (likClassStat E₆ (ULift.up false)) := by
      change inducedMass E₅ (likClassStat E₅) θ₀ (likClassStat E₅ I₁.obs) = _
      rw [hobs]
      exact hmass θ₀ (likClassStat E₆ I₂.obs)
    rw [hcard5, hcard6] at hmEq
    change E₅.mass θ₀ (ULift.up false) = E₆.mass θ₀ (ULift.up false) at hmEq
    rw [twoColModel_mass_false, twoColModel_mass_false] at hmEq
    simp only [↓reduceIte] at hmEq
    norm_num at hmEq
  · rintro (h12 | h21)
    · exact twoCol_not_condStep.{u, w} Θ θ₀ (1 / 10) (2 / 10) (2 / 10) (4 / 10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h12
    · exact twoCol_not_condStep.{u, w} Θ θ₀ (2 / 10) (4 / 10) (1 / 10) (2 / 10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h21

variable {Θ : Type w} [Fintype Θ] [Nonempty Θ]

/-- When `|Θ| ≥ 2`, `S ⊂ L` strictly. -/
theorem relS_ssubset_relL_of_nontrivial [Nontrivial Θ] :
    (fun I₁ I₂ : InferenceBase.{u, w} Θ ↦ relS I₁ I₂) <
      (fun I₁ I₂ : InferenceBase.{u, w} Θ ↦ relL I₁ I₂) := by
  refine lt_of_le_of_ne (fun _ _ ↦ relS_subset_relL) fun heq ↦ ?_
  obtain ⟨I₁, I₂, hL, hnotS, _⟩ := exists_relL_not_relS_not_relC_of_nontrivial.{u, w} Θ
  have heq' := congrFun (congrFun heq I₁) I₂
  exact hnotS (heq'.symm ▸ hL)

/-- Strictness characterization: `S ⊂ L` iff `|Θ| ≥ 2` (`Nontrivial Θ`). -/
theorem relS_ssubset_relL_iff_nontrivial :
    ((fun I₁ I₂ : InferenceBase.{u, w} Θ ↦ relS I₁ I₂) <
      (fun I₁ I₂ : InferenceBase.{u, w} Θ ↦ relL I₁ I₂)) ↔ Nontrivial Θ := by
  constructor
  · intro hlt
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hlt.ne (relS_eq_relL_of_subsingleton.{u, w} (Θ := Θ))
  · intro _
    exact relS_ssubset_relL_of_nontrivial

end Separations

section RelCNonTransitivity

private def unifPairCode (p : ULift.{u} (Fin 2 × Fin 2)) : ℕ :=
  2 * p.down.1.val + p.down.2.val

private lemma unifPairCode_injective : Function.Injective (unifPairCode.{u}) := by
  rintro ⟨⟨a₁, b₁⟩⟩ ⟨⟨a₂, b₂⟩⟩ h
  dsimp only [unifPairCode] at h
  have ha : a₁ = a₂ := Fin.ext (by omega)
  have hb : b₁ = b₂ := Fin.ext (by omega)
  subst ha
  subst hb
  rfl

private noncomputable def unifFourModel (Θ : Type w) [Fintype Θ] [Nonempty Θ] :
    StatisticalModel.{u, w} Θ where
  X := ULift.{u} (Fin 2 × Fin 2)
  fintypeX := inferInstance
  nonemptyX := ⟨ULift.up (0, 0)⟩
  pmf _ := pmfOfReal (fun _ ↦ (1 : ℝ) / 4) (fun _ ↦ by norm_num) (by
    rw [Fintype.sum_equiv Equiv.ulift (fun _ : ULift.{u} (Fin 2 × Fin 2) ↦ (1 : ℝ) / 4)
      (fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ) / 4) (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    norm_num)
  effective _ := ⟨Classical.arbitrary Θ, by rw [pmfOfReal_apply, ENNReal.ofReal_pos]; norm_num⟩
  code := unifPairCode
  code_injective := unifPairCode_injective

private lemma unifFourModel_mass (Θ : Type w) [Fintype Θ] [Nonempty Θ]
    (θ : Θ) (p : ULift.{u} (Fin 2 × Fin 2)) :
    (unifFourModel.{u, w} Θ).mass θ p = 1 / 4 := by
  let p' : (unifFourModel.{u, w} Θ).X := p
  change (unifFourModel.{u, w} Θ).mass θ p' = _
  rw [StatisticalModel.mass_def]
  dsimp only [unifFourModel, p']
  exact pmfOfReal_toReal _ _ _ p

private def equivSubU0 : {p : ULift.{u} (Fin 2 × Fin 2) // p.down.1 = 0} ≃ Fin 2 where
  toFun p := p.1.down.2
  invFun b := ⟨ULift.up (0, b), rfl⟩
  left_inv := fun ⟨⟨⟨_, _⟩⟩, h⟩ ↦ Subtype.ext (congrArg ULift.up (Prod.ext h.symm rfl))
  right_inv _ := rfl

private def equivSubV0 : {p : ULift.{u} (Fin 2 × Fin 2) // p.down.2 = 0} ≃ Fin 2 where
  toFun p := p.1.down.1
  invFun a := ⟨ULift.up (a, 0), rfl⟩
  left_inv := fun ⟨⟨⟨_, _⟩⟩, h⟩ ↦ Subtype.ext (congrArg ULift.up (Prod.ext rfl h.symm))
  right_inv _ := rfl

private noncomputable def condSubPMF (P : ULift.{u} (Fin 2 × Fin 2) → Prop)
    (e : {p : ULift.{u} (Fin 2 × Fin 2) // P p} ≃ Fin 2) :
    PMF {p : ULift.{u} (Fin 2 × Fin 2) // P p} :=
  let instF : Fintype {p : ULift.{u} (Fin 2 × Fin 2) // P p} := Fintype.ofEquiv (Fin 2) e.symm
  @pmfOfReal _ instF (fun _ ↦ (1 : ℝ) / 2) (fun _ ↦ by norm_num) (by
    rw [← @Fintype.sum_equiv _ _ _ _ instF _ e.symm
      (fun _ ↦ (1 : ℝ) / 2) (fun _ ↦ (1 : ℝ) / 2) (fun _ ↦ rfl), Fin.sum_univ_two]
    norm_num)

private noncomputable def condSubModel (Θ : Type w) [Fintype Θ] [Nonempty Θ]
    (P : ULift.{u} (Fin 2 × Fin 2) → Prop) (e : {p : ULift.{u} (Fin 2 × Fin 2) // P p} ≃ Fin 2) :
    StatisticalModel.{u, w} Θ where
  X := {p : ULift.{u} (Fin 2 × Fin 2) // P p}
  fintypeX := Fintype.ofEquiv (Fin 2) e.symm
  nonemptyX := ⟨e.symm 0⟩
  pmf _ := condSubPMF P e
  effective _ := ⟨Classical.arbitrary Θ, by
    let instF : Fintype {p : ULift.{u} (Fin 2 × Fin 2) // P p} :=
      Fintype.ofEquiv (Fin 2) e.symm
    dsimp only [condSubPMF]
    rw [@pmfOfReal_apply _ instF, ENNReal.ofReal_pos]
    norm_num⟩
  code p := unifPairCode p.1
  code_injective := fun _ _ h ↦ Subtype.ext (unifPairCode_injective h)

private lemma condSubModel_mass (Θ : Type w) [Fintype Θ] [Nonempty Θ]
    (P : ULift.{u} (Fin 2 × Fin 2) → Prop) (e : {p : ULift.{u} (Fin 2 × Fin 2) // P p} ≃ Fin 2)
    (θ : Θ) (p : {p : ULift.{u} (Fin 2 × Fin 2) // P p}) :
    (condSubModel.{u, w} Θ P e).mass θ p = 1 / 2 := by
  let p' : (condSubModel.{u, w} Θ P e).X := p
  change (condSubModel.{u, w} Θ P e).mass θ p' = _
  rw [StatisticalModel.mass_def]
  dsimp only [condSubModel, condSubPMF, p']
  let instF : Fintype {p : ULift.{u} (Fin 2 × Fin 2) // P p} :=
    Fintype.ofEquiv (Fin 2) e.symm
  exact @pmfOfReal_toReal _ instF _ _ _ p

private lemma not_condStep_twoPt_univ {Θ : Type w} [Fintype Θ] [Nonempty Θ]
    {E₁ E₂ : StatisticalModel.{u, w} Θ} {x₁ : E₁.X} {x₂ : E₂.X}
    (hcard₁ : Fintype.card E₁.X = 2) (hcard₂ : Fintype.card E₂.X = 2)
    (hcode : ∃ y : E₂.X, ∀ z : E₁.X, E₁.code z ≠ E₂.code y) :
    ¬ CondStep ⟨E₁, x₁⟩ ⟨E₂, x₂⟩ := by
  classical
  rintro ⟨A₀, A, _, _, ι, hιinj, hιrange, _, _, hbranch⟩
  rcases hbranch with hc | ⟨hsurj, _⟩
  · obtain ⟨y, hy⟩ := hcode
    exact hy (ι y) (hc y)
  · obtain ⟨a₁, a₂, hne⟩ := exists_pair_ne A₀
    obtain ⟨z₁, hz₁⟩ := hsurj a₁
    obtain ⟨z₂, hz₂⟩ := hsurj a₂
    have hdiff : ∃ z₀ : E₁.X, A z₀ ≠ A x₁ := by
      by_cases h1 : A z₁ = A x₁
      · exact ⟨z₂, fun h2 ↦ hne (hz₁.symm.trans (h1.trans (h2.symm.trans hz₂)))⟩
      · exact ⟨z₁, h1⟩
    obtain ⟨z₀, hz₀⟩ := hdiff
    have himg : Finset.univ.image ι ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (heq.symm ▸ Finset.mem_univ z₀)
      have hr : ι y ∈ Set.range ι := ⟨y, rfl⟩
      rw [hιrange] at hr
      exact hz₀ (hy ▸ hr)
    have hlt := Finset.card_lt_card himg
    rw [Finset.card_image_of_injective Finset.univ hιinj, Finset.card_univ,
      Finset.card_univ, hcard₁, hcard₂] at hlt
    omega

/-- Non-transitivity witnesses for `relC`: for every nonempty finite `Θ`, there exist
`I₁, I₂, I₃` with `relC I₁ I₂`, `relC I₂ I₃`, and `¬ relC I₁ I₃`. -/
theorem exists_relC_relC_not_relC (Θ : Type w) [Fintype Θ] [Nonempty Θ] :
    ∃ I₁ I₂ I₃ : InferenceBase.{u, w} Θ, relC I₁ I₂ ∧ relC I₂ I₃ ∧ ¬ relC I₁ I₃ := by
  classical
  let E := unifFourModel.{u, w} Θ
  let E_U := condSubModel.{u, w} Θ (fun p ↦ p.down.1 = 0) equivSubU0
  let E_V := condSubModel.{u, w} Θ (fun p ↦ p.down.2 = 0) equivSubV0
  let p₀ : ULift.{u} (Fin 2 × Fin 2) := ULift.up (0, 0)
  let I₁ : InferenceBase.{u, w} Θ := ⟨E_U, ⟨p₀, rfl⟩⟩
  let I₂ : InferenceBase.{u, w} Θ := ⟨E, p₀⟩
  let I₃ : InferenceBase.{u, w} Θ := ⟨E_V, ⟨p₀, rfl⟩⟩
  let U : E.X → Fin 2 := fun p ↦ p.down.1
  let V : E.X → Fin 2 := fun p ↦ p.down.2
  have hU_mass : ∀ θ a, inducedMass E U θ a = 1 / 2 := by
    intro θ a
    rw [inducedMass_def]
    change (∑ p : ULift.{u} (Fin 2 × Fin 2), if p.down.1 = a then E.mass θ p else 0) = 1 / 2
    rw [Fintype.sum_equiv Equiv.ulift (fun p ↦ if p.down.1 = a then E.mass θ p else 0)
      (fun p ↦ if p.1 = a then (1 : ℝ) / 4 else 0)
      (fun p ↦ by simp [E, unifFourModel_mass]), Fintype.sum_prod_type]
    fin_cases a <;> simp <;> norm_num
  have hV_mass : ∀ θ a, inducedMass E V θ a = 1 / 2 := by
    intro θ a
    rw [inducedMass_def]
    change (∑ p : ULift.{u} (Fin 2 × Fin 2), if p.down.2 = a then E.mass θ p else 0) = 1 / 2
    rw [Fintype.sum_equiv Equiv.ulift (fun p ↦ if p.down.2 = a then E.mass θ p else 0)
      (fun p ↦ if p.2 = a then (1 : ℝ) / 4 else 0)
      (fun p ↦ by simp [E, unifFourModel_mass]), Fintype.sum_prod_type]
    fin_cases a <;> simp <;> norm_num
  have h12 : relC I₁ I₂ := by
    refine relC_symm (Or.inl (condStep_of_any_universe U
      (fun a θ₁ θ₂ ↦ (hU_mass θ₁ a).trans (hU_mass θ₂ a).symm)
      (fun θ ↦ by rw [hU_mass]; norm_num) Subtype.val Subtype.val_injective
      (by ext p; exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ q.2, fun hp ↦ ⟨⟨p, hp⟩, rfl⟩⟩) rfl
      (fun θ y ↦ ?_) (Or.inl fun _ ↦ rfl)))
    rw [hU_mass]
    let y' : {p : ULift.{u} (Fin 2 × Fin 2) // p.down.1 = 0} := y
    change (condSubModel.{u, w} Θ (fun p ↦ p.down.1 = 0) equivSubU0).mass θ y' =
      (unifFourModel.{u, w} Θ).mass θ y'.1 / (1 / 2)
    rw [condSubModel_mass, unifFourModel_mass]
    norm_num
  have h23 : relC I₂ I₃ := by
    refine Or.inl (condStep_of_any_universe V
      (fun a θ₁ θ₂ ↦ (hV_mass θ₁ a).trans (hV_mass θ₂ a).symm)
      (fun θ ↦ by rw [hV_mass]; norm_num) Subtype.val Subtype.val_injective
      (by ext p; exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ q.2, fun hp ↦ ⟨⟨p, hp⟩, rfl⟩⟩) rfl
      (fun θ y ↦ ?_) (Or.inl fun _ ↦ rfl))
    rw [hV_mass]
    let y' : {p : ULift.{u} (Fin 2 × Fin 2) // p.down.2 = 0} := y
    change (condSubModel.{u, w} Θ (fun p ↦ p.down.2 = 0) equivSubV0).mass θ y' =
      (unifFourModel.{u, w} Θ).mass θ y'.1 / (1 / 2)
    rw [condSubModel_mass, unifFourModel_mass]
    norm_num
  have hcU : Fintype.card E_U.X = 2 := by
    change Fintype.card {p : ULift.{u} (Fin 2 × Fin 2) // p.down.1 = 0} = 2
    rw [Fintype.card_congr equivSubU0, Fintype.card_fin]
  have hcV : Fintype.card E_V.X = 2 := by
    change Fintype.card {p : ULift.{u} (Fin 2 × Fin 2) // p.down.2 = 0} = 2
    rw [Fintype.card_congr equivSubV0, Fintype.card_fin]
  refine ⟨I₁, I₂, I₃, h12, h23, ?_⟩
  rintro (hcs | hcs)
  · refine not_condStep_twoPt_univ hcU hcV ⟨⟨ULift.up (1, 0), rfl⟩, fun p ↦ ?_⟩ hcs
    rcases p with ⟨⟨⟨a, b⟩⟩, ha⟩
    change unifPairCode.{u} (ULift.up.{u} (a, b)) ≠ unifPairCode.{u} (ULift.up.{u} (1, 0))
    have ha' : a = 0 := ha
    subst ha'
    dsimp only [unifPairCode]
    omega
  · refine not_condStep_twoPt_univ hcV hcU ⟨⟨ULift.up (0, 1), rfl⟩, fun p ↦ ?_⟩ hcs
    rcases p with ⟨⟨⟨a, b⟩⟩, hb⟩
    change unifPairCode.{u} (ULift.up.{u} (a, b)) ≠ unifPairCode.{u} (ULift.up.{u} (0, 1))
    have hb' : b = 0 := hb
    subst hb'
    dsimp only [unifPairCode]
    omega

/-- The conditionality relation `relC` is not transitive for any nonempty finite `Θ`. -/
theorem not_transitive_relC (Θ : Type w) [Fintype Θ] [Nonempty Θ] :
    ¬ IsTrans (InferenceBase.{u, w} Θ) relC := by
  intro htrans
  obtain ⟨I₁, I₂, I₃, h12, h23, hnot⟩ := exists_relC_relC_not_relC.{u, w} Θ
  exact hnot (htrans.trans I₁ I₂ I₃ h12 h23)

end RelCNonTransitivity

section ReducedStableConditionality

variable {Θ : Type w} [Fintype Θ] [Nonempty Θ]

/-- An event `s ⊆ E.X` lies in Basu's stable-ancillary family `Γ₀` if `s` is ancillary and its
intersection `s ∩ t` with every ancillary event `t` is ancillary. -/
def IsStableAncillary (E : StatisticalModel.{u, w} Θ) (s : Set E.X) : Prop :=
  IsAncillarySet E s ∧ ∀ t : Set E.X, IsAncillarySet E t → IsAncillarySet E (s ∩ t)

/-- Definitional unfolding of `IsStableAncillary`. -/
lemma isStableAncillary_def (E : StatisticalModel.{u, w} Θ) (s : Set E.X) :
    IsStableAncillary E s =
      (IsAncillarySet E s ∧ ∀ t : Set E.X, IsAncillarySet E t → IsAncillarySet E (s ∩ t)) := rfl

private lemma eventProb_sdiff (E : StatisticalModel.{u, w} Θ) (θ : Θ) (s t : Set E.X) :
    E.eventProb θ (t \ s) = E.eventProb θ t - E.eventProb θ (s ∩ t) := by
  have hpart := E.eventProb_inter_add_compl θ t s
  have h1 : t ∩ s = s ∩ t := Set.inter_comm t s
  have h2 : t ∩ sᶜ = t \ s := rfl
  rw [h1, h2] at hpart
  linarith

/-- `Set.univ` belongs to `Γ₀`. -/
theorem isStableAncillary_univ (E : StatisticalModel.{u, w} Θ) :
    IsStableAncillary E Set.univ := by
  refine ⟨fun θ₁ θ₂ ↦ by simp, fun t ht ↦ ?_⟩
  simpa [Set.univ_inter] using ht

/-- Complements preserve `Γ₀`. -/
theorem isStableAncillary_compl {E : StatisticalModel.{u, w} Θ} {s : Set E.X}
    (hs : IsStableAncillary E s) : IsStableAncillary E sᶜ := by
  refine ⟨fun θ₁ θ₂ ↦ ?_, fun t ht θ₁ θ₂ ↦ ?_⟩
  · rw [E.eventProb_compl, E.eventProb_compl, hs.1 θ₁ θ₂]
  · have heq : sᶜ ∩ t = t \ s := by ext x; simp [and_comm]
    rw [heq, eventProb_sdiff, eventProb_sdiff, ht θ₁ θ₂, hs.2 t ht θ₁ θ₂]

/-- Finite intersections preserve `Γ₀`. -/
theorem isStableAncillary_inter {E : StatisticalModel.{u, w} Θ} {s t : Set E.X}
    (hs : IsStableAncillary E s) (ht : IsStableAncillary E t) :
    IsStableAncillary E (s ∩ t) := by
  refine ⟨hs.2 t ht.1, fun u hu ↦ ?_⟩
  rw [Set.inter_assoc]
  exact hs.2 (t ∩ u) (ht.2 u hu)

private lemma isStableAncillary_finset_iInter (E : StatisticalModel.{u, w} Θ)
    (F : Finset (Set E.X)) (hF : ∀ s ∈ F, IsStableAncillary E s) :
    IsStableAncillary E (⋂ s ∈ F, s) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using isStableAncillary_univ E
  | insert s F hs ih =>
    simp only [Finset.mem_insert] at hF
    rw [Finset.set_biInter_insert]
    exact isStableAncillary_inter (hF s (Or.inl rfl))
      (ih fun u hu ↦ hF u (Or.inr hu))

/-- The laminal cell of `y : E.X` is the intersection of all `Γ₀`-events containing `y`. -/
noncomputable def laminalCell (E : StatisticalModel.{u, w} Θ) (y : E.X) : Set E.X :=
  ⋂₀ {s : Set E.X | IsStableAncillary E s ∧ y ∈ s}

/-- Definitional unfolding of `laminalCell`. -/
lemma laminalCell_def (E : StatisticalModel.{u, w} Θ) (y : E.X) :
    laminalCell E y = ⋂₀ {s : Set E.X | IsStableAncillary E s ∧ y ∈ s} := rfl

/-- Every outcome belongs to its own laminal cell. -/
@[simp]
lemma mem_laminalCell_self (E : StatisticalModel.{u, w} Θ) (y : E.X) :
    y ∈ laminalCell E y := by
  intro s hs
  exact hs.2

/-- Every laminal cell belongs to `Γ₀`. -/
theorem isStableAncillary_laminalCell (E : StatisticalModel.{u, w} Θ) (y : E.X) :
    IsStableAncillary E (laminalCell E y) := by
  classical
  let F : Finset (Set E.X) :=
    Set.Finite.toFinset (Set.toFinite {s : Set E.X | IsStableAncillary E s ∧ y ∈ s})
  have heq : laminalCell E y = ⋂ s ∈ F, s := by
    ext x
    simp only [laminalCell_def, Set.mem_sInter, Set.mem_ofPred_eq, Set.mem_iInter,
      Set.Finite.mem_toFinset, F]
  rw [heq]
  refine isStableAncillary_finset_iInter E F fun s hs ↦ ?_
  rw [Set.Finite.mem_toFinset] at hs
  exact hs.1

/-- Outcomes in the same laminal cell generate identical laminal cells. -/
theorem laminalCell_eq_of_mem {E : StatisticalModel.{u, w} Θ} {y z : E.X}
    (hz : z ∈ laminalCell E y) : laminalCell E z = laminalCell E y := by
  ext w
  constructor
  · intro hw s ⟨hs, hys⟩
    exact hw s ⟨hs, hz s ⟨hs, hys⟩⟩
  · intro hw s ⟨hs, hzs⟩
    by_contra hwnot
    have hynot : y ∉ s := fun hys ↦ hwnot (hw s ⟨hs, hys⟩)
    have hzc : z ∈ sᶜ := fun hzs' ↦ by
      have hyc : y ∈ sᶜ := hynot
      exact (hz sᶜ ⟨isStableAncillary_compl hs, hyc⟩) hzs'
    exact hzc hzs

/-- Every laminal cell has strictly positive probability under every parameter `θ ∈ Θ`. -/
theorem laminalCell_pos (E : StatisticalModel.{u, w} Θ) (y : E.X) (θ : Θ) :
    0 < E.eventProb θ (laminalCell E y) := by
  obtain ⟨θ₀, hθ₀⟩ := E.effective_mass y
  have hle : E.mass θ₀ y ≤ E.eventProb θ₀ (laminalCell E y) :=
    E.mass_le_eventProb_of_mem θ₀ (mem_laminalCell_self E y)
  rw [(isStableAncillary_laminalCell E y).1 θ θ₀]
  exact lt_of_lt_of_le hθ₀ hle

/-- Conditional PMF within the observed laminal cell, extended by zero outside it. -/
noncomputable def laminalCondMass (E : StatisticalModel.{u, w} Θ) (x : E.X)
    (θ : Θ) (y : E.X) : ℝ :=
  by classical exact
    if y ∈ laminalCell E x then E.mass θ y / E.eventProb θ (laminalCell E x) else 0

/-- Definitional unfolding of `laminalCondMass`. -/
lemma laminalCondMass_def (E : StatisticalModel.{u, w} Θ) (x : E.X) (θ : Θ) (y : E.X)
    [Decidable (y ∈ laminalCell E x)] :
    laminalCondMass E x θ y =
      if y ∈ laminalCell E x then E.mass θ y / E.eventProb θ (laminalCell E x) else 0 := by
  dsimp only [laminalCondMass]
  by_cases hy : y ∈ laminalCell E x <;> simp [hy]

private lemma eventProb_image_equiv {E₁ E₂ : StatisticalModel.{u, w} Θ} (e : E₂.X ≃ E₁.X)
    (hmass : ∀ (θ : Θ) (t : E₂.X), E₁.mass θ (e t) = E₂.mass θ t)
    (θ : Θ) (s : Set E₂.X) :
    E₁.eventProb θ (e '' s) = E₂.eventProb θ s := by
  classical
  rw [StatisticalModel.eventProb_def, StatisticalModel.eventProb_def,
    ← Fintype.sum_equiv e (fun t ↦ if t ∈ s then E₂.mass θ t else 0)
      (fun x ↦ if x ∈ e '' s then E₁.mass θ x else 0)]
  intro t
  simp [hmass θ t]

private lemma isStableAncillary_image_equiv {E₁ E₂ : StatisticalModel.{u, w} Θ} (e : E₂.X ≃ E₁.X)
    (hmass : ∀ (θ : Θ) (t : E₂.X), E₁.mass θ (e t) = E₂.mass θ t) (s : Set E₂.X) :
    IsStableAncillary E₁ (e '' s) ↔ IsStableAncillary E₂ s := by
  have heq_pre : ∀ u : Set E₁.X, e '' (e ⁻¹' u) = u := e.image_preimage
  have heq_anc : ∀ u : Set E₂.X, IsAncillarySet E₁ (e '' u) ↔ IsAncillarySet E₂ u := by
    intro u
    simp only [isAncillarySet_def, eventProb_image_equiv e hmass]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨(heq_anc s).mp h1, fun t ht ↦ ?_⟩
    have h2' := h2 (e '' t) ((heq_anc t).mpr ht)
    rw [← Set.image_inter e.injective] at h2'
    exact (heq_anc (s ∩ t)).mp h2'
  · intro ⟨h1, h2⟩
    refine ⟨(heq_anc s).mpr h1, fun u hu ↦ ?_⟩
    have hu' : IsAncillarySet E₂ (e ⁻¹' u) := by
      rw [← heq_anc (e ⁻¹' u), heq_pre u]
      exact hu
    have h2' := (heq_anc (s ∩ e ⁻¹' u)).mpr (h2 (e ⁻¹' u) hu')
    rwa [Set.image_inter e.injective, heq_pre u] at h2'

private lemma laminalCell_image_equiv {E₁ E₂ : StatisticalModel.{u, w} Θ} (e : E₂.X ≃ E₁.X)
    (hmass : ∀ (θ : Θ) (t : E₂.X), E₁.mass θ (e t) = E₂.mass θ t) (x₂ : E₂.X) :
    e '' laminalCell E₂ x₂ = laminalCell E₁ (e x₂) := by
  ext y₁
  obtain ⟨y₂, rfl⟩ := e.surjective y₁
  simp only [Set.mem_image, e.apply_eq_iff_eq, exists_eq_right, laminalCell_def, Set.mem_sInter,
    Set.mem_ofPred_eq]
  constructor
  · intro hy₂ s₁ ⟨hs₁, hx₂s₁⟩
    have hpre : IsStableAncillary E₂ (e ⁻¹' s₁) := by
      rw [← isStableAncillary_image_equiv e hmass (e ⁻¹' s₁), e.image_preimage]
      exact hs₁
    exact hy₂ (e ⁻¹' s₁) ⟨hpre, hx₂s₁⟩
  · intro hy₁ s₂ ⟨hs₂, hx₂s₂⟩
    have himg : IsStableAncillary E₁ (e '' s₂) :=
      (isStableAncillary_image_equiv e hmass s₂).mpr hs₂
    have hyimg := hy₁ (e '' s₂) ⟨himg, ⟨x₂, hx₂s₂, rfl⟩⟩
    exact (e.injective.mem_set_image).mp hyimg

private lemma laminalCondMass_equiv {E₁ E₂ : StatisticalModel.{u, w} Θ} (e : E₂.X ≃ E₁.X)
    (hmass : ∀ (θ : Θ) (t : E₂.X), E₁.mass θ (e t) = E₂.mass θ t)
    (x₂ : E₂.X) (θ : Θ) (t : E₂.X) :
    laminalCondMass E₁ (e x₂) θ (e t) = laminalCondMass E₂ x₂ θ t := by
  classical
  rw [laminalCondMass_def, laminalCondMass_def, ← laminalCell_image_equiv e hmass x₂,
    eventProb_image_equiv e hmass, e.injective.mem_set_image, hmass θ t]

/-- Reduced stable conditionality relation `SC_red`: there exist surjective minimal sufficient
statistics `Tᵢ : X_{Eᵢ} ↠ Yᵢ` into coded finite reduced models `E_{Tᵢ}` and a bijection
`h : Y₂ ≃ Y₁` matching the observed values `T₁(x₁) = h(T₂(x₂))` and transporting the observed
laminal conditional PMF `laminalCondMass` (zero outside the observed laminal cell). -/
def relSCRed (I₁ I₂ : InferenceBase.{u, w} Θ) : Prop :=
  ∃ (Y₁ Y₂ : Type u) (inst₁ : Fintype Y₁) (inst₂ : Fintype Y₂)
    (T₁ : I₁.model.X → Y₁) (hT₁ : Function.Surjective T₁)
    (code₁ : Y₁ → ℕ) (hcode₁ : Function.Injective code₁)
    (T₂ : I₂.model.X → Y₂) (hT₂ : Function.Surjective T₂)
    (code₂ : Y₂ → ℕ) (hcode₂ : Function.Injective code₂),
    IsMinimalSufficient I₁.model T₁ ∧
    IsMinimalSufficient I₂.model T₂ ∧
    ∃ h : Y₂ ≃ Y₁,
      T₁ I₁.obs = h (T₂ I₂.obs) ∧
      ∀ (θ : Θ) (t : Y₂),
        laminalCondMass (@inducedModel Θ _ _ I₁.model Y₁ inst₁ T₁ hT₁ code₁ hcode₁)
          (T₁ I₁.obs) θ (h t) =
        laminalCondMass (@inducedModel Θ _ _ I₂.model Y₂ inst₂ T₂ hT₂ code₂ hcode₂)
          (T₂ I₂.obs) θ t

/-- Definitional unfolding of `relSCRed`. -/
lemma relSCRed_def (I₁ I₂ : InferenceBase.{u, w} Θ) :
    relSCRed I₁ I₂ =
      ∃ (Y₁ Y₂ : Type u) (inst₁ : Fintype Y₁) (inst₂ : Fintype Y₂)
        (T₁ : I₁.model.X → Y₁) (hT₁ : Function.Surjective T₁)
        (code₁ : Y₁ → ℕ) (hcode₁ : Function.Injective code₁)
        (T₂ : I₂.model.X → Y₂) (hT₂ : Function.Surjective T₂)
        (code₂ : Y₂ → ℕ) (hcode₂ : Function.Injective code₂),
        IsMinimalSufficient I₁.model T₁ ∧
        IsMinimalSufficient I₂.model T₂ ∧
        ∃ h : Y₂ ≃ Y₁,
          T₁ I₁.obs = h (T₂ I₂.obs) ∧
          ∀ (θ : Θ) (t : Y₂),
            laminalCondMass (@inducedModel Θ _ _ I₁.model Y₁ inst₁ T₁ hT₁ code₁ hcode₁)
              (T₁ I₁.obs) θ (h t) =
            laminalCondMass (@inducedModel Θ _ _ I₂.model Y₂ inst₂ T₂ hT₂ code₂ hcode₂)
              (T₂ I₂.obs) θ t := rfl

/-- Sufficiency implies reduced stable conditionality: `S ⊆ SC_red`. -/
theorem relS_subset_relSCRed {I₁ I₂ : InferenceBase.{u, w} Θ} (hs : relS I₁ I₂) :
    relSCRed I₁ I₂ := by
  rcases hs with ⟨Y₁, Y₂, inst₁, inst₂, T₁, hT₁, code₁, hcode₁, T₂, hT₂, code₂, hcode₂,
    hm₁, hm₂, h, hmass, hobs⟩
  refine ⟨Y₁, Y₂, inst₁, inst₂, T₁, hT₁, code₁, hcode₁, T₂, hT₂, code₂, hcode₂,
    hm₁, hm₂, h, hobs, fun θ t ↦ ?_⟩
  let E₁' := @inducedModel Θ _ _ I₁.model Y₁ inst₁ T₁ hT₁ code₁ hcode₁
  let E₂' := @inducedModel Θ _ _ I₂.model Y₂ inst₂ T₂ hT₂ code₂ hcode₂
  have hobs' : (T₁ I₁.obs : E₁'.X) = h (T₂ I₂.obs) := hobs
  rw [hobs']
  exact laminalCondMass_equiv (E₁ := E₁') (E₂ := E₂') h hmass (T₂ I₂.obs) θ t

end ReducedStableConditionality

/-- For every nonempty finite parameter space `Θ`, `SC_red ⊈ C` via the coded fair-coin pair. -/
theorem exists_relSCRed_not_relC (Θ : Type w) [Fintype Θ] [Nonempty Θ] :
    ∃ I₁ I₂ : InferenceBase.{u, w} Θ, relSCRed I₁ I₂ ∧ ¬ relC I₁ I₂ := by
  obtain ⟨I₁, I₂, hS, hnotC⟩ := exists_relS_not_relC.{u, w} Θ
  exact ⟨I₁, I₂, relS_subset_relSCRed hS, hnotC⟩

end Papers.arxiv_2609_26776
