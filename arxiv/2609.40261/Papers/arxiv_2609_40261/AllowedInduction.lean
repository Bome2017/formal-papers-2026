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

public import Papers.arxiv_2609_40261.SpecialPreservation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.GroupTheory.Perm.Basic

/-!
# Commuting Collection Induction (Proposition 2) and Section 3.3 Counterexample

This module formalizes elementary induction steps on commuting collections in
$\mathrm{PSL}(2, \mathbb{R})$, proves Proposition 2 (`IsCommutingCollection.step`), and formalizes
the $N = 2$ (`Fin 4`) rotational interval exchange example admitting no simultaneously allowed and
applicable step together with its source-discrepancy counterexamples and repaired statements under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_40261.stepCommutingCollection`,
  `Papers.arxiv_2609_40261.invStepCommutingCollection`,
  `Papers.arxiv_2609_40261.IsCommutingCollection.step`,
  `Papers.arxiv_2609_40261.isCommutingCollection_stepCommutingCollection`
* `Papers.arxiv_2609_40261.sec3ExampleScheme`, `Papers.arxiv_2609_40261.sec3ExampleEndpoints`,
  `Papers.arxiv_2609_40261.sec3PrintedCollection`,
  `Papers.arxiv_2609_40261.sec3RepairedCollection`,
  `Papers.arxiv_2609_40261.not_isAllowedIRStep_and_isApplicableIRStep_sec3Example`

## Source correspondence

* `arXiv:2609.40261`, `LF_eng.tex`: Subsection 3.2
  (`\label{subsect:prohibited}`, lines 353--394, Proposition 2 `\label{prop:induction_cc}`) and
  Subsection 3.3 (`\label{subsect:counterexample}`, lines 398--456).

## Formalization Notes

* `LF_eng.tex:428--429` (`arXiv:2609.40261`): `sec3ExampleScheme` has $8$ defined steps (not $4$)
  and $3$ defined non-prohibited steps (not $2$) due to $(0\mathrm{b}, 2\mathrm{e})$, while
  $\Pi_{0,2}^{\mathrm{rb}}$ ruins positiveness so $2$ steps are allowed.
* `LF_eng.tex:448--450` (`arXiv:2609.40261`): $F_\beta$ shift is printed as $3$ instead of $2$;
  shift $3$ fails commutation and $I_{\beta\mathrm{b}} \to I_{\beta\mathrm{e}}$, while $2$ holds.
-/

public section

namespace Papers.arxiv_2609_40261

open Dynamics Matrix
open scoped MatrixGroups OnePoint

private lemma classical_ite_eq {X : Type*} (p : Prop) [Decidable p] (a b : X) :
    @ite X p (Classical.propDecidable p) a b = if p then a else b := by congr

/-! ### 4. Induction on commuting collections in `PSL(2, ℝ)` -/

section CommutingInduction
variable {𝒜 : Type*}

/-- Forward elementary induction action $F' = \Pi F$ on `F : 𝒜 → PSL(2, ℝ)`. -/
noncomputable def stepCommutingCollection (s : IRElemStep 𝒜) (F : 𝒜 → PSL(2, ℝ)) (ξ : 𝒜) :
    PSL(2, ℝ) :=
  match s.kind with
  | .rb | .lb => @ite _ (ξ = s.β) (Classical.propDecidable _) (F s.α * F s.β) (F ξ)
  | .re | .le => @ite _ (ξ = s.α) (Classical.propDecidable _) (F s.α * F s.β) (F ξ)

theorem stepCommutingCollection_def (s : IRElemStep 𝒜) (F : 𝒜 → PSL(2, ℝ)) (ξ : 𝒜) :
    stepCommutingCollection s F ξ = match s.kind with
      | .rb | .lb => @ite _ (ξ = s.β) (Classical.propDecidable _) (F s.α * F s.β) (F ξ)
      | .re | .le => @ite _ (ξ = s.α) (Classical.propDecidable _) (F s.α * F s.β) (F ξ) := by rfl
theorem stepCommutingCollection_rb {α β : 𝒜} (h : α ≠ β) (F : 𝒜 → PSL(2, ℝ)) (ξ : 𝒜) :
    stepCommutingCollection ⟨.rb, α, β, h⟩ F ξ =
      @ite _ (ξ = β) (Classical.propDecidable _) (F α * F β) (F ξ) := by rfl
theorem stepCommutingCollection_re {α β : 𝒜} (h : α ≠ β) (F : 𝒜 → PSL(2, ℝ)) (ξ : 𝒜) :
    stepCommutingCollection ⟨.re, α, β, h⟩ F ξ =
      @ite _ (ξ = α) (Classical.propDecidable _) (F α * F β) (F ξ) := by rfl
theorem stepCommutingCollection_lb {α β : 𝒜} (h : α ≠ β) (F : 𝒜 → PSL(2, ℝ)) (ξ : 𝒜) :
    stepCommutingCollection ⟨.lb, α, β, h⟩ F ξ =
      @ite _ (ξ = β) (Classical.propDecidable _) (F α * F β) (F ξ) := by rfl
theorem stepCommutingCollection_le {α β : 𝒜} (h : α ≠ β) (F : 𝒜 → PSL(2, ℝ)) (ξ : 𝒜) :
    stepCommutingCollection ⟨.le, α, β, h⟩ F ξ =
      @ite _ (ξ = α) (Classical.propDecidable _) (F α * F β) (F ξ) := by rfl

/-- Inverse elementary induction action $F = \Pi^{-1} F'$ on `F' : 𝒜 → PSL(2, ℝ)`. -/
noncomputable def invStepCommutingCollection (s : IRElemStep 𝒜) (F' : 𝒜 → PSL(2, ℝ)) (ξ : 𝒜) :
    PSL(2, ℝ) :=
  match s.kind with
  | .rb | .lb => @ite _ (ξ = s.β) (Classical.propDecidable _) ((F' s.α)⁻¹ * F' s.β) (F' ξ)
  | .re | .le => @ite _ (ξ = s.α) (Classical.propDecidable _) (F' s.α * (F' s.β)⁻¹) (F' ξ)

theorem invStepCommutingCollection_def (s : IRElemStep 𝒜) (F' : 𝒜 → PSL(2, ℝ)) (ξ : 𝒜) :
    invStepCommutingCollection s F' ξ = match s.kind with
      | .rb | .lb => @ite _ (ξ = s.β) (Classical.propDecidable _) ((F' s.α)⁻¹ * F' s.β) (F' ξ)
      | .re | .le => @ite _ (ξ = s.α) (Classical.propDecidable _) (F' s.α * (F' s.β)⁻¹) (F' ξ) := by
  rfl
theorem invStepCommutingCollection_rb {α β : 𝒜} (h : α ≠ β) (F' : 𝒜 → PSL(2, ℝ)) (ξ : 𝒜) :
    invStepCommutingCollection ⟨.rb, α, β, h⟩ F' ξ =
      @ite _ (ξ = β) (Classical.propDecidable _) ((F' α)⁻¹ * F' β) (F' ξ) := by rfl
theorem invStepCommutingCollection_re {α β : 𝒜} (h : α ≠ β) (F' : 𝒜 → PSL(2, ℝ)) (ξ : 𝒜) :
    invStepCommutingCollection ⟨.re, α, β, h⟩ F' ξ =
      @ite _ (ξ = α) (Classical.propDecidable _) (F' α * (F' β)⁻¹) (F' ξ) := by rfl
theorem invStepCommutingCollection_lb {α β : 𝒜} (h : α ≠ β) (F' : 𝒜 → PSL(2, ℝ)) (ξ : 𝒜) :
    invStepCommutingCollection ⟨.lb, α, β, h⟩ F' ξ =
      @ite _ (ξ = β) (Classical.propDecidable _) ((F' α)⁻¹ * F' β) (F' ξ) := by rfl
theorem invStepCommutingCollection_le {α β : 𝒜} (h : α ≠ β) (F' : 𝒜 → PSL(2, ℝ)) (ξ : 𝒜) :
    invStepCommutingCollection ⟨.le, α, β, h⟩ F' ξ =
      @ite _ (ξ = α) (Classical.propDecidable _) (F' α * (F' β)⁻¹) (F' ξ) := by rfl

@[simp] theorem invStepCommutingCollection_stepCommutingCollection (s : IRElemStep 𝒜)
    (F : 𝒜 → PSL(2, ℝ)) : invStepCommutingCollection s (stepCommutingCollection s F) = F := by
  funext ξ; rcases s with ⟨k, α, β, hne⟩
  cases k <;> simp only [invStepCommutingCollection, stepCommutingCollection]
  · by_cases h : ξ = β <;> simp [h, hne]
  · by_cases h : ξ = α <;> simp [h, hne.symm]
  · by_cases h : ξ = β <;> simp [h, hne]
  · by_cases h : ξ = α <;> simp [h, hne.symm]

@[simp] theorem stepCommutingCollection_invStepCommutingCollection (s : IRElemStep 𝒜)
    (F' : 𝒜 → PSL(2, ℝ)) : stepCommutingCollection s (invStepCommutingCollection s F') = F' := by
  funext ξ; rcases s with ⟨k, α, β, hne⟩
  cases k <;> simp only [invStepCommutingCollection, stepCommutingCollection]
  · by_cases h : ξ = β <;> simp [h, hne]
  · by_cases h : ξ = α <;> simp [h, hne.symm]
  · by_cases h : ξ = β <;> simp [h, hne]
  · by_cases h : ξ = α <;> simp [h, hne.symm]

private lemma chainComp_eq_iff_exists_potential [Finite 𝒜] {τ : IRScheme 𝒜}
    (htwo : IsTwoArcIRScheme τ) (G F : 𝒜 → PSL(2, ℝ)) :
    (∀ z : Quotient (Equiv.Perm.SameCycle.setoid τ),
        chainComp G (cycleTopArc τ z) = chainComp F (cycleBotArc τ z)) ↔
      ∃ P : IRLabel 𝒜 → PSL(2, ℝ),
        ∀ γ : 𝒜, P (τ (γ, .b)) = G γ * P (γ, .b) ∧ P (γ, .e) = F γ * P (τ (γ, .e)) := by
  refine ⟨fun hcomm ↦ ?_, fun ⟨P, hP⟩ z ↦ ?_⟩
  · let zb (γ : 𝒜) := Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (γ, .b)
    let ze (γ : 𝒜) := Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (γ, .e)
    have hmb (γ : 𝒜) := List.mem_iff_getElem.mp ((mem_cycleTopArc_iff (htwo (zb γ))).mpr rfl)
    have hme (γ : 𝒜) := List.mem_iff_getElem.mp ((mem_cycleBotArc_iff (htwo (ze γ))).mpr rfl)
    let P : IRLabel 𝒜 → PSL(2, ℝ)
      | (γ, .b) => chainComp G ((cycleTopArc τ (zb γ)).take (Classical.choose (hmb γ)))
      | (γ, .e) => chainComp F ((cycleBotArc τ (ze γ)).take (Classical.choose (hme γ) + 1))
    have hPb {z} {γ : 𝒜} {k : ℕ} (hk : k < (cycleTopArc τ z).length)
        (hget : (cycleTopArc τ z)[k]'hk = γ) :
        P (γ, .b) = chainComp G ((cycleTopArc τ z).take k) := by
      have hz : zb γ = z := by
        rw [← hget]; exact (mem_cycleTopArc_iff (htwo z)).mp (List.getElem_mem hk)
      subst z
      obtain ⟨hk', hget'⟩ := Classical.choose_spec (hmb γ)
      have hkeq : Classical.choose (hmb γ) = k :=
        (List.Nodup.getElem_inj_iff (nodup_cycleTopArc (htwo _))).mp (hget'.trans hget.symm)
      dsimp [P]; rw [hkeq]
    have hPe {z} {γ : 𝒜} {k : ℕ} (hk : k < (cycleBotArc τ z).length)
        (hget : (cycleBotArc τ z)[k]'hk = γ) :
        P (γ, .e) = chainComp F ((cycleBotArc τ z).take (k + 1)) := by
      have hz : ze γ = z := by
        rw [← hget]; exact (mem_cycleBotArc_iff (htwo z)).mp (List.getElem_mem hk)
      subst z
      obtain ⟨hk', hget'⟩ := Classical.choose_spec (hme γ)
      have hkeq : Classical.choose (hme γ) = k :=
        (List.Nodup.getElem_inj_iff (nodup_cycleBotArc (htwo _))).mp (hget'.trans hget.symm)
      dsimp [P]; rw [hkeq]
    refine ⟨P, fun γ ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨k, hk, hget⟩ : ∃ k, ∃ hk : k < (cycleTopArc τ (zb γ)).length,
          (cycleTopArc τ (zb γ))[k]'hk = γ := ⟨_, Classical.choose_spec (hmb γ)⟩
      have hz := htwo (zb γ); set as := cycleTopArc τ (zb γ); set bs := cycleBotArc τ (zb γ)
      have hPγ : P (γ, .b) = chainComp G (as.take k) := hPb hk hget
      by_cases hk1 : k + 1 < as.length
      · have hτ : τ (γ, .b) = (as[k + 1]'hk1, .b) := by rw [← hget, cycleTopArc_step hz hk1]
        rw [hτ, hPb hk1 rfl, hPγ, List.take_succ_eq_append_getElem hk, chainComp_append,
          chainComp_singleton, hget]
      · have hn : 0 < bs.length := List.length_pos_of_ne_nil (cycleBotArc_ne_nil hz)
        have hm : 0 < as.length := by omega
        have hlast_b : τ (γ, .b) = cycleRightE τ (zb γ) := by
          rw [cycleRightE_def]; congr 1
          refine Prod.ext (hget.symm.trans ?_) (cycleLastB_snd hz).symm
          exact (by congr 1; omega : as[k]'hk = as[as.length - 1]'(Nat.sub_lt hm Nat.one_pos)).trans
            (cycleTopArc_getElem_last hz)
        have hlast_e : (bs[bs.length - 1]'(Nat.sub_lt hn Nat.one_pos), IRSide.e) =
            cycleRightE τ (zb γ) :=
          Prod.ext (cycleBotArc_getElem_last hz) (cycleRightE_snd hz).symm
        have has_eq : chainComp G as = G γ * chainComp G (as.take k) := by
          conv_lhs => rw [← List.take_length (l := as), show as.length = k + 1 by omega]
          rw [List.take_succ_eq_append_getElem hk, chainComp_append, chainComp_singleton, hget]
        rw [hlast_b, ← hlast_e, hPe (Nat.sub_lt hn Nat.one_pos) rfl,
          Nat.sub_add_cancel hn, List.take_length, ← hcomm (zb γ), hPγ, has_eq]
    · obtain ⟨k, hk, hget⟩ : ∃ k, ∃ hk : k < (cycleBotArc τ (ze γ)).length,
          (cycleBotArc τ (ze γ))[k]'hk = γ := ⟨_, Classical.choose_spec (hme γ)⟩
      have hz := htwo (ze γ); set as := cycleTopArc τ (ze γ); set bs := cycleBotArc τ (ze γ)
      have hPγ : P (γ, .e) = chainComp F (bs.take (k + 1)) := hPe hk hget
      cases k with
      | zero =>
        have hm : 0 < as.length := List.length_pos_of_ne_nil (cycleTopArc_ne_nil hz)
        have h0_e : (γ, IRSide.e) = cycleLastE τ (ze γ) :=
          Prod.ext (hget.symm.trans (cycleBotArc_getElem_zero hz)) (cycleLastE_snd hz).symm
        have h0_b : (as[0]'hm, IRSide.b) = cycleFirstB τ (ze γ) :=
          Prod.ext (cycleTopArc_getElem_zero hz) (cycleFirstB_snd hz).symm
        rw [hPγ, h0_e, apply_cycleLastE, ← h0_b, hPb hm rfl, List.take_zero, chainComp_nil,
          mul_one, List.take_succ_eq_append_getElem hk, List.take_zero, List.nil_append,
          chainComp_singleton, hget]
      | succ j =>
        have hτ : τ (γ, .e) = (bs[j]'(Nat.lt_of_succ_lt hk), .e) := by
          rw [← hget, cycleBotArc_step hz hk]
        rw [hPγ, hτ, hPe (Nat.lt_of_succ_lt hk) rfl, List.take_succ_eq_append_getElem hk,
          chainComp_append, chainComp_singleton, hget]
  · have hz := htwo z; set as := cycleTopArc τ z; set bs := cycleBotArc τ z
    have hm : 0 < as.length := List.length_pos_of_ne_nil (cycleTopArc_ne_nil hz)
    have hn : 0 < bs.length := List.length_pos_of_ne_nil (cycleBotArc_ne_nil hz)
    have h0_b : (as[0]'hm, IRSide.b) = cycleFirstB τ z :=
      Prod.ext (cycleTopArc_getElem_zero hz) (cycleFirstB_snd hz).symm
    have htop : ∀ k (hk : k < as.length),
        P (as[k]'hk, .b) = chainComp G (as.take k) * P (cycleFirstB τ z) := fun k hk ↦ by
      induction k with
      | zero => rw [h0_b, List.take_zero, chainComp_nil, one_mul]
      | succ k ih =>
        rw [← cycleTopArc_step hz hk, (hP _).1, ih (Nat.lt_of_succ_lt hk),
          List.take_succ_eq_append_getElem (Nat.lt_of_succ_lt hk), chainComp_append,
          chainComp_singleton, mul_assoc]
    have hbot : ∀ k (hk : k < bs.length),
        P (bs[k]'hk, .e) = chainComp F (bs.take (k + 1)) * P (cycleFirstB τ z) := fun k hk ↦ by
      induction k with
      | zero =>
        have h0_e : (bs[0]'hn, IRSide.e) = cycleLastE τ z :=
          Prod.ext (cycleBotArc_getElem_zero hz) (cycleLastE_snd hz).symm
        rw [(hP _).2, h0_e, apply_cycleLastE, List.take_succ_eq_append_getElem hk, List.take_zero,
          List.nil_append, chainComp_singleton]
      | succ k ih =>
        rw [(hP _).2, cycleBotArc_step hz hk, ih (Nat.lt_of_succ_lt hk),
          List.take_succ_eq_append_getElem hk, chainComp_append, chainComp_singleton, mul_assoc]
    have hlast_b : (as[as.length - 1]'(Nat.sub_lt hm Nat.one_pos), IRSide.b) = cycleLastB τ z :=
      Prod.ext (cycleTopArc_getElem_last hz) (cycleLastB_snd hz).symm
    have hlast_e : (bs[bs.length - 1]'(Nat.sub_lt hn Nat.one_pos), IRSide.e) = cycleRightE τ z :=
      Prod.ext (cycleBotArc_getElem_last hz) (cycleRightE_snd hz).symm
    have h1 : P (cycleRightE τ z) = chainComp G as * P (cycleFirstB τ z) := by
      rw [cycleRightE_def, ← hlast_b, (hP _).1, htop _ (Nat.sub_lt hm Nat.one_pos), ← mul_assoc,
        ← chainComp_singleton G, ← chainComp_append, ← List.take_succ_eq_append_getElem,
        Nat.sub_add_cancel hm, List.take_length]
    have h2 : P (cycleRightE τ z) = chainComp F bs * P (cycleFirstB τ z) := by
      rw [← hlast_e, hbot _ (Nat.sub_lt hn Nat.one_pos), Nat.sub_add_cancel hn, List.take_length]
    exact mul_right_cancel (h1.symm.trans h2)

/-- Any allowed elementary induction step transforms a commuting collection for `(σ, stat, ν)`
into a commuting collection for `(applyIRStep s σ, stat, ν)` with the same stationary set and
break sizes. -/
theorem IsCommutingCollection.step [Fintype 𝒜] {σ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ}
    {s : IRElemStep 𝒜} {F : 𝒜 → PSL(2, ℝ)} (hspec : IsSpecialRotationalScheme σ stat)
    (hall : IsAllowedIRStep σ stat s) (hF : IsCommutingCollection σ stat ν F) :
    IsCommutingCollection (applyIRStep s σ) stat ν (stepCommutingCollection s F) := by
  classical
  refine ⟨hF.1, ?_⟩
  obtain ⟨P, hP⟩ := (chainComp_eq_iff_exists_potential hspec.isTwoArcIRScheme_dual
    (adjustedFunc stat ν F) F).mp hF.2
  rw [chainComp_eq_iff_exists_potential (hspec.applyIRStep hall).isTwoArcIRScheme_dual
    (adjustedFunc stat ν (stepCommutingCollection s F)) (stepCommutingCollection s F)]
  have hτ'_eq : dualIRScheme (applyIRStep s σ) = invApplyIRStep s.dual (dualIRScheme σ) := by
    rw [invApplyIRStep_eq_dual_applyIRStep_dual, IRElemStep.dual_dual, dualIRScheme_dualIRScheme]
  rw [hτ'_eq]
  have htgt : IsTargetIRStep s.dual (dualIRScheme σ) :=
    (isTargetIRStep_dual_dualIRScheme_iff s σ).mpr hall.defined
  rcases s with ⟨k, α, β, hne⟩; cases k with
  | rb =>
    rw [IRElemStep.dual_rb] at htgt ⊢
    let P' : IRLabel 𝒜 → PSL(2, ℝ) := fun l ↦
      @ite _ (l = (β, .e)) (Classical.propDecidable _) (P (α, .e))
        (@ite _ (l = (α, .e)) (Classical.propDecidable _)
          (F α * P (dualIRScheme σ (β, .b))) (P l))
    obtain ⟨hs, ht, ho⟩ := invApplyIRStep_eval ⟨.rb, β, α, hne.symm⟩ htgt P P'
      (F α * P (dualIRScheme σ (β, .b))) (fun _ ↦ rfl)
    simp only [stepSrc_rb, stepTgt_rb] at hs ht; rw [isTargetIRStep_rb] at htgt
    have hP' (l) : P' l = if l = (β, .e) then P (α, .e) else
        if l = (α, .e) then F α * P (dualIRScheme σ (β, .b)) else P l := by
      dsimp [P']; rw [classical_ite_eq, classical_ite_eq]
    refine ⟨P', fun γ ↦ ⟨?_, ?_⟩⟩
    · by_cases hγ : γ = β
      · subst γ
        have hG' := adjustedFunc_apply_eq_mul_of_eq stat ν F
          (stepCommutingCollection ⟨.rb, α, β, hne⟩ F) (F α) (β := β)
          (by simp [stepCommutingCollection])
        rw [hs, (hP β).1, hP', ite_eq_right (by simp), ite_eq_right (by simp), hG', mul_assoc]
      · have hG' : adjustedFunc stat ν (stepCommutingCollection ⟨.rb, α, β, hne⟩ F) γ =
            adjustedFunc stat ν F γ :=
          adjustedFunc_congr_apply (by simp [stepCommutingCollection, hγ])
        rw [ho (γ, .b) (by simp [hγ]) (by simp), (hP γ).1, hP',
          ite_eq_right (by simp), ite_eq_right (by simp), hG']
    · by_cases hγα : γ = α
      · subst γ; rw [ht, hP', ite_eq_right (by simp [hne]), ite_eq_left rfl]
        simp [stepCommutingCollection, hne]
      · rw [ho (γ, .e) (by simp) (by simp [hγα])]
        by_cases hγβ : γ = β
        · subst γ; rw [hP', ite_eq_left rfl, (hP α).2, htgt, (hP β).2]
          simp [stepCommutingCollection, mul_assoc]
        · rw [hP', ite_eq_right (by simp [hγβ]), ite_eq_right (by simp [hγα]), (hP γ).2]
          simp [stepCommutingCollection, hγβ]
  | re =>
    have hnstat : α ∉ stat := hall.not_prohibited
    rw [IRElemStep.dual_re] at htgt ⊢
    let P' : IRLabel 𝒜 → PSL(2, ℝ) := fun l ↦
      @ite _ (l = (β, .e)) (Classical.propDecidable _) (P (α, .b))
        (@ite _ (l = (α, .b)) (Classical.propDecidable _) ((F β)⁻¹ * P (α, .b)) (P l))
    obtain ⟨hs, ht, ho⟩ := invApplyIRStep_eval ⟨.lb, α, β, hne⟩ htgt P P'
      ((F β)⁻¹ * P (α, .b)) (fun _ ↦ rfl)
    simp only [stepSrc_lb, stepTgt_lb] at hs ht; rw [isTargetIRStep_lb] at htgt
    have hP' (l) : P' l = if l = (β, .e) then P (α, .b) else
        if l = (α, .b) then (F β)⁻¹ * P (α, .b) else P l := by
      dsimp [P']; rw [classical_ite_eq, classical_ite_eq]
    refine ⟨P', fun γ ↦ ⟨?_, ?_⟩⟩
    · rw [ho (γ, .b) (by simp) (by simp), (hP γ).1]
      by_cases hγα : γ = α
      · subst γ; rw [hP', ite_eq_right (by simp), ite_eq_left rfl, adjustedFunc_of_notMem F hnstat,
          adjustedFunc_of_notMem _ hnstat]
        simp [stepCommutingCollection, mul_assoc]
      · have hG' : adjustedFunc stat ν (stepCommutingCollection ⟨.re, α, β, hne⟩ F) γ =
            adjustedFunc stat ν F γ :=
          adjustedFunc_congr_apply (by simp [stepCommutingCollection, hγα])
        rw [hP', ite_eq_right (by simp), ite_eq_right (by simp [hγα]), hG']
    · by_cases hγβ : γ = β
      · subst γ; rw [hs, hP', ite_eq_left rfl]; simp [stepCommutingCollection, hne.symm]
      · by_cases hγα : γ = α
        · subst γ; rw [ht, hP', ite_eq_right (by simp [hne]), ite_eq_right (by simp), (hP α).2,
            htgt, (hP β).2]
          simp [stepCommutingCollection, mul_assoc]
        · rw [ho (γ, .e) (by simp [hγβ]) (by simp [hγα]), hP',
            ite_eq_right (by simp [hγβ]), ite_eq_right (by simp), (hP γ).2]
          simp [stepCommutingCollection, hγα]
  | lb =>
    have hnstat : α ∉ stat := hall.not_prohibited
    rw [IRElemStep.dual_lb] at htgt ⊢
    let P' : IRLabel 𝒜 → PSL(2, ℝ) := fun l ↦
      @ite _ (l = (α, .b)) (Classical.propDecidable _) (P (β, .e))
        (@ite _ (l = (β, .e)) (Classical.propDecidable _) (F α * P (β, .e)) (P l))
    obtain ⟨hs, ht, ho⟩ := invApplyIRStep_eval ⟨.re, α, β, hne⟩ htgt P P'
      (F α * P (β, .e)) (fun _ ↦ rfl)
    simp only [stepSrc_re, stepTgt_re] at hs ht; rw [isTargetIRStep_re] at htgt
    have hP' (l) : P' l = if l = (α, .b) then P (β, .e) else
        if l = (β, .e) then F α * P (β, .e) else P l := by
      dsimp [P']; rw [classical_ite_eq, classical_ite_eq]
    refine ⟨P', fun γ ↦ ⟨?_, ?_⟩⟩
    · by_cases hγα : γ = α
      · subst γ; rw [hs, hP', ite_eq_left rfl, adjustedFunc_of_notMem _ hnstat]
        simp [stepCommutingCollection, hne]
      · by_cases hγβ : γ = β
        · subst γ
          have hG'β := adjustedFunc_apply_eq_mul_of_eq stat ν F
            (stepCommutingCollection ⟨.lb, α, β, hne⟩ F) (F α) (β := β)
            (by simp [stepCommutingCollection])
          rw [ht, (hP α).1, adjustedFunc_of_notMem F hnstat, ← htgt, (hP β).1, hP',
            ite_eq_right (by simp [hne.symm]), ite_eq_right (by simp), hG'β, mul_assoc]
        · have hG' : adjustedFunc stat ν (stepCommutingCollection ⟨.lb, α, β, hne⟩ F) γ =
              adjustedFunc stat ν F γ :=
            adjustedFunc_congr_apply (by simp [stepCommutingCollection, hγβ])
          rw [ho (γ, .b) (by simp [hγα]) (by simp [hγβ]), (hP γ).1, hP',
            ite_eq_right (by simp [hγα]), ite_eq_right (by simp), hG']
    · rw [ho (γ, .e) (by simp) (by simp)]
      by_cases hγβ : γ = β
      · subst γ; rw [hP', ite_eq_right (by simp), ite_eq_left rfl, (hP β).2]
        simp [stepCommutingCollection, mul_assoc]
      · rw [hP', ite_eq_right (by simp), ite_eq_right (by simp [hγβ]), (hP γ).2]
        simp [stepCommutingCollection, hγβ]
  | le =>
    have hnstatα : α ∉ stat := fun hα ↦ hall.not_prohibited (Or.inl hα)
    have hnstatβ : β ∉ stat := fun hβ ↦ hall.not_prohibited (Or.inr hβ)
    rw [IRElemStep.dual_le] at htgt ⊢
    let P' : IRLabel 𝒜 → PSL(2, ℝ) := fun l ↦
      @ite _ (l = (α, .b)) (Classical.propDecidable _) (P (β, .b))
        (@ite _ (l = (β, .b)) (Classical.propDecidable _)
          ((F β)⁻¹ * P (dualIRScheme σ (α, .e))) (P l))
    obtain ⟨hs, ht, ho⟩ := invApplyIRStep_eval ⟨.le, β, α, hne.symm⟩ htgt P P'
      ((F β)⁻¹ * P (dualIRScheme σ (α, .e))) (fun _ ↦ rfl)
    simp only [stepSrc_le, stepTgt_le] at hs ht; rw [isTargetIRStep_le] at htgt
    have hP' (l) : P' l = if l = (α, .b) then P (β, .b) else
        if l = (β, .b) then (F β)⁻¹ * P (dualIRScheme σ (α, .e)) else P l := by
      dsimp [P']; rw [classical_ite_eq, classical_ite_eq]
    refine ⟨P', fun γ ↦ ⟨?_, ?_⟩⟩
    · by_cases hγβ : γ = β
      · subst γ; rw [ht, hP', ite_eq_right (by simp [hne.symm]), ite_eq_left rfl,
          adjustedFunc_of_notMem _ hnstatβ]
        simp [stepCommutingCollection, hne.symm]
      · rw [ho (γ, .b) (by simp) (by simp [hγβ]), (hP γ).1]
        by_cases hγα : γ = α
        · subst γ; rw [hP', ite_eq_left rfl, adjustedFunc_of_notMem F hnstatα, ← htgt, (hP β).1,
            adjustedFunc_of_notMem F hnstatβ, adjustedFunc_of_notMem _ hnstatα]
          simp [stepCommutingCollection, mul_assoc]
        · have hG' : adjustedFunc stat ν (stepCommutingCollection ⟨.le, α, β, hne⟩ F) γ =
              adjustedFunc stat ν F γ :=
            adjustedFunc_congr_apply (by simp [stepCommutingCollection, hγα])
          rw [hP', ite_eq_right (by simp [hγα]), ite_eq_right (by simp [hγβ]), hG']
    · rw [hP', ite_eq_right (by simp), ite_eq_right (by simp), (hP γ).2]
      by_cases hγα : γ = α
      · subst γ; rw [hs]; simp [stepCommutingCollection, mul_assoc]
      · rw [ho (γ, .e) (by simp [hγα]) (by simp)]
        simp [stepCommutingCollection, hγα]

/-- Standalone form of commuting collection preservation under an allowed induction step. -/
theorem isCommutingCollection_stepCommutingCollection [Fintype 𝒜] {σ : IRScheme 𝒜}
    {stat : Set 𝒜} {ν : 𝒜 → ℝ} {s : IRElemStep 𝒜} {F : 𝒜 → PSL(2, ℝ)}
    (hspec : IsSpecialRotationalScheme σ stat) (hall : IsAllowedIRStep σ stat s)
    (hF : IsCommutingCollection σ stat ν F) :
    IsCommutingCollection (applyIRStep s σ) stat ν (stepCommutingCollection s F) :=
  hF.step hspec hall

end CommutingInduction

/-! ### 5. Non-existence example on `Fin 4` and source discrepancies verification -/

section Counterexample

/-- Two-cycle $N = 2$ rotational scheme of special type on `Fin 4` (`0 = ω₁`, `1 = ω₂`, `2 = α`,
`3 = β`) with cycles `((0, .b), (2, .e))` and
`((3, .b), (2, .b), (1, .b), (0, .e), (3, .e), (1, .e))`. -/
@[expose] def sec3ExampleScheme : IRScheme (Fin 4) where
  toFun
    | (0, .b) => (2, .e) | (2, .e) => (0, .b) | (3, .b) => (2, .b) | (2, .b) => (1, .b)
    | (1, .b) => (0, .e) | (0, .e) => (3, .e) | (3, .e) => (1, .e) | (1, .e) => (3, .b)
  invFun
    | (2, .e) => (0, .b) | (0, .b) => (2, .e) | (2, .b) => (3, .b) | (1, .b) => (2, .b)
    | (0, .e) => (1, .b) | (3, .e) => (0, .e) | (1, .e) => (3, .e) | (3, .b) => (1, .e)
  left_inv l := by rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl
  right_inv l := by rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl

/-- Endpoint vector on `Fin 4` for `sec3ExampleScheme` with lengths `(3, 2, 3, 1)`. -/
@[expose] def sec3ExampleEndpoints : IRLabel (Fin 4) → ℝ
  | (0, .b) | (1, .b) => 0 | (2, .b) => -3 | (3, .b) => -4
  | (0, .e) => 2 | (1, .e) => -2 | (2, .e) => 3 | (3, .e) => -1

private def sec3DualVertEndpoints : IRLabel (Fin 4) → ℝ
  | (0, .b) | (3, .b) | (2, .e) => 1 | (1, .b) | (2, .b) => 0 | (0, .e) | (3, .e) => 2
  | (1, .e) => 3

/-- `(sec3ExampleScheme, sec3ExampleEndpoints)` is a positive IRE. -/
theorem isPositiveIRE_sec3Example : IsPositiveIRE sec3ExampleScheme sec3ExampleEndpoints :=
  ⟨fun α ↦ by fin_cases α <;> norm_num [sec3ExampleScheme, sec3ExampleEndpoints],
    fun α ↦ by fin_cases α <;> norm_num [ireLength_def, sec3ExampleScheme, sec3ExampleEndpoints]⟩

/-- Interval lengths of `(sec3ExampleScheme, sec3ExampleEndpoints)` equal `(3, 2, 3, 1)`. -/
theorem ireLength_sec3Example :
    ireLength sec3ExampleScheme sec3ExampleEndpoints 0 = 3 ∧
      ireLength sec3ExampleScheme sec3ExampleEndpoints 1 = 2 ∧
      ireLength sec3ExampleScheme sec3ExampleEndpoints 2 = 3 ∧
      ireLength sec3ExampleScheme sec3ExampleEndpoints 3 = 1 := by
  norm_num [ireLength_def, sec3ExampleScheme, sec3ExampleEndpoints]

/-- `sec3ExampleScheme` is a rotational scheme of special type with stationary set `{0, 1}`. -/
theorem isSpecialRotationalScheme_sec3ExampleScheme :
    IsSpecialRotationalScheme sec3ExampleScheme ({0, 1} : Set (Fin 4)) := by
  have hpos₂ : IsPositiveIRScheme (dualIRScheme sec3ExampleScheme) :=
    ⟨sec3DualVertEndpoints,
      ⟨fun α ↦ by fin_cases α <;> norm_num [dualIRScheme_apply, sec3ExampleScheme,
          sec3DualVertEndpoints],
        fun α ↦ by fin_cases α <;> norm_num [ireLength_def, dualIRScheme_apply, sec3ExampleScheme,
          sec3DualVertEndpoints]⟩⟩
  have hcard : Nat.card ({0, 1} : Set (Fin 4)) = 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
  refine ⟨⟨⟨⟨_, isPositiveIRE_sec3Example⟩,
      by simp only [isTwoArcIRScheme_iff, isTwoArcIRCycle_iff, ExistsUnique]; decide⟩,
    ⟨hpos₂, by simp only [isTwoArcIRScheme_iff, isTwoArcIRCycle_iff, ExistsUnique]; decide⟩⟩,
    ⟨2, by decide, by decide, hcard⟩, ?_, ?_⟩ <;>
    (simp only [ExistsUnique, Set.mem_insert_iff, Set.mem_singleton_iff]; decide)

/-- Exactly $8$ elementary induction steps are defined on `sec3ExampleScheme`. -/
theorem card_definedSteps_sec3ExampleScheme :
    (Finset.univ.filter fun s : IRElemStep (Fin 4) ↦ IsDefinedIRStep s sec3ExampleScheme).card =
      8 := by decide

/-- The number of elementary steps defined on `sec3ExampleScheme` is not $4$. -/
theorem card_definedSteps_sec3ExampleScheme_ne_four :
    (Finset.univ.filter fun s : IRElemStep (Fin 4) ↦ IsDefinedIRStep s sec3ExampleScheme).card ≠
      4 := by rw [card_definedSteps_sec3ExampleScheme]; decide

/-- Exactly $3$ elementary steps are defined on `sec3ExampleScheme` and not prohibited. -/
theorem card_nonProhibitedSteps_sec3ExampleScheme :
    (Finset.univ.filter fun s : IRElemStep (Fin 4) ↦
      IsDefinedIRStep s sec3ExampleScheme ∧ ¬ IsProhibitedStep ({0, 1} : Set (Fin 4)) s).card =
        3 := by decide

/-- The number of defined non-prohibited steps on `sec3ExampleScheme` is not $2$. -/
theorem card_nonProhibitedSteps_sec3ExampleScheme_ne_two :
    (Finset.univ.filter fun s : IRElemStep (Fin 4) ↦
      IsDefinedIRStep s sec3ExampleScheme ∧ ¬ IsProhibitedStep ({0, 1} : Set (Fin 4)) s).card ≠
        2 := by rw [card_nonProhibitedSteps_sec3ExampleScheme]; decide

/-- The defined non-prohibited step `⟨.rb, 0, 2, _⟩` ruins positiveness by fixing `(0, .b)`. -/
theorem isRuiningPositivityStep_sec3ExampleScheme_rb_zero_two :
    IsRuiningPositivityStep sec3ExampleScheme ⟨.rb, 0, 2, by decide⟩ :=
  not_isPositiveIRScheme_of_fixed_b (α := 0) (by rw [applyIRStep_rb_eq_swap_mul_swap]; decide)

private def sec3SteppedRB10Endpoints : IRLabel (Fin 4) → ℝ
  | (0, .b) | (1, .b) => 0 | (2, .b) => -3 | (3, .b) => -4
  | (0, .e) => 1 | (1, .e) => -2 | (2, .e) => 3 | (3, .e) => 2

/-- The allowed elementary steps for `(sec3ExampleScheme, {0, 1})` are `⟨.lb, 3, 1, _⟩` and
`⟨.rb, 1, 0, _⟩`. -/
theorem filter_isAllowedIRStep_sec3ExampleScheme :
    (Finset.univ.filter fun s : IRElemStep (Fin 4) ↦
      IsAllowedIRStep sec3ExampleScheme ({0, 1} : Set (Fin 4)) s) =
        {⟨.lb, 3, 1, by decide⟩, ⟨.rb, 1, 0, by decide⟩} := by
  have hmem (s : IRElemStep (Fin 4)) :
      (IsDefinedIRStep s sec3ExampleScheme ∧ ¬ IsProhibitedStep ({0, 1} : Set (Fin 4)) s) ↔
        s = ⟨.rb, 0, 2, by decide⟩ ∨ s = ⟨.lb, 3, 1, by decide⟩ ∨ s = ⟨.rb, 1, 0, by decide⟩ := by
    rcases s with ⟨k, i, j, h⟩
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [sec3ExampleScheme]
  have hlb : ¬ IsRuiningPositivityStep sec3ExampleScheme ⟨.lb, 3, 1, by decide⟩ := by
    rw [isRuiningPositivityStep_iff, not_not, applyIRStep_lb_eq_self rfl rfl]
    exact ⟨_, isPositiveIRE_sec3Example⟩
  have hrb10 : ¬ IsRuiningPositivityStep sec3ExampleScheme ⟨.rb, 1, 0, by decide⟩ := by
    rw [isRuiningPositivityStep_iff, not_not]
    refine ⟨sec3SteppedRB10Endpoints, fun α ↦ ?_, fun α ↦ ?_⟩ <;> fin_cases α <;>
      simp only [applyIRStep_rb_eq_swap_mul_swap, ireLength_def] <;>
      norm_num [Equiv.Perm.mul_apply, Equiv.swap_apply_def, sec3ExampleScheme,
        sec3SteppedRB10Endpoints]
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isAllowedIRStep_iff, ← and_assoc,
    hmem s, Finset.mem_insert, Finset.mem_singleton]
  rcases eq_or_ne s ⟨.rb, 0, 2, by decide⟩ with rfl | h0
  · simp [isRuiningPositivityStep_sec3ExampleScheme_rb_zero_two]
  · rcases eq_or_ne s ⟨.lb, 3, 1, by decide⟩ with rfl | h1
    · simp [hlb]
    · rcases eq_or_ne s ⟨.rb, 1, 0, by decide⟩ with rfl | h2
      · simp [hrb10]
      · simp [h0, h1, h2]

/-- Exactly $2$ elementary induction steps are allowed for `(sec3ExampleScheme, {0, 1})`. -/
theorem card_allowedSteps_sec3ExampleScheme :
    (Finset.univ.filter fun s : IRElemStep (Fin 4) ↦
      IsAllowedIRStep sec3ExampleScheme ({0, 1} : Set (Fin 4)) s).card = 2 := by
  rw [filter_isAllowedIRStep_sec3ExampleScheme]
  exact Finset.card_pair fun h ↦ by cases congrArg IRElemStep.kind h

/-- Unit break size vector `ν ≡ 1` on `Fin 4`. -/
@[expose] def sec3UnitBreaks : Fin 4 → ℝ := fun _ ↦ 1

/-- Printed translation collection on `Fin 4` with `F 3 = upperRightHom 3`. -/
noncomputable def sec3PrintedCollection : Fin 4 → PSL(2, ℝ)
  | 0 => ProjectiveSpecialLinearGroup.upperRightHom (-1)
  | 1 => ProjectiveSpecialLinearGroup.upperRightHom (-4)
  | _ => ProjectiveSpecialLinearGroup.upperRightHom 3

/-- Repaired translation collection on `Fin 4` with `F 3 = upperRightHom 2`. -/
noncomputable def sec3RepairedCollection : Fin 4 → PSL(2, ℝ)
  | 0 => ProjectiveSpecialLinearGroup.upperRightHom (-1)
  | 1 => ProjectiveSpecialLinearGroup.upperRightHom (-4)
  | 2 => ProjectiveSpecialLinearGroup.upperRightHom 3
  | 3 => ProjectiveSpecialLinearGroup.upperRightHom 2

private lemma adjustedFunc_sec3UnitBreaks (F : Fin 4 → PSL(2, ℝ)) :
    adjustedFunc ({0, 1} : Set (Fin 4)) sec3UnitBreaks F = F := by
  funext ξ; change adjustedFunc ({0, 1} : Set (Fin 4)) (fun _ ↦ 1) F ξ = F ξ
  by_cases h : ξ ∈ ({0, 1} : Set (Fin 4))
  · rw [adjustedFunc_of_mem F h zero_lt_one, ProjectiveSpecialLinearGroup.scaleDiag_one, mul_one]
  · exact adjustedFunc_of_notMem F h

/-- The printed collection with `F 3 = upperRightHom 3` fails commutation on `⟦(0, .b)⟧`. -/
theorem not_isCommutingCollection_sec3PrintedCollection :
    ¬ IsCommutingCollection sec3ExampleScheme ({0, 1} : Set (Fin 4)) sec3UnitBreaks
        sec3PrintedCollection := by
  intro hcomm
  let τ := dualIRScheme sec3ExampleScheme
  let z := Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (0, .b)
  have hz := isSpecialRotationalScheme_sec3ExampleScheme.isTwoArcIRScheme_dual z
  have htop : cycleTopArc τ z = [2, 0] := cycleTopArc_eq_pair hz
    (Quotient.sound ⟨1, rfl⟩) rfl rfl rfl
  have hbot : cycleBotArc τ z = [3] := cycleBotArc_eq_of_steps hz (by simp)
    (Quotient.sound (.symm ⟨1, rfl⟩)) rfl (fun _ hi ↦ by simp at hi) rfl
  have heq := hcomm.2 z
  rw [adjustedFunc_sec3UnitBreaks, htop, hbot, chainComp_pair, chainComp_singleton] at heq
  change ProjectiveSpecialLinearGroup.upperRightHom (-1 : ℝ) *
      ProjectiveSpecialLinearGroup.upperRightHom 3 =
    ProjectiveSpecialLinearGroup.upperRightHom 3 at heq
  rw [← AddChar.map_add_eq_mul] at heq
  have hinj := ProjectiveSpecialLinearGroup.upperRightHom_injective heq; norm_num at hinj

/-- The printed collection with `F 3 = upperRightHom 3` does not realize `sec3ExampleEndpoints`. -/
theorem not_isStationaryLFRealization_sec3PrintedCollection :
    ¬ IsStationaryLFRealization sec3ExampleScheme ({0, 1} : Set (Fin 4)) sec3PrintedCollection
        sec3ExampleEndpoints := by
  intro hreal; have h3 := (hreal.2.2 3).2.1
  change ProjectiveSpecialLinearGroup.evalReal (ProjectiveSpecialLinearGroup.upperRightHom 3)
      (-4) = -2 at h3
  rw [ProjectiveSpecialLinearGroup.evalReal_upperRightHom] at h3; norm_num at h3

/-- The repaired collection with `F 3 = upperRightHom 2` is a commuting collection for
`(sec3ExampleScheme, {0, 1}, sec3UnitBreaks)`. -/
theorem isCommutingCollection_sec3RepairedCollection :
    IsCommutingCollection sec3ExampleScheme ({0, 1} : Set (Fin 4)) sec3UnitBreaks
      sec3RepairedCollection := by
  refine ⟨fun _ _ ↦ by norm_num [sec3UnitBreaks], fun z ↦ ?_⟩
  rw [adjustedFunc_sec3UnitBreaks]
  let τ := dualIRScheme sec3ExampleScheme
  let z₀ := Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (0, .b)
  let z₁ := Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (1, .b)
  have hzc := isSpecialRotationalScheme_sec3ExampleScheme.isTwoArcIRScheme_dual
  have hor (l : IRLabel (Fin 4)) :
      Quotient.mk (Equiv.Perm.SameCycle.setoid τ) l = z₀ ∨
        Quotient.mk (Equiv.Perm.SameCycle.setoid τ) l = z₁ := by
    rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> decide
  induction z using Quotient.inductionOn with
  | _ l =>
    rcases hor l with hz | hz <;> rw [hz]
    · have htop : cycleTopArc τ z₀ = [2, 0] := cycleTopArc_eq_pair (hzc z₀)
        (Quotient.sound ⟨1, rfl⟩) rfl rfl rfl
      have hbot : cycleBotArc τ z₀ = [3] := cycleBotArc_eq_of_steps (hzc z₀) (by simp)
        (Quotient.sound (.symm ⟨1, rfl⟩)) rfl (fun _ hi ↦ by simp at hi) rfl
      rw [htop, hbot, chainComp_pair, chainComp_singleton]
      change ProjectiveSpecialLinearGroup.upperRightHom (-1 : ℝ) *
          ProjectiveSpecialLinearGroup.upperRightHom 3 =
        ProjectiveSpecialLinearGroup.upperRightHom 2
      rw [← AddChar.map_add_eq_mul]; congr 1; norm_num
    · have htop : cycleTopArc τ z₁ = [1, 3] := cycleTopArc_eq_pair (hzc z₁) rfl rfl rfl rfl
      have hbot : cycleBotArc τ z₁ = [2, 0, 1] := cycleBotArc_eq_of_steps (hzc z₁) (by simp)
        (Quotient.sound ⟨1, rfl⟩) rfl
        (fun i hi ↦ by
          have : i = 0 ∨ i = 1 := by simp at hi; omega
          rcases this with rfl | rfl <;> rfl) rfl
      rw [htop, hbot, chainComp_pair, chainComp_cons, chainComp_pair]
      change ProjectiveSpecialLinearGroup.upperRightHom (2 : ℝ) *
          ProjectiveSpecialLinearGroup.upperRightHom (-4) =
        (ProjectiveSpecialLinearGroup.upperRightHom (-4) *
          ProjectiveSpecialLinearGroup.upperRightHom (-1)) *
          ProjectiveSpecialLinearGroup.upperRightHom 3
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1; norm_num

/-- `sec3ExampleEndpoints` realizes `(sec3ExampleScheme, {0, 1}, sec3RepairedCollection)` as a
stationary linear-fractional interval exchange transformation. -/
theorem isStationaryLFRealization_sec3RepairedCollection :
    IsStationaryLFRealization sec3ExampleScheme ({0, 1} : Set (Fin 4)) sec3RepairedCollection
      sec3ExampleEndpoints := by
  refine ⟨isPositiveIRE_sec3Example.endpointPositive,
    fun ω hω ↦ by fin_cases ω <;> simp_all [sec3ExampleEndpoints], fun α ↦ ?_⟩
  fin_cases α <;>
    simp [sec3RepairedCollection, sec3ExampleScheme, sec3ExampleEndpoints] <;> norm_num

/-- No elementary induction step on `Fin 4` is simultaneously allowed for `(sec3ExampleScheme,
{0, 1})` and applicable to `(sec3ExampleScheme, sec3ExampleEndpoints)`. -/
theorem not_isAllowedIRStep_and_isApplicableIRStep_sec3Example (s : IRElemStep (Fin 4)) :
    ¬ (IsAllowedIRStep sec3ExampleScheme ({0, 1} : Set (Fin 4)) s ∧
        IsApplicableIRStep s sec3ExampleScheme sec3ExampleEndpoints) := by
  rintro ⟨hall, happ⟩
  have hmem : s ∈ (Finset.univ.filter fun s : IRElemStep (Fin 4) ↦
      IsAllowedIRStep sec3ExampleScheme ({0, 1} : Set (Fin 4)) s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ s, hall⟩
  rw [filter_isAllowedIRStep_sec3ExampleScheme, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · rw [isApplicableIRStep_lb_iff] at happ
    norm_num [sec3ExampleScheme, sec3ExampleEndpoints] at happ
  · rw [isApplicableIRStep_rb_iff] at happ
    norm_num [sec3ExampleScheme, sec3ExampleEndpoints] at happ

end Counterexample

end Papers.arxiv_2609_40261

end
