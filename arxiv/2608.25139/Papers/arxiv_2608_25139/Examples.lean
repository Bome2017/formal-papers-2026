module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnd Hartmanns, Robert Modderman, "Path
   Abstraction for Markov Reward Models", arXiv:2608.25139, https://arxiv.org/abs/2608.25139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25139.NumericalRecipe

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Paper Examples and Non-Vacuity Witnesses

Formalization of the concrete examples from Hartmanns and Modderman, "Path Abstraction for Markov
Reward Models" (`arXiv:2608.25139`):

* Section 2.1 word-combinatorics examples (`|aabab|_{ab} = 2`, `|aaabaababb|_{aa} = 3`,
  `red({a, b})(a⁺ b c) = ac`, `red({p, i, n, g}, mapping) = map`).
* Figure 1: the 8-state MRM `ℳ` and its sequential path abstractions `ℳ₁`, `ℳ₁₂`,
  and `ℳ₁₂₃`, verified via Lemma 2, Theorem 4, isolated-state invariance, and Theorem 5.
* The counterexample refinement example: path `s₁ s₂ s₃ s₇` in `ℳ₁₂`
  refuting `E^{s₁}(◇ s₇) ≤ 10`.
* Joint non-vacuity witnesses exercising all main theorems on the non-degenerate 8-state MRM `ℳ`.
-/

public section

open scoped Computability

namespace Papers.arxiv_2608_25139

section WordExamples

/-- Example from Section 2.1 (`main.tex:274`): `|aabab|_{ab} = 2`. -/
theorem example_factorOcc_aabab :
    factorOcc ([0, 0, 1, 0, 1] : List (Fin 2)) [0, 1] = 2 := by
  rw [factorOcc_pair_eq_card_range]
  decide

/-- Example from Section 2.1 (`main.tex:274`): `|aaabaababb|_{aa} = 3`. -/
theorem example_factorOcc_aaabaababb :
    factorOcc ([0, 0, 0, 1, 0, 0, 1, 0, 1, 1] : List (Fin 2)) [0, 0] = 3 := by
  rw [factorOcc_pair_eq_card_range]
  decide

/-- Example from Section 2.1 (`main.tex:297`): `red({a, b}, a⁺ b c) = ac`. -/
theorem example_red_aPlus_bc (n : ℕ) :
    red ({(0 : Fin 3), 1} : Set (Fin 3)) (List.replicate (n + 1) 0 ++ [1, 2]) = [0, 2] := by
  induction n with
  | zero =>
    change red ({(0 : Fin 3), 1} : Set (Fin 3)) [0, 1, 2] = [0, 2]
    rw [red_cons_cons_of_mem (by simp) (by simp), red_cons_cons_of_not_mem (by simp), red_singleton]
  | succ k ih =>
    have hstep : List.replicate (k + 2) (0 : Fin 3) ++ [1, 2] =
        0 :: 0 :: (List.replicate k 0 ++ [1, 2]) := by
      simp [List.replicate_succ]
    rw [hstep, red_cons_cons_of_mem (by simp) (by simp)]
    simpa [List.replicate_succ] using ih

/-- Example from Section 2.1 (`main.tex:298`): `red({p, i, n, g}, mapping) = map`. -/
theorem example_red_mapping :
    red ({'p', 'i', 'n', 'g'} : Set Char)
      ['m', 'a', 'p', 'p', 'i', 'n', 'g'] = ['m', 'a', 'p'] := by
  rw [red_cons_cons_of_not_mem (by simp), red_cons_cons_of_not_mem (by simp),
    red_cons_cons_of_mem (by simp) (by simp), red_cons_cons_of_mem (by simp) (by simp),
    red_cons_cons_of_mem (by simp) (by simp), red_cons_cons_of_mem (by simp) (by simp),
    red_singleton]

end WordExamples

section FigureOneMRM

/-- State `s₁` of the 8-state MRM in Figure 1. -/
abbrev figS1 : Fin 8 := 0
/-- State `s₂` of the 8-state MRM in Figure 1. -/
abbrev figS2 : Fin 8 := 1
/-- State `s₃` of the 8-state MRM in Figure 1. -/
abbrev figS3 : Fin 8 := 2
/-- State `s₄` of the 8-state MRM in Figure 1. -/
abbrev figS4 : Fin 8 := 3
/-- State `s₅` of the 8-state MRM in Figure 1. -/
abbrev figS5 : Fin 8 := 4
/-- State `s₆` of the 8-state MRM in Figure 1. -/
abbrev figS6 : Fin 8 := 5
/-- State `s₇` of the 8-state MRM in Figure 1. -/
abbrev figS7 : Fin 8 := 6
/-- State `s₈` of the 8-state MRM in Figure 1. -/
abbrev figS8 : Fin 8 := 7

/-- Transition probability matrix of the Figure 1 MRM `ℳ`. -/
noncomputable def figOneTrans : Fin 8 → Fin 8 → ℝ
  | 0, 1 => 5 / 6
  | 0, 2 => 1 / 6
  | 1, 2 => 2 / 3
  | 1, 4 => 1 / 3
  | 2, 3 => 1
  | 3, 2 => 3 / 4
  | 3, 6 => 1 / 6
  | 3, 7 => 1 / 12
  | 4, 5 => 1
  | 5, 1 => 1 / 4
  | 5, 4 => 1 / 2
  | 5, 7 => 1 / 4
  | 6, 6 => 1
  | 7, 7 => 1
  | _, _ => 0

/-- Transition reward matrix of the Figure 1 MRM `ℳ`. -/
def figOneRewardMat : Fin 8 → Fin 8 → ℝ
  | 0, 1 => 2
  | 0, 2 => 3
  | 1, 2 => 2
  | 1, 4 => 3
  | 2, 3 => 1
  | 3, 2 => 5
  | 3, 6 => 4
  | 3, 7 => 3
  | 4, 5 => 2
  | 5, 1 => 1
  | 5, 4 => 2
  | 5, 7 => 8
  | 6, 6 => 2
  | 7, 7 => 4
  | _, _ => 0

/-- Classical MRM representation of Figure 1. -/
noncomputable def figOneClassical : ClassicalMRM (Fin 8) where
  init := figS1
  trans := Matrix.of figOneTrans
  trans_nonneg s t := by
    fin_cases s <;> fin_cases t <;> simp [figOneTrans] <;> norm_num
  sum_trans_le_one s := by
    fin_cases s <;> simp [Fin.sum_univ_eight, figOneTrans] <;> norm_num
  rewardMat := Matrix.of figOneRewardMat
  rewardMat_of_trans_eq_zero s t h := by
    fin_cases s <;> fin_cases t <;> simp [figOneTrans, figOneRewardMat] at h ⊢

/-- The 8-state free-monoid MRM `ℳ` of Figure 1. -/
noncomputable def figOneMRM : MRM (Fin 8) :=
  figOneClassical.toMRM

theorem figOneMRM_init : figOneMRM.init = figS1 := by
  rw [figOneMRM, ClassicalMRM.toMRM_init]
  rfl

theorem figOneMRM_prob_pair (s t : Fin 8) :
    figOneMRM.prob [s, t] = figOneTrans s t := by
  rw [figOneMRM, ClassicalMRM.toMRM_prob_pair]
  rfl

theorem figOneMRM_reward_pair (s t : Fin 8) :
    figOneMRM.reward [s, t] = figOneRewardMat s t := by
  rw [figOneMRM, ClassicalMRM.toMRM_reward_pair]
  rfl

/-- First abstraction set `A₁ = {s₂, s₅, s₆}` from Figure 1. -/
def figOneA1 : Set (Fin 8) := {figS2, figS5, figS6}
/-- Second abstraction set `A₂ = {s₃, s₄}` from Figure 1. -/
def figOneA2 : Set (Fin 8) := {figS3, figS4}
/-- Third abstraction set `A₃ = {s₁, s₂, s₃}` from Figure 1. -/
def figOneA3 : Set (Fin 8) := {figS1, figS2, figS3}
/-- Full non-absorbing abstraction set `{s₁, ..., s₆}` from Figure 1. -/
def figOneAAll : Set (Fin 8) := {figS1, figS2, figS3, figS4, figS5, figS6}

/-- First sequential abstraction `ℳ₁ = abstr(A₁, ℳ)`. -/
noncomputable def figOneM1 : MRM (Fin 8) := figOneMRM.pathAbstr figOneA1
/-- Second sequential abstraction `ℳ₁₂ = abstr(A₂, ℳ₁)`. -/
noncomputable def figOneM12 : MRM (Fin 8) := figOneM1.pathAbstr figOneA2
/-- Final sequential abstraction `ℳ₁₂₃ = abstr(A₃, ℳ₁₂)`. -/
noncomputable def figOneM123 : MRM (Fin 8) := figOneM12.pathAbstr figOneA3

/-- Helper to evaluate a subtype sum over a `Finset` via `Finset.sum_subtype` and rewrite the
underlying finset without abstracting dependent subtype binders. -/
private theorem sum_subtype_eq {α β : Type*} [AddCommMonoid β] {F G : Finset α} (hFG : F = G)
    (f : F → β) (g : α → β) (hfg : ∀ x : F, f x = g x.1) :
    ∑ x : F, f x = ∑ a ∈ G, g a := by
  calc ∑ x : F, f x = ∑ x : F, g x.1 := Finset.sum_congr rfl fun x _ ↦ hfg x
    _ = ∑ a ∈ F, g a := (Finset.sum_subtype F (fun _ ↦ Iff.rfl) g).symm
    _ = ∑ a ∈ G, g a := Finset.sum_congr hFG fun _ _ ↦ rfl

private theorem sum_triple_fin8 {a b c : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Fin 8 → ℝ) :
    ∑ x ∈ ({a, b, c} : Finset (Fin 8)), f x = f a + (f b + f c) := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]

/-- Helper: if `s ∉ A` and `t ∈ M.keptStates A`, then
`(M.pathAbstr A).prob [s, t] = M.prob [s, t]`. -/
private theorem pathAbstr_prob_pair_of_not_mem {S : Type*} [Fintype S] (M : MarkovChain S)
    (A : Set S) {s t : S} (hs : s ∉ A) (ht : t ∈ M.keptStates A) :
    (M.pathAbstr A).prob [s, t] = M.prob [s, t] := by
  have hsK : s ∈ M.keptStates A := (M.mem_keptStates_iff A).mpr (Or.inl hs)
  have hkept : [s, t] ∈ (letterLang (M.keptStates A))∗ :=
    mem_kstar_letterLang.mpr fun a ha ↦ by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hsK
      · rcases List.mem_singleton.mp ha with rfl; exact ht
  have hpm : prefixMin (redPreimage A {[s, t]}) = {[s, t]} := by
    by_cases htA : t ∈ A
    · exact (prefixMin_redPreimage_pair A s t).2.2.1 ⟨hs, htA⟩
    · exact (prefixMin_redPreimage_pair A s t).2.2.2 ⟨hs, htA⟩
  rw [M.pathAbstr_prob, abstrProb_of_kept M A (by simp) hkept, M.probMass_eq_tsum, hpm,
    ← prefixMin_singleton [s, t], ← M.probMass_eq_tsum, M.probMass_singleton]

/-- Helper: any state in `A \ I` is isolated after abstracting over `A`. -/
private theorem isIsolated_pathAbstr_of_not_kept {S : Type*} [Fintype S] (M : MarkovChain S)
    (A : Set S) {s : S} (hs : s ∉ M.keptStates A) :
    (M.pathAbstr A).IsIsolated s := by
  rw [MarkovChain.isIsolated_iff]
  intro r
  constructor
  · rw [M.pathAbstr_prob]
    exact abstrProb_of_not_kept M A (by simp) (fun h ↦ hs (mem_kstar_letterLang.mp h s (by simp)))
  · rw [M.pathAbstr_prob]
    exact abstrProb_of_not_kept M A (by simp) (fun h ↦ hs (mem_kstar_letterLang.mp h s (by simp)))

/-- Helper: an isolated state outside `A` remains isolated after abstracting over `A`. -/
private theorem isIsolated_pathAbstr_of_isIsolated {S : Type*} [Fintype S] (M : MarkovChain S)
    (A : Set S) {s : S} (hs : M.IsIsolated s) (hsA : s ∉ A) :
    (M.pathAbstr A).IsIsolated s := by
  rw [MarkovChain.isIsolated_iff] at hs ⊢
  intro r
  constructor
  · by_cases hrA : r ∈ A
    · rw [M.pathAbstr_prob]
      by_cases hk : [r, s] ∈ (letterLang (M.keptStates A))∗
      · rw [abstrProb_of_kept M A (by simp) hk, M.probMass_eq_zero_iff,
          (prefixMin_redPreimage_pair A r s).2.1 ⟨hrA, hsA⟩]
        intro w hw
        obtain ⟨u, _, rfl⟩ := mem_singleton_mul_kstar_mul_singleton.mp hw
        cases hrev : [r] ++ u using List.reverseRecOn with
        | nil => simp at hrev
        | append_singleton v b =>
          have hinfix : [b, s] <:+: (v ++ [b]) ++ [s] := ⟨v, [], by simp [List.append_assoc]⟩
          exact M.prob_eq_zero_of_infix_eq_zero hinfix (by simp) (hs b).1
      · exact abstrProb_of_not_kept M A (by simp) hk
    · by_cases hrK : r ∈ M.keptStates A
      · have hsK : s ∈ M.keptStates A := (M.mem_keptStates_iff A).mpr (Or.inl hsA)
        rw [pathAbstr_prob_pair_of_not_mem M A hrA hsK]
        exact (hs r).1
      · rw [M.pathAbstr_prob]
        exact abstrProb_of_not_kept M A (by simp)
          (fun h ↦ hrK (mem_kstar_letterLang.mp h r (by simp)))
  · by_cases hrK : r ∈ M.keptStates A
    · rw [pathAbstr_prob_pair_of_not_mem M A hsA hrK]
      exact (hs r).2
    · rw [M.pathAbstr_prob]
      exact abstrProb_of_not_kept M A (by simp)
        (fun h ↦ hrK (mem_kstar_letterLang.mp h r (by simp)))

/-! ### Step 1: Computing `ℳ₁ = abstr({s₂, s₅, s₆}, ℳ)` -/

theorem figOneM1_inputStates :
    figOneMRM.toMarkovChain.inputStates figOneA1 = {figS2} := by
  ext s
  rw [figOneMRM.toMarkovChain.mem_inputStates_iff]
  constructor
  · rintro ⟨hsA, hinit | ⟨r, hr, hpos⟩⟩
    · rw [figOneMRM_init] at hinit
      subst hinit
      simp only [figOneA1, Set.mem_insert_iff, Set.mem_singleton_iff] at hsA
      exact absurd hsA (by decide)
    · rcases hsA with rfl | rfl | rfl
      · rfl
      · exfalso
        rw [figOneMRM_prob_pair] at hpos
        fin_cases r <;> simp [figOneA1, figOneTrans] at hr hpos
      · exfalso
        rw [figOneMRM_prob_pair] at hpos
        fin_cases r <;> simp [figOneA1, figOneTrans] at hr hpos
  · rintro rfl
    refine ⟨Or.inl rfl, Or.inr ⟨figS1,
      (by simp only [figOneA1, Set.mem_insert_iff, Set.mem_singleton_iff]; decide), ?_⟩⟩
    rw [figOneMRM_prob_pair]; norm_num [figOneTrans]

theorem figOneM1_outputStates :
    figOneMRM.toMarkovChain.outputStates figOneA1 = {figS3, figS8} := by
  ext s
  rw [figOneMRM.toMarkovChain.mem_outputStates_iff]
  constructor
  · rintro ⟨hsA, r, hr, hpos⟩
    rw [figOneMRM_prob_pair] at hpos
    rcases hr with rfl | rfl | rfl
    · fin_cases s <;> simp [figOneA1, figOneTrans] at hsA hpos ⊢
    · fin_cases s <;> simp [figOneA1, figOneTrans] at hsA hpos ⊢
    · fin_cases s <;> simp [figOneA1, figOneTrans] at hsA hpos ⊢
  · rintro (rfl | rfl)
    · refine ⟨by simp only [figOneA1, Set.mem_insert_iff, Set.mem_singleton_iff]; decide,
        figS2, Or.inl rfl, by rw [figOneMRM_prob_pair]; norm_num [figOneTrans]⟩
    · refine ⟨by simp only [figOneA1, Set.mem_insert_iff, Set.mem_singleton_iff]; decide,
        figS6, Or.inr (Or.inr rfl), by rw [figOneMRM_prob_pair]; norm_num [figOneTrans]⟩

theorem figOneM1_reachingStates :
    figOneMRM.toMarkovChain.reachingStates figOneA1 = {figS2, figS5, figS6} := by
  ext s
  rw [figOneMRM.toMarkovChain.mem_reachingStates_iff]
  constructor
  · exact And.left
  · intro hs
    refine ⟨hs, ?_⟩
    rcases hs with rfl | rfl | rfl
    · refine ⟨[], by simp, figS3,
        by simp only [figOneA1, Set.mem_insert_iff, Set.mem_singleton_iff]; decide, ?_⟩
      change 0 < figOneMRM.prob [figS2, figS3]
      rw [figOneMRM_prob_pair]; norm_num [figOneTrans]
    · refine ⟨[figS6], by simp [figOneA1], figS8,
        by simp only [figOneA1, Set.mem_insert_iff, Set.mem_singleton_iff]; decide, ?_⟩
      change 0 < figOneMRM.prob [figS5, figS6, figS8]
      rw [figOneMRM.prob_cons_cons, figOneMRM_prob_pair, figOneMRM_prob_pair]
      norm_num [figOneTrans]
    · refine ⟨[], by simp, figS8,
        by simp only [figOneA1, Set.mem_insert_iff, Set.mem_singleton_iff]; decide, ?_⟩
      change 0 < figOneMRM.prob [figS6, figS8]
      rw [figOneMRM_prob_pair]; norm_num [figOneTrans]

theorem figOneM1_oneStepReachingStates :
    figOneMRM.toMarkovChain.oneStepReachingStates figOneA1 = {figS2, figS6} := by
  ext s
  rw [figOneMRM.toMarkovChain.mem_oneStepReachingStates_iff, figOneM1_outputStates]
  constructor
  · rintro ⟨hsA, t, ht, hpos⟩
    rw [figOneMRM_prob_pair] at hpos
    rcases hsA with rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso
      rcases ht with rfl | rfl <;>
        norm_num [figS3, figS5, figS8, figOneTrans] at hpos
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, figS3, Or.inl rfl, by rw [figOneMRM_prob_pair]; norm_num [figOneTrans]⟩
    · exact ⟨Or.inr (Or.inr rfl), figS8, Or.inr rfl,
        by rw [figOneMRM_prob_pair]; norm_num [figOneTrans]⟩

private theorem figOneM1_reachingFinset :
    figOneMRM.toMarkovChain.reachingFinset figOneA1 = {figS2, figS5, figS6} := by
  ext s
  rw [figOneMRM.toMarkovChain.mem_reachingFinset, figOneM1_reachingStates]
  simp

private theorem figOneM1_oneStepReachingFinset :
    figOneMRM.toMarkovChain.oneStepReachingFinset figOneA1 = {figS2, figS6} := by
  ext s
  rw [figOneMRM.toMarkovChain.mem_oneStepReachingFinset, figOneM1_oneStepReachingStates]
  simp

private noncomputable def figOneQ1Val : Fin 8 → Fin 8 → ℝ
  | 1, 1 => 6 / 5
  | 1, 4 => 4 / 5
  | 1, 5 => 4 / 5
  | 4, 1 => 3 / 5
  | 4, 4 => 12 / 5
  | 4, 5 => 12 / 5
  | 5, 1 => 3 / 5
  | 5, 4 => 7 / 5
  | 5, 5 => 12 / 5
  | _, _ => 0

private theorem figOneM1_fundamentalMatrix :
    figOneMRM.toMarkovChain.fundamentalMatrix figOneA1 =
      Matrix.of fun u v ↦ figOneQ1Val u.1 v.1 := by
  refine figOneMRM.toMarkovChain.fundamentalMatrix_eq_of_right_inv figOneA1 _ ?_
  ext u v
  rw [Matrix.mul_apply]
  have hu : u.1 ∈ ({figS2, figS5, figS6} : Finset (Fin 8)) := by
    rw [← figOneM1_reachingFinset]; exact u.2
  have hv : v.1 ∈ ({figS2, figS5, figS6} : Finset (Fin 8)) := by
    rw [← figOneM1_reachingFinset]; exact v.2
  rw [sum_subtype_eq figOneM1_reachingFinset _ (fun w ↦
    ((if u.1 = w then (1 : ℝ) else 0) - figOneTrans u.1 w) * figOneQ1Val w v.1) (fun w ↦ by
      rw [Matrix.sub_apply, Matrix.one_apply, MarkovChain.subTransMatrix_apply, Matrix.of_apply,
        figOneMRM_prob_pair]
      simp only [Subtype.ext_iff])]
  rw [sum_triple_fin8 (by decide) (by decide) (by decide)]
  simp only [Matrix.one_apply, Subtype.ext_iff, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
    simp only [hu, hv, figS2, figS5, figS6, figOneTrans, figOneQ1Val] <;> norm_num

theorem figOneM1_prob_s2_s3 : figOneM1.prob [figS2, figS3] = 4 / 5 := by
  have hs : figS2 ∈ figOneMRM.toMarkovChain.inputStates figOneA1 ∩
      figOneMRM.toMarkovChain.reachingStates figOneA1 := by
    rw [figOneM1_inputStates, figOneM1_reachingStates]; simp
  have ht : figS3 ∈ figOneMRM.toMarkovChain.outputStates figOneA1 := by
    rw [figOneM1_outputStates]; simp
  rw [figOneM1, MRM.pathAbstr_prob, ← MarkovChain.pathAbstr_prob,
    figOneMRM.toMarkovChain.pathAbstr_prob_pair_eq_sum_fundamentalMatrix figOneA1 hs ht,
    figOneM1_fundamentalMatrix]
  rw [sum_subtype_eq figOneM1_reachingFinset _ (fun r ↦ figOneQ1Val figS2 r * figOneTrans r figS3)
    (fun r ↦ by simp [figOneMRM_prob_pair]), sum_triple_fin8 (by decide) (by decide) (by decide)]
  norm_num [figS2, figS3, figS5, figS6, figOneQ1Val, figOneTrans]

theorem figOneM1_prob_s2_s8 : figOneM1.prob [figS2, figS8] = 1 / 5 := by
  have hs : figS2 ∈ figOneMRM.toMarkovChain.inputStates figOneA1 ∩
      figOneMRM.toMarkovChain.reachingStates figOneA1 := by
    rw [figOneM1_inputStates, figOneM1_reachingStates]; simp
  have ht : figS8 ∈ figOneMRM.toMarkovChain.outputStates figOneA1 := by
    rw [figOneM1_outputStates]; simp
  rw [figOneM1, MRM.pathAbstr_prob, ← MarkovChain.pathAbstr_prob,
    figOneMRM.toMarkovChain.pathAbstr_prob_pair_eq_sum_fundamentalMatrix figOneA1 hs ht,
    figOneM1_fundamentalMatrix]
  rw [sum_subtype_eq figOneM1_reachingFinset _ (fun r ↦ figOneQ1Val figS2 r * figOneTrans r figS8)
    (fun r ↦ by simp [figOneMRM_prob_pair]), sum_triple_fin8 (by decide) (by decide) (by decide)]
  norm_num [figS2, figS5, figS6, figS8, figOneQ1Val, figOneTrans]

theorem figOneM1_reward_s2_s3 : figOneM1.reward [figS2, figS3] = 4 := by
  have hs : figS2 ∈ figOneMRM.toMarkovChain.inputStates figOneA1 ∩
      figOneMRM.toMarkovChain.reachingStates figOneA1 := by
    rw [figOneM1_inputStates, figOneM1_reachingStates]; simp
  have ht : figS3 ∈ figOneMRM.toMarkovChain.outputStates figOneA1 := by
    rw [figOneM1_outputStates]; simp
  have hpos : 0 < (figOneMRM.pathAbstr figOneA1).prob [figS2, figS3] := by
    rw [← figOneM1, figOneM1_prob_s2_s3]; norm_num
  have h := figOneMRM.prob_mul_reward_pathAbstr_eq_matrix_formula figOneA1 hs ht hpos
  dsimp only at h
  rw [← figOneM1] at h
  simp_rw [figOneMRM.toMarkovChain.mul_singleTransMatrix_mul_apply, figOneM1_fundamentalMatrix,
    Matrix.of_apply, MarkovChain.oneStepToReaching_val, figOneMRM_prob_pair,
    figOneMRM_reward_pair] at h
  have h1 :
      (∑ r : figOneMRM.toMarkovChain.oneStepReachingFinset figOneA1,
        ∑ i : figOneMRM.toMarkovChain.reachingFinset figOneA1,
          ∑ j : figOneMRM.toMarkovChain.reachingFinset figOneA1,
            figOneQ1Val figS2 i.1 * figOneTrans i.1 j.1 * figOneQ1Val j.1 r.1 *
              figOneTrans r.1 figS3 * figOneRewardMat i.1 j.1) = 8 / 5 := by
    rw [sum_subtype_eq figOneM1_oneStepReachingFinset _ (fun r ↦
      ∑ i ∈ ({figS2, figS5, figS6} : Finset (Fin 8)),
        ∑ j ∈ ({figS2, figS5, figS6} : Finset (Fin 8)),
          figOneQ1Val figS2 i * figOneTrans i j * figOneQ1Val j r *
            figOneTrans r figS3 * figOneRewardMat i j) (fun r ↦ by
      rw [sum_subtype_eq figOneM1_reachingFinset _ (fun i ↦
        ∑ j ∈ ({figS2, figS5, figS6} : Finset (Fin 8)),
          figOneQ1Val figS2 i * figOneTrans i j * figOneQ1Val j r.1 *
            figOneTrans r.1 figS3 * figOneRewardMat i j) (fun i ↦
        sum_subtype_eq figOneM1_reachingFinset _ _ (fun _ ↦ rfl))])]
    rw [Finset.sum_pair (by decide)]
    simp_rw [sum_triple_fin8 (by decide : figS2 ≠ figS5) (by decide : figS2 ≠ figS6)
      (by decide : figS5 ≠ figS6)]
    norm_num [figS2, figS3, figS5, figS6, figOneQ1Val, figOneTrans, figOneRewardMat]
  set sU : figOneMRM.toMarkovChain.reachingFinset figOneA1 :=
    ⟨figS2, (figOneMRM.toMarkovChain.mem_reachingFinset figOneA1).mpr hs.2⟩
  have h3 :
      (∑ i ∈ (Finset.univ : Finset (figOneMRM.toMarkovChain.reachingFinset figOneA1)).erase sU,
        ((Matrix.of fun u v : figOneMRM.toMarkovChain.reachingFinset figOneA1 ↦
            figOneQ1Val u.1 v.1) - 1) sU i *
          figOneTrans i.1 figS3 * figOneRewardMat i.1 figS3) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_ne : i.1 ≠ figS2 := fun heq ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext heq)
    have hi_mem : i.1 ∈ ({figS2, figS5, figS6} : Finset (Fin 8)) := by
      rw [← figOneM1_reachingFinset]; exact i.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
    rcases hi_mem with h' | h' | h'
    · exact absurd h' hi_ne
    · simp [h', figS3, figS5, figOneTrans]
    · simp [h', figS3, figS6, figOneTrans]
  rw [h1, h3, figOneM1_prob_s2_s3] at h
  norm_num [figS2, figS3, figOneQ1Val, figOneTrans, figOneRewardMat] at h
  linarith

theorem figOneM1_reward_s2_s8 : figOneM1.reward [figS2, figS8] = 19 := by
  have hs : figS2 ∈ figOneMRM.toMarkovChain.inputStates figOneA1 ∩
      figOneMRM.toMarkovChain.reachingStates figOneA1 := by
    rw [figOneM1_inputStates, figOneM1_reachingStates]; simp
  have ht : figS8 ∈ figOneMRM.toMarkovChain.outputStates figOneA1 := by
    rw [figOneM1_outputStates]; simp
  have hpos : 0 < (figOneMRM.pathAbstr figOneA1).prob [figS2, figS8] := by
    rw [← figOneM1, figOneM1_prob_s2_s8]; norm_num
  have h := figOneMRM.prob_mul_reward_pathAbstr_eq_matrix_formula figOneA1 hs ht hpos
  dsimp only at h
  rw [← figOneM1] at h
  simp_rw [figOneMRM.toMarkovChain.mul_singleTransMatrix_mul_apply, figOneM1_fundamentalMatrix,
    Matrix.of_apply, MarkovChain.oneStepToReaching_val, figOneMRM_prob_pair,
    figOneMRM_reward_pair] at h
  have h1 :
      (∑ r : figOneMRM.toMarkovChain.oneStepReachingFinset figOneA1,
        ∑ i : figOneMRM.toMarkovChain.reachingFinset figOneA1,
          ∑ j : figOneMRM.toMarkovChain.reachingFinset figOneA1,
            figOneQ1Val figS2 i.1 * figOneTrans i.1 j.1 * figOneQ1Val j.1 r.1 *
              figOneTrans r.1 figS8 * figOneRewardMat i.1 j.1) = 11 / 5 := by
    rw [sum_subtype_eq figOneM1_oneStepReachingFinset _ (fun r ↦
      ∑ i ∈ ({figS2, figS5, figS6} : Finset (Fin 8)),
        ∑ j ∈ ({figS2, figS5, figS6} : Finset (Fin 8)),
          figOneQ1Val figS2 i * figOneTrans i j * figOneQ1Val j r *
            figOneTrans r figS8 * figOneRewardMat i j) (fun r ↦ by
      rw [sum_subtype_eq figOneM1_reachingFinset _ (fun i ↦
        ∑ j ∈ ({figS2, figS5, figS6} : Finset (Fin 8)),
          figOneQ1Val figS2 i * figOneTrans i j * figOneQ1Val j r.1 *
            figOneTrans r.1 figS8 * figOneRewardMat i j) (fun i ↦
        sum_subtype_eq figOneM1_reachingFinset _ _ (fun _ ↦ rfl))])]
    rw [Finset.sum_pair (by decide)]
    simp_rw [sum_triple_fin8 (by decide : figS2 ≠ figS5) (by decide : figS2 ≠ figS6)
      (by decide : figS5 ≠ figS6)]
    norm_num [figS2, figS5, figS6, figS8, figOneQ1Val, figOneTrans, figOneRewardMat]
  set sU : figOneMRM.toMarkovChain.reachingFinset figOneA1 :=
    ⟨figS2, (figOneMRM.toMarkovChain.mem_reachingFinset figOneA1).mpr hs.2⟩
  have h3 :
      (∑ i ∈ (Finset.univ : Finset (figOneMRM.toMarkovChain.reachingFinset figOneA1)).erase sU,
        ((Matrix.of fun u v : figOneMRM.toMarkovChain.reachingFinset figOneA1 ↦
            figOneQ1Val u.1 v.1) - 1) sU i *
          figOneTrans i.1 figS8 * figOneRewardMat i.1 figS8) = 8 / 5 := by
    let s6U : figOneMRM.toMarkovChain.reachingFinset figOneA1 :=
      ⟨figS6, (figOneMRM.toMarkovChain.mem_reachingFinset figOneA1).mpr
        (by rw [figOneM1_reachingStates]; simp)⟩
    have hmem6 : s6U ∈ (Finset.univ : Finset _).erase sU := by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Subtype.ext_iff, s6U, sU]
      decide
    rw [← Finset.add_sum_erase _ _ hmem6]
    have hrest : ∀ i ∈ ((Finset.univ : Finset _).erase sU).erase s6U,
        ((Matrix.of fun u v : figOneMRM.toMarkovChain.reachingFinset figOneA1 ↦
            figOneQ1Val u.1 v.1) - 1) sU i *
          figOneTrans i.1 figS8 * figOneRewardMat i.1 figS8 = 0 := by
      intro i hi
      have hne6 : i.1 ≠ figS6 := fun heq ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext heq)
      have hne2 : i.1 ≠ figS2 := fun heq ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Subtype.ext heq)
      have hmem : i.1 ∈ ({figS2, figS5, figS6} : Finset (Fin 8)) := by
        rw [← figOneM1_reachingFinset]; exact i.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h' | h'
      · exact absurd h' hne2
      · simp [h', figS5, figS8, figOneTrans]
      · exact absurd h' hne6
    rw [Finset.sum_eq_zero hrest, add_zero]
    have hne26 : sU ≠ s6U := fun h ↦ absurd (congrArg Subtype.val h) (show figS2 ≠ figS6 by decide)
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_ne hne26, sU, s6U]
    norm_num [figS2, figS6, figS8, figOneQ1Val, figOneTrans, figOneRewardMat]
  rw [h1, h3, figOneM1_prob_s2_s8] at h
  norm_num [figS2, figS8, figOneQ1Val, figOneTrans, figOneRewardMat] at h
  linarith

theorem figOneM1_prob_outer {s t : Fin 8} (hs : s ∉ figOneA1)
    (ht : t ≠ figS5 ∧ t ≠ figS6) :
    figOneM1.prob [s, t] = figOneTrans s t := by
  have htK : t ∈ figOneMRM.toMarkovChain.keptStates figOneA1 := by
    rw [figOneMRM.toMarkovChain.mem_keptStates_iff, figOneM1_inputStates]
    by_cases h2 : t = figS2
    · exact Or.inr h2
    · exact Or.inl (by simp [figOneA1, h2, ht.1, ht.2])
  rw [figOneM1, MRM.pathAbstr_prob, ← MarkovChain.pathAbstr_prob,
    pathAbstr_prob_pair_of_not_mem figOneMRM.toMarkovChain figOneA1 hs htK, figOneMRM_prob_pair]

theorem figOneM1_reward_outer {s t : Fin 8} (hs : s ∉ figOneA1)
    (ht : t ≠ figS5 ∧ t ≠ figS6) :
    figOneM1.reward [s, t] = figOneRewardMat s t := by
  have htK : t ∈ figOneMRM.toMarkovChain.keptStates figOneA1 := by
    rw [figOneMRM.toMarkovChain.mem_keptStates_iff, figOneM1_inputStates]
    by_cases h2 : t = figS2
    · exact Or.inr h2
    · exact Or.inl (by simp [figOneA1, h2, ht.1, ht.2])
  rw [figOneM1, figOneMRM.pathAbstr_reward_pair_of_not_mem figOneA1 hs htK, figOneMRM_reward_pair]

theorem figOneM1_isIsolated_s5 : figOneM1.toMarkovChain.IsIsolated figS5 := by
  rw [figOneM1, MRM.pathAbstr_toMarkovChain]
  refine isIsolated_pathAbstr_of_not_kept figOneMRM.toMarkovChain figOneA1 ?_
  rw [figOneMRM.toMarkovChain.mem_keptStates_iff, figOneM1_inputStates]
  simp only [figOneA1, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

theorem figOneM1_isIsolated_s6 : figOneM1.toMarkovChain.IsIsolated figS6 := by
  rw [figOneM1, MRM.pathAbstr_toMarkovChain]
  refine isIsolated_pathAbstr_of_not_kept figOneMRM.toMarkovChain figOneA1 ?_
  rw [figOneMRM.toMarkovChain.mem_keptStates_iff, figOneM1_inputStates]
  simp only [figOneA1, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- Explicit transition matrix of `ℳ₁`. -/
private noncomputable def figOneM1Trans : Fin 8 → Fin 8 → ℝ
  | 0, 1 => 5 / 6
  | 0, 2 => 1 / 6
  | 1, 2 => 4 / 5
  | 1, 7 => 1 / 5
  | 2, 3 => 1
  | 3, 2 => 3 / 4
  | 3, 6 => 1 / 6
  | 3, 7 => 1 / 12
  | 6, 6 => 1
  | 7, 7 => 1
  | _, _ => 0

private theorem figOneM1_prob_pair (s t : Fin 8) :
    figOneM1.prob [s, t] = figOneM1Trans s t := by
  by_cases hs5 : s = figS5
  · subst hs5
    have h0 := ((MarkovChain.isIsolated_iff _ _).mp figOneM1_isIsolated_s5 t).2
    fin_cases t <;> simpa [figOneM1Trans] using h0
  by_cases hs6 : s = figS6
  · subst hs6
    have h0 := ((MarkovChain.isIsolated_iff _ _).mp figOneM1_isIsolated_s6 t).2
    fin_cases t <;> simpa [figOneM1Trans] using h0
  by_cases ht5 : t = figS5
  · subst ht5
    have h0 := ((MarkovChain.isIsolated_iff _ _).mp figOneM1_isIsolated_s5 s).1
    fin_cases s <;> simpa [figOneM1Trans] using h0
  by_cases ht6 : t = figS6
  · subst ht6
    have h0 := ((MarkovChain.isIsolated_iff _ _).mp figOneM1_isIsolated_s6 s).1
    fin_cases s <;> simpa [figOneM1Trans] using h0
  by_cases hs2 : s = figS2
  · subst hs2
    by_cases ht3 : t = figS3
    · subst ht3; exact figOneM1_prob_s2_s3
    by_cases ht8 : t = figS8
    · subst ht8; exact figOneM1_prob_s2_s8
    have hsum := figOneM1.sum_prob_pair_le_one figS2
    have hsplit : figOneM1.prob [figS2, figS3] + figOneM1.prob [figS2, figS8] +
        figOneM1.prob [figS2, t] ≤ ∑ u : Fin 8, figOneM1.prob [figS2, u] := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({figS3, figS8, t} : Finset (Fin 8)))
        (fun u _ _ ↦ figOneM1.prob_nonneg [figS2, u])
      have hne38 : figS3 ≠ figS8 := by decide
      have hne3t : figS3 ≠ t := fun h ↦ ht3 h.symm
      have hne8t : figS8 ≠ t := fun h ↦ ht8 h.symm
      rw [Finset.sum_insert (by simp [hne38, hne3t]), Finset.sum_insert (by simp [hne8t]),
        Finset.sum_singleton] at hle
      linarith
    rw [figOneM1_prob_s2_s3, figOneM1_prob_s2_s8] at hsplit
    have h0 : figOneM1.prob [figS2, t] = 0 := by linarith [figOneM1.prob_nonneg [figS2, t]]
    fin_cases t <;> simp_all [figOneM1Trans]
  · have hsA1 : s ∉ figOneA1 := by simp [figOneA1, hs2, hs5, hs6]
    rw [figOneM1_prob_outer hsA1 ⟨ht5, ht6⟩]
    fin_cases s <;> fin_cases t <;> simp_all [figOneTrans, figOneM1Trans]

/-! ### Step 2: Computing `ℳ₁₂ = abstr({s₃, s₄}, ℳ₁)` -/

theorem figOneM12_inputStates :
    figOneM1.toMarkovChain.inputStates figOneA2 = {figS3} := by
  ext s
  rw [figOneM1.toMarkovChain.mem_inputStates_iff]
  constructor
  · rintro ⟨hsA, hinit | ⟨r, hr, hpos⟩⟩
    · have hi : figOneM1.toMarkovChain.init = figS1 := by
        rw [figOneM1, MRM.pathAbstr_toMarkovChain, MarkovChain.pathAbstr_init, figOneMRM_init]
      rw [hi] at hinit
      subst hinit
      simp only [figOneA2, Set.mem_insert_iff, Set.mem_singleton_iff] at hsA
      exact absurd hsA (by decide)
    · rcases hsA with rfl | rfl
      · rfl
      · exfalso
        change 0 < figOneM1.prob [r, figS4] at hpos
        rw [figOneM1_prob_pair] at hpos
        fin_cases r <;> simp [figOneA2, figOneM1Trans] at hr hpos
  · rintro rfl
    refine ⟨Or.inl rfl, Or.inr ⟨figS1,
      (by simp only [figOneA2, Set.mem_insert_iff, Set.mem_singleton_iff]; decide), ?_⟩⟩
    rw [figOneM1_prob_pair]; norm_num [figS1, figS3, figOneM1Trans]

theorem figOneM12_outputStates :
    figOneM1.toMarkovChain.outputStates figOneA2 = {figS7, figS8} := by
  ext s
  rw [figOneM1.toMarkovChain.mem_outputStates_iff]
  constructor
  · rintro ⟨hsA, r, hr, hpos⟩
    change 0 < figOneM1.prob [r, s] at hpos
    rw [figOneM1_prob_pair] at hpos
    rcases hr with rfl | rfl
    · fin_cases s <;> simp [figOneA2, figOneM1Trans] at hsA hpos ⊢
    · fin_cases s <;> simp [figOneA2, figOneM1Trans] at hsA hpos ⊢
  · rintro (rfl | rfl)
    · refine ⟨by simp only [figOneA2, Set.mem_insert_iff, Set.mem_singleton_iff]; decide,
        figS4, Or.inr rfl, ?_⟩
      rw [figOneM1_prob_pair]; norm_num [figS4, figS7, figOneM1Trans]
    · refine ⟨by simp only [figOneA2, Set.mem_insert_iff, Set.mem_singleton_iff]; decide,
        figS4, Or.inr rfl, ?_⟩
      rw [figOneM1_prob_pair]; norm_num [figS4, figS8, figOneM1Trans]

theorem figOneM12_reachingStates :
    figOneM1.toMarkovChain.reachingStates figOneA2 = {figS3, figS4} := by
  ext s
  rw [figOneM1.toMarkovChain.mem_reachingStates_iff]
  constructor
  · exact And.left
  · intro hs
    refine ⟨hs, ?_⟩
    rcases hs with rfl | rfl
    · refine ⟨[figS4], by simp [figOneA2], figS7,
        by simp only [figOneA2, Set.mem_insert_iff, Set.mem_singleton_iff]; decide, ?_⟩
      change 0 < figOneM1.prob [figS3, figS4, figS7]
      rw [figOneM1.prob_cons_cons, figOneM1_prob_pair, figOneM1_prob_pair]
      norm_num [figS3, figS4, figS7, figOneM1Trans]
    · refine ⟨[], by simp, figS7,
        by simp only [figOneA2, Set.mem_insert_iff, Set.mem_singleton_iff]; decide, ?_⟩
      change 0 < figOneM1.prob [figS4, figS7]
      rw [figOneM1_prob_pair]; norm_num [figS4, figS7, figOneM1Trans]

theorem figOneM12_oneStepReachingStates :
    figOneM1.toMarkovChain.oneStepReachingStates figOneA2 = {figS4} := by
  ext s
  rw [figOneM1.toMarkovChain.mem_oneStepReachingStates_iff, figOneM12_outputStates]
  constructor
  · rintro ⟨hsA, t, ht, hpos⟩
    change 0 < figOneM1.prob [s, t] at hpos
    rw [figOneM1_prob_pair] at hpos
    rcases hsA with rfl | rfl
    · exfalso
      rcases ht with rfl | rfl <;> norm_num [figS3, figS7, figS8, figOneM1Trans] at hpos
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, figS7, Or.inl rfl, ?_⟩
    rw [figOneM1_prob_pair]; norm_num [figS4, figS7, figOneM1Trans]

private theorem figOneM12_reachingFinset :
    figOneM1.toMarkovChain.reachingFinset figOneA2 = {figS3, figS4} := by
  ext s
  rw [figOneM1.toMarkovChain.mem_reachingFinset, figOneM12_reachingStates]
  simp

private theorem figOneM12_oneStepReachingFinset :
    figOneM1.toMarkovChain.oneStepReachingFinset figOneA2 = {figS4} := by
  ext s
  rw [figOneM1.toMarkovChain.mem_oneStepReachingFinset, figOneM12_oneStepReachingStates]
  simp

private def figOneQ2Val : Fin 8 → Fin 8 → ℝ
  | 2, 2 => 4
  | 2, 3 => 4
  | 3, 2 => 3
  | 3, 3 => 4
  | _, _ => 0

private theorem figOneM12_fundamentalMatrix :
    figOneM1.toMarkovChain.fundamentalMatrix figOneA2 =
      Matrix.of fun u v ↦ figOneQ2Val u.1 v.1 := by
  refine figOneM1.toMarkovChain.fundamentalMatrix_eq_of_right_inv figOneA2 _ ?_
  ext u v
  rw [Matrix.mul_apply]
  have hu : u.1 ∈ ({figS3, figS4} : Finset (Fin 8)) := by
    rw [← figOneM12_reachingFinset]; exact u.2
  have hv : v.1 ∈ ({figS3, figS4} : Finset (Fin 8)) := by
    rw [← figOneM12_reachingFinset]; exact v.2
  rw [sum_subtype_eq figOneM12_reachingFinset _ (fun w ↦
    ((if u.1 = w then (1 : ℝ) else 0) - figOneM1Trans u.1 w) * figOneQ2Val w v.1) (fun w ↦ by
      rw [Matrix.sub_apply, Matrix.one_apply, MarkovChain.subTransMatrix_apply, Matrix.of_apply,
        figOneM1_prob_pair]
      simp only [Subtype.ext_iff]),
    Finset.sum_pair (by decide)]
  simp only [Matrix.one_apply, Subtype.ext_iff, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
  rcases hu with hu | hu <;> rcases hv with hv | hv <;>
    simp only [hu, hv, figS3, figS4, figOneM1Trans, figOneQ2Val] <;> norm_num

theorem figOneM12_prob_s3_s7 : figOneM12.prob [figS3, figS7] = 2 / 3 := by
  have hs : figS3 ∈ figOneM1.toMarkovChain.inputStates figOneA2 ∩
      figOneM1.toMarkovChain.reachingStates figOneA2 := by
    rw [figOneM12_inputStates, figOneM12_reachingStates]; simp
  have ht : figS7 ∈ figOneM1.toMarkovChain.outputStates figOneA2 := by
    rw [figOneM12_outputStates]; simp
  rw [figOneM12, MRM.pathAbstr_prob, ← MarkovChain.pathAbstr_prob,
    figOneM1.toMarkovChain.pathAbstr_prob_pair_eq_sum_fundamentalMatrix figOneA2 hs ht,
    figOneM12_fundamentalMatrix]
  rw [sum_subtype_eq figOneM12_reachingFinset _
      (fun r ↦ figOneQ2Val figS3 r * figOneM1Trans r figS7)
      (fun r ↦ by simp [figOneM1_prob_pair]), Finset.sum_pair (by decide)]
  norm_num [figS3, figS4, figS7, figOneQ2Val, figOneM1Trans]

theorem figOneM12_prob_s3_s8 : figOneM12.prob [figS3, figS8] = 1 / 3 := by
  have hs : figS3 ∈ figOneM1.toMarkovChain.inputStates figOneA2 ∩
      figOneM1.toMarkovChain.reachingStates figOneA2 := by
    rw [figOneM12_inputStates, figOneM12_reachingStates]; simp
  have ht : figS8 ∈ figOneM1.toMarkovChain.outputStates figOneA2 := by
    rw [figOneM12_outputStates]; simp
  rw [figOneM12, MRM.pathAbstr_prob, ← MarkovChain.pathAbstr_prob,
    figOneM1.toMarkovChain.pathAbstr_prob_pair_eq_sum_fundamentalMatrix figOneA2 hs ht,
    figOneM12_fundamentalMatrix]
  rw [sum_subtype_eq figOneM12_reachingFinset _
      (fun r ↦ figOneQ2Val figS3 r * figOneM1Trans r figS8)
      (fun r ↦ by simp [figOneM1_prob_pair]), Finset.sum_pair (by decide)]
  norm_num [figS3, figS4, figS8, figOneQ2Val, figOneM1Trans]

private theorem figOneM1_reward_s3_s4 : figOneM1.reward [figS3, figS4] = 1 := by
  rw [figOneM1_reward_outer
    (by simp only [figOneA1, Set.mem_insert_iff, Set.mem_singleton_iff]; decide) (by decide)]
  rfl

private theorem figOneM1_reward_s4_s3 : figOneM1.reward [figS4, figS3] = 5 := by
  rw [figOneM1_reward_outer
    (by simp only [figOneA1, Set.mem_insert_iff, Set.mem_singleton_iff]; decide) (by decide)]
  rfl

theorem figOneM12_reward_s3_s7 : figOneM12.reward [figS3, figS7] = 23 := by
  have hs : figS3 ∈ figOneM1.toMarkovChain.inputStates figOneA2 ∩
      figOneM1.toMarkovChain.reachingStates figOneA2 := by
    rw [figOneM12_inputStates, figOneM12_reachingStates]; simp
  have ht : figS7 ∈ figOneM1.toMarkovChain.outputStates figOneA2 := by
    rw [figOneM12_outputStates]; simp
  have hpos : 0 < (figOneM1.pathAbstr figOneA2).prob [figS3, figS7] := by
    rw [← figOneM12, figOneM12_prob_s3_s7]; norm_num
  have h := figOneM1.prob_mul_reward_pathAbstr_eq_matrix_formula figOneA2 hs ht hpos
  dsimp only at h
  rw [← figOneM12] at h
  simp_rw [figOneM1.toMarkovChain.mul_singleTransMatrix_mul_apply, figOneM12_fundamentalMatrix,
    Matrix.of_apply, MarkovChain.oneStepToReaching_val, figOneM1_prob_pair] at h
  have hr47 : figOneM1.reward [figS4, figS7] = 4 := by
    rw [figOneM1_reward_outer
      (by simp only [figOneA1, Set.mem_insert_iff, Set.mem_singleton_iff]; decide) (by decide)]
    rfl
  have h1 :
      (∑ r : figOneM1.toMarkovChain.oneStepReachingFinset figOneA2,
        ∑ i : figOneM1.toMarkovChain.reachingFinset figOneA2,
          ∑ j : figOneM1.toMarkovChain.reachingFinset figOneA2,
            figOneQ2Val figS3 i.1 * figOneM1Trans i.1 j.1 * figOneQ2Val j.1 r.1 *
              figOneM1Trans r.1 figS7 * figOneM1.reward [i.1, j.1]) = 38 / 3 := by
    rw [sum_subtype_eq figOneM12_oneStepReachingFinset _ (fun r ↦
      ∑ i ∈ ({figS3, figS4} : Finset (Fin 8)),
        ∑ j ∈ ({figS3, figS4} : Finset (Fin 8)),
          figOneQ2Val figS3 i * figOneM1Trans i j * figOneQ2Val j r *
            figOneM1Trans r figS7 * figOneM1.reward [i, j]) (fun r ↦ by
      rw [sum_subtype_eq figOneM12_reachingFinset _ (fun i ↦
        ∑ j ∈ ({figS3, figS4} : Finset (Fin 8)),
          figOneQ2Val figS3 i * figOneM1Trans i j * figOneQ2Val j r.1 *
            figOneM1Trans r.1 figS7 * figOneM1.reward [i, j]) (fun i ↦
        sum_subtype_eq figOneM12_reachingFinset _ _ (fun _ ↦ rfl))])]
    rw [Finset.sum_singleton]
    simp_rw [Finset.sum_pair (by decide : figS3 ≠ figS4)]
    rw [figOneM1_reward_s3_s4, figOneM1_reward_s4_s3]
    norm_num [figS3, figS4, figS7, figOneQ2Val, figOneM1Trans]
  set s3U : figOneM1.toMarkovChain.reachingFinset figOneA2 :=
    ⟨figS3, (figOneM1.toMarkovChain.mem_reachingFinset figOneA2).mpr hs.2⟩
  have h3 :
      (∑ i ∈ (Finset.univ : Finset (figOneM1.toMarkovChain.reachingFinset figOneA2)).erase s3U,
        ((Matrix.of fun u v : figOneM1.toMarkovChain.reachingFinset figOneA2 ↦
            figOneQ2Val u.1 v.1) - 1) s3U i *
          figOneM1Trans i.1 figS7 * figOneM1.reward [i.1, figS7]) = 8 / 3 := by
    let s4U : figOneM1.toMarkovChain.reachingFinset figOneA2 :=
      ⟨figS4, (figOneM1.toMarkovChain.mem_reachingFinset figOneA2).mpr
        (by rw [figOneM12_reachingStates]; simp)⟩
    have herase : (Finset.univ : Finset _).erase s3U = {s4U} := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton, ne_eq,
        Subtype.ext_iff]
      dsimp only [s3U, s4U]
      have hmem : i.1 ∈ ({figS3, figS4} : Finset (Fin 8)) := by
        rw [← figOneM12_reachingFinset]; exact i.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h' <;> rw [h'] <;> decide
    rw [herase, Finset.sum_singleton]
    have hne : s3U ≠ s4U := fun h ↦ absurd (congrArg Subtype.val h) (show figS3 ≠ figS4 by decide)
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_ne hne, s3U, s4U, hr47]
    norm_num [figS3, figS4, figS7, figOneQ2Val, figOneM1Trans]
  rw [h1, h3, figOneM12_prob_s3_s7] at h
  norm_num [figS3, figS7, figOneQ2Val, figOneM1Trans] at h
  linarith

theorem figOneM12_reward_s3_s8 : figOneM12.reward [figS3, figS8] = 22 := by
  have hs : figS3 ∈ figOneM1.toMarkovChain.inputStates figOneA2 ∩
      figOneM1.toMarkovChain.reachingStates figOneA2 := by
    rw [figOneM12_inputStates, figOneM12_reachingStates]; simp
  have ht : figS8 ∈ figOneM1.toMarkovChain.outputStates figOneA2 := by
    rw [figOneM12_outputStates]; simp
  have hpos : 0 < (figOneM1.pathAbstr figOneA2).prob [figS3, figS8] := by
    rw [← figOneM12, figOneM12_prob_s3_s8]; norm_num
  have h := figOneM1.prob_mul_reward_pathAbstr_eq_matrix_formula figOneA2 hs ht hpos
  dsimp only at h
  rw [← figOneM12] at h
  simp_rw [figOneM1.toMarkovChain.mul_singleTransMatrix_mul_apply, figOneM12_fundamentalMatrix,
    Matrix.of_apply, MarkovChain.oneStepToReaching_val, figOneM1_prob_pair] at h
  have hr48 : figOneM1.reward [figS4, figS8] = 3 := by
    rw [figOneM1_reward_outer
      (by simp only [figOneA1, Set.mem_insert_iff, Set.mem_singleton_iff]; decide) (by decide)]
    rfl
  have h1 :
      (∑ r : figOneM1.toMarkovChain.oneStepReachingFinset figOneA2,
        ∑ i : figOneM1.toMarkovChain.reachingFinset figOneA2,
          ∑ j : figOneM1.toMarkovChain.reachingFinset figOneA2,
            figOneQ2Val figS3 i.1 * figOneM1Trans i.1 j.1 * figOneQ2Val j.1 r.1 *
              figOneM1Trans r.1 figS8 * figOneM1.reward [i.1, j.1]) = 19 / 3 := by
    rw [sum_subtype_eq figOneM12_oneStepReachingFinset _ (fun r ↦
      ∑ i ∈ ({figS3, figS4} : Finset (Fin 8)),
        ∑ j ∈ ({figS3, figS4} : Finset (Fin 8)),
          figOneQ2Val figS3 i * figOneM1Trans i j * figOneQ2Val j r *
            figOneM1Trans r figS8 * figOneM1.reward [i, j]) (fun r ↦ by
      rw [sum_subtype_eq figOneM12_reachingFinset _ (fun i ↦
        ∑ j ∈ ({figS3, figS4} : Finset (Fin 8)),
          figOneQ2Val figS3 i * figOneM1Trans i j * figOneQ2Val j r.1 *
            figOneM1Trans r.1 figS8 * figOneM1.reward [i, j]) (fun i ↦
        sum_subtype_eq figOneM12_reachingFinset _ _ (fun _ ↦ rfl))])]
    rw [Finset.sum_singleton]
    simp_rw [Finset.sum_pair (by decide : figS3 ≠ figS4)]
    rw [figOneM1_reward_s3_s4, figOneM1_reward_s4_s3]
    norm_num [figS3, figS4, figS8, figOneQ2Val, figOneM1Trans]
  set s3U : figOneM1.toMarkovChain.reachingFinset figOneA2 :=
    ⟨figS3, (figOneM1.toMarkovChain.mem_reachingFinset figOneA2).mpr hs.2⟩
  have h3 :
      (∑ i ∈ (Finset.univ : Finset (figOneM1.toMarkovChain.reachingFinset figOneA2)).erase s3U,
        ((Matrix.of fun u v : figOneM1.toMarkovChain.reachingFinset figOneA2 ↦
            figOneQ2Val u.1 v.1) - 1) s3U i *
          figOneM1Trans i.1 figS8 * figOneM1.reward [i.1, figS8]) = 1 := by
    let s4U : figOneM1.toMarkovChain.reachingFinset figOneA2 :=
      ⟨figS4, (figOneM1.toMarkovChain.mem_reachingFinset figOneA2).mpr
        (by rw [figOneM12_reachingStates]; simp)⟩
    have herase : (Finset.univ : Finset _).erase s3U = {s4U} := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton, ne_eq,
        Subtype.ext_iff]
      dsimp only [s3U, s4U]
      have hmem : i.1 ∈ ({figS3, figS4} : Finset (Fin 8)) := by
        rw [← figOneM12_reachingFinset]; exact i.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h' <;> rw [h'] <;> decide
    rw [herase, Finset.sum_singleton]
    have hne : s3U ≠ s4U := fun h ↦ absurd (congrArg Subtype.val h) (show figS3 ≠ figS4 by decide)
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_ne hne, s3U, s4U, hr48]
    norm_num [figS3, figS4, figS8, figOneQ2Val, figOneM1Trans]
  rw [h1, h3, figOneM12_prob_s3_s8] at h
  norm_num [figS3, figS8, figOneQ2Val, figOneM1Trans] at h
  linarith

theorem figOneM12_prob_outer {s t : Fin 8} (hs : s ∉ figOneA2) (ht : t ≠ figS4) :
    figOneM12.prob [s, t] = figOneM1.prob [s, t] := by
  have htK : t ∈ figOneM1.toMarkovChain.keptStates figOneA2 := by
    rw [figOneM1.toMarkovChain.mem_keptStates_iff, figOneM12_inputStates]
    by_cases h3 : t = figS3
    · exact Or.inr h3
    · exact Or.inl (by simp [figOneA2, h3, ht])
  rw [figOneM12, MRM.pathAbstr_prob, ← MarkovChain.pathAbstr_prob]
  exact pathAbstr_prob_pair_of_not_mem figOneM1.toMarkovChain figOneA2 hs htK

theorem figOneM12_reward_outer {s t : Fin 8} (hs : s ∉ figOneA2) (ht : t ≠ figS4) :
    figOneM12.reward [s, t] = figOneM1.reward [s, t] := by
  have htK : t ∈ figOneM1.toMarkovChain.keptStates figOneA2 := by
    rw [figOneM1.toMarkovChain.mem_keptStates_iff, figOneM12_inputStates]
    by_cases h3 : t = figS3
    · exact Or.inr h3
    · exact Or.inl (by simp [figOneA2, h3, ht])
  exact figOneM1.pathAbstr_reward_pair_of_not_mem figOneA2 hs htK

theorem figOneM12_isIsolated_s4 : figOneM12.toMarkovChain.IsIsolated figS4 := by
  rw [figOneM12, MRM.pathAbstr_toMarkovChain]
  refine isIsolated_pathAbstr_of_not_kept figOneM1.toMarkovChain figOneA2 ?_
  rw [figOneM1.toMarkovChain.mem_keptStates_iff, figOneM12_inputStates]
  simp only [figOneA2, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

theorem figOneM12_isIsolated_s5 : figOneM12.toMarkovChain.IsIsolated figS5 := by
  rw [figOneM12, MRM.pathAbstr_toMarkovChain]
  exact isIsolated_pathAbstr_of_isIsolated _ figOneA2 figOneM1_isIsolated_s5
    (by simp only [figOneA2, Set.mem_insert_iff, Set.mem_singleton_iff]; decide)

theorem figOneM12_isIsolated_s6 : figOneM12.toMarkovChain.IsIsolated figS6 := by
  rw [figOneM12, MRM.pathAbstr_toMarkovChain]
  exact isIsolated_pathAbstr_of_isIsolated _ figOneA2 figOneM1_isIsolated_s6
    (by simp only [figOneA2, Set.mem_insert_iff, Set.mem_singleton_iff]; decide)

/-- Explicit transition matrix of `ℳ₁₂`. -/
private noncomputable def figOneM12Trans : Fin 8 → Fin 8 → ℝ
  | 0, 1 => 5 / 6
  | 0, 2 => 1 / 6
  | 1, 2 => 4 / 5
  | 1, 7 => 1 / 5
  | 2, 6 => 2 / 3
  | 2, 7 => 1 / 3
  | 6, 6 => 1
  | 7, 7 => 1
  | _, _ => 0

private theorem figOneM12_prob_pair (s t : Fin 8) :
    figOneM12.prob [s, t] = figOneM12Trans s t := by
  by_cases hs4 : s = figS4
  · subst hs4
    have h0 := ((MarkovChain.isIsolated_iff _ _).mp figOneM12_isIsolated_s4 t).2
    fin_cases t <;> simpa [figOneM12Trans] using h0
  by_cases ht4 : t = figS4
  · subst ht4
    have h0 := ((MarkovChain.isIsolated_iff _ _).mp figOneM12_isIsolated_s4 s).1
    fin_cases s <;> simpa [figOneM12Trans] using h0
  by_cases hs3 : s = figS3
  · subst hs3
    by_cases ht7 : t = figS7
    · subst ht7; exact figOneM12_prob_s3_s7
    by_cases ht8 : t = figS8
    · subst ht8; exact figOneM12_prob_s3_s8
    have hsum := figOneM12.sum_prob_pair_le_one figS3
    have hsplit : figOneM12.prob [figS3, figS7] + figOneM12.prob [figS3, figS8] +
        figOneM12.prob [figS3, t] ≤ ∑ u : Fin 8, figOneM12.prob [figS3, u] := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({figS7, figS8, t} : Finset (Fin 8)))
        (fun u _ _ ↦ figOneM12.prob_nonneg [figS3, u])
      have hne78 : figS7 ≠ figS8 := by decide
      have hne7t : figS7 ≠ t := fun h ↦ ht7 h.symm
      have hne8t : figS8 ≠ t := fun h ↦ ht8 h.symm
      rw [Finset.sum_insert (by simp [hne78, hne7t]), Finset.sum_insert (by simp [hne8t]),
        Finset.sum_singleton] at hle
      linarith
    rw [figOneM12_prob_s3_s7, figOneM12_prob_s3_s8] at hsplit
    have h0 : figOneM12.prob [figS3, t] = 0 := by linarith [figOneM12.prob_nonneg [figS3, t]]
    fin_cases t <;> simp_all [figOneM12Trans]
  · have hsA2 : s ∉ figOneA2 := by simp [figOneA2, hs3, hs4]
    rw [figOneM12_prob_outer hsA2 ht4, figOneM1_prob_pair]
    fin_cases s <;> fin_cases t <;> simp_all [figOneM1Trans, figOneM12Trans]

/-! ### Step 3: Computing `ℳ₁₂₃ = abstr({s₁, s₂, s₃}, ℳ₁₂)` -/

theorem figOneM123_inputStates :
    figOneM12.toMarkovChain.inputStates figOneA3 = {figS1} := by
  ext s
  rw [figOneM12.toMarkovChain.mem_inputStates_iff]
  have hi : figOneM12.toMarkovChain.init = figS1 := by
    rw [figOneM12, MRM.pathAbstr_toMarkovChain, MarkovChain.pathAbstr_init, figOneM1,
      MRM.pathAbstr_toMarkovChain, MarkovChain.pathAbstr_init, figOneMRM_init]
  constructor
  · rintro ⟨hsA, hinit | ⟨r, hr, hpos⟩⟩
    · exact hinit.trans hi
    · rcases hsA with rfl | rfl | rfl
      · rfl
      · exfalso
        change 0 < figOneM12.prob [r, figS2] at hpos
        rw [figOneM12_prob_pair] at hpos
        fin_cases r <;> simp [figOneA3, figOneM12Trans] at hr hpos
      · exfalso
        change 0 < figOneM12.prob [r, figS3] at hpos
        rw [figOneM12_prob_pair] at hpos
        fin_cases r <;> simp [figOneA3, figOneM12Trans] at hr hpos
  · rintro rfl
    exact ⟨Or.inl rfl, Or.inl hi.symm⟩

theorem figOneM123_outputStates :
    figOneM12.toMarkovChain.outputStates figOneA3 = {figS7, figS8} := by
  ext s
  rw [figOneM12.toMarkovChain.mem_outputStates_iff]
  constructor
  · rintro ⟨hsA, r, hr, hpos⟩
    change 0 < figOneM12.prob [r, s] at hpos
    rw [figOneM12_prob_pair] at hpos
    rcases hr with rfl | rfl | rfl
    · fin_cases s <;> simp [figOneA3, figOneM12Trans] at hsA hpos ⊢
    · fin_cases s <;> simp [figOneA3, figOneM12Trans] at hsA hpos ⊢
    · fin_cases s <;> simp [figOneA3, figOneM12Trans] at hsA hpos ⊢
  · rintro (rfl | rfl)
    · refine ⟨by simp only [figOneA3, Set.mem_insert_iff, Set.mem_singleton_iff]; decide,
        figS3, Or.inr (Or.inr rfl), ?_⟩
      rw [figOneM12_prob_s3_s7]; norm_num
    · refine ⟨by simp only [figOneA3, Set.mem_insert_iff, Set.mem_singleton_iff]; decide,
        figS3, Or.inr (Or.inr rfl), ?_⟩
      rw [figOneM12_prob_s3_s8]; norm_num

theorem figOneM123_reachingStates :
    figOneM12.toMarkovChain.reachingStates figOneA3 = {figS1, figS2, figS3} := by
  ext s
  rw [figOneM12.toMarkovChain.mem_reachingStates_iff]
  constructor
  · exact And.left
  · intro hs
    refine ⟨hs, ?_⟩
    rcases hs with rfl | rfl | rfl
    · refine ⟨[figS3], by simp [figOneA3], figS7,
        by simp only [figOneA3, Set.mem_insert_iff, Set.mem_singleton_iff]; decide, ?_⟩
      change 0 < figOneM12.prob [figS1, figS3, figS7]
      rw [figOneM12.prob_cons_cons, figOneM12_prob_pair, figOneM12_prob_s3_s7]
      norm_num [figS1, figS3, figOneM12Trans]
    · refine ⟨[], by simp, figS8,
        by simp only [figOneA3, Set.mem_insert_iff, Set.mem_singleton_iff]; decide, ?_⟩
      change 0 < figOneM12.prob [figS2, figS8]
      rw [figOneM12_prob_pair]; norm_num [figS2, figS8, figOneM12Trans]
    · refine ⟨[], by simp, figS7,
        by simp only [figOneA3, Set.mem_insert_iff, Set.mem_singleton_iff]; decide, ?_⟩
      change 0 < figOneM12.prob [figS3, figS7]
      rw [figOneM12_prob_s3_s7]; norm_num

theorem figOneM123_oneStepReachingStates :
    figOneM12.toMarkovChain.oneStepReachingStates figOneA3 = {figS2, figS3} := by
  ext s
  rw [figOneM12.toMarkovChain.mem_oneStepReachingStates_iff, figOneM123_outputStates]
  constructor
  · rintro ⟨hsA, t, ht, hpos⟩
    change 0 < figOneM12.prob [s, t] at hpos
    rw [figOneM12_prob_pair] at hpos
    rcases hsA with rfl | rfl | rfl
    · exfalso
      rcases ht with rfl | rfl <;> norm_num [figS1, figS7, figS8, figOneM12Trans] at hpos
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨Or.inr (Or.inl rfl), figS8, Or.inr rfl, ?_⟩
      rw [figOneM12_prob_pair]; norm_num [figS2, figS8, figOneM12Trans]
    · refine ⟨Or.inr (Or.inr rfl), figS7, Or.inl rfl, ?_⟩
      rw [figOneM12_prob_s3_s7]; norm_num

private theorem figOneM123_reachingFinset :
    figOneM12.toMarkovChain.reachingFinset figOneA3 = {figS1, figS2, figS3} := by
  ext s
  rw [figOneM12.toMarkovChain.mem_reachingFinset, figOneM123_reachingStates]
  simp

private theorem figOneM123_oneStepReachingFinset :
    figOneM12.toMarkovChain.oneStepReachingFinset figOneA3 = {figS2, figS3} := by
  ext s
  rw [figOneM12.toMarkovChain.mem_oneStepReachingFinset, figOneM123_oneStepReachingStates]
  simp

private noncomputable def figOneQ3Val : Fin 8 → Fin 8 → ℝ
  | 0, 0 => 1
  | 0, 1 => 5 / 6
  | 0, 2 => 5 / 6
  | 1, 1 => 1
  | 1, 2 => 4 / 5
  | 2, 2 => 1
  | _, _ => 0

private theorem figOneM123_fundamentalMatrix :
    figOneM12.toMarkovChain.fundamentalMatrix figOneA3 =
      Matrix.of fun u v ↦ figOneQ3Val u.1 v.1 := by
  refine figOneM12.toMarkovChain.fundamentalMatrix_eq_of_right_inv figOneA3 _ ?_
  ext u v
  rw [Matrix.mul_apply]
  have hu : u.1 ∈ ({figS1, figS2, figS3} : Finset (Fin 8)) := by
    rw [← figOneM123_reachingFinset]; exact u.2
  have hv : v.1 ∈ ({figS1, figS2, figS3} : Finset (Fin 8)) := by
    rw [← figOneM123_reachingFinset]; exact v.2
  rw [sum_subtype_eq figOneM123_reachingFinset _ (fun w ↦
    ((if u.1 = w then (1 : ℝ) else 0) - figOneM12Trans u.1 w) * figOneQ3Val w v.1) (fun w ↦ by
      rw [Matrix.sub_apply, Matrix.one_apply, MarkovChain.subTransMatrix_apply, Matrix.of_apply,
        figOneM12_prob_pair]
      simp only [Subtype.ext_iff]),
    sum_triple_fin8 (by decide) (by decide) (by decide)]
  simp only [Matrix.one_apply, Subtype.ext_iff, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
    simp only [hu, hv, figS1, figS2, figS3, figOneM12Trans, figOneQ3Val] <;> norm_num

theorem figOneM123_prob_s1_s7 : figOneM123.prob [figS1, figS7] = 5 / 9 := by
  have hs : figS1 ∈ figOneM12.toMarkovChain.inputStates figOneA3 ∩
      figOneM12.toMarkovChain.reachingStates figOneA3 := by
    rw [figOneM123_inputStates, figOneM123_reachingStates]; simp
  have ht : figS7 ∈ figOneM12.toMarkovChain.outputStates figOneA3 := by
    rw [figOneM123_outputStates]; simp
  rw [figOneM123, MRM.pathAbstr_prob, ← MarkovChain.pathAbstr_prob,
    figOneM12.toMarkovChain.pathAbstr_prob_pair_eq_sum_fundamentalMatrix figOneA3 hs ht,
    figOneM123_fundamentalMatrix]
  rw [sum_subtype_eq figOneM123_reachingFinset _
      (fun r ↦ figOneQ3Val figS1 r * figOneM12Trans r figS7)
      (fun r ↦ by simp [figOneM12_prob_pair]), sum_triple_fin8 (by decide) (by decide) (by decide)]
  norm_num [figS1, figS2, figS3, figS7, figOneQ3Val, figOneM12Trans]

theorem figOneM123_prob_s1_s8 : figOneM123.prob [figS1, figS8] = 4 / 9 := by
  have hs : figS1 ∈ figOneM12.toMarkovChain.inputStates figOneA3 ∩
      figOneM12.toMarkovChain.reachingStates figOneA3 := by
    rw [figOneM123_inputStates, figOneM123_reachingStates]; simp
  have ht : figS8 ∈ figOneM12.toMarkovChain.outputStates figOneA3 := by
    rw [figOneM123_outputStates]; simp
  rw [figOneM123, MRM.pathAbstr_prob, ← MarkovChain.pathAbstr_prob,
    figOneM12.toMarkovChain.pathAbstr_prob_pair_eq_sum_fundamentalMatrix figOneA3 hs ht,
    figOneM123_fundamentalMatrix]
  rw [sum_subtype_eq figOneM123_reachingFinset _
      (fun r ↦ figOneQ3Val figS1 r * figOneM12Trans r figS8)
      (fun r ↦ by simp [figOneM12_prob_pair]), sum_triple_fin8 (by decide) (by decide) (by decide)]
  norm_num [figS1, figS2, figS3, figS8, figOneQ3Val, figOneM12Trans]

private theorem figOneM12_reward_s1_s2 : figOneM12.reward [figS1, figS2] = 2 := by
  rw [figOneM12_reward_outer
      (by simp only [figOneA2, Set.mem_insert_iff, Set.mem_singleton_iff]; decide) (by decide),
    figOneM1_reward_outer
      (by simp only [figOneA1, Set.mem_insert_iff, Set.mem_singleton_iff]; decide) (by decide)]
  rfl

private theorem figOneM12_reward_s1_s3 : figOneM12.reward [figS1, figS3] = 3 := by
  rw [figOneM12_reward_outer
      (by simp only [figOneA2, Set.mem_insert_iff, Set.mem_singleton_iff]; decide) (by decide),
    figOneM1_reward_outer
      (by simp only [figOneA1, Set.mem_insert_iff, Set.mem_singleton_iff]; decide) (by decide)]
  rfl

private theorem figOneM12_reward_s2_s3 : figOneM12.reward [figS2, figS3] = 4 := by
  rw [figOneM12_reward_outer
      (by simp only [figOneA2, Set.mem_insert_iff, Set.mem_singleton_iff]; decide) (by decide),
    figOneM1_reward_s2_s3]

private theorem figOneM12_reward_s2_s8 : figOneM12.reward [figS2, figS8] = 19 := by
  rw [figOneM12_reward_outer
      (by simp only [figOneA2, Set.mem_insert_iff, Set.mem_singleton_iff]; decide) (by decide),
    figOneM1_reward_s2_s8]

theorem figOneM123_reward_s1_s7 : figOneM123.reward [figS1, figS7] = 142 / 5 := by
  have hs : figS1 ∈ figOneM12.toMarkovChain.inputStates figOneA3 ∩
      figOneM12.toMarkovChain.reachingStates figOneA3 := by
    rw [figOneM123_inputStates, figOneM123_reachingStates]; simp
  have ht : figS7 ∈ figOneM12.toMarkovChain.outputStates figOneA3 := by
    rw [figOneM123_outputStates]; simp
  have hpos : 0 < (figOneM12.pathAbstr figOneA3).prob [figS1, figS7] := by
    rw [← figOneM123, figOneM123_prob_s1_s7]; norm_num
  have h := figOneM12.prob_mul_reward_pathAbstr_eq_matrix_formula figOneA3 hs ht hpos
  dsimp only at h
  rw [← figOneM123] at h
  simp_rw [figOneM12.toMarkovChain.mul_singleTransMatrix_mul_apply, figOneM123_fundamentalMatrix,
    Matrix.of_apply, MarkovChain.oneStepToReaching_val, figOneM12_prob_pair] at h
  have h1 :
      (∑ r : figOneM12.toMarkovChain.oneStepReachingFinset figOneA3,
        ∑ i : figOneM12.toMarkovChain.reachingFinset figOneA3,
          ∑ j : figOneM12.toMarkovChain.reachingFinset figOneA3,
            figOneQ3Val figS1 i.1 * figOneM12Trans i.1 j.1 * figOneQ3Val j.1 r.1 *
              figOneM12Trans r.1 figS7 * figOneM12.reward [i.1, j.1]) = 3 := by
    rw [sum_subtype_eq figOneM123_oneStepReachingFinset _ (fun r ↦
      ∑ i ∈ ({figS1, figS2, figS3} : Finset (Fin 8)),
        ∑ j ∈ ({figS1, figS2, figS3} : Finset (Fin 8)),
          figOneQ3Val figS1 i * figOneM12Trans i j * figOneQ3Val j r *
            figOneM12Trans r figS7 * figOneM12.reward [i, j]) (fun r ↦ by
      rw [sum_subtype_eq figOneM123_reachingFinset _ (fun i ↦
        ∑ j ∈ ({figS1, figS2, figS3} : Finset (Fin 8)),
          figOneQ3Val figS1 i * figOneM12Trans i j * figOneQ3Val j r.1 *
            figOneM12Trans r.1 figS7 * figOneM12.reward [i, j]) (fun i ↦
        sum_subtype_eq figOneM123_reachingFinset _ _ (fun _ ↦ rfl))])]
    rw [Finset.sum_pair (by decide)]
    simp_rw [sum_triple_fin8 (by decide : figS1 ≠ figS2) (by decide : figS1 ≠ figS3)
      (by decide : figS2 ≠ figS3)]
    rw [figOneM12_reward_s1_s2, figOneM12_reward_s1_s3, figOneM12_reward_s2_s3]
    norm_num [figS1, figS2, figS3, figS7, figOneQ3Val, figOneM12Trans]
  set s1U : figOneM12.toMarkovChain.reachingFinset figOneA3 :=
    ⟨figS1, (figOneM12.toMarkovChain.mem_reachingFinset figOneA3).mpr hs.2⟩
  have h3 :
      (∑ i ∈ (Finset.univ : Finset (figOneM12.toMarkovChain.reachingFinset figOneA3)).erase s1U,
        ((Matrix.of fun u v : figOneM12.toMarkovChain.reachingFinset figOneA3 ↦
            figOneQ3Val u.1 v.1) - 1) s1U i *
          figOneM12Trans i.1 figS7 * figOneM12.reward [i.1, figS7]) = 115 / 9 := by
    let s2U : figOneM12.toMarkovChain.reachingFinset figOneA3 :=
      ⟨figS2, (figOneM12.toMarkovChain.mem_reachingFinset figOneA3).mpr
        (by rw [figOneM123_reachingStates]; simp)⟩
    let s3U : figOneM12.toMarkovChain.reachingFinset figOneA3 :=
      ⟨figS3, (figOneM12.toMarkovChain.mem_reachingFinset figOneA3).mpr
        (by rw [figOneM123_reachingStates]; simp)⟩
    have herase : (Finset.univ : Finset _).erase s1U = {s2U, s3U} := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton, ne_eq, Subtype.ext_iff]
      dsimp only [s1U, s2U, s3U]
      have hmem : i.1 ∈ ({figS1, figS2, figS3} : Finset (Fin 8)) := by
        rw [← figOneM123_reachingFinset]; exact i.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h' | h' <;> rw [h'] <;> decide
    have hne23 : s2U ≠ s3U := fun h ↦ absurd (congrArg Subtype.val h) (show figS2 ≠ figS3 by decide)
    rw [herase, Finset.sum_pair hne23]
    have hne12 : s1U ≠ s2U := fun h ↦ absurd (congrArg Subtype.val h) (show figS1 ≠ figS2 by decide)
    have hne13 : s1U ≠ s3U := fun h ↦ absurd (congrArg Subtype.val h) (show figS1 ≠ figS3 by decide)
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_ne hne12,
      Matrix.one_apply_ne hne13, s1U, s2U, s3U, figOneM12_reward_s3_s7]
    norm_num [figS1, figS2, figS3, figS7, figOneQ3Val, figOneM12Trans]
  rw [h1, h3, figOneM123_prob_s1_s7] at h
  norm_num [figS1, figS7, figOneQ3Val, figOneM12Trans] at h
  linarith

theorem figOneM123_reward_s1_s8 : figOneM123.reward [figS1, figS8] = 25 := by
  have hs : figS1 ∈ figOneM12.toMarkovChain.inputStates figOneA3 ∩
      figOneM12.toMarkovChain.reachingStates figOneA3 := by
    rw [figOneM123_inputStates, figOneM123_reachingStates]; simp
  have ht : figS8 ∈ figOneM12.toMarkovChain.outputStates figOneA3 := by
    rw [figOneM123_outputStates]; simp
  have hpos : 0 < (figOneM12.pathAbstr figOneA3).prob [figS1, figS8] := by
    rw [← figOneM123, figOneM123_prob_s1_s8]; norm_num
  have h := figOneM12.prob_mul_reward_pathAbstr_eq_matrix_formula figOneA3 hs ht hpos
  dsimp only at h
  rw [← figOneM123] at h
  simp_rw [figOneM12.toMarkovChain.mul_singleTransMatrix_mul_apply, figOneM123_fundamentalMatrix,
    Matrix.of_apply, MarkovChain.oneStepToReaching_val, figOneM12_prob_pair] at h
  have h1 :
      (∑ r : figOneM12.toMarkovChain.oneStepReachingFinset figOneA3,
        ∑ i : figOneM12.toMarkovChain.reachingFinset figOneA3,
          ∑ j : figOneM12.toMarkovChain.reachingFinset figOneA3,
            figOneQ3Val figS1 i.1 * figOneM12Trans i.1 j.1 * figOneQ3Val j.1 r.1 *
              figOneM12Trans r.1 figS8 * figOneM12.reward [i.1, j.1]) = 11 / 6 := by
    rw [sum_subtype_eq figOneM123_oneStepReachingFinset _ (fun r ↦
      ∑ i ∈ ({figS1, figS2, figS3} : Finset (Fin 8)),
        ∑ j ∈ ({figS1, figS2, figS3} : Finset (Fin 8)),
          figOneQ3Val figS1 i * figOneM12Trans i j * figOneQ3Val j r *
            figOneM12Trans r figS8 * figOneM12.reward [i, j]) (fun r ↦ by
      rw [sum_subtype_eq figOneM123_reachingFinset _ (fun i ↦
        ∑ j ∈ ({figS1, figS2, figS3} : Finset (Fin 8)),
          figOneQ3Val figS1 i * figOneM12Trans i j * figOneQ3Val j r.1 *
            figOneM12Trans r.1 figS8 * figOneM12.reward [i, j]) (fun i ↦
        sum_subtype_eq figOneM123_reachingFinset _ _ (fun _ ↦ rfl))])]
    rw [Finset.sum_pair (by decide)]
    simp_rw [sum_triple_fin8 (by decide : figS1 ≠ figS2) (by decide : figS1 ≠ figS3)
      (by decide : figS2 ≠ figS3)]
    rw [figOneM12_reward_s1_s2, figOneM12_reward_s1_s3, figOneM12_reward_s2_s3]
    norm_num [figS1, figS2, figS3, figS8, figOneQ3Val, figOneM12Trans]
  set s1U : figOneM12.toMarkovChain.reachingFinset figOneA3 :=
    ⟨figS1, (figOneM12.toMarkovChain.mem_reachingFinset figOneA3).mpr hs.2⟩
  have h3 :
      (∑ i ∈ (Finset.univ : Finset (figOneM12.toMarkovChain.reachingFinset figOneA3)).erase s1U,
        ((Matrix.of fun u v : figOneM12.toMarkovChain.reachingFinset figOneA3 ↦
            figOneQ3Val u.1 v.1) - 1) s1U i *
          figOneM12Trans i.1 figS8 * figOneM12.reward [i.1, figS8]) = 167 / 18 := by
    let s2U : figOneM12.toMarkovChain.reachingFinset figOneA3 :=
      ⟨figS2, (figOneM12.toMarkovChain.mem_reachingFinset figOneA3).mpr
        (by rw [figOneM123_reachingStates]; simp)⟩
    let s3U : figOneM12.toMarkovChain.reachingFinset figOneA3 :=
      ⟨figS3, (figOneM12.toMarkovChain.mem_reachingFinset figOneA3).mpr
        (by rw [figOneM123_reachingStates]; simp)⟩
    have herase : (Finset.univ : Finset _).erase s1U = {s2U, s3U} := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton, ne_eq, Subtype.ext_iff]
      dsimp only [s1U, s2U, s3U]
      have hmem : i.1 ∈ ({figS1, figS2, figS3} : Finset (Fin 8)) := by
        rw [← figOneM123_reachingFinset]; exact i.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h' | h' <;> rw [h'] <;> decide
    have hne23 : s2U ≠ s3U := fun h ↦ absurd (congrArg Subtype.val h) (show figS2 ≠ figS3 by decide)
    rw [herase, Finset.sum_pair hne23]
    have hne12 : s1U ≠ s2U := fun h ↦ absurd (congrArg Subtype.val h) (show figS1 ≠ figS2 by decide)
    have hne13 : s1U ≠ s3U := fun h ↦ absurd (congrArg Subtype.val h) (show figS1 ≠ figS3 by decide)
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_ne hne12,
      Matrix.one_apply_ne hne13, s1U, s2U, s3U, figOneM12_reward_s2_s8, figOneM12_reward_s3_s8]
    norm_num [figS1, figS2, figS3, figS8, figOneQ3Val, figOneM12Trans]
  rw [h1, h3, figOneM123_prob_s1_s8] at h
  norm_num [figS1, figS8, figOneQ3Val, figOneM12Trans] at h
  linarith

/-! ### Full Model Checking & Counterexample Refinement (`main.tex:452, 656–659, 771`) -/

/-- Remark after Theorem 4 (`main.tex:771–772`): sequential abstraction yields the full abstraction
`ℳ₁₂₃ = abstr({s₁, ..., s₆}, ℳ)` by isolated-state invariance and monotonic absorption. -/
theorem figOneM123_eq_fullAbstr :
    figOneM123 = figOneMRM.pathAbstr figOneAAll := by
  have hset : insert figS4 (insert figS5 (insert figS6 figOneA3)) = figOneAAll := by
    ext x
    simp [figOneA3, figOneAAll]
    tauto
  calc figOneM123
      = figOneM12.pathAbstr figOneA3 := rfl
    _ = figOneM12.pathAbstr (insert figS6 figOneA3) :=
        (figOneM12.pathAbstr_insert_isolated figOneA3 figOneM12_isIsolated_s6).symm
    _ = figOneM12.pathAbstr (insert figS5 (insert figS6 figOneA3)) :=
        (figOneM12.pathAbstr_insert_isolated _ figOneM12_isIsolated_s5).symm
    _ = figOneM12.pathAbstr (insert figS4 (insert figS5 (insert figS6 figOneA3))) :=
        (figOneM12.pathAbstr_insert_isolated _ figOneM12_isIsolated_s4).symm
    _ = figOneM12.pathAbstr figOneAAll := by rw [hset]
    _ = figOneM1.pathAbstr figOneAAll :=
        figOneM1.pathAbstr_monab (by intro x hx; rcases hx with rfl | rfl <;> simp [figOneAAll])
    _ = figOneMRM.pathAbstr figOneAAll :=
        figOneMRM.pathAbstr_monab
          (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp [figOneAAll])

/-- Exact reachability probability `P^{s₁}(◇ s₇) = 5/9` (`main.tex:452`). -/
theorem figOne_reachProb_s7 :
    figOneMRM.toMarkovChain.reachProb figOneAAll figS7 = 5 / 9 := by
  rw [← figOneMRM.toMarkovChain.pathAbstr_prob_eq_reachProb figOneAAll
    (by simp [figOneMRM_init, figOneAAll])
    (by simp only [figOneAAll, Set.mem_insert_iff, Set.mem_singleton_iff]; decide)]
  rw [figOneMRM_init, MarkovChain.pathAbstr_prob, ← MRM.pathAbstr_prob, ← figOneM123_eq_fullAbstr]
  exact figOneM123_prob_s1_s7

/-- Exact expected reward `E^{s₁}(◇ s₇) = 142/9` (`main.tex:452`). -/
theorem figOne_expectedReward_s7 :
    figOneMRM.expectedReward figOneAAll figS7 = 142 / 9 := by
  rw [← figOneMRM.pathAbstr_prob_mul_reward_eq_expectedReward figOneAAll
    (by simp [figOneMRM_init, figOneAAll])
    (by simp only [figOneAAll, Set.mem_insert_iff, Set.mem_singleton_iff]; decide)]
  rw [← figOneM123_eq_fullAbstr, figOneMRM_init, figOneM123_prob_s1_s7, figOneM123_reward_s1_s7]
  norm_num

/-- Exact expected reward `E^{s₁}(◇ s₈) = 100/9` (`main.tex:452`). -/
theorem figOne_expectedReward_s8 :
    figOneMRM.expectedReward figOneAAll figS8 = 100 / 9 := by
  rw [← figOneMRM.pathAbstr_prob_mul_reward_eq_expectedReward figOneAAll
    (by simp [figOneMRM_init, figOneAAll])
    (by simp only [figOneAAll, Set.mem_insert_iff, Set.mem_singleton_iff]; decide)]
  rw [← figOneM123_eq_fullAbstr, figOneMRM_init, figOneM123_prob_s1_s8, figOneM123_reward_s1_s8]
  norm_num

/-- Exact total expected reward `E^{s₁}(◇ {s₇, s₈}) = 242/9` (`main.tex:452`). -/
theorem figOne_expectedReward_total :
    figOneMRM.expectedReward figOneAAll figS7 + figOneMRM.expectedReward figOneAAll figS8 =
      242 / 9 := by
  rw [figOne_expectedReward_s7, figOne_expectedReward_s8]
  norm_num

/-- Counterexample example (`main.tex:656–659`): path `s₁ s₂ s₃ s₇` in `ℳ₁₂` has probability `4/9`
and reward `29`, refuting `E^{s₁}(◇ s₇) ≤ 10`. -/
theorem figOneM12_counterexample :
    figOneM12.prob [figS1, figS2, figS3, figS7] = 4 / 9 ∧
    figOneM12.reward [figS1, figS2, figS3, figS7] = 29 ∧
    10 < figOneM12.prob [figS1, figS2, figS3, figS7] *
      figOneM12.reward [figS1, figS2, figS3, figS7] ∧
    10 < figOneMRM.expectedReward figOneAAll figS7 := by
  have hp12 : figOneM12.prob [figS1, figS2] = 5 / 6 := by
    rw [figOneM12_prob_pair]; rfl
  have hp23 : figOneM12.prob [figS2, figS3] = 4 / 5 := by
    rw [figOneM12_prob_pair]; rfl
  have hp37 : figOneM12.prob [figS3, figS7] = 2 / 3 := figOneM12_prob_s3_s7
  have hp_all : figOneM12.prob [figS1, figS2, figS3, figS7] = 4 / 9 := by
    rw [figOneM12.prob_cons_cons figS1 figS2 [figS3, figS7],
      figOneM12.prob_cons_cons figS2 figS3 [figS7], hp12, hp23, hp37]
    norm_num
  have hpos_all : 0 < figOneM12.prob [figS1, figS2, figS3, figS7] := by rw [hp_all]; norm_num
  have hpos_tail : 0 < figOneM12.prob [figS2, figS3, figS7] := by
    rw [figOneM12.prob_cons_cons, hp23, hp37]; norm_num
  have hr_all : figOneM12.reward [figS1, figS2, figS3, figS7] = 29 := by
    rw [figOneM12.reward_cons_cons hpos_all, figOneM12.reward_cons_cons hpos_tail,
      figOneM12_reward_s1_s2, figOneM12_reward_s2_s3, figOneM12_reward_s3_s7]
    norm_num
  refine ⟨hp_all, hr_all, ?_, ?_⟩
  · rw [hp_all, hr_all]; norm_num
  · rw [figOne_expectedReward_s7]; norm_num

/-- Joint non-vacuity witness exercising Theorems 3, 4, and 5 and Lemmas 1–4 on the non-degenerate
8-state MRM `figOneMRM` with `figOneA1 ⊆ figOneAAll`. -/
theorem figOne_joint_witness :
    (figOneA1 ⊆ figOneAAll) ∧
    (figOneMRM.pathAbstr figOneA1).pathAbstr figOneAAll = figOneMRM.pathAbstr figOneAAll ∧
    figS2 ∈ figOneMRM.toMarkovChain.inputStates figOneA1 ∩
      figOneMRM.toMarkovChain.reachingStates figOneA1 ∧
    figS3 ∈ figOneMRM.toMarkovChain.outputStates figOneA1 ∧
    0 < (figOneMRM.pathAbstr figOneA1).prob [figS2, figS3] ∧
    (figOneMRM.pathAbstr figOneA1).prob [figS2, figS3] *
      (figOneMRM.pathAbstr figOneA1).reward [figS2, figS3] = 16 / 5 := by
  have hsub : figOneA1 ⊆ figOneAAll := by
    intro x hx; rcases hx with rfl | rfl | rfl <;> simp [figOneAAll]
  refine ⟨hsub, figOneMRM.pathAbstr_monab hsub, ?_, ?_, ?_, ?_⟩
  · rw [figOneM1_inputStates, figOneM1_reachingStates]; simp
  · rw [figOneM1_outputStates]; simp
  · rw [← figOneM1, figOneM1_prob_s2_s3]; norm_num
  · rw [← figOneM1, figOneM1_prob_s2_s3, figOneM1_reward_s2_s3]; norm_num

end FigureOneMRM

end Papers.arxiv_2608_25139
