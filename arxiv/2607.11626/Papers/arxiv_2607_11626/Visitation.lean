module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Ke Wei, "On the Policy
   Convergence of Policy Mirror Descent Methods", arXiv:2607.11626v1,
   https://arxiv.org/abs/2607.11626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11626.MDP
public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Suboptimal Probabilities, Visitation Distributions, and Performance Difference Bounds

Section 2.1 of Li & Wei (*On the Policy Convergence of Policy Mirror Descent Methods*,
`arXiv:2607.11626v1`): suboptimal action probabilities `suboptProb`, the `ℓ₁`-distance formula to
`Π*` (`distL1OptimalPolicySet`), the discounted state visitation measure `visitationPMF`, the
performance difference identity via `ProbabilityTheory.stateOccupancy`, and the two-sided
suboptimal probability inequality (Lemma 2.1).

## Main declarations

- `suboptProb`, `suboptProb_eq_one_sub_sum_opt`, `isOptimalPolicy_iff_suboptProb_eq_zero`:
  total probability assigned to suboptimal actions and optimality criterion.
- `distL1OptimalPolicySet`, `distL1OptimalPolicySet_eq_two_mul_sup_suboptProb`: `ℓ₁`-distance to
  `Π*` identity.
- `visitationPMF`, `visitationPMF_toReal`: discounted state visitation `PMF` via
  `ProbabilityTheory.stateOccupancy`.
- `sum_mul_randPolicyValue_sub_eq_occupancy`, `optValue_sub_randPolicyValue_eq_occupancy`:
  performance difference identities.
- `suboptGap_mul_suboptProb_le_optValue_sub`, `optValue_sub_le_inv_sq_mul_visitation_suboptProb`,
  `norm_optValue_sub_randPolicyValue_le_inv_sq_mul_sum`, `suboptGap_mul_suboptProb_le_norm`:
  two-sided suboptimal probability inequalities.

## Source correspondence

- `main.tex` (Section 2.1, lines 433–450):
  Remark on `dist_{ℓ₁}(π, Π*)`, `\label{lem:sub-optimal-probabilities}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open ProbabilityTheory

namespace Papers.arxiv_2607_11626

/-! ### Suboptimal Action Probabilities and `ℓ₁`-Distance to `Π*` -/

section SuboptProbAndDist

variable {S A : Type*} [Fintype S] [Fintype A]
variable (P : S → A → PMF S) (r : S → A → ℝ)

/-- Total probability assigned to suboptimal actions at state $s$:
$b^\pi_s = \sum_{a' \notin \mathcal{A}^*_s} \pi(a' \mid s)$. -/
def suboptProb [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) : ℝ :=
  ∑ a' ∈ suboptActionSet P r hγ₀ hγ₁ s, (π s a').toReal

lemma suboptProb_def [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) :
    suboptProb P r hγ₀ hγ₁ π s = ∑ a' ∈ suboptActionSet P r hγ₀ hγ₁ s, (π s a').toReal := rfl

/-- Complementary identity $b^\pi_s = 1 - \sum_{a^* \in \mathcal{A}^*_s} \pi(a^* \mid s)$. -/
theorem suboptProb_eq_one_sub_sum_opt [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) :
    suboptProb P r hγ₀ hγ₁ π s =
      1 - ∑ aStar ∈ optActionSet P r hγ₀ hγ₁ s, (π s aStar).toReal := by
  classical
  have hpart := Finset.sum_add_sum_compl (optActionSet P r hγ₀ hγ₁ s) (fun a ↦ (π s a).toReal)
  rw [PMF.sum_toReal_eq_one] at hpart
  have hsub : suboptActionSet P r hγ₀ hγ₁ s = (optActionSet P r hγ₀ hγ₁ s)ᶜ :=
    suboptActionSet_eq_compl P r hγ₀ hγ₁ s
  rw [suboptProb_def, hsub]
  linarith

theorem suboptProb_nonneg [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) : 0 ≤ suboptProb P r hγ₀ hγ₁ π s :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

theorem suboptProb_le_one [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) : suboptProb P r hγ₀ hγ₁ π s ≤ 1 := by
  rw [suboptProb_eq_one_sub_sum_opt]
  linarith [Finset.sum_nonneg (s := optActionSet P r hγ₀ hγ₁ s)
    (fun a _ ↦ (ENNReal.toReal_nonneg : 0 ≤ (π s a).toReal))]

theorem suboptProb_eq_zero_of_notMem_nontrivialStates [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) {s : S} (hs : s ∉ nontrivialStates P r hγ₀ hγ₁) :
    suboptProb P r hγ₀ hγ₁ π s = 0 := by
  rw [mem_nontrivialStates_iff, not_not] at hs
  rw [suboptProb_def]
  refine Finset.sum_eq_zero fun a' ha' ↦ ?_
  exfalso
  rw [mem_suboptActionSet_iff, hs] at ha'
  exact ha' (Finset.mem_univ a')

theorem isOptimalPolicy_iff_suboptProb_eq_zero [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {π : S → PMF A} :
    IsOptimalPolicy P r hγ₀ hγ₁ π ↔ ∀ s : S, suboptProb P r hγ₀ hγ₁ π s = 0 := by
  rw [isOptimalPolicy_iff_subopt_eq_zero]
  constructor
  · intro h s
    rw [suboptProb_def]
    exact Finset.sum_eq_zero fun a' ha' ↦ h s a' ((mem_suboptActionSet_iff P r hγ₀ hγ₁).mp ha')
  · intro h s a' ha'
    have hs := h s
    rw [suboptProb_def] at hs
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).mp hs a'
      ((mem_suboptActionSet_iff P r hγ₀ hγ₁).mpr ha')

theorem le_suboptProb_of_notMem [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) {s : S} {a' : A} (ha' : a' ∉ optActionSet P r hγ₀ hγ₁ s) :
    (π s a').toReal ≤ suboptProb P r hγ₀ hγ₁ π s := by
  rw [suboptProb_def]
  exact Finset.single_le_sum (fun b _ ↦ ENNReal.toReal_nonneg)
    ((mem_suboptActionSet_iff P r hγ₀ hγ₁).mpr ha')

theorem suboptProb_pos_iff [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) :
    0 < suboptProb P r hγ₀ hγ₁ π s ↔ ∃ a' ∉ optActionSet P r hγ₀ hγ₁ s, 0 < (π s a').toReal := by
  rw [suboptProb_def]
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : ∀ a' ∈ suboptActionSet P r hγ₀ hγ₁ s, (π s a').toReal = 0 := fun a' ha' ↦
      le_antisymm (hnone a' ((mem_suboptActionSet_iff P r hγ₀ hγ₁).mp ha')) ENNReal.toReal_nonneg
    linarith [Finset.sum_eq_zero hzero]
  · rintro ⟨a', ha', hpos⟩
    have hle := le_suboptProb_of_notMem P r hγ₀ hγ₁ π ha'
    rw [suboptProb_def] at hle
    exact lt_of_lt_of_le hpos hle

/-- Worst-state $\ell_1$-distance from policy $\pi$ to the optimal policy set $\Pi^*$:
$\max_{s \in \mathcal{S}} \inf_{\pi^* \in \Pi^*} \|\pi(\cdot \mid s) - \pi^*(\cdot \mid s)\|_1$.
-/
def distL1OptimalPolicySet [Nonempty S] [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦
    sInf ((fun πStar : S → PMF A ↦
      ∑ a : A, |(π s a).toReal - (πStar s a).toReal|) ''
        optimalPolicySet P r hγ₀ hγ₁))

lemma distL1OptimalPolicySet_def [Nonempty S] [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) :
    distL1OptimalPolicySet P r hγ₀ hγ₁ π =
      Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦
        sInf ((fun πStar : S → PMF A ↦
          ∑ a : A, |(π s a).toReal - (πStar s a).toReal|) ''
            optimalPolicySet P r hγ₀ hγ₁)) := rfl

/-- Exact $\ell_1$-distance identity:
$\max_{s \in \mathcal{S}} \inf_{\pi^* \in \Pi^*} \|\pi(\cdot \mid s) - \pi^*(\cdot \mid s)\|_1
= 2 \max_{s \in \mathcal{S}} b^\pi_s$. -/
theorem distL1OptimalPolicySet_eq_two_mul_sup_suboptProb [Nonempty S] [Nonempty A] {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    distL1OptimalPolicySet P r hγ₀ hγ₁ π =
      2 * Finset.univ.sup' Finset.univ_nonempty (suboptProb P r hγ₀ hγ₁ π) := by
  have hstate (s : S) :
      sInf ((fun πStar : S → PMF A ↦
        ∑ a : A, |(π s a).toReal - (πStar s a).toReal|) ''
          optimalPolicySet P r hγ₀ hγ₁) = 2 * suboptProb P r hγ₀ hγ₁ π s := by
    obtain ⟨a₀, ha₀⟩ := optActionSet_nonempty P r hγ₀ hγ₁ s
    classical
    let w : S → A → ℝ := fun s' a ↦
      if a ∈ optActionSet P r hγ₀ hγ₁ s' then
        if a = Classical.choose (optActionSet_nonempty P r hγ₀ hγ₁ s') then
          (π s' a).toReal + suboptProb P r hγ₀ hγ₁ π s'
        else (π s' a).toReal
      else 0
    have hw_nn (s' : S) (a : A) : 0 ≤ w s' a := by
      dsimp only [w]
      split_ifs <;> positivity [suboptProb_nonneg P r hγ₀ hγ₁ π s']
    have hw_sum (s' : S) : ∑ a : A, w s' a = 1 := by
      set aStar := Classical.choose (optActionSet_nonempty P r hγ₀ hγ₁ s')
      have haStar : aStar ∈ optActionSet P r hγ₀ hγ₁ s' :=
        Classical.choose_spec (optActionSet_nonempty P r hγ₀ hγ₁ s')
      have hsplit : ∑ a : A, w s' a =
          ∑ a ∈ optActionSet P r hγ₀ hγ₁ s', w s' a +
            ∑ a ∈ (optActionSet P r hγ₀ hγ₁ s')ᶜ, w s' a :=
        (Finset.sum_add_sum_compl _ _).symm
      rw [hsplit]
      have hc0 : ∑ a ∈ (optActionSet P r hγ₀ hγ₁ s')ᶜ, w s' a = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by
          have ha' : a ∉ optActionSet P r hγ₀ hγ₁ s' := Finset.mem_compl.mp ha
          simp only [w, ha', ↓reduceIte]
      have hc1 : ∑ a ∈ optActionSet P r hγ₀ hγ₁ s', w s' a =
          (∑ a ∈ optActionSet P r hγ₀ hγ₁ s', (π s' a).toReal) + suboptProb P r hγ₀ hγ₁ π s' := by
        have hadd : suboptProb P r hγ₀ hγ₁ π s' =
            ∑ a ∈ optActionSet P r hγ₀ hγ₁ s',
              if a = aStar then suboptProb P r hγ₀ hγ₁ π s' else 0 := by
          simp only [Finset.sum_ite_eq', haStar, ↓reduceIte]
        rw [hadd, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        simp only [w, ha, ↓reduceIte]
        by_cases h : a = aStar
        · simp only [h, aStar, ↓reduceIte]
        · simp only [h, aStar, ↓reduceIte, add_zero]
      rw [hc0, add_zero, hc1, suboptProb_eq_one_sub_sum_opt]
      ring
    let πStar₀ : S → PMF A := fun s' ↦ PMF.ofFintype (fun a ↦ ENNReal.ofReal (w s' a)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw_nn s' a), hw_sum, ENNReal.ofReal_one])
    have hmem₀ : πStar₀ ∈ optimalPolicySet P r hγ₀ hγ₁ := by
      rw [mem_optimalPolicySet_iff, isOptimalPolicy_iff_subopt_eq_zero]
      intro s' a' ha'
      have hw0 : w s' a' = 0 := by simp only [w, ha', ↓reduceIte]
      simp only [πStar₀, PMF.ofFintype_apply, hw0, ENNReal.ofReal_zero, ENNReal.toReal_zero]
    have hval₀ : ∑ a : A, |(π s a).toReal - (πStar₀ s a).toReal| =
        2 * suboptProb P r hγ₀ hγ₁ π s := by
      set aStar := Classical.choose (optActionSet_nonempty P r hγ₀ hγ₁ s)
      have haStar : aStar ∈ optActionSet P r hγ₀ hγ₁ s :=
        Classical.choose_spec (optActionSet_nonempty P r hγ₀ hγ₁ s)
      have hsplit : ∑ a : A, |(π s a).toReal - (πStar₀ s a).toReal| =
          ∑ a ∈ optActionSet P r hγ₀ hγ₁ s, |(π s a).toReal - (πStar₀ s a).toReal| +
            ∑ a ∈ (optActionSet P r hγ₀ hγ₁ s)ᶜ, |(π s a).toReal - (πStar₀ s a).toReal| :=
        (Finset.sum_add_sum_compl _ _).symm
      rw [hsplit]
      have hc0 : ∑ a ∈ (optActionSet P r hγ₀ hγ₁ s)ᶜ, |(π s a).toReal - (πStar₀ s a).toReal| =
          suboptProb P r hγ₀ hγ₁ π s := by
        rw [suboptProb_def, suboptActionSet_eq_compl]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha' : a ∉ optActionSet P r hγ₀ hγ₁ s := Finset.mem_compl.mp ha
        have hw0 : w s a = 0 := by simp only [w, ha', ↓reduceIte]
        simp only [πStar₀, PMF.ofFintype_apply, hw0, ENNReal.ofReal_zero, ENNReal.toReal_zero,
          sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      have hc1 : ∑ a ∈ optActionSet P r hγ₀ hγ₁ s, |(π s a).toReal - (πStar₀ s a).toReal| =
          suboptProb P r hγ₀ hγ₁ π s := by
        have heq_f : ∀ a ∈ optActionSet P r hγ₀ hγ₁ s,
            |(π s a).toReal - (πStar₀ s a).toReal| =
              if a = aStar then suboptProb P r hγ₀ hγ₁ π s else 0 := fun a ha ↦ by
          simp only [πStar₀, PMF.ofFintype_apply]
          rw [ENNReal.toReal_ofReal (hw_nn s a)]
          simp only [w, ha, ↓reduceIte]
          by_cases h : a = aStar
          · simp only [h, aStar, ↓reduceIte, sub_add_cancel_left, abs_neg]
            exact abs_of_nonneg (suboptProb_nonneg P r hγ₀ hγ₁ π s)
          · simp only [h, aStar, ↓reduceIte, sub_self, abs_zero]
        rw [Finset.sum_congr rfl heq_f, Finset.sum_ite_eq']
        simp only [haStar, ↓reduceIte]
      rw [hc0, hc1]; ring
    refine le_antisymm ?_ (le_csInf ⟨_, πStar₀, hmem₀, rfl⟩ ?_)
    · exact csInf_le ⟨0, fun _ ⟨_, _, hq⟩ ↦ hq ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
        ⟨πStar₀, hmem₀, hval₀⟩
    · rintro _ ⟨πStar, hπStar, rfl⟩
      dsimp only
      rw [mem_optimalPolicySet_iff] at hπStar
      have hzero := (isOptimalPolicy_iff_subopt_eq_zero P r hγ₀ hγ₁).mp hπStar s
      have hsplit : ∑ a : A, |(π s a).toReal - (πStar s a).toReal| =
          ∑ a ∈ optActionSet P r hγ₀ hγ₁ s, |(π s a).toReal - (πStar s a).toReal| +
            ∑ a ∈ (optActionSet P r hγ₀ hγ₁ s)ᶜ, |(π s a).toReal - (πStar s a).toReal| :=
        (Finset.sum_add_sum_compl _ _).symm
      rw [hsplit]
      have hcomp : ∑ a ∈ (optActionSet P r hγ₀ hγ₁ s)ᶜ, |(π s a).toReal - (πStar s a).toReal| =
          suboptProb P r hγ₀ hγ₁ π s := by
        rw [suboptProb_def, suboptActionSet_eq_compl]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.mem_compl] at ha
        rw [hzero a ha, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      have hopt_sum :
          suboptProb P r hγ₀ hγ₁ π s ≤
            ∑ a ∈ optActionSet P r hγ₀ hγ₁ s, |(π s a).toReal - (πStar s a).toReal| := by
        have h1 : ∑ a ∈ optActionSet P r hγ₀ hγ₁ s, (πStar s a).toReal = 1 := by
          have := (Finset.sum_add_sum_compl (optActionSet P r hγ₀ hγ₁ s)
            (fun a ↦ (πStar s a).toReal)).symm
          rw [PMF.sum_toReal_eq_one,
            Finset.sum_eq_zero (fun a ha ↦ hzero a (Finset.mem_compl.mp ha)), add_zero] at this
          exact this.symm
        calc suboptProb P r hγ₀ hγ₁ π s
            = 1 - ∑ a ∈ optActionSet P r hγ₀ hγ₁ s, (π s a).toReal :=
              suboptProb_eq_one_sub_sum_opt P r hγ₀ hγ₁ π s
          _ = ∑ a ∈ optActionSet P r hγ₀ hγ₁ s, ((πStar s a).toReal - (π s a).toReal) := by
              rw [Finset.sum_sub_distrib, h1]
          _ ≤ ∑ a ∈ optActionSet P r hγ₀ hγ₁ s, |(π s a).toReal - (πStar s a).toReal| :=
              Finset.sum_le_sum fun a _ ↦ by rw [abs_sub_comm]; exact le_abs_self _
      linarith
  rw [distL1OptimalPolicySet_def]
  simp_rw [hstate]
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (suboptProb P r hγ₀ hγ₁ π)
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (suboptProb P r hγ₀ hγ₁ π) (Finset.mem_univ s))
      (by norm_num)
  · rw [hs₀]
    exact Finset.le_sup' (fun s : S ↦ 2 * suboptProb P r hγ₀ hγ₁ π s) (Finset.mem_univ s₀)

end SuboptProbAndDist

/-! ### Discounted Visitation Distribution and Suboptimal Probability Bounds -/

section VisitationAndSuboptimalProbs

variable {S A : Type*} [Fintype S] [Fintype A]
variable (P : S → A → PMF S) (r : S → A → ℝ)

private lemma stateOccupancy_single_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s₀ s' : S) :
    0 ≤ stateOccupancy P hγ₀ hγ₁ (fun s ↦ (PMF.pure s₀ s).toReal) π s' :=
  stateOccupancy_nonneg P hγ₀ hγ₁ (fun _ ↦ ENNReal.toReal_nonneg) π s'

private lemma one_sub_mul_sum_stateOccupancy_single {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s₀ : S) :
    ∑ s' : S, (1 - γ) * stateOccupancy P hγ₀ hγ₁ (fun s ↦ (PMF.pure s₀ s).toReal) π s' = 1 := by
  have hflow := isBellmanOccupancyFlow_policyOccupancyFlow P hγ₀ hγ₁
    (μ := fun s ↦ (PMF.pure s₀ s).toReal) (fun _ ↦ ENNReal.toReal_nonneg) π
  have htot := hflow.one_sub_mul_sum_eq
  have hsum : ∑ s : S, ∑ a : A,
      policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (PMF.pure s₀ s).toReal) π (s, a) =
      ∑ s : S, stateOccupancy P hγ₀ hγ₁ (fun s ↦ (PMF.pure s₀ s).toReal) π s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [policyOccupancyFlow_apply, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  rw [hsum] at htot
  rw [← Finset.mul_sum, htot, PMF.sum_toReal_eq_one]

/-- Discounted state visitation measure $d^\pi_{s_0}(s') = (1 - \gamma) \rho^\pi_{s_0}(s')$
solving $\rho^\pi_{s_0} - \gamma (P^\pi)^T \rho^\pi_{s_0} = e_{s_0}$, packaged as a `PMF S`. -/
def visitationPMF {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s₀ : S) : PMF S :=
  PMF.ofFintype (fun s' ↦ ENNReal.ofReal
    ((1 - γ) * stateOccupancy P hγ₀ hγ₁ (fun s ↦ (PMF.pure s₀ s).toReal) π s')) (by
    have h1γ : 0 ≤ 1 - γ := (sub_pos.mpr hγ₁).le
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s' _ ↦
      mul_nonneg h1γ (stateOccupancy_single_nonneg P hγ₀ hγ₁ π s₀ s')),
      one_sub_mul_sum_stateOccupancy_single, ENNReal.ofReal_one])

@[simp] theorem visitationPMF_toReal {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (s₀ s' : S) :
    (visitationPMF P hγ₀ hγ₁ π s₀ s').toReal =
      (1 - γ) * stateOccupancy P hγ₀ hγ₁ (fun s ↦ (PMF.pure s₀ s).toReal) π s' := by
  have h1γ : 0 ≤ 1 - γ := (sub_pos.mpr hγ₁).le
  exact ENNReal.toReal_ofReal (mul_nonneg h1γ (stateOccupancy_single_nonneg P hγ₀ hγ₁ π s₀ s'))

/-- **Performance Difference Lemma** (for arbitrary initial weights $\mu$ and two policies
$\pi, \tilde{\pi}$):
$\sum_s \mu(s)(V^{\tilde{\pi}}(s) - V^\pi(s)) = \sum_{s'} \rho^{\tilde{\pi}}_\mu(s')
\langle \tilde{\pi}(\cdot \mid s') - \pi(\cdot \mid s'), Q^\pi(s', \cdot) \rangle$. -/
theorem sum_mul_randPolicyValue_sub_eq_occupancy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : S → ℝ) (π πTilde : S → PMF A) :
    ∑ s : S, μ s * (randPolicyValue P r hγ₀ hγ₁ πTilde s - randPolicyValue P r hγ₀ hγ₁ π s) =
      ∑ s' : S, stateOccupancy P hγ₀ hγ₁ μ πTilde s' *
        ∑ a : A, ((πTilde s' a).toReal - (π s' a).toReal) *
          policyActionVal P r hγ₀ hγ₁ π s' a := by
  set vπ := randPolicyValue P r hγ₀ hγ₁ π
  set vπ' := randPolicyValue P r hγ₀ hγ₁ πTilde
  set ρ := stateOccupancy P hγ₀ hγ₁ μ πTilde
  set ν := policyOccupancyFlow P hγ₀ hγ₁ μ πTilde
  have hvπ' : ∑ s : S, μ s * vπ' s = ∑ s : S, ∑ a : A, ν (s, a) * r s a :=
    (sum_policyOccupancyFlow_mul_reward P r hγ₀ hγ₁ μ πTilde).symm
  have hvπ : ∑ s : S, μ s * vπ s =
      ∑ s : S, ∑ a : A, ν (s, a) * (vπ s - γ * ∑ s' : S, (P s a s').toReal * vπ s') := by
    have hflow := stateOccupancy_flow_eq P hγ₀ hγ₁ μ πTilde
    have hsplit : ∀ s a, ν (s, a) * (vπ s - γ * ∑ s' : S, (P s a s').toReal * vπ s') =
        ν (s, a) * vπ s - ∑ s' : S, γ * (ν (s, a) * (P s a s').toReal) * vπ s' := fun s a ↦ by
      rw [mul_sub, ← mul_assoc, Finset.mul_sum]
      exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have h1 : ∑ s : S, ∑ a : A, ν (s, a) * vπ s = ∑ s' : S, (∑ a : A, ν (s', a)) * vπ s' :=
      Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    have h2 : ∑ s : S, ∑ a : A, ∑ s' : S, γ * (ν (s, a) * (P s a s').toReal) * vπ s' =
        ∑ s' : S, (γ * ∑ s : S, ∑ a : A, ν (s, a) * (P s a s').toReal) * vπ s' := by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    symm
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    have ha : ∑ a : A, ν (s', a) = ρ s' := by
      simp only [ν, policyOccupancyFlow_apply, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
      rfl
    have hsa : ∑ s : S, ∑ a : A, ν (s, a) * (P s a s').toReal =
        ∑ s : S, ∑ a : A, ρ s * (πTilde s a).toReal * (P s a s').toReal :=
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by
        dsimp only [ν]
        rw [policyOccupancyFlow_apply]
    rw [ha, hsa, ← sub_mul]
    exact congrArg (· * vπ s') (hflow s')
  calc ∑ s : S, μ s * (vπ' s - vπ s)
      = ∑ s : S, μ s * vπ' s - ∑ s : S, μ s * vπ s := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
    _ = ∑ s : S, ∑ a : A, ν (s, a) * (r s a - vπ s + γ * ∑ s' : S, (P s a s').toReal * vπ s') := by
        rw [hvπ', hvπ, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ s : S, ρ s * ∑ a : A, (πTilde s a).toReal *
          (policyActionVal P r hγ₀ hγ₁ π s a - vπ s) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [policyActionVal_eq_reward_add]
        simp only [ν, policyOccupancyFlow_apply]
        ring
    _ = ∑ s : S, ρ s * ∑ a : A, ((πTilde s a).toReal - (π s a).toReal) *
          policyActionVal P r hγ₀ hγ₁ π s a := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        congr 1
        have hsub : ∑ a : A, (πTilde s a).toReal * (policyActionVal P r hγ₀ hγ₁ π s a - vπ s) =
            ∑ a : A, (πTilde s a).toReal * policyActionVal P r hγ₀ hγ₁ π s a - vπ s := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
            one_mul]
        have hsub2 : ∑ a : A, ((πTilde s a).toReal - (π s a).toReal) *
              policyActionVal P r hγ₀ hγ₁ π s a =
            ∑ a : A, (πTilde s a).toReal * policyActionVal P r hγ₀ hγ₁ π s a - vπ s := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          rw [← randPolicyValue_eq_sum_mul_policyActionVal]
        rw [hsub, hsub2]

/-- Optimal-difference identity via policy visitation occupancy:
$V^*(s_0) - V^\pi(s_0) = \sum_{s'} \rho^\pi_{s_0}(s') \sum_{a \in A} \pi(a \mid s')
(V^*(s') - Q^*(s', a))$. -/
theorem optValue_sub_randPolicyValue_eq_occupancy [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s₀ : S) :
    optValue P r hγ₀ hγ₁ s₀ - randPolicyValue P r hγ₀ hγ₁ π s₀ =
      ∑ s' : S, stateOccupancy P hγ₀ hγ₁ (fun s ↦ (PMF.pure s₀ s).toReal) π s' *
        ∑ a : A, (π s' a).toReal * (optValue P r hγ₀ hγ₁ s' - optActionVal P r hγ₀ hγ₁ s' a) := by
  classical
  obtain ⟨d, hd⟩ := exists_policyValue_eq_optValue P r hγ₀ hγ₁
  let πStar : S → PMF A := fun s' ↦ PMF.pure (d s')
  have hstar : randPolicyValue P r hγ₀ hγ₁ πStar = optValue P r hγ₀ hγ₁ := by
    rw [randPolicyValue_pure, hd]
  have hqstar : ∀ s' a, policyActionVal P r hγ₀ hγ₁ πStar s' a = optActionVal P r hγ₀ hγ₁ s' a := by
    intro s' a
    rw [policyActionVal_def, hstar, optActionVal_def]
  have hbell : ∀ s' : S, optValue P r hγ₀ hγ₁ s' =
      ∑ a : A, (πStar s' a).toReal * optActionVal P r hγ₀ hγ₁ s' a := by
    intro s'
    have h := randPolicyValue_eq_sum_mul_policyActionVal P r hγ₀ hγ₁ πStar s'
    simpa only [hstar, hqstar] using h
  have hpdl := sum_mul_randPolicyValue_sub_eq_occupancy P r hγ₀ hγ₁
    (fun s ↦ (PMF.pure s₀ s).toReal) πStar π
  have hlhs : ∑ s : S, (PMF.pure s₀ s).toReal *
      (randPolicyValue P r hγ₀ hγ₁ π s - randPolicyValue P r hγ₀ hγ₁ πStar s) =
      randPolicyValue P r hγ₀ hγ₁ π s₀ - optValue P r hγ₀ hγ₁ s₀ := by
    simp only [PMF.pure_apply, hstar, apply_ite ENNReal.toReal, ENNReal.toReal_one,
      ENNReal.toReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  rw [hlhs] at hpdl
  have heq : optValue P r hγ₀ hγ₁ s₀ - randPolicyValue P r hγ₀ hγ₁ π s₀ =
      -(∑ s' : S, stateOccupancy P hγ₀ hγ₁ (fun s ↦ (PMF.pure s₀ s).toReal) π s' *
        ∑ a : A, ((π s' a).toReal - (πStar s' a).toReal) *
          optActionVal P r hγ₀ hγ₁ s' a) := by
    have htmp : optValue P r hγ₀ hγ₁ s₀ - randPolicyValue P r hγ₀ hγ₁ π s₀ =
        -(randPolicyValue P r hγ₀ hγ₁ π s₀ - optValue P r hγ₀ hγ₁ s₀) := by ring
    rw [htmp, hpdl]
    congr 1
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hqstar]
  rw [heq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [← mul_neg]
  congr 1
  simp only [sub_mul, Finset.sum_sub_distrib, ← hbell s', neg_sub]
  have hone : optValue P r hγ₀ hγ₁ s' = ∑ a : A, (π s' a).toReal * optValue P r hγ₀ hγ₁ s' := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  conv_lhs => lhs; rw [hone]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Suboptimal probability lower bound on the value gap:
$\Delta \cdot b^\pi_s \le V^*(s) - V^\pi(s)$ for all $s \in \mathcal{S}$. -/
theorem suboptGap_mul_suboptProb_le_optValue_sub [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) (π : S → PMF A) (s : S) :
    suboptGap P r hγ₀ hγ₁ hS * suboptProb P r hγ₀ hγ₁ π s ≤
      optValue P r hγ₀ hγ₁ s - randPolicyValue P r hγ₀ hγ₁ π s := by
  by_cases hs : s ∈ nontrivialStates P r hγ₀ hγ₁
  · classical
    rw [optValue_sub_randPolicyValue_eq_occupancy]
    set ρ := stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (PMF.pure s s').toReal) π
    have hsingle :
        ρ s * ∑ a : A, (π s a).toReal * (optValue P r hγ₀ hγ₁ s - optActionVal P r hγ₀ hγ₁ s a) ≤
          ∑ s' : S, ρ s' * ∑ a : A, (π s' a).toReal *
            (optValue P r hγ₀ hγ₁ s' - optActionVal P r hγ₀ hγ₁ s' a) := by
      refine Finset.single_le_sum (f := fun s' ↦ ρ s' * ∑ a : A, (π s' a).toReal *
        (optValue P r hγ₀ hγ₁ s' - optActionVal P r hγ₀ hγ₁ s' a)) (fun s' _ ↦ mul_nonneg
        (stateOccupancy_single_nonneg P hγ₀ hγ₁ π s s') (Finset.sum_nonneg fun a _ ↦
          mul_nonneg ENNReal.toReal_nonneg
            (sub_nonneg.mpr (optActionVal_le_optValue P r hγ₀ hγ₁ s' a)))) (Finset.mem_univ s)
    have hρ_ge_one : 1 ≤ ρ s := by
      have hfl := stateOccupancy_flow_eq P hγ₀ hγ₁ (fun s' ↦ (PMF.pure s s').toReal) π s
      have hp : (PMF.pure s s).toReal = 1 := by simp
      change ρ s - γ * ∑ s' : S, ∑ a : A, ρ s' * (π s' a).toReal * (P s' a s).toReal =
        (PMF.pure s s).toReal at hfl
      rw [hp] at hfl
      have hnn : 0 ≤ γ * ∑ s' : S, ∑ a : A, ρ s' * (π s' a).toReal * (P s' a s).toReal :=
        mul_nonneg hγ₀ (Finset.sum_nonneg fun s' _ ↦ Finset.sum_nonneg fun a _ ↦
          mul_nonneg (mul_nonneg (stateOccupancy_single_nonneg P hγ₀ hγ₁ π s s')
            ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
      linarith
    have hact : suboptGap P r hγ₀ hγ₁ hS * suboptProb P r hγ₀ hγ₁ π s ≤
        ∑ a : A, (π s a).toReal * (optValue P r hγ₀ hγ₁ s - optActionVal P r hγ₀ hγ₁ s a) := by
      calc suboptGap P r hγ₀ hγ₁ hS * suboptProb P r hγ₀ hγ₁ π s
          = ∑ a' ∈ suboptActionSet P r hγ₀ hγ₁ s,
              (π s a').toReal * suboptGap P r hγ₀ hγ₁ hS := by
            rw [suboptProb_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a' _ ↦ by ring
        _ ≤ ∑ a' ∈ suboptActionSet P r hγ₀ hγ₁ s,
              (π s a').toReal * (optValue P r hγ₀ hγ₁ s - optActionVal P r hγ₀ hγ₁ s a') := by
            refine Finset.sum_le_sum fun a' ha' ↦ mul_le_mul_of_nonneg_left ?_
              ENNReal.toReal_nonneg
            have ha'' := (mem_suboptActionSet_iff P r hγ₀ hγ₁).mp ha'
            exact (suboptGap_le_suboptGapAt P r hγ₀ hγ₁ hS hs).trans
              (suboptGapAt_le_optValue_sub P r hγ₀ hγ₁ ha'')
        _ ≤ ∑ a : A, (π s a).toReal * (optValue P r hγ₀ hγ₁ s - optActionVal P r hγ₀ hγ₁ s a) :=
            Finset.sum_le_univ_sum_of_nonneg fun a ↦
              mul_nonneg ENNReal.toReal_nonneg
                (sub_nonneg.mpr (optActionVal_le_optValue P r hγ₀ hγ₁ s a))
    have hnonneg_gap : 0 ≤ suboptGap P r hγ₀ hγ₁ hS * suboptProb P r hγ₀ hγ₁ π s :=
      mul_nonneg (suboptGap_pos P r hγ₀ hγ₁ hS).le (suboptProb_nonneg P r hγ₀ hγ₁ π s)
    calc suboptGap P r hγ₀ hγ₁ hS * suboptProb P r hγ₀ hγ₁ π s
        ≤ 1 * ∑ a : A, (π s a).toReal *
            (optValue P r hγ₀ hγ₁ s - optActionVal P r hγ₀ hγ₁ s a) := by linarith
      _ ≤ ρ s * ∑ a : A, (π s a).toReal *
            (optValue P r hγ₀ hγ₁ s - optActionVal P r hγ₀ hγ₁ s a) :=
          mul_le_mul_of_nonneg_right hρ_ge_one (hnonneg_gap.trans hact)
      _ ≤ ∑ s' : S, ρ s' * ∑ a : A, (π s' a).toReal *
            (optValue P r hγ₀ hγ₁ s' - optActionVal P r hγ₀ hγ₁ s' a) := hsingle
  · rw [suboptProb_eq_zero_of_notMem_nontrivialStates P r hγ₀ hγ₁ π hs, mul_zero]
    exact sub_nonneg.mpr (randPolicyValue_le_optValue P r hγ₀ hγ₁ π s)

/-- Visitation upper bound on the value gap:
$V^*(s) - V^\pi(s) \le \frac{1}{(1 - \gamma)^2} \mathbb{E}_{s' \sim d^\pi_s}[b^\pi_{s'}]$
whenever $r(s, a) \in [0, 1]$. -/
theorem optValue_sub_le_inv_sq_mul_visitation_suboptProb [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hr : ∀ s a, r s a ∈ Set.Icc (0 : ℝ) 1) (π : S → PMF A) (s : S) :
    optValue P r hγ₀ hγ₁ s - randPolicyValue P r hγ₀ hγ₁ π s ≤
      (1 - γ)⁻¹ ^ 2 *
        ∑ s' : S, (visitationPMF P hγ₀ hγ₁ π s s').toReal * suboptProb P r hγ₀ hγ₁ π s' := by
  classical
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [optValue_sub_randPolicyValue_eq_occupancy]
  have hinner (s' : S) :
      ∑ a : A, (π s' a).toReal * (optValue P r hγ₀ hγ₁ s' - optActionVal P r hγ₀ hγ₁ s' a) ≤
        (1 - γ)⁻¹ * suboptProb P r hγ₀ hγ₁ π s' := by
    have hsplit : ∑ a : A, (π s' a).toReal *
        (optValue P r hγ₀ hγ₁ s' - optActionVal P r hγ₀ hγ₁ s' a) =
        ∑ a ∈ optActionSet P r hγ₀ hγ₁ s',
          (π s' a).toReal * (optValue P r hγ₀ hγ₁ s' - optActionVal P r hγ₀ hγ₁ s' a) +
        ∑ a' ∈ (optActionSet P r hγ₀ hγ₁ s')ᶜ,
          (π s' a').toReal * (optValue P r hγ₀ hγ₁ s' - optActionVal P r hγ₀ hγ₁ s' a') :=
      (Finset.sum_add_sum_compl _ _).symm
    have hopt_zero : ∑ a ∈ optActionSet P r hγ₀ hγ₁ s',
        (π s' a).toReal * (optValue P r hγ₀ hγ₁ s' - optActionVal P r hγ₀ hγ₁ s' a) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        rw [(mem_optActionSet_iff P r hγ₀ hγ₁).mp ha, sub_self, mul_zero]
    rw [hsplit, hopt_zero, zero_add, suboptProb_def, suboptActionSet_eq_compl P r hγ₀ hγ₁ s',
      Finset.mul_sum]
    refine Finset.sum_le_sum fun a' _ ↦ ?_
    have hv := optValue_mem_Icc P r hγ₀ hγ₁ hr s'
    have hq := optActionVal_mem_Icc P r hγ₀ hγ₁ hr s' a'
    rw [mul_comm (1 - γ)⁻¹]
    exact mul_le_mul_of_nonneg_left (by linarith [hv.2, hq.1]) ENNReal.toReal_nonneg
  calc ∑ s' : S, stateOccupancy P hγ₀ hγ₁ (fun u ↦ (PMF.pure s u).toReal) π s' *
          ∑ a : A, (π s' a).toReal * (optValue P r hγ₀ hγ₁ s' - optActionVal P r hγ₀ hγ₁ s' a)
      ≤ ∑ s' : S, stateOccupancy P hγ₀ hγ₁ (fun u ↦ (PMF.pure s u).toReal) π s' *
          ((1 - γ)⁻¹ * suboptProb P r hγ₀ hγ₁ π s') :=
        Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (hinner s') (stateOccupancy_single_nonneg P hγ₀ hγ₁ π s s')
    _ = (1 - γ)⁻¹ ^ 2 *
          ∑ s' : S, (visitationPMF P hγ₀ hγ₁ π s s').toReal * suboptProb P r hγ₀ hγ₁ π s' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [visitationPMF_toReal]
        field_simp [h1γ.ne']

/-- Uniform sum upper bound on the value error:
$\|V^* - V^\pi\|_\infty \le \frac{1}{(1 - \gamma)^2} \sum_{s' \in \mathcal{S}} b^\pi_{s'}$. -/
theorem norm_optValue_sub_randPolicyValue_le_inv_sq_mul_sum [Nonempty A] {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hr : ∀ s a, r s a ∈ Set.Icc (0 : ℝ) 1) (π : S → PMF A) :
    ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ π‖ ≤
      (1 - γ)⁻¹ ^ 2 * ∑ s' : S, suboptProb P r hγ₀ hγ₁ π s' := by
  have hsum_nn : 0 ≤ (1 - γ)⁻¹ ^ 2 * ∑ s' : S, suboptProb P r hγ₀ hγ₁ π s' :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun s' _ ↦ suboptProb_nonneg P r hγ₀ hγ₁ π s')
  refine (pi_norm_le_iff_of_nonneg hsum_nn).mpr fun s ↦ ?_
  have hnonneg : 0 ≤ optValue P r hγ₀ hγ₁ s - randPolicyValue P r hγ₀ hγ₁ π s :=
    sub_nonneg.mpr (randPolicyValue_le_optValue P r hγ₀ hγ₁ π s)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  refine (optValue_sub_le_inv_sq_mul_visitation_suboptProb P r hγ₀ hγ₁ hr π s).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ ↦ ?_) (sq_nonneg _)
  have hle1 : (visitationPMF P hγ₀ hγ₁ π s s').toReal ≤ 1 := by
    have hsum1 := (PMF.sum_toReal_eq_one (visitationPMF P hγ₀ hγ₁ π s)).symm
    have hle := Finset.single_le_sum
      (f := fun u : S ↦ (visitationPMF P hγ₀ hγ₁ π s u).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ s')
    linarith
  exact mul_le_of_le_one_left (suboptProb_nonneg P r hγ₀ hγ₁ π s') hle1

/-- Pointwise lower bound on the supremum-norm value error:
$\Delta \cdot b^\pi_s \le \|V^* - V^\pi\|_\infty$. -/
theorem suboptGap_mul_suboptProb_le_norm [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty)
    (π : S → PMF A) (s : S) :
    suboptGap P r hγ₀ hγ₁ hS * suboptProb P r hγ₀ hγ₁ π s ≤
      ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ π‖ := by
  refine (suboptGap_mul_suboptProb_le_optValue_sub P r hγ₀ hγ₁ hS π s).trans ?_
  have h := norm_le_pi_norm (optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ π) s
  rw [Pi.sub_apply, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

end VisitationAndSuboptimalProbs

end Papers.arxiv_2607_11626
