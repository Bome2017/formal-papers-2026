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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discounted MDP Preliminaries, Value Bounds, Optimal Policies, and Suboptimality Gaps

Section 2.1 of Li & Wei (*On the Policy Convergence of Policy Mirror Descent Methods*,
`arXiv:2607.11626v1`): discounted finite Markov decision processes stated on canonical
`ProbabilityTheory` Bellman operators, value/advantage bounds, Lipschitz/error estimates between
`(Q*, A*)` and `(Q^π, A^π)`, characterizations of optimal actions and optimal policies, the state
partition `(S_{=1}, S_{>1}, \tilde{S})`, and suboptimality gaps `(Δ, Δ_{=1})`.

## Main declarations

- `policyActionVal`, `optActionVal`, `policyAdv`, `optAdv`: action-value and advantage functions.
- `randPolicyValue_mem_Icc`, `policyActionVal_mem_Icc`, `optValue_mem_Icc`,
  `optActionVal_mem_Icc`: uniform `[0, (1 - γ)⁻¹]` range bounds.
- `optValue_eq_iSup_randPolicyValue`, `optActionVal_eq_iSup_policyActionVal`: supremum
  characterizations of `V*` and `Q*`.
- `norm_optActionVal_sub_policyActionVal_le`, `norm_optAdv_sub_policyAdv_le`: action-value and
  advantage supremum-norm error bounds in terms of `‖V* - V^π‖`.
- `optActionSet`, `suboptActionSet`, `IsOptimalPolicy`, `isOptimalPolicy_iff_subopt_eq_zero`,
  `optimalPolicySet`: optimal action sets and support characterization of `Π*`.
- `statesEq1`, `statesGt1`, `nontrivialStates`, `suboptGapAt`, `suboptGap`, `suboptGapEq1`:
  state partitions and suboptimality gaps.

## Source correspondence

- `main.tex` (Section 2.1, lines 385–434):
  `\eqref{eq:V-Bellman-eq}`, `\eqref{eq:Q-V-A-bounded}`, `\eqref{eq:optimal-action-set}`,
  `\eqref{eq:optimal-policies}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open ProbabilityTheory

namespace Papers.arxiv_2607_11626

/-! ### Action Values, Advantages, and Boundedness -/

section ActionValueDefs

variable {S A : Type*} [Fintype S] [Fintype A]
variable (P : S → A → PMF S) (r : S → A → ℝ)

/-- Policy action-value function $Q^\pi(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)
V^\pi(s')$. -/
def policyActionVal {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (s : S) (a : A) : ℝ :=
  bellmanActionVal P r γ (randPolicyValue P r hγ₀ hγ₁ π) s a

lemma policyActionVal_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (s : S) (a : A) :
    policyActionVal P r hγ₀ hγ₁ π s a =
      bellmanActionVal P r γ (randPolicyValue P r hγ₀ hγ₁ π) s a := rfl

lemma policyActionVal_eq_reward_add {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (s : S) (a : A) :
    policyActionVal P r hγ₀ hγ₁ π s a =
      r s a + γ * ∑ s' : S, (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ π s' := by
  rw [policyActionVal_def, bellmanActionVal_def]

/-- Bellman expectation relation $V^\pi(s) = \sum_{a \in A} \pi(a \mid s) Q^\pi(s, a)$. -/
theorem randPolicyValue_eq_sum_mul_policyActionVal {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) :
    randPolicyValue P r hγ₀ hγ₁ π s =
      ∑ a : A, (π s a).toReal * policyActionVal P r hγ₀ hγ₁ π s a := by
  have h := congr_fun (randPolicyBellmanOp_randPolicyValue P r hγ₀ hγ₁ π) s
  rw [randPolicyBellmanOp_apply] at h
  exact h.symm

/-- Recursive Bellman equation for $Q^\pi(s, a)$. -/
theorem policyActionVal_bellman_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (s : S) (a : A) :
    policyActionVal P r hγ₀ hγ₁ π s a =
      r s a + γ * ∑ s' : S, (P s a s').toReal *
        ∑ a' : A, (π s' a').toReal * policyActionVal P r hγ₀ hγ₁ π s' a' := by
  rw [policyActionVal_eq_reward_add]
  congr 2
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [randPolicyValue_eq_sum_mul_policyActionVal]

/-- Optimal action-value function $Q^*(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)
V^*(s')$. -/
def optActionVal [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) : ℝ :=
  bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s a

lemma optActionVal_def [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    optActionVal P r hγ₀ hγ₁ s a =
      bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s a := rfl

lemma optActionVal_eq_reward_add [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) (a : A) :
    optActionVal P r hγ₀ hγ₁ s a =
      r s a + γ * ∑ s' : S, (P s a s').toReal * optValue P r hγ₀ hγ₁ s' := by
  rw [optActionVal_def, bellmanActionVal_def]

/-- Optimal state-value identity $V^*(s) = \max_{a \in A} Q^*(s, a)$. -/
theorem optValue_eq_sup'_optActionVal [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) :
    optValue P r hγ₀ hγ₁ s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ optActionVal P r hγ₀ hγ₁ s a) := by
  have h := congr_fun (optBellmanOp_optValue P r hγ₀ hγ₁) s
  rw [optBellmanOp_apply] at h
  exact h.symm

/-- Pointwise dominance $Q^*(s, a) \le V^*(s)$. -/
theorem optActionVal_le_optValue [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) (a : A) :
    optActionVal P r hγ₀ hγ₁ s a ≤ optValue P r hγ₀ hγ₁ s := by
  rw [optValue_eq_sup'_optActionVal]
  exact Finset.le_sup' (fun b ↦ optActionVal P r hγ₀ hγ₁ s b) (Finset.mem_univ a)

/-- Bellman optimality equation for $Q^*(s, a)$. -/
theorem optActionVal_bellman_eq [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) (a : A) :
    optActionVal P r hγ₀ hγ₁ s a =
      r s a + γ * ∑ s' : S, (P s a s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ optActionVal P r hγ₀ hγ₁ s' a') := by
  rw [optActionVal_eq_reward_add]
  congr 2
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [optValue_eq_sup'_optActionVal]

/-- Policy advantage function $A^\pi(s, a) = Q^\pi(s, a) - V^\pi(s)$. -/
def policyAdv {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) : ℝ :=
  policyActionVal P r hγ₀ hγ₁ π s a - randPolicyValue P r hγ₀ hγ₁ π s

lemma policyAdv_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (s : S) (a : A) :
    policyAdv P r hγ₀ hγ₁ π s a =
      policyActionVal P r hγ₀ hγ₁ π s a - randPolicyValue P r hγ₀ hγ₁ π s := rfl

/-- Optimal advantage function $A^*(s, a) = Q^*(s, a) - V^*(s)$. -/
def optAdv [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) : ℝ :=
  optActionVal P r hγ₀ hγ₁ s a - optValue P r hγ₀ hγ₁ s

lemma optAdv_def [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    optAdv P r hγ₀ hγ₁ s a = optActionVal P r hγ₀ hγ₁ s a - optValue P r hγ₀ hγ₁ s := rfl

/-- The optimal advantage is everywhere nonpositive: $A^*(s, a) \le 0$. -/
theorem optAdv_nonpos [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    optAdv P r hγ₀ hγ₁ s a ≤ 0 :=
  sub_nonpos.mpr (optActionVal_le_optValue P r hγ₀ hγ₁ s a)

end ActionValueDefs

/-! ### Value Bounds, Supremum Optimality, and Action/Advantage Error Bounds -/

section BoundsAndComparisons

variable {S A : Type*} [Fintype S] [Fintype A]
variable (P : S → A → PMF S) (r : S → A → ℝ)

private lemma randPolicyValue_nonneg_of_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr₀ : ∀ s a, 0 ≤ r s a) (π : S → PMF A) (s : S) :
    0 ≤ randPolicyValue P r hγ₀ hγ₁ π s := by
  refine le_randPolicyValue_of_le_randPolicyBellmanOp P r hγ₀ hγ₁ π (v := 0) (fun s' ↦ ?_) s
  rw [Pi.zero_apply, randPolicyBellmanOp_apply]
  refine Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  rw [bellmanActionVal_zero_val]
  exact hr₀ s' a

private lemma randPolicyValue_le_inv_of_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr₁ : ∀ s a, r s a ≤ 1) (π : S → PMF A) (s : S) :
    randPolicyValue P r hγ₀ hγ₁ π s ≤ (1 - γ)⁻¹ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  refine randPolicyValue_le_of_randPolicyBellmanOp_le P r hγ₀ hγ₁ π
    (v := fun _ ↦ (1 - γ)⁻¹) (fun s' ↦ ?_) s
  rw [randPolicyBellmanOp_apply]
  calc
    ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ (fun _ ↦ (1 - γ)⁻¹) s' a
      ≤ ∑ a : A, (π s' a).toReal * (1 - γ)⁻¹ := by
        refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [bellmanActionVal_def]
        have hsum : ∑ s'' : S, (P s' a s'').toReal * (1 - γ)⁻¹ = (1 - γ)⁻¹ := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        rw [hsum]
        have heq : 1 + γ * (1 - γ)⁻¹ = (1 - γ)⁻¹ := by field_simp [h1γ.ne']; ring
        linarith [hr₁ s' a]
    _ = (1 - γ)⁻¹ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- When $r(s, a) \in [0, 1]$, every policy state value lies in $[0, (1 - \gamma)^{-1}]$. -/
theorem randPolicyValue_mem_Icc {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr : ∀ s a, r s a ∈ Set.Icc (0 : ℝ) 1) (π : S → PMF A) (s : S) :
    randPolicyValue P r hγ₀ hγ₁ π s ∈ Set.Icc (0 : ℝ) (1 - γ)⁻¹ :=
  ⟨randPolicyValue_nonneg_of_nonneg P r hγ₀ hγ₁ (fun s a ↦ (hr s a).1) π s,
    randPolicyValue_le_inv_of_le P r hγ₀ hγ₁ (fun s a ↦ (hr s a).2) π s⟩

/-- When $r(s, a) \in [0, 1]$, every policy action value lies in $[0, (1 - \gamma)^{-1}]$. -/
theorem policyActionVal_mem_Icc {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr : ∀ s a, r s a ∈ Set.Icc (0 : ℝ) 1) (π : S → PMF A) (s : S) (a : A) :
    policyActionVal P r hγ₀ hγ₁ π s a ∈ Set.Icc (0 : ℝ) (1 - γ)⁻¹ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hv := randPolicyValue_mem_Icc P r hγ₀ hγ₁ hr π
  rw [policyActionVal_eq_reward_add]
  refine ⟨?_, ?_⟩
  · exact add_nonneg (hr s a).1 (mul_nonneg hγ₀ (Finset.sum_nonneg fun s' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hv s').1))
  · have hsum : ∑ s' : S, (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ π s' ≤ (1 - γ)⁻¹ := by
      calc ∑ s' : S, (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ π s'
          ≤ ∑ s' : S, (P s a s').toReal * (1 - γ)⁻¹ :=
            Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hv s').2 ENNReal.toReal_nonneg
        _ = (1 - γ)⁻¹ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have heq : 1 + γ * (1 - γ)⁻¹ = (1 - γ)⁻¹ := by field_simp [h1γ.ne']; ring
    nlinarith [(hr s a).2]

/-- $Q^\pi(s, a) \le Q^*(s, a)$ for every randomized policy $\pi$. -/
theorem policyActionVal_le_optActionVal [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) (a : A) :
    policyActionVal P r hγ₀ hγ₁ π s a ≤ optActionVal P r hγ₀ hγ₁ s a :=
  bellmanActionVal_mono P r hγ₀ (randPolicyValue_le_optValue P r hγ₀ hγ₁ π) s a

/-- Optimal state value equals the pointwise supremum over all admissible policies $\Pi$. -/
theorem optValue_eq_iSup_randPolicyValue [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) :
    optValue P r hγ₀ hγ₁ s = ⨆ π : S → PMF A, randPolicyValue P r hγ₀ hγ₁ π s := by
  obtain ⟨d, hd⟩ := exists_policyValue_eq_optValue P r hγ₀ hγ₁
  let πStar : S → PMF A := fun s' ↦ PMF.pure (d s')
  have hstar : randPolicyValue P r hγ₀ hγ₁ πStar = optValue P r hγ₀ hγ₁ := by
    rw [randPolicyValue_pure, hd]
  refine le_antisymm ?_ (ciSup_le fun π ↦ randPolicyValue_le_optValue P r hγ₀ hγ₁ π s)
  calc optValue P r hγ₀ hγ₁ s = randPolicyValue P r hγ₀ hγ₁ πStar s := (congr_fun hstar s).symm
    _ ≤ ⨆ π : S → PMF A, randPolicyValue P r hγ₀ hγ₁ π s :=
      le_ciSup ⟨optValue P r hγ₀ hγ₁ s, fun _ ⟨π, hπ⟩ ↦
        hπ ▸ randPolicyValue_le_optValue P r hγ₀ hγ₁ π s⟩ πStar

/-- Optimal action value equals the pointwise supremum over all admissible policies $\Pi$. -/
theorem optActionVal_eq_iSup_policyActionVal [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) (a : A) :
    optActionVal P r hγ₀ hγ₁ s a = ⨆ π : S → PMF A, policyActionVal P r hγ₀ hγ₁ π s a := by
  obtain ⟨d, hd⟩ := exists_policyValue_eq_optValue P r hγ₀ hγ₁
  let πStar : S → PMF A := fun s' ↦ PMF.pure (d s')
  have hstar : policyActionVal P r hγ₀ hγ₁ πStar s a = optActionVal P r hγ₀ hγ₁ s a := by
    rw [policyActionVal_def, randPolicyValue_pure, hd, optActionVal_def]
  refine le_antisymm ?_ (ciSup_le fun π ↦ policyActionVal_le_optActionVal P r hγ₀ hγ₁ π s a)
  calc optActionVal P r hγ₀ hγ₁ s a = policyActionVal P r hγ₀ hγ₁ πStar s a := hstar.symm
    _ ≤ ⨆ π : S → PMF A, policyActionVal P r hγ₀ hγ₁ π s a :=
      le_ciSup ⟨optActionVal P r hγ₀ hγ₁ s a, fun _ ⟨π, hπ⟩ ↦
        hπ ▸ policyActionVal_le_optActionVal P r hγ₀ hγ₁ π s a⟩ πStar

/-- When $r(s, a) \in [0, 1]$, the optimal state value lies in $[0, (1 - \gamma)^{-1}]$. -/
theorem optValue_mem_Icc [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr : ∀ s a, r s a ∈ Set.Icc (0 : ℝ) 1) (s : S) :
    optValue P r hγ₀ hγ₁ s ∈ Set.Icc (0 : ℝ) (1 - γ)⁻¹ := by
  obtain ⟨d, hd⟩ := exists_policyValue_eq_optValue P r hγ₀ hγ₁
  rw [← hd, ← randPolicyValue_pure]
  exact randPolicyValue_mem_Icc P r hγ₀ hγ₁ hr (fun s' ↦ PMF.pure (d s')) s

/-- When $r(s, a) \in [0, 1]$, the optimal action value lies in $[0, (1 - \gamma)^{-1}]$. -/
theorem optActionVal_mem_Icc [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr : ∀ s a, r s a ∈ Set.Icc (0 : ℝ) 1) (s : S) (a : A) :
    optActionVal P r hγ₀ hγ₁ s a ∈ Set.Icc (0 : ℝ) (1 - γ)⁻¹ := by
  obtain ⟨d, hd⟩ := exists_policyValue_eq_optValue P r hγ₀ hγ₁
  have heq : optActionVal P r hγ₀ hγ₁ s a =
      policyActionVal P r hγ₀ hγ₁ (fun s' ↦ PMF.pure (d s')) s a := by
    rw [policyActionVal_def, randPolicyValue_pure, hd, optActionVal_def]
  rw [heq]
  exact policyActionVal_mem_Icc P r hγ₀ hγ₁ hr (fun s' ↦ PMF.pure (d s')) s a

/-- Contraction error bound $\|Q^* - Q^\pi\|_\infty \le \gamma \|V^* - V^\pi\|_\infty$. -/
theorem norm_optActionVal_sub_policyActionVal_le [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) :
    ‖optActionVal P r hγ₀ hγ₁ - policyActionVal P r hγ₀ hγ₁ π‖ ≤
      γ * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ π‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun s ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun a ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, optActionVal_eq_reward_add, policyActionVal_eq_reward_add]
  have hdiff : (r s a + γ * ∑ s' : S, (P s a s').toReal * optValue P r hγ₀ hγ₁ s') -
      (r s a + γ * ∑ s' : S, (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ π s') =
      γ * ∑ s' : S, (P s a s').toReal *
        (optValue P r hγ₀ hγ₁ s' - randPolicyValue P r hγ₀ hγ₁ π s') := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun s' _ ↦ by ring
  rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  calc |∑ s' : S, (P s a s').toReal *
          (optValue P r hγ₀ hγ₁ s' - randPolicyValue P r hγ₀ hγ₁ π s')|
      ≤ ∑ s' : S, |(P s a s').toReal *
          (optValue P r hγ₀ hγ₁ s' - randPolicyValue P r hγ₀ hγ₁ π s')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s' : S, (P s a s').toReal *
          |optValue P r hγ₀ hγ₁ s' - randPolicyValue P r hγ₀ hγ₁ π s'| := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ s' : S, (P s a s').toReal *
          ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ π‖ := by
        refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        simpa [Pi.sub_apply, Real.norm_eq_abs] using
          norm_le_pi_norm (optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ π) s'
    _ = ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ π‖ := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Advantage error bound $\|A^* - A^\pi\|_\infty \le \|V^* - V^\pi\|_\infty$. -/
theorem norm_optAdv_sub_policyAdv_le [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) :
    ‖optAdv P r hγ₀ hγ₁ - policyAdv P r hγ₀ hγ₁ π‖ ≤
      ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ π‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a ↦ ?_
  set D := ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ π‖
  have hV_nonneg : 0 ≤ optValue P r hγ₀ hγ₁ s - randPolicyValue P r hγ₀ hγ₁ π s :=
    sub_nonneg.mpr (randPolicyValue_le_optValue P r hγ₀ hγ₁ π s)
  have hV_le : optValue P r hγ₀ hγ₁ s - randPolicyValue P r hγ₀ hγ₁ π s ≤ D := by
    have h := norm_le_pi_norm (optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ π) s
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hV_nonneg] at h
    exact h
  have hQ_nonneg : 0 ≤ optActionVal P r hγ₀ hγ₁ s a - policyActionVal P r hγ₀ hγ₁ π s a :=
    sub_nonneg.mpr (policyActionVal_le_optActionVal P r hγ₀ hγ₁ π s a)
  have hQ_le : optActionVal P r hγ₀ hγ₁ s a - policyActionVal P r hγ₀ hγ₁ π s a ≤ γ * D := by
    have h1 := norm_le_pi_norm (optActionVal P r hγ₀ hγ₁ - policyActionVal P r hγ₀ hγ₁ π) s
    have h2 := norm_le_pi_norm
      ((optActionVal P r hγ₀ hγ₁ - policyActionVal P r hγ₀ hγ₁ π) s) a
    have h3 := norm_optActionVal_sub_policyActionVal_le P r hγ₀ hγ₁ π
    rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hQ_nonneg] at h2
    exact h2.trans (h1.trans h3)
  have hQ_le' : optActionVal P r hγ₀ hγ₁ s a - policyActionVal P r hγ₀ hγ₁ π s a ≤ D :=
    hQ_le.trans (mul_le_of_le_one_left (norm_nonneg _) hγ₁.le)
  rw [Pi.sub_apply, Pi.sub_apply, optAdv_def, policyAdv_def, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end BoundsAndComparisons

/-! ### Optimal Action Sets, Optimal Policies, Partitions, and Gaps -/

section OptimalSetsAndGaps

variable {S A : Type*} [Fintype S] [Fintype A]
variable (P : S → A → PMF S) (r : S → A → ℝ)

/-- Optimal action set $\mathcal{A}^*_s = \{a \in \mathcal{A} : Q^*(s, a) = V^*(s)\}$. -/
def optActionSet [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) : Finset A :=
  Finset.univ.filter fun a ↦ optActionVal P r hγ₀ hγ₁ s a = optValue P r hγ₀ hγ₁ s

lemma optActionSet_def [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    optActionSet P r hγ₀ hγ₁ s =
      Finset.univ.filter fun a ↦ optActionVal P r hγ₀ hγ₁ s a = optValue P r hγ₀ hγ₁ s := rfl

@[simp] theorem mem_optActionSet_iff [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {s : S} {a : A} :
    a ∈ optActionSet P r hγ₀ hγ₁ s ↔ optActionVal P r hγ₀ hγ₁ s a = optValue P r hγ₀ hγ₁ s := by
  simp [optActionSet]

/-- Equivalent characterization via optimal advantage: $a \in \mathcal{A}^*_s \iff A^*(s, a) = 0$.
-/
theorem mem_optActionSet_iff_optAdv_eq_zero [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {s : S} {a : A} :
    a ∈ optActionSet P r hγ₀ hγ₁ s ↔ optAdv P r hγ₀ hγ₁ s a = 0 := by
  rw [mem_optActionSet_iff, optAdv_def, sub_eq_zero]

/-- For every state $s$, the optimal action set $\mathcal{A}^*_s$ is nonempty. -/
theorem optActionSet_nonempty [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    (optActionSet P r hγ₀ hγ₁ s).Nonempty := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ optActionVal P r hγ₀ hγ₁ s a)
  refine ⟨a, (mem_optActionSet_iff P r hγ₀ hγ₁).mpr ?_⟩
  rw [optValue_eq_sup'_optActionVal, ha]

/-- Suboptimal action set $\mathcal{A} \setminus \mathcal{A}^*_s$. -/
def suboptActionSet [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) : Finset A := by
  classical exact Finset.univ.filter fun a ↦ a ∉ optActionSet P r hγ₀ hγ₁ s

lemma suboptActionSet_eq_compl [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    [DecidableEq A] (s : S) :
    suboptActionSet P r hγ₀ hγ₁ s = (optActionSet P r hγ₀ hγ₁ s)ᶜ := by
  classical
  ext a
  simp [suboptActionSet]

@[simp] theorem mem_suboptActionSet_iff [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {s : S} {a : A} :
    a ∈ suboptActionSet P r hγ₀ hγ₁ s ↔ a ∉ optActionSet P r hγ₀ hγ₁ s := by
  classical simp [suboptActionSet]

theorem optActionVal_lt_optValue_of_notMem [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {s : S} {a : A} (ha : a ∉ optActionSet P r hγ₀ hγ₁ s) :
    optActionVal P r hγ₀ hγ₁ s a < optValue P r hγ₀ hγ₁ s :=
  lt_of_le_of_ne (optActionVal_le_optValue P r hγ₀ hγ₁ s a)
    ((mem_optActionSet_iff P r hγ₀ hγ₁).not.mp ha)

/-- A policy $\pi$ is optimal if $V^\pi = V^*$. -/
def IsOptimalPolicy [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) : Prop :=
  randPolicyValue P r hγ₀ hγ₁ π = optValue P r hγ₀ hγ₁

lemma isOptimalPolicy_def [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    IsOptimalPolicy P r hγ₀ hγ₁ π = (randPolicyValue P r hγ₀ hγ₁ π = optValue P r hγ₀ hγ₁) := rfl

@[simp] theorem isOptimalPolicy_iff [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → PMF A} :
    IsOptimalPolicy P r hγ₀ hγ₁ π ↔ randPolicyValue P r hγ₀ hγ₁ π = optValue P r hγ₀ hγ₁ :=
  Iff.rfl

/-- Characterization of optimal policies by zero mass on suboptimal actions:
$\pi \in \Pi^*$ iff $\pi(a' \mid s) = 0$ for all $s \in \mathcal{S}$ and
$a' \notin \mathcal{A}^*_s$. -/
theorem isOptimalPolicy_iff_subopt_eq_zero [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → PMF A} :
    IsOptimalPolicy P r hγ₀ hγ₁ π ↔
      ∀ s : S, ∀ a' ∉ optActionSet P r hγ₀ hγ₁ s, (π s a').toReal = 0 := by
  constructor
  · intro hopt s a' ha'
    have hV : randPolicyValue P r hγ₀ hγ₁ π = optValue P r hγ₀ hγ₁ := hopt
    have hbell := congr_fun (randPolicyBellmanOp_randPolicyValue P r hγ₀ hγ₁ π) s
    rw [randPolicyBellmanOp_apply, hV] at hbell
    change ∑ a : A, (π s a).toReal * optActionVal P r hγ₀ hγ₁ s a = optValue P r hγ₀ hγ₁ s at hbell
    have hsum : ∑ a : A, (π s a).toReal *
        (optValue P r hγ₀ hγ₁ s - optActionVal P r hγ₀ hγ₁ s a) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
        one_mul, hbell, sub_self]
    have hnn : ∀ a ∈ (Finset.univ : Finset A), 0 ≤ (π s a).toReal *
        (optValue P r hγ₀ hγ₁ s - optActionVal P r hγ₀ hγ₁ s a) := fun a _ ↦
      mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (optActionVal_le_optValue P r hγ₀ hγ₁ s a))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum a' (Finset.mem_univ a')
    have hpos : 0 < optValue P r hγ₀ hγ₁ s - optActionVal P r hγ₀ hγ₁ s a' :=
      sub_pos.mpr (optActionVal_lt_optValue_of_notMem P r hγ₀ hγ₁ ha')
    exact (mul_eq_zero.mp hall).resolve_right hpos.ne'
  · intro hzero
    rw [isOptimalPolicy_iff]
    symm
    refine randPolicyValue_unique P r hγ₀ hγ₁ π ?_
    ext s
    rw [randPolicyBellmanOp_apply]
    change ∑ a : A, (π s a).toReal * optActionVal P r hγ₀ hγ₁ s a = optValue P r hγ₀ hγ₁ s
    calc ∑ a : A, (π s a).toReal * optActionVal P r hγ₀ hγ₁ s a
        = ∑ a : A, (π s a).toReal * optValue P r hγ₀ hγ₁ s := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases ha : a ∈ optActionSet P r hγ₀ hγ₁ s
          · rw [(mem_optActionSet_iff P r hγ₀ hγ₁).mp ha]
          · simp [hzero s a ha]
      _ = optValue P r hγ₀ hγ₁ s := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- The set of optimal policies $\Pi^*$. -/
def optimalPolicySet [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : Set (S → PMF A) :=
  {π | IsOptimalPolicy P r hγ₀ hγ₁ π}

lemma optimalPolicySet_def [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optimalPolicySet P r hγ₀ hγ₁ = {π | IsOptimalPolicy P r hγ₀ hγ₁ π} := rfl

@[simp] theorem mem_optimalPolicySet_iff [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → PMF A} :
    π ∈ optimalPolicySet P r hγ₀ hγ₁ ↔ IsOptimalPolicy P r hγ₀ hγ₁ π := Iff.rfl

theorem optimalPolicySet_nonempty [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (optimalPolicySet P r hγ₀ hγ₁).Nonempty := by
  obtain ⟨d, hd⟩ := exists_policyValue_eq_optValue P r hγ₀ hγ₁
  exact ⟨fun s ↦ PMF.pure (d s), by simpa [optimalPolicySet, isOptimalPolicy_iff] using hd⟩

/-- States with a unique optimal action: $\mathcal{S}_{=1} = \{s \in \mathcal{S} :
|\mathcal{A}^*_s| = 1\}$. -/
def statesEq1 [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : Finset S :=
  Finset.univ.filter fun s ↦ (optActionSet P r hγ₀ hγ₁ s).card = 1

lemma statesEq1_def [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    statesEq1 P r hγ₀ hγ₁ = Finset.univ.filter fun s ↦ (optActionSet P r hγ₀ hγ₁ s).card = 1 :=
  rfl

@[simp] theorem mem_statesEq1_iff [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {s : S} :
    s ∈ statesEq1 P r hγ₀ hγ₁ ↔ (optActionSet P r hγ₀ hγ₁ s).card = 1 := by
  simp [statesEq1]

/-- States with multiple optimal actions: $\mathcal{S}_{>1} = \{s \in \mathcal{S} :
|\mathcal{A}^*_s| > 1\}$. -/
def statesGt1 [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : Finset S :=
  Finset.univ.filter fun s ↦ 1 < (optActionSet P r hγ₀ hγ₁ s).card

lemma statesGt1_def [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    statesGt1 P r hγ₀ hγ₁ = Finset.univ.filter fun s ↦ 1 < (optActionSet P r hγ₀ hγ₁ s).card :=
  rfl

@[simp] theorem mem_statesGt1_iff [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {s : S} :
    s ∈ statesGt1 P r hγ₀ hγ₁ ↔ 1 < (optActionSet P r hγ₀ hγ₁ s).card := by
  simp [statesGt1]

/-- Every state belongs to either $\mathcal{S}_{=1}$ or $\mathcal{S}_{>1}$. -/
theorem mem_statesEq1_or_statesGt1 [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    s ∈ statesEq1 P r hγ₀ hγ₁ ∨ s ∈ statesGt1 P r hγ₀ hγ₁ := by
  have hpos : 0 < (optActionSet P r hγ₀ hγ₁ s).card :=
    (optActionSet_nonempty P r hγ₀ hγ₁ s).card_pos
  rcases Nat.lt_or_eq_of_le hpos with hgt | heq
  · exact Or.inr ((mem_statesGt1_iff P r hγ₀ hγ₁).mpr hgt)
  · exact Or.inl ((mem_statesEq1_iff P r hγ₀ hγ₁).mpr heq.symm)

/-- Non-trivial states $\tilde{\mathcal{S}} = \{s \in \mathcal{S} :
\mathcal{A}^*_s \neq \mathcal{A}\}$. -/
def nontrivialStates [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : Finset S := by
  classical exact Finset.univ.filter fun s ↦ optActionSet P r hγ₀ hγ₁ s ≠ Finset.univ

@[simp] theorem mem_nontrivialStates_iff [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {s : S} :
    s ∈ nontrivialStates P r hγ₀ hγ₁ ↔ optActionSet P r hγ₀ hγ₁ s ≠ Finset.univ := by
  classical simp [nontrivialStates]

theorem suboptActionSet_nonempty_iff [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {s : S} :
    (suboptActionSet P r hγ₀ hγ₁ s).Nonempty ↔ s ∈ nontrivialStates P r hγ₀ hγ₁ := by
  classical
  rw [suboptActionSet_eq_compl, Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff,
    mem_nontrivialStates_iff]

/-- Existence of a nontrivial state implies `2 ≤ Fintype.card A`. -/
theorem two_le_card_of_nontrivialStates [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) : 2 ≤ Fintype.card A := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨a₁, ha₁⟩ := optActionSet_nonempty P r hγ₀ hγ₁ s
  obtain ⟨a₂, ha₂⟩ := (suboptActionSet_nonempty_iff P r hγ₀ hγ₁).mpr hs
  rw [mem_suboptActionSet_iff] at ha₂
  have hne : a₁ ≠ a₂ := fun h ↦ ha₂ (h ▸ ha₁)
  exact Finset.one_lt_card.mpr ⟨a₁, Finset.mem_univ a₁, a₂, Finset.mem_univ a₂, hne⟩

/-- Every state with a unique optimal action lies in $\tilde{\mathcal{S}}$ whenever
$\tilde{\mathcal{S}}$ is nonempty (so $|\mathcal{A}| \ge 2$). -/
theorem statesEq1_subset_nontrivialStates [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) :
    statesEq1 P r hγ₀ hγ₁ ⊆ nontrivialStates P r hγ₀ hγ₁ := by
  have hcard := two_le_card_of_nontrivialStates P r hγ₀ hγ₁ hS
  intro s hs
  rw [mem_statesEq1_iff] at hs
  rw [mem_nontrivialStates_iff]
  intro heq
  rw [heq, Finset.card_univ] at hs
  omega

/-- State-level suboptimality gap
$\Delta_s = V^*(s) - \max_{a' \notin \mathcal{A}^*_s} Q^*(s, a')$ (defaulting to `0` when all
actions are optimal at `s`). -/
def suboptGapAt [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) : ℝ :=
  if h : (suboptActionSet P r hγ₀ hγ₁ s).Nonempty then
    optValue P r hγ₀ hγ₁ s -
      (suboptActionSet P r hγ₀ hγ₁ s).sup' h (fun a' ↦ optActionVal P r hγ₀ hγ₁ s a')
  else 0

lemma suboptGapAt_def [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    suboptGapAt P r hγ₀ hγ₁ s =
      if h : (suboptActionSet P r hγ₀ hγ₁ s).Nonempty then
        optValue P r hγ₀ hγ₁ s -
          (suboptActionSet P r hγ₀ hγ₁ s).sup' h (fun a' ↦ optActionVal P r hγ₀ hγ₁ s a')
      else 0 := rfl

theorem suboptGapAt_pos [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {s : S}
    (hs : s ∈ nontrivialStates P r hγ₀ hγ₁) : 0 < suboptGapAt P r hγ₀ hγ₁ s := by
  have hne := (suboptActionSet_nonempty_iff P r hγ₀ hγ₁).mpr hs
  rw [suboptGapAt]
  split_ifs
  obtain ⟨a', ha', hmax⟩ := Finset.exists_mem_eq_sup' hne (fun a' ↦ optActionVal P r hγ₀ hγ₁ s a')
  rw [hmax]
  rw [mem_suboptActionSet_iff] at ha'
  exact sub_pos.mpr (optActionVal_lt_optValue_of_notMem P r hγ₀ hγ₁ ha')

theorem suboptGapAt_le_optValue_sub [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {s : S}
    {a' : A} (ha' : a' ∉ optActionSet P r hγ₀ hγ₁ s) :
    suboptGapAt P r hγ₀ hγ₁ s ≤ optValue P r hγ₀ hγ₁ s - optActionVal P r hγ₀ hγ₁ s a' := by
  have ha'_sub : a' ∈ suboptActionSet P r hγ₀ hγ₁ s :=
    (mem_suboptActionSet_iff P r hγ₀ hγ₁).mpr ha'
  have hne : (suboptActionSet P r hγ₀ hγ₁ s).Nonempty := ⟨a', ha'_sub⟩
  rw [suboptGapAt]
  split_ifs
  exact sub_le_sub_left (Finset.le_sup' (fun b ↦ optActionVal P r hγ₀ hγ₁ s b) ha'_sub) _

/-- Global suboptimality gap $\Delta = \min_{s \in \tilde{\mathcal{S}}} \Delta_s$. -/
def suboptGap [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) : ℝ :=
  (nontrivialStates P r hγ₀ hγ₁).inf' hS (suboptGapAt P r hγ₀ hγ₁)

lemma suboptGap_def [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) :
    suboptGap P r hγ₀ hγ₁ hS =
      (nontrivialStates P r hγ₀ hγ₁).inf' hS (suboptGapAt P r hγ₀ hγ₁) := rfl

theorem suboptGap_pos [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) : 0 < suboptGap P r hγ₀ hγ₁ hS := by
  obtain ⟨s, hs, hmin⟩ := Finset.exists_mem_eq_inf' hS (suboptGapAt P r hγ₀ hγ₁)
  rw [suboptGap, hmin]
  exact suboptGapAt_pos P r hγ₀ hγ₁ hs

theorem suboptGap_le_suboptGapAt [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {s : S}
    (hs : s ∈ nontrivialStates P r hγ₀ hγ₁) :
    suboptGap P r hγ₀ hγ₁ hS ≤ suboptGapAt P r hγ₀ hγ₁ s :=
  Finset.inf'_le (suboptGapAt P r hγ₀ hγ₁) hs

/-- There exist $s_0 \in \tilde{\mathcal{S}}$ and $a'_0 \notin \mathcal{A}^*_{s_0}$ attaining
$V^*(s_0) - Q^*(s_0, a'_0) = \Delta$. -/
theorem exists_subopt_eq_suboptGap [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) :
    ∃ s₀ ∈ nontrivialStates P r hγ₀ hγ₁, ∃ a₀' ∉ optActionSet P r hγ₀ hγ₁ s₀,
      optValue P r hγ₀ hγ₁ s₀ - optActionVal P r hγ₀ hγ₁ s₀ a₀' =
        suboptGap P r hγ₀ hγ₁ hS := by
  obtain ⟨s₀, hs₀, hmin⟩ := Finset.exists_mem_eq_inf' hS (suboptGapAt P r hγ₀ hγ₁)
  have hne := (suboptActionSet_nonempty_iff P r hγ₀ hγ₁).mpr hs₀
  obtain ⟨a₀', ha₀', hmax⟩ := Finset.exists_mem_eq_sup' hne
    (fun a' ↦ optActionVal P r hγ₀ hγ₁ s₀ a')
  refine ⟨s₀, hs₀, a₀', (mem_suboptActionSet_iff P r hγ₀ hγ₁).mp ha₀', ?_⟩
  rw [suboptGap, hmin, suboptGapAt]
  split_ifs
  rw [hmax]

/-- Minimum suboptimality gap over unique-optimal-action states:
$\Delta_{=1} = \min_{s \in \mathcal{S}_{=1}} \Delta_s$. -/
def suboptGapEq1 [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hS₁ : (statesEq1 P r hγ₀ hγ₁).Nonempty) : ℝ :=
  (statesEq1 P r hγ₀ hγ₁).inf' hS₁ (suboptGapAt P r hγ₀ hγ₁)

lemma suboptGapEq1_def [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hS₁ : (statesEq1 P r hγ₀ hγ₁).Nonempty) :
    suboptGapEq1 P r hγ₀ hγ₁ hS₁ =
      (statesEq1 P r hγ₀ hγ₁).inf' hS₁ (suboptGapAt P r hγ₀ hγ₁) := rfl

theorem suboptGap_le_suboptGapEq1 [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty)
    (hS₁ : (statesEq1 P r hγ₀ hγ₁).Nonempty) :
    suboptGap P r hγ₀ hγ₁ hS ≤ suboptGapEq1 P r hγ₀ hγ₁ hS₁ := by
  obtain ⟨s, hs, hmin⟩ := Finset.exists_mem_eq_inf' hS₁ (suboptGapAt P r hγ₀ hγ₁)
  rw [suboptGapEq1, hmin]
  exact suboptGap_le_suboptGapAt P r hγ₀ hγ₁ hS
    (statesEq1_subset_nontrivialStates P r hγ₀ hγ₁ hS hs)

theorem suboptGapEq1_le_suboptGapAt [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hS₁ : (statesEq1 P r hγ₀ hγ₁).Nonempty) {s : S} (hs : s ∈ statesEq1 P r hγ₀ hγ₁) :
    suboptGapEq1 P r hγ₀ hγ₁ hS₁ ≤ suboptGapAt P r hγ₀ hγ₁ s :=
  Finset.inf'_le (suboptGapAt P r hγ₀ hγ₁) hs

/-- Attainment of $\Delta_{=1}$ at a state $s_0 \in \mathcal{S}_{=1}$ and suboptimal action
$a'_0 \notin \mathcal{A}^*_{s_0}$. -/
theorem exists_subopt_eq_suboptGapEq1 [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty)
    (hS₁ : (statesEq1 P r hγ₀ hγ₁).Nonempty) :
    ∃ s₀ ∈ statesEq1 P r hγ₀ hγ₁, ∃ a₀' ∉ optActionSet P r hγ₀ hγ₁ s₀,
      suboptGapAt P r hγ₀ hγ₁ s₀ = suboptGapEq1 P r hγ₀ hγ₁ hS₁ ∧
        optValue P r hγ₀ hγ₁ s₀ - optActionVal P r hγ₀ hγ₁ s₀ a₀' =
          suboptGapEq1 P r hγ₀ hγ₁ hS₁ := by
  obtain ⟨s₀, hs₀, hmin⟩ := Finset.exists_mem_eq_inf' hS₁ (suboptGapAt P r hγ₀ hγ₁)
  have hs₀_nt := statesEq1_subset_nontrivialStates P r hγ₀ hγ₁ hS hs₀
  have hne := (suboptActionSet_nonempty_iff P r hγ₀ hγ₁).mpr hs₀_nt
  obtain ⟨a₀', ha₀', hmax⟩ := Finset.exists_mem_eq_sup' hne
    (fun a' ↦ optActionVal P r hγ₀ hγ₁ s₀ a')
  refine ⟨s₀, hs₀, a₀', (mem_suboptActionSet_iff P r hγ₀ hγ₁).mp ha₀', hmin.symm, ?_⟩
  rw [suboptGapEq1_def, hmin, suboptGapAt]
  split_ifs
  rw [hmax]

end OptimalSetsAndGaps

end Papers.arxiv_2607_11626
