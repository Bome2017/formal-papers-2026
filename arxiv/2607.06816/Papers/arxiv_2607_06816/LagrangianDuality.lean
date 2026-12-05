module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, and Matteo
Giaretti, "Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially
Observed Markov Decision Process", arXiv:2607.06816 (arXiv:2607.06816v1),
https://arxiv.org/abs/2607.06816. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_06816.CausalPolicies
public import Papers.arxiv_2607_06816.PriceRegularity

import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Store Coupled POMDP Lagrangian Decomposition, Weak Duality, and Dual Convexity

Formalization of Section 6.1 and Remark 1 (`\label{sec:multistore}`, Equations
`\label{eq:network_problem}`, and `\label{eq:dual}`) of Pedro Cesar
Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, and Matteo Giaretti,
*Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially Observed Markov
Decision Process* (`main.tex`, `arXiv:2607.06816v1`).

All definitions and theorems are stated directly on `StaffingModel`, `CausalNetworkPolicy`, and
`Convexity.StdSimplex`, proving exact Lagrangian decomposition across stores, weak duality over all
non-anticipative capacity-feasible network policies, duality-gap suboptimality bounds, convexity and
continuity of `networkDual`, and attainment of a nonnegative optimal dual multiplier `λ*`. All
declarations reside in `namespace Papers.arxiv_2607_06816`.

## Main declarations

- **Network problem**:
  `Papers.arxiv_2607_06816.coupledNetworkValue`,
  `Papers.arxiv_2607_06816.IsFeasibleNetworkPolicy`,
  `Papers.arxiv_2607_06816.networkPolicyDriversAtRem_le_budget`,
  `Papers.arxiv_2607_06816.networkOptimalValue`,
  `Papers.arxiv_2607_06816.constMinNetworkPolicy`,
  `Papers.arxiv_2607_06816.isFeasible_constMinNetworkPolicy`.
- **Lagrangian decomposition and weak duality**:
  `Papers.arxiv_2607_06816.networkPolicyEvalAtRem_ofIndependent`,
  `Papers.arxiv_2607_06816.networkPolicyEvalAtRem_le_sum_valueAtRem`,
  `Papers.arxiv_2607_06816.networkLagrangianRelaxation`,
  `Papers.arxiv_2607_06816.networkDual`,
  `Papers.arxiv_2607_06816.pomdpLagrangianDecomposition`,
  `Papers.arxiv_2607_06816.coupledNetworkValue_le_networkDual`,
  `Papers.arxiv_2607_06816.networkOptimalValue_le_networkDual`,
  `Papers.arxiv_2607_06816.suboptimalityGap_le_networkDual`,
  `Papers.arxiv_2607_06816.isFiniteMaxAffine_networkDual`,
  `Papers.arxiv_2607_06816.convexOn_networkDual`,
  `Papers.arxiv_2607_06816.continuous_networkDual`,
  `Papers.arxiv_2607_06816.exists_isMinOn_networkDual`.
- **Concrete multi-store SuperGlovo witness**:
  `Papers.arxiv_2607_06816.superGlovoNetwork_duality_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2607.06816v1`, Section 6.1 and
Remark 1, lines 755–808):

- `\label{eq:network_problem}` (lines 757–762): `coupledNetworkValue`, `IsFeasibleNetworkPolicy`,
  `networkPolicyDriversAtRem_le_budget`, `networkOptimalValue`.
- `\label{eq:lagrangian}` (lines 767–772): `networkPolicyEvalAtRem_ofIndependent`,
  `networkPolicyEvalAtRem_le_sum_valueAtRem`, `networkLagrangianRelaxation`, `networkDual`,
  `pomdpLagrangianDecomposition`.
- Remark 1 and `\label{eq:dual}` (lines 801–808): `coupledNetworkValue_le_networkDual`,
  `networkOptimalValue_le_networkDual`, `suboptimalityGap_le_networkDual`,
  `isFiniteMaxAffine_networkDual`, `convexOn_networkDual`, `continuous_networkDual`,
  `exists_isMinOn_networkDual`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06816

/-! ### Finite-max-affine dual minimization helper -/

section Helpers

private lemma exists_isMinOn_Ici_of_isFiniteMaxAffine_bddBelow {f : ℝ → ℝ}
    (hf : Optimization.ComparativeStatics.IsFiniteMaxAffine f)
    (hbdd : ∃ B : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), B ≤ f x) :
    ∃ lamStar ∈ Set.Ici (0 : ℝ), IsMinOn f (Set.Ici (0 : ℝ)) lamStar := by
  classical
  have hcont_all : Continuous f := hf.continuous
  obtain ⟨s, hne, hfx⟩ := hf
  obtain ⟨B, hB⟩ := hbdd
  have hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, M ≤ x → ∃ y ∈ Set.Icc (0 : ℝ) M, f y ≤ f x := by
    by_cases hpos_slope : ∃ p ∈ s, 0 < p.1
    · obtain ⟨p₀, hp₀, hsl⟩ := hpos_slope
      let M : ℝ := max 0 ((f 0 - p₀.2) / p₀.1)
      refine ⟨M, le_max_left 0 _, fun x hx ↦ ⟨0, ⟨le_rfl, le_max_left 0 _⟩, ?_⟩⟩
      have hx_ge : (f 0 - p₀.2) / p₀.1 ≤ x := (le_max_right 0 _).trans hx
      have hmul : f 0 - p₀.2 ≤ p₀.1 * x := by
        have := mul_le_mul_of_nonneg_left hx_ge hsl.le
        rwa [mul_div_cancel₀ _ hsl.ne'] at this
      have hle_fx : p₀.1 * x + p₀.2 ≤ f x := by
        rw [hfx x]
        exact Finset.le_sup' (f := fun q : ℝ × ℝ ↦ q.1 * x + q.2) hp₀
      linarith
    · push Not at hpos_slope
      let s0 : Finset (ℝ × ℝ) := s.filter fun p ↦ p.1 = 0
      have hs0_ne : s0.Nonempty := by
        by_contra hs0_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hs0_empty
        have hneg : ∀ p ∈ s, p.1 < 0 := fun p hp ↦ by
          have hne0 : p.1 ≠ 0 := fun h0 ↦ by
            have : p ∈ s0 := Finset.mem_filter.mpr ⟨hp, h0⟩
            rw [hs0_empty] at this
            exact Finset.notMem_empty p this
          exact lt_of_le_of_ne (hpos_slope p hp) hne0
        let M : ℝ := max 0 (s.sup' hne fun p ↦ (B - 1 - p.2) / p.1)
        have hM0 : 0 ≤ M := le_max_left 0 _
        have hfx_lt : f M ≤ B - 1 := by
          rw [hfx M]
          refine Finset.sup'_le hne _ fun p hp ↦ ?_
          have hp_neg : p.1 < 0 := hneg p hp
          have hM_ge : (B - 1 - p.2) / p.1 ≤ M :=
            (Finset.le_sup' (f := fun q : ℝ × ℝ ↦ (B - 1 - q.2) / q.1) hp).trans
              (le_max_right 0 _)
          have hmul : p.1 * M ≤ p.1 * ((B - 1 - p.2) / p.1) :=
            mul_le_mul_of_nonpos_left hM_ge hp_neg.le
          rw [mul_div_cancel₀ _ hp_neg.ne] at hmul
          linarith
        linarith [hB M hM0]
      obtain ⟨p₀, hp₀, hp₀_max⟩ := Finset.exists_max_image s0 (fun p ↦ p.2) hs0_ne
      have hp₀_mem : p₀ ∈ s := (Finset.mem_filter.mp hp₀).1
      have hp₀_slope : p₀.1 = 0 := (Finset.mem_filter.mp hp₀).2
      let M : ℝ := max 0 (s.sup' hne fun p ↦ if p.1 < 0 then (p₀.2 - p.2) / p.1 else 0)
      have hM0 : 0 ≤ M := le_max_left 0 _
      refine ⟨M, hM0, fun x _ ↦ ⟨M, ⟨hM0, le_rfl⟩, ?_⟩⟩
      have hfM_eq : f M = p₀.2 := by
        refine le_antisymm ?_ ?_
        · rw [hfx M]
          refine Finset.sup'_le hne _ fun p hp ↦ ?_
          rcases lt_or_eq_of_le (hpos_slope p hp) with hp_neg | hp_zero
          · have hM_ge : (p₀.2 - p.2) / p.1 ≤ M := by
              have hle := Finset.le_sup'
                (f := fun q : ℝ × ℝ ↦ if q.1 < 0 then (p₀.2 - q.2) / q.1 else 0) hp
              simp only [hp_neg, ↓reduceIte] at hle
              exact hle.trans (le_max_right 0 _)
            have hmul := mul_le_mul_of_nonpos_left hM_ge hp_neg.le
            rw [mul_div_cancel₀ _ hp_neg.ne] at hmul
            linarith
          · rw [hp_zero, zero_mul, zero_add]
            exact hp₀_max p (Finset.mem_filter.mpr ⟨hp, hp_zero⟩)
        · rw [hfx M]
          have hle := Finset.le_sup' (f := fun q : ℝ × ℝ ↦ q.1 * M + q.2) hp₀_mem
          rw [hp₀_slope, zero_mul, zero_add] at hle
          exact hle
      have hp0_le_fx : p₀.2 ≤ f x := by
        rw [hfx x]
        have hle := Finset.le_sup' (f := fun q : ℝ × ℝ ↦ q.1 * x + q.2) hp₀_mem
        rwa [hp₀_slope, zero_mul, zero_add] at hle
      linarith
  obtain ⟨M, hM0, htail⟩ := hbound
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) M) := hcont_all.continuousOn
  obtain ⟨lamStar, hlam_mem, hlam_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hM0⟩ hcont
  refine ⟨lamStar, hlam_mem.1, fun x hx ↦ ?_⟩
  rcases le_or_gt x M with hxM | hMx
  · exact hlam_min ⟨hx, hxM⟩
  · obtain ⟨y, hy, hyx⟩ := htail x hMx.le
    exact (hlam_min hy).trans hyx

end Helpers

/-! ### Coupled multi-store POMDP Lagrangian decomposition, weak duality, and dual convexity -/

section MultistoreDuality

/-- Evaluation of an independent tuple of single-store policies matches the sum of per-store
evaluations. -/
theorem networkPolicyEvalAtRem_ofIndependent {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (lam : ℝ) :
    ∀ (rem : ℕ) (πs : ∀ ℓ : Fin L, CausalSinglePolicy (m ℓ) rem) (s : Fin L → ℕ)
      (b : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))),
      networkPolicyEvalAtRem m T hT_pos hT lam rem
          (CausalNetworkPolicy.ofIndependent m rem πs) s b =
        ∑ ℓ : Fin L, singlePolicyEvalAtRem (m ℓ) lam rem (πs ℓ) (s ℓ) (b ℓ)
  | 0, πs, s, b => by simp [CausalNetworkPolicy.ofIndependent]
  | rem + 1, πs, s, b => by
    let t := T - (rem + 1)
    have ht : ∀ ℓ, t < (m ℓ).T := fun ℓ ↦ by rw [hT ℓ]; exact Nat.sub_lt hT_pos (Nat.succ_pos rem)
    rw [CausalNetworkPolicy.ofIndependent_succ, networkPolicyEvalAtRem_step]
    have hrew_sum :
        (∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
          jointBeliefWeight m t b x *
            ((∑ ℓ : Fin L,
                periodRewardRaw (m ℓ).p ((m ℓ).cₐ + lam) (m ℓ).cₚ (m ℓ).cb (m ℓ).v
                  (s ℓ) (πs ℓ).headAct (x ℓ).1) +
              networkPolicyEvalAtRem m T hT_pos hT lam rem
                (CausalNetworkPolicy.ofIndependent m rem fun ℓ ↦
                  (πs ℓ).tailNext (x ℓ).1 (Finset.mem_Iic.mp (x ℓ).2))
                (fun ℓ ↦ nextBacklog (m ℓ).v (s ℓ) (x ℓ).1 (πs ℓ).headAct)
                (fun ℓ ↦ bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1
                  (Finset.mem_Iic.mp (x ℓ).2)))) =
        ∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
          ∑ ℓ : Fin L, jointBeliefWeight m t b x *
            (periodRewardRaw (m ℓ).p ((m ℓ).cₐ + lam) (m ℓ).cₚ (m ℓ).cb (m ℓ).v
                (s ℓ) (πs ℓ).headAct (x ℓ).1 +
              singlePolicyEvalAtRem (m ℓ) lam rem
                ((πs ℓ).tailNext (x ℓ).1 (Finset.mem_Iic.mp (x ℓ).2))
                (nextBacklog (m ℓ).v (s ℓ) (x ℓ).1 (πs ℓ).headAct)
                (bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1 (Finset.mem_Iic.mp (x ℓ).2))) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [networkPolicyEvalAtRem_ofIndependent m T hT_pos hT lam rem, ← Finset.sum_add_distrib,
        Finset.mul_sum]
    rw [show (∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
        jointBeliefWeight m t b x * _) = _ from hrew_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    let F : ℕ → ℝ := fun y ↦
      if hy : y ≤ (m ℓ).xMax then
        periodRewardRaw (m ℓ).p ((m ℓ).cₐ + lam) (m ℓ).cₚ (m ℓ).cb (m ℓ).v
          (s ℓ) (πs ℓ).headAct y +
          singlePolicyEvalAtRem (m ℓ) lam rem ((πs ℓ).tailNext y hy)
            (nextBacklog (m ℓ).v (s ℓ) y (πs ℓ).headAct) (bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) y hy)
      else 0
    have hF :
        (∑ x : (∀ i : Fin L, ↥(Finset.Iic (m i).xMax)),
          jointBeliefWeight m t b x *
            (periodRewardRaw (m ℓ).p ((m ℓ).cₐ + lam) (m ℓ).cₚ (m ℓ).cb (m ℓ).v
                (s ℓ) (πs ℓ).headAct (x ℓ).1 +
              singlePolicyEvalAtRem (m ℓ) lam rem
                ((πs ℓ).tailNext (x ℓ).1 (Finset.mem_Iic.mp (x ℓ).2))
                (nextBacklog (m ℓ).v (s ℓ) (x ℓ).1 (πs ℓ).headAct)
                (bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1 (Finset.mem_Iic.mp (x ℓ).2)))) =
        ∑ x : (∀ i : Fin L, ↥(Finset.Iic (m i).xMax)),
          jointBeliefWeight m t b x * F (x ℓ).1 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [F]
      rw [dite_eq_left (Finset.mem_Iic.mp (x ℓ).2)]
    rw [hF, sum_jointBeliefWeight_mul_single m ht b ℓ F, sum_beliefDenom_mul_eq]
    have hπ : ∃ a ha next, πs ℓ = CausalSinglePolicy.step rem a ha next := by
      cases hπℓ : πs ℓ with
      | step _ a ha next => exact ⟨a, ha, next, rfl⟩
    obtain ⟨a, ha, next, hπℓ⟩ := hπ
    have hhead : (πs ℓ).headAct = a := by rw [hπℓ]; rfl
    have htail : ∀ y hy, (πs ℓ).tailNext y hy = next y hy := fun y hy ↦ by rw [hπℓ]; rfl
    have ht_eq : (m ℓ).T - (rem + 1) = t := by dsimp only [t]; rw [hT ℓ]
    rw [hπℓ, singlePolicyEvalAtRem_step]
    have hrew_eq : ∀ k : Fin (K ℓ),
        (b ℓ).weights k *
          ∑ y ∈ Finset.Iic (m ℓ).xMax,
            (if hy : y ≤ (m ℓ).xMax then F y else 0) * (m ℓ).emission t k y =
        (b ℓ).weights k *
          ∑ y ∈ Finset.Iic (m ℓ).xMax,
            (if hy : y ≤ (m ℓ).xMax then
              periodRewardRaw (m ℓ).p ((m ℓ).cₐ + lam) (m ℓ).cₚ (m ℓ).cb (m ℓ).v (s ℓ) a y +
                singlePolicyEvalAtRem (m ℓ) lam rem (next y hy) (nextBacklog (m ℓ).v (s ℓ) y a)
                  (bayesUpdate (m ℓ) ((m ℓ).T - (rem + 1))
                    (Nat.sub_lt (m ℓ).hT (Nat.succ_pos rem)) (b ℓ) y hy)
            else 0) * (m ℓ).emission ((m ℓ).T - (rem + 1)) k y := by
      intro k
      congr 1
      refine Finset.sum_congr rfl fun y hy_mem ↦ ?_
      have hy : y ≤ (m ℓ).xMax := Finset.mem_Iic.mp hy_mem
      simp only [F, dite_eq_left hy, hhead, htail]
      have hb_eq := bayesUpdate_congr_t (m ℓ) ht_eq.symm (ht ℓ)
        (Nat.sub_lt (m ℓ).hT (Nat.succ_pos rem)) (b ℓ) hy
      have hem_eq : (m ℓ).emission t k y = (m ℓ).emission ((m ℓ).T - (rem + 1)) k y := by
        rw [ht_eq]
      rw [hb_eq, hem_eq]
    exact Finset.sum_congr rfl fun k _ ↦ hrew_eq k

/-- **Lagrangian upper bound over ALL coupled network policies**: even when a `CausalNetworkPolicy`
coordinates actions jointly across stores' demand histories, its Lagrangian-augmented expected
reward never exceeds `∑ ℓ, valueAtRem (m ℓ) lam rem (s ℓ) (b ℓ)`. -/
theorem networkPolicyEvalAtRem_le_sum_valueAtRem {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (lam : ℝ) :
    ∀ (rem : ℕ), rem ≤ T → ∀ (π : CausalNetworkPolicy m rem) (s : Fin L → ℕ)
      (b : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))),
      networkPolicyEvalAtRem m T hT_pos hT lam rem π s b ≤
        ∑ ℓ : Fin L, valueAtRem (m ℓ) lam rem (s ℓ) (b ℓ)
  | 0, _, .terminal, s, b => by simp
  | rem + 1, hrem, .step _ act hact next, s, b => by
    let t := T - (rem + 1)
    have ht : ∀ ℓ, t < (m ℓ).T := fun ℓ ↦ by rw [hT ℓ]; exact Nat.sub_lt hT_pos (Nat.succ_pos rem)
    rw [networkPolicyEvalAtRem_step]
    have hstep_le :
        (∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
          jointBeliefWeight m t b x *
            ((∑ ℓ : Fin L,
                periodRewardRaw (m ℓ).p ((m ℓ).cₐ + lam) (m ℓ).cₚ (m ℓ).cb (m ℓ).v
                  (s ℓ) (act ℓ) (x ℓ).1) +
              networkPolicyEvalAtRem m T hT_pos hT lam rem
                (next (fun ℓ ↦ (x ℓ).1) (fun ℓ ↦ Finset.mem_Iic.mp (x ℓ).2))
                (fun ℓ ↦ nextBacklog (m ℓ).v (s ℓ) (x ℓ).1 (act ℓ))
                (fun ℓ ↦ bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1
                  (Finset.mem_Iic.mp (x ℓ).2)))) ≤
        ∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
          jointBeliefWeight m t b x *
            ∑ ℓ : Fin L,
              (periodRewardRaw (m ℓ).p ((m ℓ).cₐ + lam) (m ℓ).cₚ (m ℓ).cb (m ℓ).v
                  (s ℓ) (act ℓ) (x ℓ).1 +
                valueAtRem (m ℓ) lam rem (nextBacklog (m ℓ).v (s ℓ) (x ℓ).1 (act ℓ))
                  (bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1 (Finset.mem_Iic.mp (x ℓ).2))) := by
      refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_
        (jointBeliefWeight_nonneg m ht b x)
      rw [Finset.sum_add_distrib]
      exact add_le_add le_rfl
        (networkPolicyEvalAtRem_le_sum_valueAtRem m T hT_pos hT lam rem (by omega)
          (next (fun ℓ ↦ (x ℓ).1) (fun ℓ ↦ Finset.mem_Iic.mp (x ℓ).2))
          (fun ℓ ↦ nextBacklog (m ℓ).v (s ℓ) (x ℓ).1 (act ℓ))
          (fun ℓ ↦ bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1 (Finset.mem_Iic.mp (x ℓ).2)))
    refine hstep_le.trans ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    let F : ℕ → ℝ := fun y ↦
      if hy : y ≤ (m ℓ).xMax then
        periodRewardRaw (m ℓ).p ((m ℓ).cₐ + lam) (m ℓ).cₚ (m ℓ).cb (m ℓ).v (s ℓ) (act ℓ) y +
          valueAtRem (m ℓ) lam rem (nextBacklog (m ℓ).v (s ℓ) y (act ℓ))
            (bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) y hy)
      else 0
    have hF_eq :
        (∑ x : (∀ i : Fin L, ↥(Finset.Iic (m i).xMax)),
          jointBeliefWeight m t b x *
            (periodRewardRaw (m ℓ).p ((m ℓ).cₐ + lam) (m ℓ).cₚ (m ℓ).cb (m ℓ).v
                (s ℓ) (act ℓ) (x ℓ).1 +
              valueAtRem (m ℓ) lam rem (nextBacklog (m ℓ).v (s ℓ) (x ℓ).1 (act ℓ))
                (bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1 (Finset.mem_Iic.mp (x ℓ).2)))) =
        ∑ x : (∀ i : Fin L, ↥(Finset.Iic (m i).xMax)),
          jointBeliefWeight m t b x * F (x ℓ).1 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [F]
      rw [dite_eq_left (Finset.mem_Iic.mp (x ℓ).2)]
    rw [hF_eq, sum_jointBeliefWeight_mul_single m ht b ℓ F, sum_beliefDenom_mul_eq]
    have hsub1 : (m ℓ).T - (t + 1) = rem := by dsimp only [t]; rw [hT ℓ]; omega
    have hsub : (m ℓ).T - t = rem + 1 := by dsimp only [t]; rw [hT ℓ]; omega
    have hq :
        (∑ k : Fin (K ℓ), (b ℓ).weights k *
          ∑ y ∈ Finset.Iic (m ℓ).xMax,
            (if _hy : y ≤ (m ℓ).xMax then F y else 0) * (m ℓ).emission t k y) =
        qFunPrice (m ℓ) lam t (s ℓ) (b ℓ) (act ℓ) := by
      rw [qFunPrice_eq_of_lt (m ℓ) lam (ht ℓ) (s ℓ) (b ℓ) (act ℓ)]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg ((b ℓ).weights k * ·) ?_
      refine Finset.sum_congr rfl fun y hy_mem ↦ ?_
      have hy : y ≤ (m ℓ).xMax := Finset.mem_Iic.mp hy_mem
      simp only [F, dite_eq_left hy, valueFunPrice_def, hsub1]
    rw [hq, ← hsub, ← valueFunPrice_def]
    rw [valueFunPrice_eq_sup'_qFunPrice (m ℓ) lam (ht ℓ) (s ℓ) (b ℓ)]
    exact Finset.le_sup' _ (hact ℓ)

/-- Total expected network reward of a full-horizon `CausalNetworkPolicy m T` from initial
backlogs `s₀` and prior beliefs `b₀`. -/
noncomputable def coupledNetworkValue {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (s₀ : Fin L → ℕ)
    (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ)))
    (π : CausalNetworkPolicy m T) : ℝ :=
  networkPolicyRewardAtRem m T hT_pos hT T π s₀ b₀

/-- Definitional equality for `coupledNetworkValue`. -/
theorem coupledNetworkValue_def {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (s₀ : Fin L → ℕ)
    (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) (π : CausalNetworkPolicy m T) :
    coupledNetworkValue m T hT_pos hT s₀ b₀ π =
      networkPolicyRewardAtRem m T hT_pos hT T π s₀ b₀ := rfl

/-- Hard per-period shared driver pool feasibility constraint `∑ ℓ, a_{ℓ,t} ≤ N_t` along every
reachable realization branch of a `CausalNetworkPolicy`. -/
def IsFeasibleNetworkPolicy {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (N : ℕ → ℕ) :
    ∀ (rem : ℕ), CausalNetworkPolicy m rem → Prop
  | 0, .terminal => True
  | rem + 1, .step _ act _ next =>
    ∑ ℓ : Fin L, act ℓ ≤ N (T - (rem + 1)) ∧
      ∀ (x : Fin L → ℕ) (hx : ∀ ℓ, x ℓ ≤ (m ℓ).xMax),
        IsFeasibleNetworkPolicy m T N rem (next x hx)

private lemma networkPolicyDriversAtRem_le_sum_Ico {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (N : ℕ → ℕ) :
    ∀ (rem : ℕ), rem ≤ T → ∀ (π : CausalNetworkPolicy m rem)
      (b : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))),
      IsFeasibleNetworkPolicy m T N rem π →
      networkPolicyDriversAtRem m T hT_pos hT rem π b ≤
        ∑ t ∈ Finset.Ico (T - rem) T, (N t : ℝ)
  | 0, _, .terminal, _, _ => by simp
  | rem + 1, hrem, .step _ act _ next, b, hfeas => by
    let t := T - (rem + 1)
    have ht_lt : t < T := Nat.sub_lt hT_pos (Nat.succ_pos rem)
    have ht : ∀ ℓ, t < (m ℓ).T := fun ℓ ↦ by rw [hT ℓ]; exact ht_lt
    have hnext_Ico : Finset.Ico t T = insert t (Finset.Ico (T - rem) T) := by
      have hsucc : t + 1 = T - rem := by dsimp only [t]; omega
      rw [← hsucc, ← Finset.insert_Ico_succ_left_eq_Ico ht_lt, Order.succ_eq_add_one]
    have hnotmem : t ∉ Finset.Ico (T - rem) T := by
      simp only [Finset.mem_Ico]
      intro ⟨hle, _⟩
      dsimp only [t] at hle
      omega
    rw [networkPolicyDriversAtRem_step, hnext_Ico, Finset.sum_insert hnotmem]
    have hact_le : (∑ ℓ : Fin L, (act ℓ : ℝ)) ≤ (N t : ℝ) := by
      have hcast : ((∑ ℓ : Fin L, act ℓ : ℕ) : ℝ) ≤ (N t : ℝ) :=
        Nat.cast_le.mpr hfeas.1
      simpa only [Nat.cast_sum] using hcast
    have hcont_le :
        (∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
          jointBeliefWeight m t b x *
            networkPolicyDriversAtRem m T hT_pos hT rem
              (next (fun ℓ ↦ (x ℓ).1) (fun ℓ ↦ Finset.mem_Iic.mp (x ℓ).2))
              (fun ℓ ↦ bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1
                (Finset.mem_Iic.mp (x ℓ).2))) ≤
        ∑ i ∈ Finset.Ico (T - rem) T, (N i : ℝ) := by
      have hmul_le :
          (∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
            jointBeliefWeight m t b x *
              networkPolicyDriversAtRem m T hT_pos hT rem
                (next (fun ℓ ↦ (x ℓ).1) (fun ℓ ↦ Finset.mem_Iic.mp (x ℓ).2))
                (fun ℓ ↦ bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1
                  (Finset.mem_Iic.mp (x ℓ).2))) ≤
          ∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
            jointBeliefWeight m t b x * ∑ i ∈ Finset.Ico (T - rem) T, (N i : ℝ) := by
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_
          (jointBeliefWeight_nonneg m ht b x)
        exact networkPolicyDriversAtRem_le_sum_Ico m T hT_pos hT N rem (by omega)
          (next (fun ℓ ↦ (x ℓ).1) (fun ℓ ↦ Finset.mem_Iic.mp (x ℓ).2))
          (fun ℓ ↦ bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1 (Finset.mem_Iic.mp (x ℓ).2))
          (hfeas.2 _ _)
      refine hmul_le.trans_eq ?_
      rw [← Finset.sum_mul, sum_jointBeliefWeight_eq_one m ht b, one_mul]
    linarith

/-- Any feasible coupled policy consumes in expectation at most the cumulative shared driver
budget `∑ t < T, N t`. -/
theorem networkPolicyDriversAtRem_le_budget {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (N : ℕ → ℕ) {π : CausalNetworkPolicy m T}
    (hπ : IsFeasibleNetworkPolicy m T N T π)
    (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) :
    networkPolicyDriversAtRem m T hT_pos hT T π b₀ ≤ ∑ t ∈ Finset.range T, (N t : ℝ) := by
  have hle := networkPolicyDriversAtRem_le_sum_Ico m T hT_pos hT N T le_rfl π b₀ hπ
  rwa [Nat.sub_self, Nat.Ico_zero_eq_range] at hle

/-- Optimal value of the coupled multi-store network POMDP. -/
noncomputable def networkOptimalValue {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (N : ℕ → ℕ) (s₀ : Fin L → ℕ)
    (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) : ℝ :=
  sSup (coupledNetworkValue m T hT_pos hT s₀ b₀ '' {π | IsFeasibleNetworkPolicy m T N T π})

/-- Definitional equality for `networkOptimalValue`. -/
theorem networkOptimalValue_def {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (N : ℕ → ℕ) (s₀ : Fin L → ℕ)
    (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) :
    networkOptimalValue m T hT_pos hT N s₀ b₀ =
      sSup (coupledNetworkValue m T hT_pos hT s₀ b₀ '' {π | IsFeasibleNetworkPolicy m T N T π}) :=
  rfl

/-- Un-decomposed Lagrangian relaxation over all causal network policies without capacity limits
(first line of `\label{eq:lagrangian}`). -/
noncomputable def networkLagrangianRelaxation {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (N : ℕ → ℕ) (s₀ : Fin L → ℕ)
    (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) (lam : ℝ) : ℝ :=
  sSup (Set.range fun π : CausalNetworkPolicy m T ↦
    coupledNetworkValue m T hT_pos hT s₀ b₀ π +
      lam * ((∑ t ∈ Finset.range T, (N t : ℝ)) -
        networkPolicyDriversAtRem m T hT_pos hT T π b₀))

/-- Definitional equality for `networkLagrangianRelaxation`. -/
theorem networkLagrangianRelaxation_def {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (N : ℕ → ℕ) (s₀ : Fin L → ℕ)
    (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) (lam : ℝ) :
    networkLagrangianRelaxation m T hT_pos hT N s₀ b₀ lam =
      sSup (Set.range fun π : CausalNetworkPolicy m T ↦
        coupledNetworkValue m T hT_pos hT s₀ b₀ π +
          lam * ((∑ t ∈ Finset.range T, (N t : ℝ)) -
            networkPolicyDriversAtRem m T hT_pos hT T π b₀)) := rfl

/-- Decomposed Lagrangian dual function `L(lam) = ∑ ℓ, V_{0,ℓ}(s_{0,ℓ}, b_{0,ℓ}; lam) +
lam * ∑ t, N_t`. -/
noncomputable def networkDual {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (N : ℕ → ℕ) (s₀ : Fin L → ℕ)
    (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) (lam : ℝ) : ℝ :=
  (∑ ℓ : Fin L, valueFunPrice (m ℓ) lam 0 (s₀ ℓ) (b₀ ℓ)) +
    lam * ∑ t ∈ Finset.range T, (N t : ℝ)

/-- Definitional equality for `networkDual`. -/
theorem networkDual_def {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (N : ℕ → ℕ) (s₀ : Fin L → ℕ)
    (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) (lam : ℝ) :
    networkDual m T N s₀ b₀ lam =
      (∑ ℓ : Fin L, valueFunPrice (m ℓ) lam 0 (s₀ ℓ) (b₀ ℓ)) +
        lam * ∑ t ∈ Finset.range T, (N t : ℝ) := rfl

private lemma networkDual_eq_sum_valueAtRem {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT : ∀ ℓ, (m ℓ).T = T)
    (N : ℕ → ℕ) (s₀ : Fin L → ℕ) (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) (lam : ℝ) :
    networkDual m T N s₀ b₀ lam =
      (∑ ℓ : Fin L, valueAtRem (m ℓ) lam T (s₀ ℓ) (b₀ ℓ)) +
        lam * ∑ t ∈ Finset.range T, (N t : ℝ) := by
  rw [networkDual_def]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [valueFunPrice_def, Nat.sub_zero, hT ℓ]

/-- **Multi-store POMDP Lagrangian decomposition**: for every shadow
price `lam : ℝ`, the coupled-network Lagrangian relaxation decouples exactly into the sum of
single-store shadow-price Bellman value functions plus `lam * ∑ t < T, N_t`. -/
theorem pomdpLagrangianDecomposition {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (N : ℕ → ℕ) (s₀ : Fin L → ℕ)
    (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) (lam : ℝ) :
    networkLagrangianRelaxation m T hT_pos hT N s₀ b₀ lam =
      networkDual m T N s₀ b₀ lam := by
  rw [networkLagrangianRelaxation_def, networkDual_eq_sum_valueAtRem m T hT N s₀ b₀ lam]
  have hobj_eq :
      ∀ π : CausalNetworkPolicy m T,
        coupledNetworkValue m T hT_pos hT s₀ b₀ π +
            lam * ((∑ t ∈ Finset.range T, (N t : ℝ)) -
              networkPolicyDriversAtRem m T hT_pos hT T π b₀) =
          networkPolicyEvalAtRem m T hT_pos hT lam T π s₀ b₀ +
            lam * ∑ t ∈ Finset.range T, (N t : ℝ) := fun π ↦ by
    rw [coupledNetworkValue_def, networkPolicyEvalAtRem_eq_sub m T hT_pos hT lam T π s₀ b₀]
    ring
  have hbdd : BddAbove (Set.range fun π : CausalNetworkPolicy m T ↦
      coupledNetworkValue m T hT_pos hT s₀ b₀ π +
        lam * ((∑ t ∈ Finset.range T, (N t : ℝ)) -
          networkPolicyDriversAtRem m T hT_pos hT T π b₀)) := by
    refine ⟨(∑ ℓ : Fin L, valueAtRem (m ℓ) lam T (s₀ ℓ) (b₀ ℓ)) +
        lam * ∑ t ∈ Finset.range T, (N t : ℝ), ?_⟩
    rintro _ ⟨π, rfl⟩
    dsimp only
    rw [hobj_eq π]
    exact add_le_add
      (networkPolicyEvalAtRem_le_sum_valueAtRem m T hT_pos hT lam T le_rfl π s₀ b₀) le_rfl
  let πOpt : CausalNetworkPolicy m T :=
    CausalNetworkPolicy.ofIndependent m T fun ℓ ↦
      optimalCausalSinglePolicy (m ℓ) lam T (s₀ ℓ) (b₀ ℓ)
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨πOpt, rfl⟩⟩ ?_
    rintro _ ⟨π, rfl⟩
    dsimp only
    rw [hobj_eq π]
    exact add_le_add
      (networkPolicyEvalAtRem_le_sum_valueAtRem m T hT_pos hT lam T le_rfl π s₀ b₀) le_rfl
  · have hopt_val :
        networkPolicyEvalAtRem m T hT_pos hT lam T πOpt s₀ b₀ =
          ∑ ℓ : Fin L, valueAtRem (m ℓ) lam T (s₀ ℓ) (b₀ ℓ) := by
      rw [networkPolicyEvalAtRem_ofIndependent]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      exact singlePolicyEvalAtRem_optimalCausalSinglePolicy (m ℓ) lam T (by rw [hT ℓ])
        (s₀ ℓ) (b₀ ℓ)
    rw [← hopt_val, ← hobj_eq πOpt]
    exact le_csSup hbdd ⟨πOpt, rfl⟩

/-- **Weak duality for feasible network policies**: for every feasible `CausalNetworkPolicy` `π`
and every nonnegative shadow price `0 ≤ lam`,
`coupledNetworkValue ... π ≤ networkDual ... lam`. -/
theorem coupledNetworkValue_le_networkDual {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (N : ℕ → ℕ) (s₀ : Fin L → ℕ)
    (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) {π : CausalNetworkPolicy m T}
    (hπ : IsFeasibleNetworkPolicy m T N T π) {lam : ℝ} (hlam : 0 ≤ lam) :
    coupledNetworkValue m T hT_pos hT s₀ b₀ π ≤ networkDual m T N s₀ b₀ lam := by
  have hdrv := networkPolicyDriversAtRem_le_budget m T hT_pos hT N hπ b₀
  have hpen :
      0 ≤ lam * ((∑ t ∈ Finset.range T, (N t : ℝ)) -
        networkPolicyDriversAtRem m T hT_pos hT T π b₀) :=
    mul_nonneg hlam (sub_nonneg.mpr hdrv)
  have hupper := networkPolicyEvalAtRem_le_sum_valueAtRem m T hT_pos hT lam T le_rfl π s₀ b₀
  rw [networkPolicyEvalAtRem_eq_sub m T hT_pos hT lam T π s₀ b₀,
    ← coupledNetworkValue_def] at hupper
  rw [networkDual_eq_sum_valueAtRem m T hT N s₀ b₀ lam]
  linarith

/-- Baseline minimum-staffing network policy selecting `(m ℓ).aMin` at every store and period. -/
def constMinNetworkPolicy {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) : ∀ (rem : ℕ), CausalNetworkPolicy m rem
  | 0 => .terminal
  | rem + 1 =>
    .step rem (fun ℓ ↦ (m ℓ).aMin)
      (fun ℓ ↦ (StaffingModel.mem_actionSet_iff (m ℓ)).mpr ⟨le_rfl, (m ℓ).ha⟩)
      fun _ _ ↦ constMinNetworkPolicy m rem

/-- Baseline feasibility `∀ t < T, ∑ ℓ, (m ℓ).aMin ≤ N t` ensures feasibility of
`constMinNetworkPolicy`. -/
theorem isFeasible_constMinNetworkPolicy {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (N : ℕ → ℕ)
    (hN : ∀ t < T, ∑ ℓ : Fin L, (m ℓ).aMin ≤ N t) :
    ∀ (rem : ℕ), rem ≤ T → IsFeasibleNetworkPolicy m T N rem (constMinNetworkPolicy m rem)
  | 0, _ => trivial
  | rem + 1, hrem => by
    rw [constMinNetworkPolicy, IsFeasibleNetworkPolicy]
    exact ⟨hN _ (Nat.sub_lt (by omega) (Nat.succ_pos rem)),
      fun _ _ ↦ isFeasible_constMinNetworkPolicy m T N hN rem (by omega)⟩

/-- **Weak duality for the coupled network problem**: assuming baseline feasibility
`∀ t < T, ∑ ℓ, (m ℓ).aMin ≤ N t`, the coupled optimum `networkOptimalValue` is bounded above by
`networkDual ... lam` for every `0 ≤ lam`. -/
theorem networkOptimalValue_le_networkDual {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (N : ℕ → ℕ)
    (hN : ∀ t < T, ∑ ℓ : Fin L, (m ℓ).aMin ≤ N t)
    (s₀ : Fin L → ℕ) (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ)))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    networkOptimalValue m T hT_pos hT N s₀ b₀ ≤ networkDual m T N s₀ b₀ lam := by
  rw [networkOptimalValue_def]
  refine csSup_le
    ⟨coupledNetworkValue m T hT_pos hT s₀ b₀ (constMinNetworkPolicy m T),
      constMinNetworkPolicy m T, isFeasible_constMinNetworkPolicy m T N hN T le_rfl, rfl⟩ ?_
  rintro _ ⟨π, hπ, rfl⟩
  exact coupledNetworkValue_le_networkDual m T hT_pos hT N s₀ b₀ hπ hlam

/-- **Duality-gap suboptimality bound**: for any feasible `CausalNetworkPolicy` `π` and any
nonnegative shadow price `0 ≤ lam` (in particular at a dual minimizer `λ*`), the network
suboptimality gap is bounded by `networkDual ... lam - coupledNetworkValue ... π`. -/
theorem suboptimalityGap_le_networkDual {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (N : ℕ → ℕ) (s₀ : Fin L → ℕ)
    (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) {π : CausalNetworkPolicy m T}
    (hπ : IsFeasibleNetworkPolicy m T N T π) {lam : ℝ} (hlam : 0 ≤ lam) :
    networkOptimalValue m T hT_pos hT N s₀ b₀ -
        coupledNetworkValue m T hT_pos hT s₀ b₀ π ≤
      networkDual m T N s₀ b₀ lam - coupledNetworkValue m T hT_pos hT s₀ b₀ π := by
  have hopt_le : networkOptimalValue m T hT_pos hT N s₀ b₀ ≤ networkDual m T N s₀ b₀ lam := by
    rw [networkOptimalValue_def]
    refine csSup_le ⟨coupledNetworkValue m T hT_pos hT s₀ b₀ π, π, hπ, rfl⟩ ?_
    rintro _ ⟨π', hπ', rfl⟩
    exact coupledNetworkValue_le_networkDual m T hT_pos hT N s₀ b₀ hπ' hlam
  linarith

/-- The dual function `lam ↦ networkDual m T N s₀ b₀ lam` is finite max-affine (pointwise maximum
of finitely many affine functions of `lam`). -/
theorem isFiniteMaxAffine_networkDual {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (N : ℕ → ℕ) (s₀ : Fin L → ℕ)
    (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) :
    Optimization.ComparativeStatics.IsFiniteMaxAffine (networkDual m T N s₀ b₀) := by
  have hsum := Optimization.ComparativeStatics.IsFiniteMaxAffine.sum
    (Finset.univ : Finset (Fin L))
    fun ℓ _ ↦ isFiniteMaxAffine_valueFunPrice (m ℓ) 0 (s₀ ℓ) (b₀ ℓ)
  have haff := Optimization.ComparativeStatics.isFiniteMaxAffine_affine
    (∑ t ∈ Finset.range T, (N t : ℝ)) 0
  refine (hsum.add haff).congr fun lam ↦ ?_
  rw [networkDual_def]
  ring

/-- Global convexity of the Lagrangian dual function `L(λ)`. -/
theorem convexOn_networkDual {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (N : ℕ → ℕ) (s₀ : Fin L → ℕ)
    (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) :
    ConvexOn ℝ Set.univ (networkDual m T N s₀ b₀) :=
  (isFiniteMaxAffine_networkDual m T N s₀ b₀).convexOn

/-- Global continuity of the Lagrangian dual function `L(λ)`. -/
theorem continuous_networkDual {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (N : ℕ → ℕ) (s₀ : Fin L → ℕ)
    (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) :
    Continuous (networkDual m T N s₀ b₀) :=
  (isFiniteMaxAffine_networkDual m T N s₀ b₀).continuous

/-- **Existence of an optimal dual multiplier `λ*`**: under baseline
feasibility `∀ t < T, ∑ ℓ, (m ℓ).aMin ≤ N t`, the convex piecewise-linear dual objective
`networkDual m T N s₀ b₀` attains its minimum over `Set.Ici 0` at some `lamStar ≥ 0`. -/
theorem exists_isMinOn_networkDual {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (N : ℕ → ℕ)
    (hN : ∀ t < T, ∑ ℓ : Fin L, (m ℓ).aMin ≤ N t)
    (s₀ : Fin L → ℕ) (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) :
    ∃ lamStar ∈ Set.Ici (0 : ℝ),
      IsMinOn (networkDual m T N s₀ b₀) (Set.Ici (0 : ℝ)) lamStar := by
  have hfeas := isFeasible_constMinNetworkPolicy m T N hN T le_rfl
  refine exists_isMinOn_Ici_of_isFiniteMaxAffine_bddBelow
    (isFiniteMaxAffine_networkDual m T N s₀ b₀) ?_
  refine ⟨coupledNetworkValue m T hT_pos hT s₀ b₀ (constMinNetworkPolicy m T), fun lam hlam ↦ ?_⟩
  exact coupledNetworkValue_le_networkDual m T hT_pos hT N s₀ b₀ hfeas hlam

end MultistoreDuality

/-! ### Concrete multi-store SuperGlovo witness -/

section ConcreteSuperGlovoNetwork

/-- Concrete two-store SuperGlovo intended-domain witness of multi-store Lagrangian decomposition,
weak duality, dual convexity, and dual-minimizer existence on `StaffingModel 3`. -/
theorem superGlovoNetwork_duality_witness :
    let m : Fin 2 → StaffingModel 3 := fun _ ↦ superGlovoBaseModel
    let hT_pos : 0 < 2 := by omega
    let hT : ∀ ℓ : Fin 2, (m ℓ).T = 2 := fun _ ↦ rfl
    let N : ℕ → ℕ := fun _ ↦ 2
    let s₀ : Fin 2 → ℕ := ![1, 0]
    let b₀ : Fin 2 → Convexity.StdSimplex ℝ (Fin 3) := fun _ ↦ superGlovoPrior
    let πMin : CausalNetworkPolicy m 2 := constMinNetworkPolicy m 2
    IsFeasibleNetworkPolicy m 2 N 2 πMin ∧
      networkLagrangianRelaxation m 2 hT_pos hT N s₀ b₀ 15 =
        networkDual m 2 N s₀ b₀ 15 ∧
      coupledNetworkValue m 2 hT_pos hT s₀ b₀ πMin ≤
        networkOptimalValue m 2 hT_pos hT N s₀ b₀ ∧
      networkOptimalValue m 2 hT_pos hT N s₀ b₀ ≤ networkDual m 2 N s₀ b₀ 15 ∧
      ConvexOn ℝ (Set.Ici (0 : ℝ)) (networkDual m 2 N s₀ b₀) ∧
      ∃ lamStar ∈ Set.Ici (0 : ℝ),
        IsMinOn (networkDual m 2 N s₀ b₀) (Set.Ici (0 : ℝ)) lamStar := by
  intro m hT_pos hT N s₀ b₀ πMin
  have hN : ∀ t < 2, ∑ ℓ : Fin 2, (m ℓ).aMin ≤ N t := fun _ _ ↦ by
    simp [m, superGlovoBaseModel_aMin, N]
  have hfeas : IsFeasibleNetworkPolicy m 2 N 2 πMin := by
    dsimp only [πMin]
    exact isFeasible_constMinNetworkPolicy m 2 N hN 2 le_rfl
  refine ⟨hfeas, ?_, ?_, ?_, ?_, ?_⟩
  · exact pomdpLagrangianDecomposition m 2 hT_pos hT N s₀ b₀ 15
  · refine le_csSup ?_ ⟨πMin, hfeas, rfl⟩
    refine ⟨networkDual m 2 N s₀ b₀ 0, ?_⟩
    rintro _ ⟨π, hπ, rfl⟩
    exact coupledNetworkValue_le_networkDual m 2 hT_pos hT N s₀ b₀ hπ le_rfl
  · exact networkOptimalValue_le_networkDual m 2 hT_pos hT N hN s₀ b₀ (by norm_num)
  · exact (convexOn_networkDual m 2 N s₀ b₀).subset (Set.subset_univ _) (convex_Ici 0)
  · exact exists_isMinOn_networkDual m 2 hT_pos hT N hN s₀ b₀

end ConcreteSuperGlovoNetwork

end Papers.arxiv_2607_06816
