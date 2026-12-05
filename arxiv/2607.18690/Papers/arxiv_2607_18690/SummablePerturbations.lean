module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ionel Popescu and Tushar Vaidya,
"Rank-One Fluctuations in Averaging-Learning Dynamics", arXiv:2607.18690 (v1),
https://arxiv.org/abs/2607.18690. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2607_18690.DobrushinContraction

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Summable Perturbations and Random Consensus in Averaging-Learning Dynamics

Formalization of Section 4 of Ionel Popescu and Tushar Vaidya,
*Rank-One Fluctuations in Averaging-Learning Dynamics* (`arXiv:2607.18690v1`), establishing
exponentially weighted oscillation convolution estimates, series and $L^p$ oscillation bounds,
uniform $L^1$ disagreement bounds under identically distributed perturbations, and almost-sure as
well as $L^p$ ($1 \le p \le \infty$) consensus convergence under summable perturbations.

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_18690`.

* **Oscillation convolution and deterministic series/consensus bounds**:
  * `spanSeminorm_averagingLearningSeq_succ_le`,
    `spanSeminorm_averagingLearningSeq_le_dobProd_add_sum`
  * `exists_spanSeminorm_averagingLearningSeq_le_exp_conv`,
    `exists_spanSeminorm_averagingLearningSeq_le_exp_conv_of_hasBoundedLearningNorm`
  * `exists_sum_spanSeminorm_averagingLearningSeq_le_tail`,
    `exists_sum_spanSeminorm_averagingLearningSeq_le`,
    `exists_tsum_ofReal_spanSeminorm_le`,
    `exists_summable_and_tsum_spanSeminorm_le`
  * `exists_tendsto_consensus_of_summable_perturbation`
* **Stochastic moment bounds and random consensus**:
  * `memLp_tsum_spanSeminorm_of_memLp`
  * `bddAbove_integral_spanSeminorm_of_identDistrib`,
    `bddAbove_integral_norm_disagreementPart_of_identDistrib`
  * `exists_tendsto_consensus_ae_of_summable`,
    `exists_tendsto_consensus_lp_of_tendsto_sum`,
    `exists_tendsto_consensus_lp_of_summable`

## Source correspondence

* Section 4, Lemma 4.1 (Eqs. (4.1)–(4.2)):
  `spanSeminorm_averagingLearningSeq_succ_le`,
  `spanSeminorm_averagingLearningSeq_le_dobProd_add_sum`,
  `exists_spanSeminorm_averagingLearningSeq_le_exp_conv`,
  `exists_spanSeminorm_averagingLearningSeq_le_exp_conv_of_hasBoundedLearningNorm`,
  `exists_tsum_ofReal_spanSeminorm_le`,
  `exists_summable_and_tsum_spanSeminorm_le`,
  `memLp_tsum_spanSeminorm_of_memLp`,
  `bddAbove_integral_spanSeminorm_of_identDistrib`,
  `bddAbove_integral_norm_disagreementPart_of_identDistrib`.
* Section 4, Theorem 4.2 (Eq. (4.4)):
  `exists_tendsto_consensus_of_summable_perturbation`,
  `exists_tendsto_consensus_ae_of_summable`,
  `exists_tendsto_consensus_lp_of_tendsto_sum`,
  `exists_tendsto_consensus_lp_of_summable`.
-/

@[expose] public section

open Filter MeasureTheory Matrix
open scoped BigOperators Matrix Matrix.Norms.Operator NNReal ENNReal Topology

namespace Papers.arxiv_2607_18690

/-! ### 1. Deterministic oscillation convolution and series bounds -/

section ContinuityHelpers

variable {ι : Type*} [Fintype ι]

private lemma continuous_mulVec_right (M : Matrix ι ι ℝ) :
    Continuous fun v : ι → ℝ ↦ M *ᵥ v := by
  refine continuous_pi fun i ↦ ?_
  simpa only [mulVec, dotProduct, Pi.mul_apply] using
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)

private lemma continuous_vecMean : Continuous (vecMean : (ι → ℝ) → ℝ) := by
  rw [funext vecMean_def]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)

private lemma continuous_disagreementPart : Continuous (disagreementPart : (ι → ℝ) → ι → ℝ) := by
  have heq : (disagreementPart : (ι → ℝ) → ι → ℝ) = fun x ↦ x - vecMean x • (1 : ι → ℝ) :=
    funext disagreementPart_def
  rw [heq]
  exact continuous_id.sub (continuous_vecMean.smul continuous_const)

end ContinuityHelpers

section DeterministicConvolution

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma norm_disagreementPart_le_spanSeminorm (x : ι → ℝ) :
    ‖disagreementPart x‖ ≤ spanSeminorm x :=
  (norm_le_spanSeminorm_of_mem_disagreementSubspace
    (disagreementPart_mem_disagreementSubspace x)).trans_eq (spanSeminorm_disagreementPart x)

/-- Single-step Dobrushin contraction bound for the oscillation of `averagingLearningSeq` when
`B (t + 1)` has constant row sums. -/
theorem spanSeminorm_averagingLearningSeq_succ_le {B E : ℕ → Matrix ι ι ℝ} {t : ℕ}
    (hB : HasConstRowSum (B (t + 1))) (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ) :
    spanSeminorm (averagingLearningSeq B E X₀ γ (t + 1)) ≤
      rowTvDobrushin (B (t + 1)) * spanSeminorm (averagingLearningSeq B E X₀ γ t) +
        2 * ‖E (t + 1)‖ * ‖γ (t + 1)‖ := by
  rw [averagingLearningSeq_succ]
  have hpert : spanSeminorm (E (t + 1) *ᵥ γ (t + 1)) ≤ 2 * ‖E (t + 1)‖ * ‖γ (t + 1)‖ := by
    calc
      spanSeminorm (E (t + 1) *ᵥ γ (t + 1))
          ≤ 2 * ‖E (t + 1) *ᵥ γ (t + 1)‖ := spanSeminorm_le_two_mul_norm _
      _ ≤ 2 * (‖E (t + 1)‖ * ‖γ (t + 1)‖) :=
        mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) (by norm_num)
      _ = 2 * ‖E (t + 1)‖ * ‖γ (t + 1)‖ := (mul_assoc _ _ _).symm
  exact (spanSeminorm_add_le _ _).trans
    (add_le_add (spanSeminorm_mulVec_le_rowTvDobrushin_mul hB _) hpert)

/-- Iterated Dobrushin convolution bound on `spanSeminorm (averagingLearningSeq B E X₀ γ t)` in
terms of `dobProd` when every `B u` (`u ≥ 1`) has constant row sums. -/
theorem spanSeminorm_averagingLearningSeq_le_dobProd_add_sum {B E : ℕ → Matrix ι ι ℝ}
    (hB : ∀ u ≥ 1, HasConstRowSum (B u)) (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ) (t : ℕ) :
    spanSeminorm (averagingLearningSeq B E X₀ γ t) ≤
      dobProd B t 1 * spanSeminorm X₀ +
        2 * ∑ s ∈ Finset.Icc 1 t, dobProd B t (s + 1) * ‖E s‖ * ‖γ s‖ := by
  induction t with
  | zero =>
    rw [averagingLearningSeq_zero, dobProd_of_lt B Nat.zero_lt_one, one_mul,
      Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, mul_zero, add_zero]
  | succ t ih =>
    have hstep :=
      spanSeminorm_averagingLearningSeq_succ_le (E := E) (hB (t + 1) (Nat.succ_pos t)) X₀ γ
    have hicc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : t + 1 ∉ Finset.Icc 1 t := by simp
    have hsum_step :
        rowTvDobrushin (B (t + 1)) *
            ∑ s ∈ Finset.Icc 1 t, dobProd B t (s + 1) * ‖E s‖ * ‖γ s‖ =
          ∑ s ∈ Finset.Icc 1 t, dobProd B (t + 1) (s + 1) * ‖E s‖ * ‖γ s‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hst : s + 1 ≤ t + 1 := Nat.succ_le_succ (Finset.mem_Icc.mp hs).2
      rw [← mul_assoc, ← mul_assoc, ← dobProd_succ_left B hst]
    calc
      spanSeminorm (averagingLearningSeq B E X₀ γ (t + 1))
          ≤ rowTvDobrushin (B (t + 1)) * spanSeminorm (averagingLearningSeq B E X₀ γ t) +
              2 * ‖E (t + 1)‖ * ‖γ (t + 1)‖ := hstep
      _ ≤ rowTvDobrushin (B (t + 1)) *
              (dobProd B t 1 * spanSeminorm X₀ +
                2 * ∑ s ∈ Finset.Icc 1 t, dobProd B t (s + 1) * ‖E s‖ * ‖γ s‖) +
            2 * ‖E (t + 1)‖ * ‖γ (t + 1)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left ih (rowTvDobrushin_nonneg _)) le_rfl
      _ = dobProd B (t + 1) 1 * spanSeminorm X₀ +
            2 * (dobProd B (t + 1) (t + 2) * ‖E (t + 1)‖ * ‖γ (t + 1)‖ +
              ∑ s ∈ Finset.Icc 1 t, dobProd B (t + 1) (s + 1) * ‖E s‖ * ‖γ s‖) := by
        rw [dobProd_succ_left B (Nat.succ_pos t), dobProd_of_lt B (Nat.lt_succ_self (t + 1)),
          ← hsum_step]
        ring
      _ = dobProd B (t + 1) 1 * spanSeminorm X₀ +
            2 * ∑ s ∈ Finset.Icc 1 (t + 1), dobProd B (t + 1) (s + 1) * ‖E s‖ * ‖γ s‖ := by
        rw [hicc, Finset.sum_insert hmem]

/-- Exponentially weighted convolution bound on `spanSeminorm (averagingLearningSeq B E X₀ γ t)`
under `HasUniformDobrushinSum B` and an explicit norm bound `‖E s‖ ≤ K` (`s ≥ 1`). -/
theorem exists_spanSeminorm_averagingLearningSeq_le_exp_conv {B E : ℕ → Matrix ι ι ℝ}
    (hB : ∀ u ≥ 1, HasConstRowSum (B u)) (hA : HasUniformDobrushinSum B) {K : ℝ} (hK0 : 0 ≤ K)
    (hE : ∀ s ≥ 1, ‖E s‖ ≤ K) :
    ∃ C > 0, ∃ c > 0, ∀ (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ) (t : ℕ), 1 ≤ t →
      spanSeminorm (averagingLearningSeq B E X₀ γ t) ≤
        C * Real.exp (-c * (t : ℝ)) * spanSeminorm X₀ +
          2 * K * C * ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖ := by
  obtain ⟨C, hC, c, hc, hdecay⟩ := exists_dobProd_succ_le_exp_neg hA
  refine ⟨C, hC, c, hc, fun X₀ γ t _ ↦ ?_⟩
  have h1 : dobProd B t 1 * spanSeminorm X₀ ≤
      C * Real.exp (-c * (t : ℝ)) * spanSeminorm X₀ := by
    have hd0 := hdecay 0 t (Nat.zero_le t)
    simp only [Nat.cast_zero, sub_zero] at hd0
    exact mul_le_mul_of_nonneg_right hd0 (spanSeminorm_nonneg X₀)
  have h2 : 2 * ∑ s ∈ Finset.Icc 1 t, dobProd B t (s + 1) * ‖E s‖ * ‖γ s‖ ≤
      2 * K * C * ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖ := by
    have hsum_le : ∑ s ∈ Finset.Icc 1 t, dobProd B t (s + 1) * ‖E s‖ * ‖γ s‖ ≤
        ∑ s ∈ Finset.Icc 1 t, K * C * (Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖) := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      obtain ⟨hs1, hst⟩ := Finset.mem_Icc.mp hs
      have hd := hdecay s t hst
      have hEs := hE s hs1
      calc
        dobProd B t (s + 1) * ‖E s‖ * ‖γ s‖
            = ‖E s‖ * dobProd B t (s + 1) * ‖γ s‖ := by ring
        _ ≤ K * (C * Real.exp (-c * ((t : ℝ) - s))) * ‖γ s‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hEs hd (dobProd_nonneg B t (s + 1)) hK0) (norm_nonneg _)
        _ = K * C * (Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖) := by ring
    calc
      2 * ∑ s ∈ Finset.Icc 1 t, dobProd B t (s + 1) * ‖E s‖ * ‖γ s‖
          ≤ 2 * ∑ s ∈ Finset.Icc 1 t, K * C * (Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖) :=
        mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ = 2 * K * C * ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖ := by
        rw [← Finset.mul_sum]; ring
  exact (spanSeminorm_averagingLearningSeq_le_dobProd_add_sum hB X₀ γ t).trans (add_le_add h1 h2)

/-- Convenience wrapper for `exists_spanSeminorm_averagingLearningSeq_le_exp_conv` under
`HasBoundedLearningNorm E`, absorbing `2 * K` into a single positive constant `C`. -/
theorem exists_spanSeminorm_averagingLearningSeq_le_exp_conv_of_hasBoundedLearningNorm
    {B E : ℕ → Matrix ι ι ℝ} (hB : ∀ u ≥ 1, HasConstRowSum (B u))
    (hA : HasUniformDobrushinSum B) (hEK : HasBoundedLearningNorm E) :
    ∃ C > 0, ∃ c > 0, ∀ (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ) (t : ℕ), 1 ≤ t →
      spanSeminorm (averagingLearningSeq B E X₀ γ t) ≤
        C * Real.exp (-c * (t : ℝ)) * spanSeminorm X₀ +
          C * ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖ := by
  obtain ⟨K, hK0, hE⟩ := hasBoundedLearningNorm_iff.mp hEK
  obtain ⟨C, hC, c, hc, hconv⟩ :=
    exists_spanSeminorm_averagingLearningSeq_le_exp_conv hB hA hK0 hE
  refine ⟨C + 2 * K * C, by positivity, c, hc, fun X₀ γ t ht ↦ ?_⟩
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖ :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hfirst : C * Real.exp (-c * (t : ℝ)) * spanSeminorm X₀ ≤
      (C + 2 * K * C) * Real.exp (-c * (t : ℝ)) * spanSeminorm X₀ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hK0 hC.le]) (Real.exp_nonneg _))
      (spanSeminorm_nonneg X₀)
  have hsecond : 2 * K * C * ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖ ≤
      (C + 2 * K * C) * ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖ :=
    mul_le_mul_of_nonneg_right (by linarith) hsum_nn
  exact (hconv X₀ γ t ht).trans (add_le_add hfirst hsecond)

end DeterministicConvolution

section ExpConvHelpers

variable {ι : Type*} [Fintype ι]

private lemma sum_Icc_exp_neg_sub_le {c : ℝ} (hc : 0 < c) (s N : ℕ) :
    ∑ t ∈ Finset.Icc s N, Real.exp (-c * ((t : ℝ) - s)) ≤ (1 - Real.exp (-c))⁻¹ := by
  have hρ0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hgeom := hasSum_geometric_of_lt_one hρ0 hρ1
  by_cases hsN : s ≤ N
  · have hbij : ∑ t ∈ Finset.Icc s N, Real.exp (-c * ((t : ℝ) - s)) =
        ∑ m ∈ Finset.range (N + 1 - s), (Real.exp (-c)) ^ m := by
      refine Finset.sum_bij (fun t _ ↦ t - s) ?_ ?_ ?_ ?_
      · intro t ht
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
        exact Finset.mem_range.mpr (by omega)
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 := (Finset.mem_Icc.mp ht₁).1
        have h2 := (Finset.mem_Icc.mp ht₂).1
        omega
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        exact ⟨s + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht
        have h1 := (Finset.mem_Icc.mp ht).1
        have hsub : (t : ℝ) - s = ((t - s : ℕ) : ℝ) := (Nat.cast_sub h1).symm
        rw [hsub, mul_comm (-c), Real.exp_nat_mul]
    rw [hbij, ← hgeom.tsum_eq]
    exact hgeom.summable.sum_le_tsum _ fun m _ ↦ pow_nonneg hρ0 m
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hsN), Finset.sum_empty]
    exact inv_nonneg.mpr (by linarith)

private lemma sum_Icc_exp_conv_le_tail {c : ℝ} (hc : 0 < c) (γ : ℕ → ι → ℝ) {M N : ℕ}
    (hM1 : 1 ≤ M) (hMN : M ≤ N) :
    ∑ t ∈ Finset.Icc M N, ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖ ≤
      (1 - Real.exp (-c))⁻¹ * Real.exp (-c * ((M / 2 : ℕ) : ℝ)) *
          (∑ s ∈ Finset.Icc 1 (M / 2), ‖γ s‖) +
        (1 - Real.exp (-c))⁻¹ *
          ((∑ s ∈ Finset.Icc 1 N, ‖γ s‖) - ∑ s ∈ Finset.Icc 1 (M / 2), ‖γ s‖) := by
  set k := M / 2
  have hk_lt_M : k < M := Nat.div_lt_self hM1 (by decide)
  have h2k_le_M : 2 * k ≤ M := Nat.mul_div_le M 2
  have hsplit_inner : ∀ t ∈ Finset.Icc M N,
      ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖ =
        (∑ s ∈ Finset.Icc 1 k, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖) +
          ∑ s ∈ Finset.Icc (k + 1) t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖ := fun t ht ↦ by
    have hkt : k ≤ t := hk_lt_M.le.trans (Finset.mem_Icc.mp ht).1
    have hunion : Finset.Icc 1 t = Finset.Icc 1 k ∪ Finset.Icc (k + 1) t := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) t) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      have := (Finset.mem_Icc.mp hs1).2
      have := (Finset.mem_Icc.mp hs2).1
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hlow : ∑ t ∈ Finset.Icc M N,
      ∑ s ∈ Finset.Icc 1 k, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖ ≤
        (1 - Real.exp (-c))⁻¹ * Real.exp (-c * (k : ℝ)) * ∑ s ∈ Finset.Icc 1 k, ‖γ s‖ := by
    rw [Finset.sum_comm]
    calc
      ∑ s ∈ Finset.Icc 1 k, ∑ t ∈ Finset.Icc M N, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖
          = ∑ s ∈ Finset.Icc 1 k,
              (∑ t ∈ Finset.Icc M N, Real.exp (-c * ((t : ℝ) - s))) * ‖γ s‖ :=
        Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ s ∈ Finset.Icc 1 k,
            ((1 - Real.exp (-c))⁻¹ * Real.exp (-c * (k : ℝ))) * ‖γ s‖ := by
        refine Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hsk : (s : ℝ) ≤ k := Nat.cast_le.mpr (Finset.mem_Icc.mp hs).2
        have h2k_real : (2 : ℝ) * k ≤ M := by exact_mod_cast h2k_le_M
        have hle_t : ∀ t ∈ Finset.Icc M N,
            Real.exp (-c * ((t : ℝ) - s)) ≤
              Real.exp (-c * (k : ℝ)) * Real.exp (-c * ((t : ℝ) - M)) := fun t _ ↦ by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        calc
          ∑ t ∈ Finset.Icc M N, Real.exp (-c * ((t : ℝ) - s))
              ≤ ∑ t ∈ Finset.Icc M N,
                  Real.exp (-c * (k : ℝ)) * Real.exp (-c * ((t : ℝ) - M)) :=
            Finset.sum_le_sum hle_t
          _ = Real.exp (-c * (k : ℝ)) * ∑ t ∈ Finset.Icc M N, Real.exp (-c * ((t : ℝ) - M)) :=
            (Finset.mul_sum _ _ _).symm
          _ ≤ Real.exp (-c * (k : ℝ)) * (1 - Real.exp (-c))⁻¹ :=
            mul_le_mul_of_nonneg_left (sum_Icc_exp_neg_sub_le hc M N) (Real.exp_nonneg _)
          _ = (1 - Real.exp (-c))⁻¹ * Real.exp (-c * (k : ℝ)) := mul_comm _ _
      _ = (1 - Real.exp (-c))⁻¹ * Real.exp (-c * (k : ℝ)) * ∑ s ∈ Finset.Icc 1 k, ‖γ s‖ :=
        (Finset.mul_sum _ _ _).symm
  have hhigh : ∑ t ∈ Finset.Icc M N,
      ∑ s ∈ Finset.Icc (k + 1) t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖ ≤
        (1 - Real.exp (-c))⁻¹ * ((∑ s ∈ Finset.Icc 1 N, ‖γ s‖) - ∑ s ∈ Finset.Icc 1 k, ‖γ s‖) := by
    have hsub_Icc : Finset.Icc M N ⊆ Finset.Icc (k + 1) N := fun t ht ↦ by
      obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
      exact Finset.mem_Icc.mpr ⟨by omega, ht2⟩
    have hswap : ∑ t ∈ Finset.Icc (k + 1) N,
        ∑ s ∈ Finset.Icc (k + 1) t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖ =
      ∑ s ∈ Finset.Icc (k + 1) N,
        (∑ t ∈ Finset.Icc s N, Real.exp (-c * ((t : ℝ) - s))) * ‖γ s‖ := by
      trans ∑ p ∈ (Finset.Icc (k + 1) N ×ˢ Finset.Icc (k + 1) N).filter (fun p ↦ p.2 ≤ p.1),
          Real.exp (-c * ((p.1 : ℝ) - p.2)) * ‖γ p.2‖
      · rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htN := (Finset.mem_Icc.mp ht).2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext s; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      · rw [Finset.sum_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hks := (Finset.mem_Icc.mp hs).1
        rw [← Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext t; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    have hdiff_sum : ∑ s ∈ Finset.Icc (k + 1) N, ‖γ s‖ =
        (∑ s ∈ Finset.Icc 1 N, ‖γ s‖) - ∑ s ∈ Finset.Icc 1 k, ‖γ s‖ := by
      have hkN : k ≤ N := hk_lt_M.le.trans hMN
      have hunion : Finset.Icc 1 N = Finset.Icc 1 k ∪ Finset.Icc (k + 1) N := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) N) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        have := (Finset.mem_Icc.mp hs1).2
        have := (Finset.mem_Icc.mp hs2).1
        omega
      rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    calc
      ∑ t ∈ Finset.Icc M N,
          ∑ s ∈ Finset.Icc (k + 1) t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖
          ≤ ∑ t ∈ Finset.Icc (k + 1) N,
              ∑ s ∈ Finset.Icc (k + 1) t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun t _ _ ↦
          Finset.sum_nonneg fun s _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
      _ = ∑ s ∈ Finset.Icc (k + 1) N,
            (∑ t ∈ Finset.Icc s N, Real.exp (-c * ((t : ℝ) - s))) * ‖γ s‖ := hswap
      _ ≤ ∑ s ∈ Finset.Icc (k + 1) N, (1 - Real.exp (-c))⁻¹ * ‖γ s‖ :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_right (sum_Icc_exp_neg_sub_le hc s N) (norm_nonneg _)
      _ = (1 - Real.exp (-c))⁻¹ * ∑ s ∈ Finset.Icc (k + 1) N, ‖γ s‖ :=
        (Finset.mul_sum _ _ _).symm
      _ = (1 - Real.exp (-c))⁻¹ *
            ((∑ s ∈ Finset.Icc 1 N, ‖γ s‖) - ∑ s ∈ Finset.Icc 1 k, ‖γ s‖) := by
        rw [hdiff_sum]
  rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib]
  exact add_le_add hlow hhigh

end ExpConvHelpers

section DeterministicSeries

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Tail-sum bound on `∑ t ∈ Icc M N, spanSeminorm (averagingLearningSeq B E X₀ γ t)` for
`1 ≤ M ≤ N` via splitting the perturbation convolution at `M / 2`. -/
theorem exists_sum_spanSeminorm_averagingLearningSeq_le_tail {B E : ℕ → Matrix ι ι ℝ}
    (hB : ∀ u ≥ 1, HasConstRowSum (B u)) (hA : HasUniformDobrushinSum B)
    (hE : HasBoundedLearningNorm E) :
    ∃ C > 0, ∃ c > 0, ∀ (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ) {M N : ℕ}, 1 ≤ M → M ≤ N →
      ∑ t ∈ Finset.Icc M N, spanSeminorm (averagingLearningSeq B E X₀ γ t) ≤
        C * Real.exp (-c * (M : ℝ)) * spanSeminorm X₀ +
          C * Real.exp (-c * ((M / 2 : ℕ) : ℝ)) * (∑ s ∈ Finset.Icc 1 (M / 2), ‖γ s‖) +
          C * ((∑ s ∈ Finset.Icc 1 N, ‖γ s‖) - ∑ s ∈ Finset.Icc 1 (M / 2), ‖γ s‖) := by
  obtain ⟨C₁, hC₁, c, hc, hconv⟩ :=
    exists_spanSeminorm_averagingLearningSeq_le_exp_conv_of_hasBoundedLearningNorm hB hA hE
  have h1exp_pos : 0 < 1 - Real.exp (-c) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  let C : ℝ := C₁ * (1 - Real.exp (-c))⁻¹
  have hC_pos : 0 < C := mul_pos hC₁ (inv_pos.mpr h1exp_pos)
  refine ⟨C, hC_pos, c, hc, fun X₀ γ {M N} hM1 hMN ↦ ?_⟩
  have hterm0 : ∑ t ∈ Finset.Icc M N, C₁ * Real.exp (-c * (t : ℝ)) * spanSeminorm X₀ ≤
      C * Real.exp (-c * (M : ℝ)) * spanSeminorm X₀ := by
    have hfactor : ∀ t ∈ Finset.Icc M N,
        C₁ * Real.exp (-c * (t : ℝ)) * spanSeminorm X₀ =
          C₁ * Real.exp (-c * (M : ℝ)) * spanSeminorm X₀ *
            Real.exp (-c * ((t : ℝ) - M)) := fun t _ ↦ by
      have hexp : Real.exp (-c * (t : ℝ)) =
          Real.exp (-c * (M : ℝ)) * Real.exp (-c * ((t : ℝ) - M)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    calc
      C₁ * Real.exp (-c * (M : ℝ)) * spanSeminorm X₀ *
          ∑ t ∈ Finset.Icc M N, Real.exp (-c * ((t : ℝ) - M))
          ≤ C₁ * Real.exp (-c * (M : ℝ)) * spanSeminorm X₀ * (1 - Real.exp (-c))⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_Icc_exp_neg_sub_le hc M N)
          (mul_nonneg (mul_nonneg hC₁.le (Real.exp_nonneg _)) (spanSeminorm_nonneg X₀))
      _ = C * Real.exp (-c * (M : ℝ)) * spanSeminorm X₀ := by dsimp [C]; ring
  calc
    ∑ t ∈ Finset.Icc M N, spanSeminorm (averagingLearningSeq B E X₀ γ t)
        ≤ ∑ t ∈ Finset.Icc M N,
            (C₁ * Real.exp (-c * (t : ℝ)) * spanSeminorm X₀ +
              C₁ * ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖) :=
      Finset.sum_le_sum fun t ht ↦ hconv X₀ γ t (hM1.trans (Finset.mem_Icc.mp ht).1)
    _ = (∑ t ∈ Finset.Icc M N, C₁ * Real.exp (-c * (t : ℝ)) * spanSeminorm X₀) +
          C₁ * ∑ t ∈ Finset.Icc M N,
            ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s‖ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ C * Real.exp (-c * (M : ℝ)) * spanSeminorm X₀ +
          C₁ * ((1 - Real.exp (-c))⁻¹ * Real.exp (-c * ((M / 2 : ℕ) : ℝ)) *
              (∑ s ∈ Finset.Icc 1 (M / 2), ‖γ s‖) +
            (1 - Real.exp (-c))⁻¹ *
              ((∑ s ∈ Finset.Icc 1 N, ‖γ s‖) - ∑ s ∈ Finset.Icc 1 (M / 2), ‖γ s‖)) :=
      add_le_add hterm0
        (mul_le_mul_of_nonneg_left (sum_Icc_exp_conv_le_tail hc γ hM1 hMN) hC₁.le)
    _ = C * Real.exp (-c * (M : ℝ)) * spanSeminorm X₀ +
          C * Real.exp (-c * ((M / 2 : ℕ) : ℝ)) * (∑ s ∈ Finset.Icc 1 (M / 2), ‖γ s‖) +
          C * ((∑ s ∈ Finset.Icc 1 N, ‖γ s‖) - ∑ s ∈ Finset.Icc 1 (M / 2), ‖γ s‖) := by
      dsimp [C]; ring

/-- Finite-horizon partial-sum bound on `∑ t ∈ range N, spanSeminorm (X (t + 1))` in terms of
`spanSeminorm X₀` and `∑ t ∈ range N, ‖γ (t + 1)‖`. -/
theorem exists_sum_spanSeminorm_averagingLearningSeq_le {B E : ℕ → Matrix ι ι ℝ}
    (hB : ∀ u ≥ 1, HasConstRowSum (B u)) (hA : HasUniformDobrushinSum B)
    (hE : HasBoundedLearningNorm E) :
    ∃ C > 0, ∀ (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ) (N : ℕ),
      ∑ t ∈ Finset.range N, spanSeminorm (averagingLearningSeq B E X₀ γ (t + 1)) ≤
        C * (spanSeminorm X₀ + ∑ t ∈ Finset.range N, ‖γ (t + 1)‖) := by
  obtain ⟨C, hC, c, hc, htail⟩ :=
    exists_sum_spanSeminorm_averagingLearningSeq_le_tail hB hA hE
  refine ⟨C, hC, fun X₀ γ N ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    exact mul_nonneg hC.le (spanSeminorm_nonneg X₀)
  · have hbij : ∀ f : ℕ → ℝ, ∑ t ∈ Finset.range N, f (t + 1) = ∑ t ∈ Finset.Icc 1 N, f t :=
      fun f ↦ Finset.sum_bij (fun t _ ↦ t + 1)
        (fun t ht ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos t, Finset.mem_range.mp ht⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun s hs ↦ ⟨s - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega),
          by have := Finset.mem_Icc.mp hs; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij (fun t ↦ spanSeminorm (averagingLearningSeq B E X₀ γ t)), hbij (fun t ↦ ‖γ t‖)]
    have h1 := htail X₀ γ le_rfl hN
    have hexp_le : Real.exp (-c * (1 : ℕ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by simp; linarith)
    have h0 : Finset.Icc 1 (1 / 2) = ∅ := by decide
    rw [h0, Finset.sum_empty, mul_zero, sub_zero, add_zero] at h1
    have hX₀_le : C * Real.exp (-c * (1 : ℕ)) * spanSeminorm X₀ ≤ C * spanSeminorm X₀ := by
      calc
        C * Real.exp (-c * (1 : ℕ)) * spanSeminorm X₀
            ≤ C * 1 * spanSeminorm X₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hC.le)
            (spanSeminorm_nonneg X₀)
        _ = C * spanSeminorm X₀ := by ring
    linarith

/-- Unconditional `ℝ≥0∞` series bound on `∑' t, ENNReal.ofReal (spanSeminorm (X (t + 1)))`
requiring no summability assumption on the perturbations `γ`. -/
theorem exists_tsum_ofReal_spanSeminorm_le {B E : ℕ → Matrix ι ι ℝ}
    (hB : ∀ u ≥ 1, HasConstRowSum (B u)) (hA : HasUniformDobrushinSum B)
    (hE : HasBoundedLearningNorm E) :
    ∃ C > 0, ∀ (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ),
      (∑' t : ℕ, ENNReal.ofReal (spanSeminorm (averagingLearningSeq B E X₀ γ (t + 1)))) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (spanSeminorm X₀) + ∑' t : ℕ, ENNReal.ofReal ‖γ (t + 1)‖) := by
  obtain ⟨C, hC, hfin⟩ := exists_sum_spanSeminorm_averagingLearningSeq_le hB hA hE
  refine ⟨C, hC, fun X₀ γ ↦ ?_⟩
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.range N, ‖γ (t + 1)‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  calc
    ∑ t ∈ Finset.range N, ENNReal.ofReal (spanSeminorm (averagingLearningSeq B E X₀ γ (t + 1)))
        = ENNReal.ofReal
            (∑ t ∈ Finset.range N, spanSeminorm (averagingLearningSeq B E X₀ γ (t + 1))) :=
      (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ spanSeminorm_nonneg _).symm
    _ ≤ ENNReal.ofReal (C * (spanSeminorm X₀ + ∑ t ∈ Finset.range N, ‖γ (t + 1)‖)) :=
      ENNReal.ofReal_le_ofReal (hfin X₀ γ N)
    _ = ENNReal.ofReal C *
          (ENNReal.ofReal (spanSeminorm X₀) +
            ∑ t ∈ Finset.range N, ENNReal.ofReal ‖γ (t + 1)‖) := by
      rw [ENNReal.ofReal_mul hC.le,
        ENNReal.ofReal_add (spanSeminorm_nonneg X₀) hsum_nn,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
    _ ≤ ENNReal.ofReal C *
          (ENNReal.ofReal (spanSeminorm X₀) + ∑' t : ℕ, ENNReal.ofReal ‖γ (t + 1)‖) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (sum_le_tsum (Finset.range N))) zero_le

/-- Pointwise series bound on `∑' t, spanSeminorm (averagingLearningSeq B E X₀ γ (t + 1))` when
`t ↦ ‖γ (t + 1)‖` is summable. -/
theorem exists_summable_and_tsum_spanSeminorm_le {B E : ℕ → Matrix ι ι ℝ}
    (hB : ∀ u ≥ 1, HasConstRowSum (B u)) (hA : HasUniformDobrushinSum B)
    (hE : HasBoundedLearningNorm E) :
    ∃ C > 0, ∀ (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ),
      Summable (fun t : ℕ ↦ ‖γ (t + 1)‖) →
        Summable (fun t : ℕ ↦ spanSeminorm (averagingLearningSeq B E X₀ γ (t + 1))) ∧
          ∑' t : ℕ, spanSeminorm (averagingLearningSeq B E X₀ γ (t + 1)) ≤
            C * (spanSeminorm X₀ + ∑' t : ℕ, ‖γ (t + 1)‖) := by
  obtain ⟨C, hC, hfin⟩ := exists_sum_spanSeminorm_averagingLearningSeq_le hB hA hE
  refine ⟨C, hC, fun X₀ γ hγ ↦ ?_⟩
  have hrange : ∀ N : ℕ,
      ∑ t ∈ Finset.range N, spanSeminorm (averagingLearningSeq B E X₀ γ (t + 1)) ≤
        C * (spanSeminorm X₀ + ∑' t : ℕ, ‖γ (t + 1)‖) := fun N ↦
    (hfin X₀ γ N).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (hγ.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _)) hC.le)
  have hsum : Summable (fun t : ℕ ↦ spanSeminorm (averagingLearningSeq B E X₀ γ (t + 1))) :=
    summable_of_sum_range_le (fun _ ↦ spanSeminorm_nonneg _) hrange
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hrange⟩

end DeterministicSeries

/-! ### 2. Deterministic consensus under summable perturbations -/

section DeterministicConsensus

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma tendsto_vecMean_and_consensus_of_summable_perturbation
    {B E : ℕ → Matrix ι ι ℝ} (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1)
    (hA : HasUniformDobrushinSum B) (hL : HasBoundedSystemNorm B)
    (hE : HasBoundedLearningNorm E) (X₀ : ι → ℝ) {γ : ℕ → ι → ℝ}
    (hγ : Summable fun t : ℕ ↦ ‖γ (t + 1)‖) :
    let z := vecMean X₀ + ∑' t : ℕ,
      (vecMean (averagingLearningSeq B E X₀ γ (t + 1)) -
        vecMean (averagingLearningSeq B E X₀ γ t))
    Tendsto (fun t ↦ vecMean (averagingLearningSeq B E X₀ γ t)) atTop (𝓝 z) ∧
      Tendsto (averagingLearningSeq B E X₀ γ) atTop (𝓝 (z • (1 : ι → ℝ))) := by
  intro z
  have hB : ∀ u ≥ 1, HasConstRowSum (B u) := fun u hu ↦ HasConstRowSum.of_mulVec_one (hB1 u hu)
  obtain ⟨_, _, hosc⟩ := exists_summable_and_tsum_spanSeminorm_le hB hA hE
  have hsum_osc1 : Summable (fun t : ℕ ↦ spanSeminorm (averagingLearningSeq B E X₀ γ (t + 1))) :=
    (hosc X₀ γ hγ).1
  have hsum_osc0 : Summable (fun t : ℕ ↦ spanSeminorm (averagingLearningSeq B E X₀ γ t)) :=
    (summable_nat_add_iff 1).mp hsum_osc1
  obtain ⟨L, hL0, hBL⟩ := hasBoundedSystemNorm_iff.mp hL
  obtain ⟨K, hK0, hEK⟩ := hasBoundedLearningNorm_iff.mp hE
  have hdiff_sum : Summable fun t : ℕ ↦
      vecMean (averagingLearningSeq B E X₀ γ (t + 1)) -
        vecMean (averagingLearningSeq B E X₀ γ t) := by
    refine Summable.of_norm_bounded
      (((hsum_osc0.mul_left L).add hsum_osc1).add (hγ.mul_left K)) fun t ↦ ?_
    rw [Real.norm_eq_abs]
    calc
      |vecMean (averagingLearningSeq B E X₀ γ (t + 1)) -
          vecMean (averagingLearningSeq B E X₀ γ t)|
          ≤ ‖B (t + 1)‖ * ‖disagreementPart (averagingLearningSeq B E X₀ γ t)‖ +
              ‖disagreementPart (averagingLearningSeq B E X₀ γ (t + 1))‖ +
              ‖E (t + 1)‖ * ‖γ (t + 1)‖ :=
        abs_vecMean_averagingLearningSeq_succ_sub_le (hB1 (t + 1) (Nat.succ_pos t))
      _ ≤ L * spanSeminorm (averagingLearningSeq B E X₀ γ t) +
            spanSeminorm (averagingLearningSeq B E X₀ γ (t + 1)) +
            K * ‖γ (t + 1)‖ :=
        add_le_add
          (add_le_add
            (mul_le_mul (hBL (t + 1) (Nat.succ_pos t))
              (norm_disagreementPart_le_spanSeminorm _) (norm_nonneg _) hL0)
            (norm_disagreementPart_le_spanSeminorm _))
          (mul_le_mul (hEK (t + 1) (Nat.succ_pos t)) le_rfl (norm_nonneg _) hK0)
  have hm_tendsto : Tendsto (fun N ↦ vecMean (averagingLearningSeq B E X₀ γ N)) atTop (𝓝 z) := by
    have htele : (fun N ↦ vecMean (averagingLearningSeq B E X₀ γ N)) =
        fun N ↦ vecMean X₀ + ∑ t ∈ Finset.range N,
          (vecMean (averagingLearningSeq B E X₀ γ (t + 1)) -
            vecMean (averagingLearningSeq B E X₀ γ t)) := by
      ext N
      rw [Finset.sum_range_sub (fun t ↦ vecMean (averagingLearningSeq B E X₀ γ t)) N,
        averagingLearningSeq_zero, add_sub_cancel]
    rw [htele]
    exact tendsto_const_nhds.add hdiff_sum.hasSum.tendsto_sum_nat
  have hR_tendsto :
      Tendsto (fun t ↦ disagreementPart (averagingLearningSeq B E X₀ γ t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ norm_disagreementPart_le_spanSeminorm _) hsum_osc0.tendsto_atTop_zero
  have hX_tendsto : Tendsto (averagingLearningSeq B E X₀ γ) atTop (𝓝 (z • (1 : ι → ℝ))) := by
    have hdecomp : averagingLearningSeq B E X₀ γ =
        fun t ↦ vecMean (averagingLearningSeq B E X₀ γ t) • (1 : ι → ℝ) +
          disagreementPart (averagingLearningSeq B E X₀ γ t) :=
      funext fun t ↦ eq_vecMean_smul_add_disagreementPart _
    rw [hdecomp, show z • (1 : ι → ℝ) = z • (1 : ι → ℝ) + 0 by simp]
    exact (hm_tendsto.smul_const (1 : ι → ℝ)).add hR_tendsto
  exact ⟨hm_tendsto, hX_tendsto⟩

private lemma sum_Ico_succ_eq_sum_Icc (f : ℕ → ℝ) (M N : ℕ) :
    ∑ u ∈ Finset.Ico M N, f (u + 1) = ∑ t ∈ Finset.Icc (M + 1) N, f t :=
  Finset.sum_bij (fun u _ ↦ u + 1)
    (fun u hu ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hu
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun t ht ↦ ⟨t - 1, Finset.mem_Ico.mpr (by have := Finset.mem_Icc.mp ht; omega),
      by have := Finset.mem_Icc.mp ht; omega⟩)
    (fun _ _ ↦ rfl)

private lemma abs_vecMean_averagingLearningSeq_sub_le_sum
    {B E : ℕ → Matrix ι ι ℝ} (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1)
    {L K : ℝ} (hL0 : 0 ≤ L) (hBL : ∀ t ≥ 1, ‖B t‖ ≤ L)
    (hK0 : 0 ≤ K) (hEK : ∀ t ≥ 1, ‖E t‖ ≤ K)
    (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ) {M N : ℕ} (hMN : M ≤ N) :
    |vecMean (averagingLearningSeq B E X₀ γ N) -
        vecMean (averagingLearningSeq B E X₀ γ M)| ≤
      (L + 1) * (∑ t ∈ Finset.Icc M N, spanSeminorm (averagingLearningSeq B E X₀ γ t)) +
        K * ((∑ s ∈ Finset.Icc 1 N, ‖γ s‖) - ∑ s ∈ Finset.Icc 1 M, ‖γ s‖) := by
  let X := averagingLearningSeq B E X₀ γ
  have htele : vecMean (X N) - vecMean (X M) =
      ∑ u ∈ Finset.Ico M N, (vecMean (X (u + 1)) - vecMean (X u)) :=
    (Finset.sum_Ico_sub (fun u ↦ vecMean (X u)) hMN).symm
  have hstep : ∀ u ∈ Finset.Ico M N,
      |vecMean (X (u + 1)) - vecMean (X u)| ≤
        L * spanSeminorm (X u) + spanSeminorm (X (u + 1)) + K * ‖γ (u + 1)‖ := fun u _ ↦
    (abs_vecMean_averagingLearningSeq_succ_sub_le (hB1 (u + 1) (Nat.succ_pos u))).trans
      (add_le_add
        (add_le_add
          (mul_le_mul (hBL (u + 1) (Nat.succ_pos u))
            (norm_disagreementPart_le_spanSeminorm _) (norm_nonneg _) hL0)
          (norm_disagreementPart_le_spanSeminorm _))
        (mul_le_mul (hEK (u + 1) (Nat.succ_pos u)) le_rfl (norm_nonneg _) hK0))
  have hsum_u : ∑ u ∈ Finset.Ico M N, spanSeminorm (X u) ≤
      ∑ t ∈ Finset.Icc M N, spanSeminorm (X t) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
      fun _ _ _ ↦ spanSeminorm_nonneg _
  have hsum_u1 : ∑ u ∈ Finset.Ico M N, spanSeminorm (X (u + 1)) ≤
      ∑ t ∈ Finset.Icc M N, spanSeminorm (X t) := by
    rw [sum_Ico_succ_eq_sum_Icc (fun t ↦ spanSeminorm (X t)) M N]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun t ht ↦ Finset.mem_Icc.mpr
        ⟨(Nat.le_succ M).trans (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2⟩)
      fun _ _ _ ↦ spanSeminorm_nonneg _
  have hsum_γ : ∑ u ∈ Finset.Ico M N, ‖γ (u + 1)‖ =
      (∑ s ∈ Finset.Icc 1 N, ‖γ s‖) - ∑ s ∈ Finset.Icc 1 M, ‖γ s‖ := by
    have hunion : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have := (Finset.mem_Icc.mp ht1).2
      have := (Finset.mem_Icc.mp ht2).1
      omega
    rw [sum_Ico_succ_eq_sum_Icc (fun t ↦ ‖γ t‖) M N, hunion, Finset.sum_union hdisj,
      add_sub_cancel_left]
  calc
    |vecMean (X N) - vecMean (X M)|
        ≤ ∑ u ∈ Finset.Ico M N, |vecMean (X (u + 1)) - vecMean (X u)| := by
      rw [htele]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ Finset.Ico M N,
          (L * spanSeminorm (X u) + spanSeminorm (X (u + 1)) + K * ‖γ (u + 1)‖) :=
      Finset.sum_le_sum hstep
    _ = L * (∑ u ∈ Finset.Ico M N, spanSeminorm (X u)) +
          (∑ u ∈ Finset.Ico M N, spanSeminorm (X (u + 1))) +
          K * (∑ u ∈ Finset.Ico M N, ‖γ (u + 1)‖) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ L * (∑ t ∈ Finset.Icc M N, spanSeminorm (X t)) +
          (∑ t ∈ Finset.Icc M N, spanSeminorm (X t)) +
          K * ((∑ s ∈ Finset.Icc 1 N, ‖γ s‖) - ∑ s ∈ Finset.Icc 1 M, ‖γ s‖) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsum_u hL0) hsum_u1)
        (by rw [hsum_γ])
    _ = (L + 1) * (∑ t ∈ Finset.Icc M N, spanSeminorm (X t)) +
          K * ((∑ s ∈ Finset.Icc 1 N, ‖γ s‖) - ∑ s ∈ Finset.Icc 1 M, ‖γ s‖) := by
      ring

/-- Deterministic consensus convergence of `averagingLearningSeq` under uniform Dobrushin
summability, bounded system and learning operator norms, and summable perturbations. -/
theorem exists_tendsto_consensus_of_summable_perturbation
    {B E : ℕ → Matrix ι ι ℝ} (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1)
    (hA : HasUniformDobrushinSum B) (hL : HasBoundedSystemNorm B)
    (hE : HasBoundedLearningNorm E) (X₀ : ι → ℝ) {γ : ℕ → ι → ℝ}
    (hγ : Summable fun t : ℕ ↦ ‖γ (t + 1)‖) :
    ∃ z : ℝ, Tendsto (averagingLearningSeq B E X₀ γ) atTop (𝓝 (z • (1 : ι → ℝ))) :=
  ⟨_, (tendsto_vecMean_and_consensus_of_summable_perturbation hB1 hA hL hE X₀ hγ).2⟩

end DeterministicConsensus

/-! ### 3. Stochastic oscillation bounds and random consensus -/

section Stochastic

open ProbabilityTheory

section MeasurabilityHelpers

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

private lemma aestronglyMeasurable_averagingLearningSeq {B E : ℕ → Matrix ι ι ℝ}
    {X₀ : Ω → ι → ℝ} {γ : ℕ → Ω → ι → ℝ} (hX₀ : AEStronglyMeasurable X₀ P)
    (hγ : ∀ t ≥ 1, AEStronglyMeasurable (γ t) P) (t : ℕ) :
    AEStronglyMeasurable (fun ω ↦ averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t) P := by
  induction t with
  | zero => simpa only [averagingLearningSeq_zero] using hX₀
  | succ t ih =>
    simp only [averagingLearningSeq_succ]
    exact ((continuous_mulVec_right (B (t + 1))).comp_aestronglyMeasurable ih).add
      ((continuous_mulVec_right (E (t + 1))).comp_aestronglyMeasurable
        (hγ (t + 1) (Nat.succ_pos t)))

private lemma memLp_averagingLearningSeq {p : ℝ≥0∞} {B E : ℕ → Matrix ι ι ℝ}
    {X₀ : Ω → ι → ℝ} {γ : ℕ → Ω → ι → ℝ} (hX₀ : MemLp X₀ p P)
    (hγ : ∀ t ≥ 1, MemLp (γ t) p P) (t : ℕ) :
    MemLp (fun ω ↦ averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t) p P := by
  induction t with
  | zero => simpa only [averagingLearningSeq_zero] using hX₀
  | succ t ih =>
    have h1 : MemLp (fun ω ↦ B (t + 1) *ᵥ
        averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t) p P :=
      (ih.norm.const_mul ‖B (t + 1)‖).mono'
        ((continuous_mulVec_right (B (t + 1))).comp_aestronglyMeasurable
          ih.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ Matrix.linfty_opNorm_mulVec _ _)
    have hγt := hγ (t + 1) (Nat.succ_pos t)
    have h2 : MemLp (fun ω ↦ E (t + 1) *ᵥ γ (t + 1) ω) p P :=
      (hγt.norm.const_mul ‖E (t + 1)‖).mono'
        ((continuous_mulVec_right (E (t + 1))).comp_aestronglyMeasurable
          hγt.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ Matrix.linfty_opNorm_mulVec _ _)
    have h12 := h1.add h2
    exact h12.congr_norm
      ((continuous_mulVec_right (B (t + 1))).comp_aestronglyMeasurable
        ih.aestronglyMeasurable |>.add
        ((continuous_mulVec_right (E (t + 1))).comp_aestronglyMeasurable
          hγt.aestronglyMeasurable))
      (Eventually.of_forall fun ω ↦ by simp only [averagingLearningSeq_succ, Pi.add_apply])

private lemma measurable_pi_norm [Nonempty ι] : Measurable (fun v : ι → ℝ ↦ ‖v‖) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have heq : (fun v : ι → ℝ ↦ ‖v‖) =
      fun v ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ |v i|) := by
    ext v
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ ?_)
    · rw [pi_norm_le_iff_of_nonneg
        ((abs_nonneg (v i₀)).trans
          (Finset.le_sup' (f := fun i : ι ↦ |v i|) (Finset.mem_univ i₀)))]
      intro i
      rw [Real.norm_eq_abs]
      exact Finset.le_sup' (f := fun i : ι ↦ |v i|) (Finset.mem_univ i)
    · simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
  rw [heq]
  have hsup : ∀ (s : Finset ι) (hs : s.Nonempty),
      Measurable (fun v : ι → ℝ ↦ s.sup' hs (fun i : ι ↦ |v i|)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | insert a s ha ih =>
      intro hs
      rcases s.eq_empty_or_nonempty with rfl | hne
      · have hsing : (fun v : ι → ℝ ↦
            Finset.sup' (insert a (∅ : Finset ι)) hs (fun i : ι ↦ |v i|)) =
            fun v ↦ |v a| := by
          ext v
          refine le_antisymm
            (Finset.sup'_le _ _ fun j hj ↦ ?_)
            (Finset.le_sup' (f := fun i : ι ↦ |v i|) (Finset.mem_insert_self a ∅))
          rcases Finset.mem_insert.mp hj with rfl | hmem
          · exact le_rfl
          · exact absurd hmem (Finset.notMem_empty j)
        rw [hsing]
        exact measurable_norm.comp (measurable_pi_apply a)
      · simp only [Finset.sup'_insert hne]
        exact (measurable_norm.comp (measurable_pi_apply a)).max (ih hne)
  exact hsup Finset.univ Finset.univ_nonempty

end MeasurabilityHelpers

section FinitePiMeasurability

private lemma aestronglyMeasurable_of_aemeasurable_pi {ι Ω : Type*} [Finite ι]
    [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ι → ℝ} (hf : AEMeasurable f P) :
    AEStronglyMeasurable f P := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let g : ι → ℝ → ι → ℝ := fun i r j ↦ if j = i then r else 0
  have heq : f = fun ω ↦ ∑ i : ι, g i (f ω i) := by
    ext ω j
    simp [g]
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  have hcont : Continuous (g i) :=
    continuous_pi fun j ↦ by
      dsimp only [g]
      split_ifs
      · exact continuous_id
      · exact continuous_const
  exact hcont.comp_aestronglyMeasurable
    (((measurable_pi_apply i).comp_aemeasurable hf).aestronglyMeasurable)

end FinitePiMeasurability

section MomentBounds

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω}

/-- $L^p$ membership transfer from `spanSeminorm (X₀ ω) + ∑' t, ‖γ (t + 1) ω‖` to the oscillation
series `∑' t, spanSeminorm (averagingLearningSeq B E (X₀ ω) (γ · ω) (t + 1))`. -/
theorem memLp_tsum_spanSeminorm_of_memLp {p : ℝ≥0∞} {B E : ℕ → Matrix ι ι ℝ}
    (hB : ∀ u ≥ 1, HasConstRowSum (B u)) (hA : HasUniformDobrushinSum B)
    (hE : HasBoundedLearningNorm E) {X₀ : Ω → ι → ℝ} {γ : ℕ → Ω → ι → ℝ}
    (hX₀ : AEStronglyMeasurable X₀ P) (hγ : ∀ t ≥ 1, AEStronglyMeasurable (γ t) P)
    (hsum_ae : ∀ᵐ ω ∂P, Summable fun t : ℕ ↦ ‖γ (t + 1) ω‖)
    (hrhs : MemLp (fun ω ↦ spanSeminorm (X₀ ω) + ∑' t : ℕ, ‖γ (t + 1) ω‖) p P) :
    MemLp (fun ω ↦
      ∑' t : ℕ, spanSeminorm (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) (t + 1))) p P := by
  obtain ⟨C, _, hC⟩ := exists_summable_and_tsum_spanSeminorm_le hB hA hE
  have hterm_meas : ∀ t : ℕ, AEStronglyMeasurable (fun ω ↦
      spanSeminorm (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) (t + 1))) P := fun t ↦
    continuous_spanSeminorm.comp_aestronglyMeasurable
      (aestronglyMeasurable_averagingLearningSeq hX₀ hγ (t + 1))
  have hpart_meas : ∀ N : ℕ, AEStronglyMeasurable (fun ω ↦
      ∑ t ∈ Finset.range N,
        spanSeminorm (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) (t + 1))) P := fun N ↦
    Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun t _ ↦ hterm_meas t
  have hae_tendsto : ∀ᵐ ω ∂P, Tendsto (fun N ↦
      ∑ t ∈ Finset.range N,
        spanSeminorm (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) (t + 1))) atTop
      (𝓝 (∑' t : ℕ,
        spanSeminorm (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) (t + 1)))) := by
    filter_upwards [hsum_ae] with ω hω
    exact (hC (X₀ ω) (fun s ↦ γ s ω) hω).1.hasSum.tendsto_sum_nat
  have hf_meas : AEStronglyMeasurable (fun ω ↦
      ∑' t : ℕ, spanSeminorm (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) (t + 1))) P :=
    aestronglyMeasurable_of_tendsto_ae atTop hpart_meas hae_tendsto
  refine (hrhs.const_mul C).mono' hf_meas ?_
  filter_upwards [hsum_ae] with ω hω
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ spanSeminorm_nonneg _)]
  exact (hC (X₀ ω) (fun s ↦ γ s ω) hω).2

/-- Uniform $L^1$ boundedness of `spanSeminorm (averagingLearningSeq B E (X₀ ω) (γ · ω) t)` for
`t ≥ 1` (and integrability for all `t : ℕ`) when `spanSeminorm ∘ X₀` is integrable and the
perturbations `(γ t)_{t ≥ 1}` are identically distributed with `‖γ 1 ·‖` integrable. -/
theorem bddAbove_integral_spanSeminorm_of_identDistrib
    {B E : ℕ → Matrix ι ι ℝ} (hB : ∀ u ≥ 1, HasConstRowSum (B u))
    (hA : HasUniformDobrushinSum B) (hE : HasBoundedLearningNorm E)
    {X₀ : Ω → ι → ℝ} {γ : ℕ → Ω → ι → ℝ}
    (hX₀_int : Integrable (fun ω ↦ spanSeminorm (X₀ ω)) P)
    (hX₀_meas : AEStronglyMeasurable X₀ P)
    (hident : ∀ t ≥ 1, ProbabilityTheory.IdentDistrib (γ t) (γ 1) P P)
    (hγ1 : Integrable (fun ω ↦ ‖γ 1 ω‖) P) :
    (∀ t : ℕ, Integrable (fun ω ↦
      spanSeminorm (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t)) P) ∧
    BddAbove ((Set.Ici 1).image fun t ↦
      ∫ ω, spanSeminorm (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t) ∂P) := by
  obtain ⟨C, hC, c, hc, hconv⟩ :=
    exists_spanSeminorm_averagingLearningSeq_le_exp_conv_of_hasBoundedLearningNorm hB hA hE
  have hγ_meas : ∀ t ≥ 1, AEStronglyMeasurable (γ t) P := fun t ht ↦
    aestronglyMeasurable_of_aemeasurable_pi (hident t ht).aemeasurable_fst
  have hγ_norm_id : ∀ s ≥ 1,
      IdentDistrib (fun ω ↦ ‖γ s ω‖) (fun ω ↦ ‖γ 1 ω‖) P P := fun s hs ↦
    (hident s hs).comp measurable_pi_norm
  have hγ_int : ∀ s ≥ 1, Integrable (fun ω ↦ ‖γ s ω‖) P := fun s hs ↦
    (hγ_norm_id s hs).integrable_iff.mpr hγ1
  have hγ_int_eq : ∀ s ≥ 1, ∫ ω, ‖γ s ω‖ ∂P = ∫ ω, ‖γ 1 ω‖ ∂P := fun s hs ↦
    (hγ_norm_id s hs).integral_eq
  have hmaj_int : ∀ t : ℕ, Integrable (fun ω ↦
      C * Real.exp (-c * (t : ℝ)) * spanSeminorm (X₀ ω) +
        C * ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s ω‖) P := fun t ↦ by
    have hsum_int : Integrable (fun ω ↦
        ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s ω‖) P :=
      integrable_finsetSum _ fun s hs ↦
        (hγ_int s (Finset.mem_Icc.mp hs).1).const_mul _
    exact (hX₀_int.const_mul (C * Real.exp (-c * (t : ℝ)))).add (hsum_int.const_mul C)
  have hint : ∀ t : ℕ, Integrable (fun ω ↦
      spanSeminorm (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t)) P := fun t ↦ by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simpa only [averagingLearningSeq_zero] using hX₀_int
    · refine (hmaj_int t).mono'
        (continuous_spanSeminorm.comp_aestronglyMeasurable
          (aestronglyMeasurable_averagingLearningSeq hX₀_meas hγ_meas t)) ?_
      exact Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (spanSeminorm_nonneg _)]
        exact hconv (X₀ ω) (fun s ↦ γ s ω) t ht
  refine ⟨hint, ⟨C * (∫ ω, spanSeminorm (X₀ ω) ∂P) +
    C * (1 - Real.exp (-c))⁻¹ * (∫ ω, ‖γ 1 ω‖ ∂P), ?_⟩⟩
  rintro _ ⟨t, ht : 1 ≤ t, rfl⟩
  have hle_maj : ∫ ω, spanSeminorm (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t) ∂P ≤
      ∫ ω, (C * Real.exp (-c * (t : ℝ)) * spanSeminorm (X₀ ω) +
        C * ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s ω‖) ∂P :=
    integral_mono (hint t) (hmaj_int t) fun ω ↦ hconv (X₀ ω) (fun s ↦ γ s ω) t ht
  have hsum_int : Integrable (fun ω ↦
      ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s ω‖) P :=
    integrable_finsetSum _ fun s hs ↦ (hγ_int s (Finset.mem_Icc.mp hs).1).const_mul _
  have hrhs_eq :
      ∫ ω, (C * Real.exp (-c * (t : ℝ)) * spanSeminorm (X₀ ω) +
          C * ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s ω‖) ∂P =
        C * Real.exp (-c * (t : ℝ)) * (∫ ω, spanSeminorm (X₀ ω) ∂P) +
          C * (∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s))) *
            (∫ ω, ‖γ 1 ω‖ ∂P) := by
    rw [integral_add (hX₀_int.const_mul _) (hsum_int.const_mul C),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun s hs ↦ (hγ_int s (Finset.mem_Icc.mp hs).1).const_mul _]
    have hcongr : ∑ s ∈ Finset.Icc 1 t, ∫ ω, Real.exp (-c * ((t : ℝ) - s)) * ‖γ s ω‖ ∂P =
        (∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s))) * ∫ ω, ‖γ 1 ω‖ ∂P := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [integral_const_mul, hγ_int_eq s (Finset.mem_Icc.mp hs).1]
    rw [hcongr]
    ring
  have hX₀_nn : 0 ≤ ∫ ω, spanSeminorm (X₀ ω) ∂P :=
    integral_nonneg fun _ ↦ spanSeminorm_nonneg _
  have hγ1_nn : 0 ≤ ∫ ω, ‖γ 1 ω‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
  have hexp_le_one : Real.exp (-c * (t : ℝ)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
  have hgeom_t : ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) ≤ (1 - Real.exp (-c))⁻¹ := by
    have hrev : ∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s)) =
        ∑ u ∈ Finset.Icc 1 t, Real.exp (-c * ((u : ℝ) - 1)) := by
      refine Finset.sum_bij (fun s _ ↦ t + 1 - s) ?_ ?_ ?_ ?_
      · intro s hs
        obtain ⟨hs1, hst⟩ := Finset.mem_Icc.mp hs
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        have := (Finset.mem_Icc.mp hs₁).2
        have := (Finset.mem_Icc.mp hs₂).2
        omega
      · intro u hu
        obtain ⟨hu1, hut⟩ := Finset.mem_Icc.mp hu
        exact ⟨t + 1 - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs
        obtain ⟨hs1, hst⟩ := Finset.mem_Icc.mp hs
        have hcast : ((t + 1 - s : ℕ) : ℝ) - 1 = (t : ℝ) - s := by
          rw [Nat.cast_sub (by omega : s ≤ t + 1), Nat.cast_add, Nat.cast_one]
          ring
        rw [hcast]
    rw [hrev]
    simpa only [Nat.cast_one] using sum_Icc_exp_neg_sub_le hc 1 t
  calc
    ∫ ω, spanSeminorm (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t) ∂P
        ≤ C * Real.exp (-c * (t : ℝ)) * (∫ ω, spanSeminorm (X₀ ω) ∂P) +
            C * (∑ s ∈ Finset.Icc 1 t, Real.exp (-c * ((t : ℝ) - s))) *
              (∫ ω, ‖γ 1 ω‖ ∂P) := hle_maj.trans_eq hrhs_eq
    _ ≤ C * 1 * (∫ ω, spanSeminorm (X₀ ω) ∂P) +
          C * (1 - Real.exp (-c))⁻¹ * (∫ ω, ‖γ 1 ω‖ ∂P) :=
      add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le_one hC.le) hX₀_nn)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom_t hC.le) hγ1_nn)
    _ = C * (∫ ω, spanSeminorm (X₀ ω) ∂P) +
          C * (1 - Real.exp (-c))⁻¹ * (∫ ω, ‖γ 1 ω‖ ∂P) := by ring

/-- Uniform $L^1$ boundedness of the disagreement norm
`‖disagreementPart (averagingLearningSeq B E (X₀ ω) (γ · ω) t)‖` across all `t ≥ 0` when
`B u *ᵥ 1 = 1` (`u ≥ 1`) and the perturbations `(γ t)_{t ≥ 1}` are identically distributed with
integrable norm. -/
theorem bddAbove_integral_norm_disagreementPart_of_identDistrib
    {B E : ℕ → Matrix ι ι ℝ} (hB1 : ∀ u ≥ 1, B u *ᵥ 1 = 1)
    (hA : HasUniformDobrushinSum B) (hE : HasBoundedLearningNorm E)
    {X₀ : Ω → ι → ℝ} {γ : ℕ → Ω → ι → ℝ}
    (hX₀_int : Integrable (fun ω ↦ spanSeminorm (X₀ ω)) P)
    (hX₀_meas : AEStronglyMeasurable X₀ P)
    (hident : ∀ t ≥ 1, ProbabilityTheory.IdentDistrib (γ t) (γ 1) P P)
    (hγ1 : Integrable (fun ω ↦ ‖γ 1 ω‖) P) :
    (∀ t : ℕ, Integrable (fun ω ↦
      ‖disagreementPart (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t)‖) P) ∧
    BddAbove ((Set.Ici 0).image fun t ↦
      ∫ ω, ‖disagreementPart (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t)‖ ∂P) := by
  have hB : ∀ u ≥ 1, HasConstRowSum (B u) := fun u hu ↦ HasConstRowSum.of_mulVec_one (hB1 u hu)
  obtain ⟨hint_span, ⟨M, hM⟩⟩ :=
    bddAbove_integral_spanSeminorm_of_identDistrib hB hA hE hX₀_int hX₀_meas hident hγ1
  have hγ_meas : ∀ t ≥ 1, AEStronglyMeasurable (γ t) P := fun t ht ↦
    aestronglyMeasurable_of_aemeasurable_pi (hident t ht).aemeasurable_fst
  have hint_R : ∀ t : ℕ, Integrable (fun ω ↦
      ‖disagreementPart (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t)‖) P := fun t ↦
    (hint_span t).mono'
      ((continuous_norm.comp continuous_disagreementPart).comp_aestronglyMeasurable
        (aestronglyMeasurable_averagingLearningSeq hX₀_meas hγ_meas t))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_disagreementPart_le_spanSeminorm _)
  refine ⟨hint_R, ⟨max (∫ ω, spanSeminorm (X₀ ω) ∂P) M, ?_⟩⟩
  rintro _ ⟨t, _, rfl⟩
  have hle_span :
      ∫ ω, ‖disagreementPart (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t)‖ ∂P ≤
        ∫ ω, spanSeminorm (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t) ∂P :=
    integral_mono (hint_R t) (hint_span t) fun _ ↦ norm_disagreementPart_le_spanSeminorm _
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [averagingLearningSeq_zero] at hle_span
    exact hle_span.trans (le_max_left _ _)
  · exact hle_span.trans ((hM ⟨t, ht, rfl⟩).trans (le_max_right _ _))

end MomentBounds

/-! ### 4. Almost-sure and $L^p$ consensus with summable perturbations -/

section RandomConsensus

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω}

/-- Almost-sure consensus convergence to a measurable random scalar multiple of `1` when
`∑_t ‖γ_t‖ < ∞` almost surely. -/
theorem exists_tendsto_consensus_ae_of_summable
    {B E : ℕ → Matrix ι ι ℝ} (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1)
    (hA : HasUniformDobrushinSum B) (hL : HasBoundedSystemNorm B)
    (hE : HasBoundedLearningNorm E) {X₀ : Ω → ι → ℝ} {γ : ℕ → Ω → ι → ℝ}
    (hX₀ : AEStronglyMeasurable X₀ P) (hγ : ∀ t ≥ 1, AEStronglyMeasurable (γ t) P)
    (hsum : ∀ᵐ ω ∂P, Summable fun t : ℕ ↦ ‖γ (t + 1) ω‖) :
    ∃ Z : Ω → ℝ, AEStronglyMeasurable Z P ∧
      ∀ᵐ ω ∂P, Tendsto (fun t ↦ averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t)
        atTop (𝓝 (Z ω • (1 : ι → ℝ))) := by
  let Z : Ω → ℝ := fun ω ↦ vecMean (X₀ ω) + ∑' t : ℕ,
    (vecMean (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) (t + 1)) -
      vecMean (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t))
  have hm_meas : ∀ t : ℕ, AEStronglyMeasurable
      (fun ω ↦ vecMean (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t)) P := fun t ↦
    continuous_vecMean.comp_aestronglyMeasurable
      (aestronglyMeasurable_averagingLearningSeq hX₀ hγ t)
  have hae : ∀ᵐ ω ∂P,
      Tendsto (fun t ↦ vecMean (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t))
        atTop (𝓝 (Z ω)) ∧
      Tendsto (fun t ↦ averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t)
        atTop (𝓝 (Z ω • (1 : ι → ℝ))) := by
    filter_upwards [hsum] with ω hω
    exact tendsto_vecMean_and_consensus_of_summable_perturbation hB1 hA hL hE (X₀ ω) hω
  refine ⟨Z, aestronglyMeasurable_of_tendsto_ae atTop hm_meas (hae.mono fun _ h ↦ h.1),
    hae.mono fun _ h ↦ h.2⟩

private lemma cauchySeq_toLp_of_eLpNorm_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {m : ℕ → Ω → ℝ} (hm : ∀ t : ℕ, MemLp (m t) p P) {φ ψ : ℕ → ℝ≥0∞}
    (hφ : Tendsto φ atTop (𝓝 0)) (hψ : Tendsto ψ atTop (𝓝 0))
    (hle : ∀ {M N : ℕ}, 1 ≤ M → M ≤ N → eLpNorm (fun ω ↦ m N ω - m M ω) p P ≤ φ M + ψ N) :
    CauchySeq (fun t ↦ (hm t).toLp (m t)) := by
  let u : ℕ → Lp ℝ p P := fun t ↦ (hm t).toLp (m t)
  rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
  have hmin_atTop : Tendsto (fun mn : ℕ × ℕ ↦ min mn.1 mn.2) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨(b, b), fun mn hmn ↦ le_min hmn.1 hmn.2⟩
  have hmax_atTop : Tendsto (fun mn : ℕ × ℕ ↦ max mn.1 mn.2) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr
      ⟨(b, b), fun mn hmn ↦ hmn.1.trans (le_max_left _ _)⟩
  have hbound_zero :
      Tendsto (fun mn : ℕ × ℕ ↦ φ (min mn.1 mn.2) + ψ (max mn.1 mn.2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_zero] using (hφ.comp hmin_atTop).add (hψ.comp hmax_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_zero
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop (1, 1)] with mn hmn
  have hae_sub : (⇑(u mn.1) - ⇑(u mn.2)) =ᵐ[P] fun ω ↦ m mn.1 ω - m mn.2 ω :=
    (MemLp.coeFn_toLp (hm mn.1)).sub (MemLp.coeFn_toLp (hm mn.2))
  rw [eLpNorm_congr_ae hae_sub]
  rcases le_total mn.1 mn.2 with hmn_le | hmn_le
  · have hneg : (fun ω ↦ m mn.1 ω - m mn.2 ω) = -(fun ω ↦ m mn.2 ω - m mn.1 ω) := by
      ext ω; simp
    rw [hneg, eLpNorm_neg]
    simpa only [min_eq_left hmn_le, max_eq_right hmn_le] using hle hmn.1 hmn_le
  · simpa only [min_eq_right hmn_le, max_eq_left hmn_le] using hle hmn.2 hmn_le

private lemma exists_eLpNorm_sum_spanSeminorm_le_tail {p : ℝ≥0∞} (hp : 1 ≤ p)
    {B E : ℕ → Matrix ι ι ℝ} (hB : ∀ u ≥ 1, HasConstRowSum (B u))
    (hA : HasUniformDobrushinSum B) (hE : HasBoundedLearningNorm E)
    {X₀ : Ω → ι → ℝ} {γ : ℕ → Ω → ι → ℝ} {G : Ω → ℝ}
    (hX₀ : MemLp X₀ p P) (hγ : ∀ t ≥ 1, MemLp (γ t) p P) (hG : MemLp G p P)
    (hconv : Tendsto (fun N ↦ eLpNorm (fun ω ↦ (∑ t ∈ Finset.Icc 1 N, ‖γ t ω‖) - G ω) p P)
      atTop (𝓝 0)) :
    ∃ α β : ℕ → ℝ≥0∞, Tendsto α atTop (𝓝 0) ∧ Tendsto β atTop (𝓝 0) ∧
      ∀ {M N : ℕ}, 1 ≤ M → M ≤ N →
        eLpNorm (fun ω ↦
          ∑ t ∈ Finset.Icc M N,
            spanSeminorm (averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t)) p P ≤
          α M + β N := by
  obtain ⟨C, hC, c, hc, htail⟩ :=
    exists_sum_spanSeminorm_averagingLearningSeq_le_tail hB hA hE
  let X : ℕ → Ω → ι → ℝ := fun t ω ↦ averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t
  let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ s ∈ Finset.Icc 1 n, ‖γ s ω‖
  have hX_lp : ∀ t : ℕ, MemLp (X t) p P := memLp_averagingLearningSeq hX₀ hγ
  have hosc_lp : ∀ t : ℕ, MemLp (fun ω ↦ spanSeminorm (X t ω)) p P := fun t ↦
    ((hX_lp t).norm.const_mul 2).mono'
      (continuous_spanSeminorm.comp_aestronglyMeasurable (hX_lp t).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (spanSeminorm_nonneg _)]
        exact spanSeminorm_le_two_mul_norm _)
  have hX₀_osc_lp : MemLp (fun ω ↦ spanSeminorm (X₀ ω)) p P := by
    simpa only [X, averagingLearningSeq_zero] using hosc_lp 0
  have hdiv2_atTop : Tendsto (fun M : ℕ ↦ M / 2) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨2 * b, fun M hM ↦ by omega⟩
  have hexp_tendsto : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C * Real.exp (-c * (n : ℝ))))
      atTop (𝓝 0) := by
    have hc_atTop : Tendsto (fun n : ℕ ↦ c * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
    have hneg_atBot : Tendsto (fun n : ℕ ↦ -c * (n : ℝ)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hc_atTop).congr fun n ↦ by dsimp; ring
    have hreal0 : Tendsto (fun n : ℕ ↦ C * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp hneg_atBot).const_mul C
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal0
  let α : ℕ → ℝ≥0∞ := fun M ↦
    ENNReal.ofReal (C * Real.exp (-c * (M : ℝ))) *
        eLpNorm (fun ω ↦ spanSeminorm (X₀ ω)) p P +
      ENNReal.ofReal (C * Real.exp (-c * ((M / 2 : ℕ) : ℝ))) *
        (eLpNorm (fun ω ↦ S (M / 2) ω - G ω) p P + eLpNorm G p P) +
      ENNReal.ofReal C * eLpNorm (fun ω ↦ S (M / 2) ω - G ω) p P
  let β : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal C * eLpNorm (fun ω ↦ S N ω - G ω) p P
  have hα_zero : Tendsto α atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ ENNReal.ofReal (C * Real.exp (-c * (M : ℝ))) *
        eLpNorm (fun ω ↦ spanSeminorm (X₀ ω)) p P) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        ENNReal.Tendsto.mul_const hexp_tendsto (Or.inr hX₀_osc_lp.eLpNorm_ne_top)
    have h2 : Tendsto (fun M : ℕ ↦ ENNReal.ofReal (C * Real.exp (-c * ((M / 2 : ℕ) : ℝ))) *
        (eLpNorm (fun ω ↦ S (M / 2) ω - G ω) p P + eLpNorm G p P)) atTop (𝓝 0) := by
      have hfactor2 : Tendsto (fun M : ℕ ↦
          eLpNorm (fun ω ↦ S (M / 2) ω - G ω) p P + eLpNorm G p P)
          atTop (𝓝 (eLpNorm G p P)) := by
        simpa only [Function.comp_def, zero_add] using
          (hconv.comp hdiv2_atTop).add tendsto_const_nhds
      simpa only [Function.comp_def, zero_mul] using
        ENNReal.Tendsto.mul (hexp_tendsto.comp hdiv2_atTop)
          (Or.inr hG.eLpNorm_ne_top) hfactor2 (Or.inr ENNReal.zero_ne_top)
    have h3 : Tendsto (fun M : ℕ ↦ ENNReal.ofReal C *
        eLpNorm (fun ω ↦ S (M / 2) ω - G ω) p P) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ENNReal.Tendsto.const_mul (hconv.comp hdiv2_atTop) (Or.inr ENNReal.ofReal_ne_top)
    simpa only [add_zero] using (h1.add h2).add h3
  have hβ_zero : Tendsto β atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hconv (Or.inr ENNReal.ofReal_ne_top)
  refine ⟨α, β, hα_zero, hβ_zero, fun {M N} hM1 hMN ↦ ?_⟩
  set k := M / 2
  have hf_meas : AEStronglyMeasurable
      (fun ω ↦ ∑ t ∈ Finset.Icc M N, spanSeminorm (X t ω)) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun t _ ↦ (hosc_lp t).aestronglyMeasurable
  let g1 : Ω → ℝ := fun ω ↦ C * Real.exp (-c * (M : ℝ)) * spanSeminorm (X₀ ω)
  let g2 : Ω → ℝ := fun ω ↦ C * Real.exp (-c * (k : ℝ)) * S k ω
  let g3 : Ω → ℝ := fun ω ↦ C * (S N ω - S k ω)
  have hmono : eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc M N, spanSeminorm (X t ω)) p P ≤
      eLpNorm (g1 + g2 + g3) p P := by
    refine eLpNorm_mono_real hf_meas fun ω ↦ ?_
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ spanSeminorm_nonneg _)]
    exact htail (X₀ ω) (fun s ↦ γ s ω) hM1 hMN
  have htri123 : eLpNorm (g1 + g2 + g3) p P ≤
      eLpNorm g1 p P + eLpNorm g2 p P + eLpNorm g3 p P :=
    (eLpNorm_add_le hp).trans (add_le_add (eLpNorm_add_le hp) le_rfl)
  have hg1_eq : eLpNorm g1 p P =
      ENNReal.ofReal (C * Real.exp (-c * (M : ℝ))) *
        eLpNorm (fun ω ↦ spanSeminorm (X₀ ω)) p P := by
    rw [show g1 = (C * Real.exp (-c * (M : ℝ))) • fun ω ↦ spanSeminorm (X₀ ω) by rfl,
      eLpNorm_const_smul, Real.eNorm_eq_ofReal (mul_nonneg hC.le (Real.exp_nonneg _))]
  have hg2_le : eLpNorm g2 p P ≤
      ENNReal.ofReal (C * Real.exp (-c * (k : ℝ))) *
        (eLpNorm (fun ω ↦ S k ω - G ω) p P + eLpNorm G p P) := by
    conv_lhs =>
      rw [show g2 = (C * Real.exp (-c * (k : ℝ))) • ((fun ω ↦ S k ω - G ω) + G) by
        ext ω; simp [g2]]
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (mul_nonneg hC.le (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_left (eLpNorm_add_le hp) zero_le
  have hg3_le : eLpNorm g3 p P ≤
      ENNReal.ofReal C *
        (eLpNorm (fun ω ↦ S N ω - G ω) p P + eLpNorm (fun ω ↦ S k ω - G ω) p P) := by
    have heq_diff : (fun ω ↦ S N ω - S k ω) =
        (fun ω ↦ S N ω - G ω) - (fun ω ↦ S k ω - G ω) := by
      ext ω; simp only [Pi.sub_apply]; ring
    rw [show g3 = C • fun ω ↦ S N ω - S k ω by rfl, eLpNorm_const_smul,
      Real.eNorm_eq_ofReal hC.le, heq_diff]
    exact mul_le_mul_of_nonneg_left (eLpNorm_sub_le hp) zero_le
  calc
    eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc M N, spanSeminorm (X t ω)) p P
        ≤ eLpNorm g1 p P + eLpNorm g2 p P + eLpNorm g3 p P := hmono.trans htri123
    _ ≤ ENNReal.ofReal (C * Real.exp (-c * (M : ℝ))) *
            eLpNorm (fun ω ↦ spanSeminorm (X₀ ω)) p P +
          ENNReal.ofReal (C * Real.exp (-c * (k : ℝ))) *
            (eLpNorm (fun ω ↦ S k ω - G ω) p P + eLpNorm G p P) +
          ENNReal.ofReal C *
            (eLpNorm (fun ω ↦ S N ω - G ω) p P + eLpNorm (fun ω ↦ S k ω - G ω) p P) :=
      add_le_add (add_le_add hg1_eq.le hg2_le) hg3_le
    _ = α M + β N := by dsimp only [α, β, k]; simp only [mul_add]; ac_rfl

/-- $L^p$ consensus convergence for all `1 ≤ p ≤ ∞` (`p : ℝ≥0∞` with `1 ≤ p`) when `X₀ ∈ L^p`
and the partial sums `∑_{t = 1}^N ‖γ_t‖` converge in $L^p$ to some `G ∈ L^p`. -/
theorem exists_tendsto_consensus_lp_of_tendsto_sum {p : ℝ≥0∞} (hp : 1 ≤ p)
    {B E : ℕ → Matrix ι ι ℝ} (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1)
    (hA : HasUniformDobrushinSum B) (hL : HasBoundedSystemNorm B)
    (hE : HasBoundedLearningNorm E) {X₀ : Ω → ι → ℝ} {γ : ℕ → Ω → ι → ℝ} {G : Ω → ℝ}
    (hX₀ : MemLp X₀ p P) (hγ : ∀ t ≥ 1, MemLp (γ t) p P) (hG : MemLp G p P)
    (hconv : Tendsto (fun N ↦ eLpNorm (fun ω ↦ (∑ t ∈ Finset.Icc 1 N, ‖γ t ω‖) - G ω) p P)
      atTop (𝓝 0)) :
    ∃ Z : Ω → ℝ, MemLp Z p P ∧
      Tendsto (fun t ↦ eLpNorm
        (fun ω ↦ averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t - Z ω • (1 : ι → ℝ)) p P)
        atTop (𝓝 0) := by
  have hFact : Fact (1 ≤ p) := ⟨hp⟩
  have hB : ∀ u ≥ 1, HasConstRowSum (B u) := fun u hu ↦ HasConstRowSum.of_mulVec_one (hB1 u hu)
  obtain ⟨α, β, hα_zero, hβ_zero, htail_eLpNorm⟩ :=
    exists_eLpNorm_sum_spanSeminorm_le_tail hp hB hA hE hX₀ hγ hG hconv
  obtain ⟨L, hL0, hBL⟩ := hasBoundedSystemNorm_iff.mp hL
  obtain ⟨K, hK0, hEK⟩ := hasBoundedLearningNorm_iff.mp hE
  let X : ℕ → Ω → ι → ℝ := fun t ω ↦ averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t
  let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ s ∈ Finset.Icc 1 n, ‖γ s ω‖
  have hX_lp : ∀ t : ℕ, MemLp (X t) p P := memLp_averagingLearningSeq hX₀ hγ
  have hm_lp : ∀ t : ℕ, MemLp (fun ω ↦ vecMean (X t ω)) p P := fun t ↦
    (hX_lp t).norm.mono'
      (continuous_vecMean.comp_aestronglyMeasurable (hX_lp t).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_vecMean_le_norm _)
  have hosc_zero : Tendsto (fun t ↦ eLpNorm (fun ω ↦ spanSeminorm (X t ω)) p P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hα_zero.add hβ_zero)
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    simpa only [Finset.Icc_self, Finset.sum_singleton] using htail_eLpNorm hN le_rfl
  let φ : ℕ → ℝ≥0∞ := fun M ↦
    ENNReal.ofReal (L + 1) * α M + ENNReal.ofReal K * eLpNorm (fun ω ↦ S M ω - G ω) p P
  let ψ : ℕ → ℝ≥0∞ := fun N ↦
    ENNReal.ofReal (L + 1) * β N + ENNReal.ofReal K * eLpNorm (fun ω ↦ S N ω - G ω) p P
  have hφ_zero : Tendsto φ atTop (𝓝 0) := by
    have h1 : Tendsto (fun M ↦ ENNReal.ofReal (L + 1) * α M) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hα_zero (Or.inr ENNReal.ofReal_ne_top)
    have h2 : Tendsto (fun M ↦ ENNReal.ofReal K * eLpNorm (fun ω ↦ S M ω - G ω) p P)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hconv (Or.inr ENNReal.ofReal_ne_top)
    simpa only [add_zero] using h1.add h2
  have hψ_zero : Tendsto ψ atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ ENNReal.ofReal (L + 1) * β N) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hβ_zero (Or.inr ENNReal.ofReal_ne_top)
    have h2 : Tendsto (fun N ↦ ENNReal.ofReal K * eLpNorm (fun ω ↦ S N ω - G ω) p P)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hconv (Or.inr ENNReal.ofReal_ne_top)
    simpa only [add_zero] using h1.add h2
  have hm_diff_le : ∀ {M N : ℕ}, 1 ≤ M → M ≤ N →
      eLpNorm (fun ω ↦ vecMean (X N ω) - vecMean (X M ω)) p P ≤ φ M + ψ N := by
    intro M N hM1 hMN
    let h1_fn : Ω → ℝ := fun ω ↦ (L + 1) * ∑ t ∈ Finset.Icc M N, spanSeminorm (X t ω)
    let h2_fn : Ω → ℝ := fun ω ↦ K * (S N ω - S M ω)
    have hmono : eLpNorm (fun ω ↦ vecMean (X N ω) - vecMean (X M ω)) p P ≤
        eLpNorm (h1_fn + h2_fn) p P := by
      refine eLpNorm_mono_real
        ((hm_lp N).aestronglyMeasurable.sub (hm_lp M).aestronglyMeasurable) fun ω ↦ ?_
      rw [Real.norm_eq_abs]
      exact abs_vecMean_averagingLearningSeq_sub_le_sum hB1 hL0 hBL hK0 hEK
        (X₀ ω) (fun s ↦ γ s ω) hMN
    have hh1_le : eLpNorm h1_fn p P ≤ ENNReal.ofReal (L + 1) * (α M + β N) := by
      rw [show h1_fn = (L + 1) • fun ω ↦ ∑ t ∈ Finset.Icc M N, spanSeminorm (X t ω) by rfl,
        eLpNorm_const_smul, Real.eNorm_eq_ofReal (by linarith)]
      exact mul_le_mul_of_nonneg_left (htail_eLpNorm hM1 hMN) zero_le
    have hh2_le : eLpNorm h2_fn p P ≤
        ENNReal.ofReal K *
          (eLpNorm (fun ω ↦ S N ω - G ω) p P + eLpNorm (fun ω ↦ S M ω - G ω) p P) := by
      have heq_diff : (fun ω ↦ S N ω - S M ω) =
          (fun ω ↦ S N ω - G ω) - (fun ω ↦ S M ω - G ω) := by
        ext ω; simp only [Pi.sub_apply]; ring
      rw [show h2_fn = K • fun ω ↦ S N ω - S M ω by rfl, eLpNorm_const_smul,
        Real.eNorm_eq_ofReal hK0, heq_diff]
      exact mul_le_mul_of_nonneg_left (eLpNorm_sub_le hp) zero_le
    calc
      eLpNorm (fun ω ↦ vecMean (X N ω) - vecMean (X M ω)) p P
          ≤ eLpNorm (h1_fn + h2_fn) p P := hmono
      _ ≤ eLpNorm h1_fn p P + eLpNorm h2_fn p P := eLpNorm_add_le hp
      _ ≤ ENNReal.ofReal (L + 1) * (α M + β N) +
            ENNReal.ofReal K *
              (eLpNorm (fun ω ↦ S N ω - G ω) p P + eLpNorm (fun ω ↦ S M ω - G ω) p P) :=
        add_le_add hh1_le hh2_le
      _ = φ M + ψ N := by dsimp only [φ, ψ]; simp only [mul_add]; ac_rfl
  let u : ℕ → Lp ℝ p P := fun t ↦ (hm_lp t).toLp (fun ω ↦ vecMean (X t ω))
  have hcauchy : CauchySeq u :=
    cauchySeq_toLp_of_eLpNorm_sub_le hm_lp hφ_zero hψ_zero hm_diff_le
  obtain ⟨Z_Lp, hZ_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨Z_Lp, Lp.memLp Z_Lp, ?_⟩
  have hm_conv : Tendsto (fun t ↦ eLpNorm (fun ω ↦ vecMean (X t ω) - Z_Lp ω) p P)
      atTop (𝓝 0) := by
    have hLp_conv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u Z_Lp).mp hZ_lim
    refine hLp_conv.congr fun t ↦ eLpNorm_congr_ae ?_
    exact (MemLp.coeFn_toLp (hm_lp t)).sub EventuallyEq.rfl
  have hR_conv : Tendsto (fun t ↦ eLpNorm (fun ω ↦ disagreementPart (X t ω)) p P)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hosc_zero
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun t ↦ ?_)
    refine eLpNorm_mono_real
      (continuous_disagreementPart.comp_aestronglyMeasurable
        (hX_lp t).aestronglyMeasurable) fun ω ↦ ?_
    exact norm_disagreementPart_le_spanSeminorm _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hm_conv.add hR_conv)
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun t ↦ ?_)
  have hdecomp : (fun ω ↦ X t ω - Z_Lp ω • (1 : ι → ℝ)) =
      (fun ω ↦ (vecMean (X t ω) - Z_Lp ω) • (1 : ι → ℝ)) +
        fun ω ↦ disagreementPart (X t ω) := by
    ext ω i
    have hi := congrFun (eq_vecMean_smul_add_disagreementPart (X t ω)) i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one] at hi ⊢
    linarith
  have hm_sub_meas : AEStronglyMeasurable (fun ω ↦ vecMean (X t ω) - Z_Lp ω) P :=
    (hm_lp t).aestronglyMeasurable.sub (Lp.memLp Z_Lp).aestronglyMeasurable
  have hsmul_eq : eLpNorm (fun ω ↦ (vecMean (X t ω) - Z_Lp ω) • (1 : ι → ℝ)) p P =
      eLpNorm (fun ω ↦ vecMean (X t ω) - Z_Lp ω) p P := by
    refine eLpNorm_congr_norm_ae (hm_sub_meas.smul_const (1 : ι → ℝ)) hm_sub_meas
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, norm_one, mul_one]
  rw [hdecomp]
  exact (eLpNorm_add_le hp).trans_eq (by rw [hsmul_eq])

/-- Corollary of `exists_tendsto_consensus_lp_of_tendsto_sum` for finite exponents
(`1 ≤ p`, `p ≠ ⊤`) when `∑_t ‖γ_t‖ < ∞` almost surely and `∑' t, ‖γ (t + 1) ·‖` belongs to
$L^p$. -/
theorem exists_tendsto_consensus_lp_of_summable {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {B E : ℕ → Matrix ι ι ℝ} (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1)
    (hA : HasUniformDobrushinSum B) (hL : HasBoundedSystemNorm B)
    (hE : HasBoundedLearningNorm E) {X₀ : Ω → ι → ℝ} {γ : ℕ → Ω → ι → ℝ}
    (hX₀ : MemLp X₀ p P) (hγ : ∀ t ≥ 1, MemLp (γ t) p P)
    (hsum_ae : ∀ᵐ ω ∂P, Summable fun t : ℕ ↦ ‖γ (t + 1) ω‖)
    (hG : MemLp (fun ω ↦ ∑' t : ℕ, ‖γ (t + 1) ω‖) p P) :
    ∃ Z : Ω → ℝ, MemLp Z p P ∧
      Tendsto (fun t ↦ eLpNorm
        (fun ω ↦ averagingLearningSeq B E (X₀ ω) (fun s ↦ γ s ω) t - Z ω • (1 : ι → ℝ)) p P)
        atTop (𝓝 0) := by
  let G : Ω → ℝ := fun ω ↦ ∑' t : ℕ, ‖γ (t + 1) ω‖
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  refine exists_tendsto_consensus_lp_of_tendsto_sum hp hB1 hA hL hE hX₀ hγ hG ?_
  have hf_meas : ∀ N : ℕ, AEStronglyMeasurable
      (fun ω ↦ (∑ t ∈ Finset.Icc 1 N, ‖γ t ω‖) - G ω) P := fun N ↦
    (Finset.aestronglyMeasurable_fun_sum _ fun t ht ↦
      (hγ t (Finset.mem_Icc.mp ht).1).norm.aestronglyMeasurable).sub hG.aestronglyMeasurable
  let F : ℕ → Ω → ℝ≥0∞ := fun N ω ↦
    ‖(∑ t ∈ Finset.Icc 1 N, ‖γ t ω‖) - G ω‖ₑ ^ p.toReal
  let bound : Ω → ℝ≥0∞ := fun ω ↦ ‖G ω‖ₑ ^ p.toReal
  have hF_meas : ∀ N : ℕ, AEMeasurable (F N) P := fun N ↦
    (hf_meas N).eNorm.pow_const p.toReal
  have hbound_fin : ∫⁻ ω, bound ω ∂P ≠ ⊤ := by
    have hlt := hG.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hG.aestronglyMeasurable] at hlt
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpr_pos)] at hlt
    exact lt_irrefl _ hlt
  have hbij_sum : ∀ (N : ℕ) (ω : Ω),
      ∑ t ∈ Finset.Icc 1 N, ‖γ t ω‖ = ∑ t ∈ Finset.range N, ‖γ (t + 1) ω‖ := fun N ω ↦
    (Finset.sum_bij (fun t _ ↦ t + 1)
      (fun t ht ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos t, Finset.mem_range.mp ht⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun s hs ↦ ⟨s - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega),
        by have := Finset.mem_Icc.mp hs; omega⟩)
      (fun _ _ ↦ rfl)).symm
  have hF_le : ∀ N : ℕ, F N ≤ᵐ[P] bound := fun N ↦ by
    filter_upwards [hsum_ae] with ω hω
    dsimp [F, bound]
    refine ENNReal.rpow_le_rpow ?_ hpr_pos.le
    rw [hbij_sum N ω]
    have hle_G : ∑ t ∈ Finset.range N, ‖γ (t + 1) ω‖ ≤ G ω :=
      hω.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range N, ‖γ (t + 1) ω‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hG_nn : 0 ≤ G ω := hsum_nn.trans hle_G
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_of_nonneg hG_nn,
      abs_of_nonpos (sub_nonpos.mpr hle_G)]
    linarith
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ F N ω) atTop (𝓝 0) := by
    filter_upwards [hsum_ae] with ω hω
    dsimp [F]
    have hdiff0 : Tendsto (fun N ↦ (∑ t ∈ Finset.Icc 1 N, ‖γ t ω‖) - G ω) atTop (𝓝 0) := by
      simp_rw [hbij_sum _ ω]
      have hsub := hω.hasSum.tendsto_sum_nat.sub (tendsto_const_nhds (x := G ω))
      simpa only [G, sub_self] using hsub
    have henorm0 : Tendsto (fun N ↦ ‖(∑ t ∈ Finset.Icc 1 N, ‖γ t ω‖) - G ω‖ₑ) atTop (𝓝 0) := by
      have hnorm0 : Tendsto (fun N ↦ ‖(∑ t ∈ Finset.Icc 1 N, ‖γ t ω‖) - G ω‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hdiff0.norm
      have hofReal0 : Tendsto (fun N ↦
          ENNReal.ofReal ‖(∑ t ∈ Finset.Icc 1 N, ‖γ t ω‖) - G ω‖) atTop (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hnorm0
      refine hofReal0.congr fun N ↦ ?_
      rw [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs]
    rw [← ENNReal.zero_rpow_of_pos hpr_pos]
    exact (ENNReal.continuous_rpow_const.tendsto 0).comp henorm0
  have hlintegral0 : Tendsto (fun N ↦ ∫⁻ ω, F N ω ∂P) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence' bound hF_meas hF_le hbound_fin hF_lim
  have heq_eLpNorm : (fun N ↦ eLpNorm (fun ω ↦ (∑ t ∈ Finset.Icc 1 N, ‖γ t ω‖) - G ω) p P) =
      fun N ↦ (∫⁻ ω, F N ω ∂P) ^ (1 / p.toReal) :=
    funext fun N ↦ eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hf_meas N)
  rw [heq_eLpNorm, ← ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpr_pos)]
  exact (ENNReal.continuous_rpow_const.tendsto 0).comp hlintegral0

end RandomConsensus

end Stochastic

end Papers.arxiv_2607_18690
