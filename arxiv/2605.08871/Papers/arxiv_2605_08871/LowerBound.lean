module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhirayr Tovmasyan, Artavazd Maranjyan, and Peter
Richtárik, "Rennala MVR: Improved Time Complexity for Parallel Stochastic Optimization via
Momentum-Based Variance Reduction", arXiv:2605.08871 (v1), https://arxiv.org/abs/2605.08871.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_08871/README.md.
-/

public import Papers.arxiv_2605_08871.ChainLowerBound
public import Papers.arxiv_2605_08871.StatLowerBound

/-!
# Minimax Time Complexity Lower Bound for Heterogeneous Parallel Stochastic Optimization

Main minimax time complexity lower bound
combining the rescaled smoothed zero-chain time lower bound (`chain_minimaxTime_ge` in
`Papers.arxiv_2605_08871.ChainLowerBound`) with the hypercube statistical time lower bound
(`hypercube_minimaxTime_ge` in `Papers.arxiv_2605_08871.StatLowerBound`), together with a concrete
intended-domain non-vacuity witness instantiating all hypotheses of `minimaxTime_ge`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2605_08871` (re-exporting
`Papers.arxiv_2605_08871.ChainLowerBound` and `Papers.arxiv_2605_08871.StatLowerBound`):

* `minimaxTime_ge`: headline minimax time complexity lower bound,
  establishing
  `ENNReal.ofReal ((1 / 1599086592) * (Lbar * Δ * min (√ε / σ) 1 / ε + 1) * T(σ² / ε)) ≤`
  `minimaxTime` for `ε < (1 / 157440) * Lbar * Δ` (`c' = 1 / (40 * 328 * 12)`) and sufficiently
  large ambient dimension `d`.
* `minimaxTime_ge_exists_dim`: existential-dimension form of `\label{thm:lower_bound}` matching the
  implicit ambient dimension `d` in the paper statement.
* `minimaxTime_ge_witness`: concrete non-degenerate instantiation verifying joint satisfiability of
  all hypotheses of `minimaxTime_ge` on a heterogeneous multi-worker system.

## Source correspondence

From `arXiv:2605.08871v1`:

* `\label{thm:lower_bound}`, `\label{proof:lower_bound}` (`paper.tex` lines 838–860, 2467–2701):
  `minimaxTime_ge`, `minimaxTime_ge_exists_dim`, `minimaxTime_ge_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2605_08871

section MainLowerBound

private lemma inv_chainProb_mul_le {n : ℕ} [NeZero n] {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i)
    {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    (1 / 1058 : ℝ) * parallelBatchTime τ (σ ^ 2 / ε) ≤
      parallelBatchTime τ (1 / chainProb σ ε) := by
  have hp_le : chainProb σ ε ≤ 2 * ε * Optimization.zeroChainVarsigma ^ 2 / σ ^ 2 := by
    rw [chainProb_def]; exact min_le_left _ _
  have hp_pos : 0 < chainProb σ ε := chainProb_pos hσ hε
  have hinv_ge : (1 / 1058 : ℝ) * (σ ^ 2 / ε) ≤ 1 / chainProb σ ε := by
    rw [Optimization.zeroChainVarsigma_def] at hp_le
    have hmul := mul_le_mul_of_nonneg_right hp_le (by positivity : 0 ≤ σ ^ 2 / (1058 * ε))
    have hleft : (2 * ε * (23 : ℝ) ^ 2 / σ ^ 2) * (σ ^ 2 / (1058 * ε)) = 1 := by
      field_simp [hσ.ne', hε.ne']; norm_num
    have hright : chainProb σ ε * ((1 / 1058 : ℝ) * (σ ^ 2 / ε)) ≤ 1 := by
      have heq : chainProb σ ε * ((1 / 1058 : ℝ) * (σ ^ 2 / ε)) =
          chainProb σ ε * (σ ^ 2 / (1058 * ε)) := by ring
      linarith
    rw [le_div_iff₀ hp_pos, mul_comm]
    exact hright
  calc
    (1 / 1058 : ℝ) * parallelBatchTime τ (σ ^ 2 / ε)
      ≤ parallelBatchTime τ ((1 / 1058 : ℝ) * (σ ^ 2 / ε)) :=
        mul_parallelBatchTime_le hτ (by norm_num) (by norm_num)
    _ ≤ parallelBatchTime τ (1 / chainProb σ ε) :=
        parallelBatchTime_mono_right hτ hinv_ge

private lemma min_sqrt_div_le_sqrt_chainProb {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    min (Real.sqrt ε / σ) 1 ≤ Real.sqrt (chainProb σ ε) := by
  rw [chainProb_def, Optimization.zeroChainVarsigma_def]
  rcases le_total (Real.sqrt ε / σ) 1 with h | h
  · rw [min_eq_left h]
    refine Real.le_sqrt_of_sq_le (le_min ?_ (pow_le_one₀ (by positivity) h))
    rw [div_pow, Real.sq_sqrt hε.le]
    have hnonneg : 0 ≤ ε / σ ^ 2 := by positivity
    have heq : (2 : ℝ) * ε * 23 ^ 2 / σ ^ 2 = 1058 * (ε / σ ^ 2) := by ring
    linarith
  · rw [min_eq_right h, Real.one_le_sqrt]
    refine le_min ?_ le_rfl
    have h1 : 1 ≤ ε / σ ^ 2 := by
      have hsq := pow_le_pow_left₀ zero_le_one h 2
      rwa [one_pow, div_pow, Real.sq_sqrt hε.le] at hsq
    have heq : (2 : ℝ) * ε * 23 ^ 2 / σ ^ 2 = 1058 * (ε / σ ^ 2) := by ring
    linarith

/-- Headline minimax time complexity lower bound:
for `n ≥ 1`, `1 ≤ B`, `IsBatchTimeModel τ`, `0 < Δ, Lbar, σ`,
`0 < ε < (1 / 157440) * Lbar * Δ` (where `157440 = 40 * 328 * 12`), and ambient dimension
`d ≥ max (chainDim Δ Lbar σ ε) (8 * (Nat.log 2 (2 * ⌊σ ^ 2 / (64 * ε)⌋₊ * B + 2) + 1))`,
`ENNReal.ofReal ((1 / 1599086592) * (Lbar * Δ * min (√ε / σ) 1 / ε + 1) * T(σ² / ε)) ≤
  minimaxTime`. -/
theorem minimaxTime_ge {d n B : ℕ} [NeZero n] (hB : 1 ≤ B)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ) {Δ Lbar σ ε : ℝ}
    (hΔ : 0 < Δ) (hL : 0 < Lbar) (hσ : 0 < σ) (hε : 0 < ε)
    (hε_ub : ε < (1 / 157440 : ℝ) * Lbar * Δ)
    (hd_chain : chainDim Δ Lbar σ ε ≤ d)
    (hd_hyp : 8 * (Nat.log 2 (2 * ⌊σ ^ 2 / (64 * ε)⌋₊ * B + 2) + 1) ≤ d) :
    ENNReal.ofReal ((1 / 1599086592 : ℝ) *
        (Lbar * Δ * min (Real.sqrt ε / σ) 1 / ε + 1) *
        parallelBatchTime (fun i ↦ τ i 1) (σ ^ 2 / ε)) ≤
      minimaxTime d n B τ Δ Lbar σ ε := by
  have hε_stat : ε < Lbar * Δ / 8 := by linarith [mul_pos hL hΔ]
  have hchain := chain_minimaxTime_ge hB hτ hΔ hL hσ hε hd_chain
  have hhyp := hypercube_minimaxTime_ge hB hτ hΔ hL hσ hε hε_stat hd_hyp
  set q : ℝ := min (Real.sqrt ε / σ) 1
  set Tbatch : ℝ := parallelBatchTime (fun i ↦ τ i 1) (σ ^ 2 / ε)
  have hTbatch_nonneg : 0 ≤ Tbatch :=
    parallelBatchTime_nonneg hτ.unitTime_pos (by positivity)
  have hq_pos : 0 < q := lt_min (div_pos (Real.sqrt_pos.mpr hε) hσ) zero_lt_one
  have hq_sqrt_p : q ≤ Real.sqrt (chainProb σ ε) := min_sqrt_div_le_sqrt_chainProb hσ hε
  set x : ℝ := Lbar * Δ * Real.sqrt (chainProb σ ε) /
    (2 * Optimization.zeroChainDelta0 * Optimization.zeroChainEll1Bar * ε)
  have hx_eq : x = Lbar * Δ * Real.sqrt (chainProb σ ε) / (7872 * ε) := by
    dsimp only [x]
    rw [Optimization.zeroChainDelta0_def, Optimization.zeroChainEll1Bar_def]
    ring
  rcases le_or_gt 5 x with hx5 | hx5
  · have hT5 : 5 ≤ chainDim Δ Lbar σ ε := by
      rw [chainDim_eq_floor]
      exact Nat.le_floor hx5
    have hx_lt : x < (chainDim Δ Lbar σ ε : ℝ) + 1 := by
      rw [chainDim_eq_floor]
      exact Nat.lt_floor_add_one _
    have hT_half_sub : x / 4 ≤ (chainDim Δ Lbar σ ε : ℝ) / 2 - 1 := by
      have hT5R : (5 : ℝ) ≤ (chainDim Δ Lbar σ ε : ℝ) := by exact_mod_cast hT5
      linarith
    have hq_x : Lbar * Δ * q / (7872 * ε) ≤ x := by
      rw [hx_eq]
      gcongr
    have hstep1 : Lbar * Δ * q / (31488 * ε) ≤ (chainDim Δ Lbar σ ε : ℝ) / 2 - 1 := by
      have hdiv : Lbar * Δ * q / (31488 * ε) = (Lbar * Δ * q / (7872 * ε)) / 4 := by ring
      linarith
    have hpbt_le : (1 / 1058 : ℝ) * Tbatch ≤
        parallelBatchTime (fun i ↦ τ i 1) (1 / chainProb σ ε) :=
      inv_chainProb_mul_le hτ.unitTime_pos hσ hε
    have hchain_real : (1 / 799543296 : ℝ) * (Lbar * Δ * q / ε) * Tbatch ≤
        (1 / 24 : ℝ) * ((chainDim Δ Lbar σ ε : ℝ) / 2 - 1) *
          parallelBatchTime (fun i ↦ τ i 1) (1 / chainProb σ ε) := by
      have hnonneg1 : 0 ≤ Lbar * Δ * q / (31488 * ε) := by positivity
      have hnonneg2 : 0 ≤ (1 / 1058 : ℝ) * Tbatch := by positivity
      have hnonneg3 : 0 ≤ (1 / 24 : ℝ) * ((chainDim Δ Lbar σ ε : ℝ) / 2 - 1) := by linarith
      calc (1 / 799543296 : ℝ) * (Lbar * Δ * q / ε) * Tbatch
          = (1 / 24 : ℝ) * (Lbar * Δ * q / (31488 * ε)) * ((1 / 1058 : ℝ) * Tbatch) := by ring
        _ ≤ (1 / 24 : ℝ) * ((chainDim Δ Lbar σ ε : ℝ) / 2 - 1) *
              parallelBatchTime (fun i ↦ τ i 1) (1 / chainProb σ ε) := by
            gcongr
    have hchain' : ENNReal.ofReal ((1 / 799543296 : ℝ) * (Lbar * Δ * q / ε) * Tbatch) ≤
        minimaxTime d n B τ Δ Lbar σ ε :=
      (ENNReal.ofReal_le_ofReal hchain_real).trans hchain
    have hhyp' : ENNReal.ofReal ((1 / 799543296 : ℝ) * Tbatch) ≤
        minimaxTime d n B τ Δ Lbar σ ε := by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hhyp
      nlinarith
    have hmax := max_le hchain' hhyp'
    have htarget : (1 / 1599086592 : ℝ) * (Lbar * Δ * q / ε + 1) * Tbatch ≤
        max ((1 / 799543296 : ℝ) * (Lbar * Δ * q / ε) * Tbatch)
            ((1 / 799543296 : ℝ) * Tbatch) := by
      have h1 : (1 / 1599086592 : ℝ) * (Lbar * Δ * q / ε + 1) * Tbatch =
          (1 / 2 : ℝ) * ((1 / 799543296 : ℝ) * (Lbar * Δ * q / ε) * Tbatch +
            (1 / 799543296 : ℝ) * Tbatch) := by ring
      rw [h1]
      linarith [le_max_left ((1 / 799543296 : ℝ) * (Lbar * Δ * q / ε) * Tbatch)
          ((1 / 799543296 : ℝ) * Tbatch),
        le_max_right ((1 / 799543296 : ℝ) * (Lbar * Δ * q / ε) * Tbatch)
          ((1 / 799543296 : ℝ) * Tbatch)]
    refine le_trans (ENNReal.ofReal_le_ofReal htarget) ?_
    rwa [ENNReal.ofReal_max]
  · have hq_bound : Lbar * Δ * q / ε ≤ 39360 := by
      have hx_mul : Lbar * Δ * Real.sqrt (chainProb σ ε) / ε < 39360 := by
        rw [hx_eq] at hx5
        have hpos : (0 : ℝ) < 7872 * ε := by positivity
        have hmul := (div_lt_iff₀ hpos).mp hx5
        have hlt : Lbar * Δ * Real.sqrt (chainProb σ ε) / ε < 39360 := by
          rw [div_lt_iff₀ hε]; linarith
        exact hlt
      have hmono : Lbar * Δ * q / ε ≤ Lbar * Δ * Real.sqrt (chainProb σ ε) / ε := by
        gcongr
      linarith
    have htarget : (1 / 1599086592 : ℝ) * (Lbar * Δ * q / ε + 1) * Tbatch ≤
        (1 / 384 : ℝ) * Tbatch := by
      have h1 : (1 / 1599086592 : ℝ) * (Lbar * Δ * q / ε + 1) * Tbatch ≤
          (1 / 1599086592 : ℝ) * (39360 + 1) * Tbatch := by
        gcongr
      have h2 : (1 / 1599086592 : ℝ) * (39360 + 1) * Tbatch ≤ (1 / 384 : ℝ) * Tbatch := by
        nlinarith
      exact h1.trans h2
    exact (ENNReal.ofReal_le_ofReal htarget).trans hhyp

/-- Existential-dimension form of `\label{thm:lower_bound}`: for every valid parameter tuple
`(n, B, τ, Δ, Lbar, σ, ε)` with `0 < ε < (1 / 157440) * Lbar * Δ`, there exists an ambient
dimension `d ≥ 1` on which `minimaxTime d n B τ Δ Lbar σ ε` satisfies the stated lower bound. -/
theorem minimaxTime_ge_exists_dim {n B : ℕ} [NeZero n] (hB : 1 ≤ B)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ) {Δ Lbar σ ε : ℝ}
    (hΔ : 0 < Δ) (hL : 0 < Lbar) (hσ : 0 < σ) (hε : 0 < ε)
    (hε_ub : ε < (1 / 157440 : ℝ) * Lbar * Δ) :
    ∃ d : ℕ, 1 ≤ d ∧
      ENNReal.ofReal ((1 / 1599086592 : ℝ) *
          (Lbar * Δ * min (Real.sqrt ε / σ) 1 / ε + 1) *
          parallelBatchTime (fun i ↦ τ i 1) (σ ^ 2 / ε)) ≤
        minimaxTime d n B τ Δ Lbar σ ε := by
  let d := max (chainDim Δ Lbar σ ε) (8 * (Nat.log 2 (2 * ⌊σ ^ 2 / (64 * ε)⌋₊ * B + 2) + 1))
  have hd_hyp : 8 * (Nat.log 2 (2 * ⌊σ ^ 2 / (64 * ε)⌋₊ * B + 2) + 1) ≤ d := le_max_right _ _
  have hd1 : 1 ≤ d := by omega
  exact ⟨d, hd1, minimaxTime_ge hB hτ hΔ hL hσ hε hε_ub (le_max_left _ _) hd_hyp⟩

/-- Concrete non-degenerate intended-domain witness verifying joint satisfiability and strict
positivity of all hypotheses and conclusion of `minimaxTime_ge` on a 2-worker heterogeneous system
(`τ 0 b = b`, `τ 1 b = 2 * b`, `B = 2`, `Δ = 157441`, `Lbar = 1`, `σ = 8`, `ε = 1`). -/
theorem minimaxTime_ge_witness :
    let τ : Fin 2 → ℕ → ℝ := fun i b ↦ ((i : ℝ) + 1) * (b : ℝ)
    let Δ : ℝ := 157441
    let Lbar : ℝ := 1
    let σ : ℝ := 8
    let ε : ℝ := 1
    let d := max (chainDim Δ Lbar σ ε) (8 * (Nat.log 2 (2 * ⌊σ ^ 2 / (64 * ε)⌋₊ * 2 + 2) + 1))
    2 ≤ d ∧ τ 0 1 < τ 1 1 ∧
      0 < (1 / 1599086592 : ℝ) * (Lbar * Δ * min (Real.sqrt ε / σ) 1 / ε + 1) *
          parallelBatchTime (fun i ↦ τ i 1) (σ ^ 2 / ε) ∧
      IsBatchTimeModel τ ∧
      ENNReal.ofReal ((1 / 1599086592 : ℝ) *
          (Lbar * Δ * min (Real.sqrt ε / σ) 1 / ε + 1) *
          parallelBatchTime (fun i ↦ τ i 1) (σ ^ 2 / ε)) ≤
        minimaxTime d 2 2 τ Δ Lbar σ ε := by
  intro τ Δ Lbar σ ε d
  have hτ : IsBatchTimeModel τ := by
    refine ⟨fun i k l hk hkl ↦ ?_, ⟨fun i ↦ by dsimp [τ]; positivity, fun i j hij ↦ ?_⟩⟩
    · dsimp [τ]
      have hcast : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
      exact mul_le_mul_of_nonneg_left hcast (by positivity)
    · dsimp [τ]
      have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      push_cast
      linarith
  have hd2 : 2 ≤ d := by
    have h1 : 8 ≤ 8 * (Nat.log 2 (2 * ⌊σ ^ 2 / (64 * ε)⌋₊ * 2 + 2) + 1) := by omega
    exact le_trans (by omega) (le_trans h1 (le_max_right _ _))
  have hlt : τ 0 1 < τ 1 1 := by norm_num [τ]
  have hpbt : 0 < parallelBatchTime (fun i ↦ τ i 1) (σ ^ 2 / ε) :=
    parallelBatchTime_pos hτ.unitTime_pos (by norm_num [σ, ε])
  have hmin_pos : 0 < min (Real.sqrt ε / σ) 1 := lt_min (by norm_num [σ, ε]) zero_lt_one
  have hpos : 0 < (1 / 1599086592 : ℝ) * (Lbar * Δ * min (Real.sqrt ε / σ) 1 / ε + 1) *
      parallelBatchTime (fun i ↦ τ i 1) (σ ^ 2 / ε) := by positivity
  exact ⟨hd2, hlt, hpos, hτ, minimaxTime_ge (by decide : 1 ≤ 2) hτ (by norm_num [Δ])
    (by norm_num [Lbar]) (by norm_num [σ]) (by norm_num [ε]) (by norm_num [Δ, Lbar, ε])
    (le_max_left _ _) (le_max_right _ _)⟩

end MainLowerBound

end Papers.arxiv_2605_08871
