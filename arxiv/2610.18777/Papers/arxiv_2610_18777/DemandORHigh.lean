module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18777.DemandORCoupling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Budget Demand-OR Matching Upper Bounds (`thm:demand-or-upper`, High Budget)

Formalizes the expected-size and constant-error (`2/3`-probability) parts of Theorem
`thm:demand-or-upper` in Section 5.3 of "Bipartite Matching with Few Rounds of Demand Queries"
(`arXiv:2610.18777`, `or-query-ub.tex:18-28, 165-208`), and combines them with
`demand_or_constant_approx_whp` into the complete three-part `thm_demand_or_upper`:

- `orHigh_progress`, `demand_or_expected_size_high`, `demand_or_prob_high`: high-budget (`q ≥ n`)
  Demand-OR greedy algorithm with `δ = 1/16`, `O(q log² n)` queries/round, expected-size and
  `2/3`-probability guarantees (including the small-threshold `x < 1` single-edge failure bound
  `≤ 1/16 ≤ 1/3`).
- `orGreedyLow`, `orLow_progress`, `demand_or_expected_size_low`: low-budget (`1 ≤ q < n`)
  Demand-OR greedy algorithm with `δ = 1/16`, `O(q log² n)` queries/round, expected-size guarantee.
- `thm_demand_or_upper`: full statement of Theorem `thm:demand-or-upper`.
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow Cslib.Probability.PMF

/-! ### Elementary Helpers -/

/-- For `n ≥ 2` and `T := samplerTrials (1 / 16)`, `samplerQueryCount n T ≤ 140 * (log₂ n + 2)²`. -/
theorem const_delta_query_budget_le {n : ℕ} (hn : 2 ≤ n) :
    (samplerQueryCount n (samplerTrials (1 / 16 : ℝ)) : ℝ) ≤
      140 * (Real.log (n : ℝ) / Real.log 2 + 2) ^ 2 := by
  have h1 := (demand_or_rand_neighbour hn ⟨0, by omega⟩ ∅
    (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (1 / 16 : ℝ) < 1)).1
  have hlog16 : Real.log (1 / (1 / 16 : ℝ)) ≤ 4 := by
    have h16 : (1 / (1 / 16 : ℝ)) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have := Real.log_le_log (by norm_num) this
      rwa [Real.log_exp] at this
    push_cast
    linarith
  have hsq_nn : 0 ≤ 28 * (Real.log (n : ℝ) / Real.log 2 + 2) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left
    (show 1 + Real.log (1 / (1 / 16 : ℝ)) ≤ 5 by linarith) hsq_nn
  linarith

/-- Equivalence of the two forms of the approximation ratio:
`n^{1/(k+1)} / (k * (q/n))^{k/(k+1)} = n / (k * q)^{k/(k+1)}`. -/
theorem approx_ratio_form_eq {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    (n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) /
      (((k : ℝ) * ((q : ℝ) / (n : ℝ))) ^ ((k : ℝ) / (k + 1 : ℝ))) =
    (n : ℝ) / (((k : ℝ) * (q : ℝ)) ^ ((k : ℝ) / (k + 1 : ℝ))) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hkqpos : (0 : ℝ) < (k : ℝ) * (q : ℝ) := by positivity
  have hrew : (k : ℝ) * ((q : ℝ) / (n : ℝ)) = ((k : ℝ) * (q : ℝ)) / (n : ℝ) := by ring
  rw [hrew, Real.div_rpow hkqpos.le hnpos.le, div_div_eq_mul_div, ← Real.rpow_add hnpos]
  have hexp : (1 : ℝ) / ((k : ℝ) + 1) + (k : ℝ) / ((k : ℝ) + 1) = 1 := by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  rw [hexp, Real.rpow_one]

/-- Abstract expected-size deduction from
`(1 / 4) * max (μ - 2 X) 0 * min 1 (z / (X + 1)^{1/k}) ≤ A` and `E[X] = E[A]`: yields
`(1 / 48) * min μ (min (μ z) ((μ z)^{k/(k+1)})) ≤ E[X]`. -/
theorem or_expected_size_of_progress {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X A : Ω → ℝ)
    {k : ℕ} (hk : 1 ≤ k) {μ z : ℝ} (hμ : 0 ≤ μ) (hz : 0 < z)
    (hXnn : ∀ ω, 0 ≤ X ω) (hAnn : ∀ ω, 0 ≤ A ω)
    (heq : pmfExpect p X = pmfExpect p A)
    (hprog : ∀ ω,
      (1 / 4 : ℝ) * max (μ - 2 * X ω) 0 * min 1 (z / (X ω + 1) ^ ((1 : ℝ) / k)) ≤ A ω) :
    (1 / 48 : ℝ) * min μ (min (μ * z) ((μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤ pmfExpect p X := by
  classical
  set m := pmfExpect p X
  have hm_nn : 0 ≤ m := pmfExpect_nonneg p hXnn
  by_cases hμ0 : μ = 0
  · subst hμ0
    have hmin : min (0 : ℝ) (min (0 * z) ((0 * z) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤ 0 := min_le_left _ _
    linarith
  have hμpos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
  by_cases hbig : μ / 8 ≤ m
  · have hmin : min μ (min (μ * z) ((μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤ μ := min_le_left _ _
    linarith
  push Not at hbig
  have hm_pos : 0 < m := by
    by_contra hle
    push Not at hle
    have hm0 : m = 0 := le_antisymm hle hm_nn
    have hXzero : ∀ ω, (p ω).toReal ≠ 0 → X ω = 0 := by
      intro ω hω
      by_contra hXne
      have hXpos : 0 < X ω := lt_of_le_of_ne (hXnn ω) (Ne.symm hXne)
      have hpos_term : 0 < (p ω).toReal * X ω :=
        mul_pos (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hω)) hXpos
      have hsum_pos : 0 < m := by
        dsimp only [m]
        rw [pmfExpect_eq_sum]
        exact lt_of_lt_of_le hpos_term
          (Finset.single_le_sum (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hXnn x))
            (Finset.mem_univ ω))
      linarith
    have hA_lb : (1 / 4 : ℝ) * μ * min 1 z ≤ pmfExpect p A := by
      rw [← pmfExpect_const p ((1 / 4 : ℝ) * μ * min 1 z), pmfExpect_eq_sum, pmfExpect_eq_sum]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      by_cases hω : (p ω).toReal = 0
      · simp [hω]
      · have hX0 := hXzero ω hω
        have h1 := hprog ω
        simp only [hX0, mul_zero, sub_zero, zero_add, Real.one_rpow, div_one,
          max_eq_left hμpos.le] at h1
        exact mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
    have hpos_lb : 0 < (1 / 4 : ℝ) * μ * min 1 z := by positivity
    linarith [heq, hm0, hA_lb]
  have hmarkov := pmfProb_le_two_expect p X hXnn hm_pos
  have hm_prog : (1 / 16 : ℝ) * μ * min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k)) ≤ m := by
    have hE_lb : ∀ ω ∈ ({ω | X ω ≤ 2 * m} : Set Ω),
        (1 / 8 : ℝ) * μ * min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k)) ≤ A ω := by
      intro ω hω
      have hXle : X ω ≤ 2 * m := hω
      have hμ2 : μ / 2 ≤ max (μ - 2 * X ω) 0 := le_max_of_le_left (by linarith)
      have hpow_le : (X ω + 1) ^ ((1 : ℝ) / k) ≤ (2 * m + 1) ^ ((1 : ℝ) / k) :=
        Real.rpow_le_rpow (by linarith [hXnn ω]) (by linarith) (by positivity)
      have hpow_pos : 0 < (X ω + 1) ^ ((1 : ℝ) / k) :=
        Real.rpow_pos_of_pos (by linarith [hXnn ω]) _
      have hdiv_le : z / (2 * m + 1) ^ ((1 : ℝ) / k) ≤ z / (X ω + 1) ^ ((1 : ℝ) / k) :=
        div_le_div_of_nonneg_left hz.le hpow_pos hpow_le
      have hmin_le : min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k)) ≤
          min 1 (z / (X ω + 1) ^ ((1 : ℝ) / k)) :=
        min_le_min_left 1 hdiv_le
      have hmin_nn : 0 ≤ min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k)) :=
        le_min zero_le_one (by positivity)
      have h1 : (1 / 8 : ℝ) * μ * min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k)) ≤
          (1 / 4 : ℝ) * max (μ - 2 * X ω) 0 * min 1 (z / (X ω + 1) ^ ((1 : ℝ) / k)) := by
        have hL : (1 / 8 : ℝ) * μ = (1 / 4 : ℝ) * (μ / 2) := by ring
        rw [hL]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hμ2 (by norm_num)) hmin_le hmin_nn
          (by positivity)
      exact h1.trans (hprog ω)
    set c := (1 / 8 : ℝ) * μ * min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k))
    have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
    have hEA : c * pmfProb p {ω | X ω ≤ 2 * m} ≤ pmfExpect p A := by
      rw [pmfProb_eq_expect, ← pmfExpect_smul]
      refine pmfExpect_mono p fun ω ↦ ?_
      by_cases hω : ω ∈ ({ω | X ω ≤ 2 * m} : Set Ω)
      · simp only [hω, ↓reduceIte, mul_one]; exact hE_lb ω hω
      · simp only [hω, ↓reduceIte, mul_zero]; exact hAnn ω
    have hhalf := mul_le_mul_of_nonneg_left hmarkov hc_nn
    have hc_half : c * (1 / 2 : ℝ) =
        (1 / 16 : ℝ) * μ * min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k)) := by
      dsimp only [c]; ring
    linarith [heq, hEA, hhalf, hc_half]
  by_cases hmin1 : 1 ≤ z / (2 * m + 1) ^ ((1 : ℝ) / k)
  · rw [min_eq_left hmin1, mul_one] at hm_prog
    have hmin : min μ (min (μ * z) ((μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤ μ := min_le_left _ _
    linarith
  · push Not at hmin1
    rw [min_eq_right hmin1.le] at hm_prog
    have hpow_pos : 0 < (2 * m + 1) ^ ((1 : ℝ) / k) := Real.rpow_pos_of_pos (by linarith) _
    by_cases hm1 : m ≤ 1
    · have h2m1_le3 : (2 * m + 1) ^ ((1 : ℝ) / k) ≤ 3 :=
        (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)).trans
          (rpow_inv_nat_le_self (by norm_num) hk)
      have hdiv_ge : z / 3 ≤ z / (2 * m + 1) ^ ((1 : ℝ) / k) :=
        div_le_div_of_nonneg_left hz.le hpow_pos h2m1_le3
      have h1 : (1 / 48 : ℝ) * (μ * z) ≤ m := by
        have hmul := mul_le_mul_of_nonneg_left hdiv_ge (by positivity : (0 : ℝ) ≤ (1 / 16) * μ)
        have hL : (1 / 16 : ℝ) * μ * (z / 3) = (1 / 48 : ℝ) * (μ * z) := by ring
        linarith
      have hmin : min μ (min (μ * z) ((μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤ μ * z :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith
    · push Not at hm1
      have h2m1_le3m : (2 * m + 1) ^ ((1 : ℝ) / k) ≤ 3 * m ^ ((1 : ℝ) / k) := by
        calc
          (2 * m + 1) ^ ((1 : ℝ) / k) ≤ (3 * m) ^ ((1 : ℝ) / k) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
          _ = (3 : ℝ) ^ ((1 : ℝ) / k) * m ^ ((1 : ℝ) / k) :=
            Real.mul_rpow (by norm_num) hm_pos.le
          _ ≤ 3 * m ^ ((1 : ℝ) / k) :=
            mul_le_mul_of_nonneg_right (rpow_inv_nat_le_self (by norm_num) hk) (by positivity)
      have hmpow_pos : 0 < m ^ ((1 : ℝ) / k) := Real.rpow_pos_of_pos hm_pos _
      have hdiv_ge : z / (3 * m ^ ((1 : ℝ) / k)) ≤ z / (2 * m + 1) ^ ((1 : ℝ) / k) :=
        div_le_div_of_nonneg_left hz.le hpow_pos h2m1_le3m
      have hbase : (1 / 48 : ℝ) * (μ * z) ≤ m ^ (((k : ℝ) + 1) / (k : ℝ)) := by
        have h1 : (1 / 16 : ℝ) * μ * (z / (3 * m ^ ((1 : ℝ) / k))) ≤ m :=
          (mul_le_mul_of_nonneg_left hdiv_ge (by positivity)).trans hm_prog
        have h2 := mul_le_mul_of_nonneg_right h1 hmpow_pos.le
        have hL : (1 / 16 : ℝ) * μ * (z / (3 * m ^ ((1 : ℝ) / k))) * m ^ ((1 : ℝ) / k) =
            (1 / 48 : ℝ) * (μ * z) := by field_simp; ring
        have hR : m * m ^ ((1 : ℝ) / k) = m ^ (((k : ℝ) + 1) / (k : ℝ)) := by
          conv_lhs => arg 1; rw [← Real.rpow_one m]
          rw [← Real.rpow_add hm_pos]
          congr 1; field_simp
        linarith
      have hpow_both := Real.rpow_le_rpow (by positivity) hbase
        (by positivity : (0 : ℝ) ≤ (k : ℝ) / ((k : ℝ) + 1))
      rw [← Real.rpow_mul hm_pos.le] at hpow_both
      have hexp : (((k : ℝ) + 1) / (k : ℝ)) * ((k : ℝ) / ((k : ℝ) + 1)) = 1 := by
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [hexp, Real.rpow_one, Real.mul_rpow (by norm_num) (by positivity)] at hpow_both
      have hc_ge : (1 / 48 : ℝ) ≤ (1 / 48 : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
        conv_lhs => rw [← Real.rpow_one (1 / 48 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          (div_le_one_of_le₀ (by linarith) (by positivity))
      have hmin : min μ (min (μ * z) ((μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤
          (μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hfinal : (1 / 48 : ℝ) * (μ * z) ^ ((k : ℝ) / ((k : ℝ) + 1)) ≤ m :=
        (mul_le_mul_of_nonneg_right hc_ge (by positivity)).trans hpow_both
      linarith

/-- Peeling the last step off `runStepState` on `N + 1` steps. -/
theorem or_runStepState_snoc {σ β : Type*} :
    ∀ {N : ℕ} (upd : Fin (N + 1) → σ → β → σ) (s₀ : σ) (τ : Fin (N + 1) → β),
      runStepState (β := fun _ ↦ β) upd s₀ τ =
        upd (Fin.last N)
          (runStepState (β := fun _ ↦ β) (fun i : Fin N ↦ upd i.castSucc) s₀ (fun i ↦ τ i.castSucc))
          (τ (Fin.last N))
  | 0, _, _, _ => by simp only [runStepState_succ, runStepState_zero]; rfl
  | N + 1, upd, s₀, τ => by
      rw [runStepState_succ]
      conv_rhs => rw [runStepState_succ]
      exact or_runStepState_snoc (fun i ↦ upd i.succ) (upd 0 s₀ (τ 0)) (fun i ↦ τ i.succ)

/-- Peeling the last step off `runStepSum` on `N + 1` steps. -/
theorem or_runStepSum_snoc {σ β : Type*} :
    ∀ {N : ℕ} (upd : Fin (N + 1) → σ → β → σ)
      (val : Fin (N + 1) → σ → β → ℝ) (s₀ : σ) (τ : Fin (N + 1) → β),
      runStepSum (β := fun _ ↦ β) upd val s₀ τ =
        runStepSum (β := fun _ ↦ β) (fun i : Fin N ↦ upd i.castSucc)
          (fun i : Fin N ↦ val i.castSucc) s₀ (fun i ↦ τ i.castSucc) +
        val (Fin.last N)
          (runStepState (β := fun _ ↦ β) (fun i : Fin N ↦ upd i.castSucc) s₀ (fun i ↦ τ i.castSucc))
          (τ (Fin.last N))
  | 0, _, _, _, _ => by
      simp only [runStepSum_succ, runStepSum_zero, runStepState_zero, zero_add, add_zero]; rfl
  | N + 1, upd, val, s₀, τ => by
      rw [runStepSum_succ]
      conv_rhs => rw [runStepSum_succ, runStepState_succ]
      rw [or_runStepSum_snoc (fun i ↦ upd i.succ) (fun i ↦ val i.succ) (upd 0 s₀ (τ 0))
        (fun i ↦ τ i.succ)]
      simp only [Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last]
      rw [add_assoc (val 0 s₀ (τ 0))]

/-- Peeling the last step off `runStepComp` on `N + 1` steps. -/
theorem or_runStepComp_snoc {σ β : Type*} [Fintype β] :
    ∀ {N : ℕ} (p : Fin (N + 1) → PMF β)
      (upd : Fin (N + 1) → σ → β → σ)
      (val : Fin (N + 1) → σ → β → ℝ) (s₀ : σ) (τ : Fin (N + 1) → β),
      runStepComp (β := fun _ ↦ β) p upd val s₀ τ =
        runStepComp (β := fun _ ↦ β) (fun i : Fin N ↦ p i.castSucc)
          (fun i : Fin N ↦ upd i.castSucc) (fun i : Fin N ↦ val i.castSucc) s₀
          (fun i ↦ τ i.castSucc) +
        pmfExpect (p (Fin.last N))
          (val (Fin.last N)
            (runStepState (β := fun _ ↦ β) (fun i : Fin N ↦ upd i.castSucc) s₀
              (fun i ↦ τ i.castSucc)))
  | 0, _, _, _, _, _ => by
      simp only [runStepComp_succ, runStepComp_zero, runStepState_zero, zero_add, add_zero]; rfl
  | N + 1, p, upd, val, s₀, τ => by
      rw [runStepComp_succ]
      conv_rhs => rw [runStepComp_succ, runStepState_succ]
      rw [or_runStepComp_snoc (fun i ↦ p i.succ) (fun i ↦ upd i.succ) (fun i ↦ val i.succ)
        (upd 0 s₀ (τ 0)) (fun i ↦ τ i.succ)]
      simp only [Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last]
      rw [add_assoc (pmfExpect (p 0) (val 0 s₀))]

/-- `runStepState` matches `orHighStateAt` at every prefix `m ≤ k * n`. -/
private lemma orHigh_runStepState_prefix {n k t T : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : OrHighTape n k t T) (m : ℕ) (hm : m ≤ k * n) :
    runStepState (fun i : Fin m ↦ orHighStepUpd hn G ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)
      (GreedyState.init n) (fun i : Fin m ↦ ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩) =
    orHighStateAt hn G ω m hm := by
  induction m with
  | zero => simp only [runStepState_zero, orHighStateAt_zero]
  | succ m ih =>
    rw [or_runStepState_snoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hm), orHighStateAt_succ]

/-! ### Part 1 & 2 (High-Budget `q ≥ n`): Progress, Expected Size, and `2/3`-Prob -/

/-- `runStepSum` of `orHighStepVal` equals the final matching size `(orHighStateAt ...).M.card`. -/
theorem orHighStepSum_eq_card {n k t T : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : OrHighTape n k t T) :
    runStepSum (orHighStepUpd hn G) (orHighStepVal hn G) (GreedyState.init n) ω =
      ((orHighStateAt hn G ω (k * n) le_rfl).M.card : ℝ) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ k * n),
      runStepSum (fun (i : Fin m) st x ↦ orHighStepUpd hn G ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ st x)
        (fun (i : Fin m) st x ↦ orHighStepVal hn G ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ st x)
        (GreedyState.init n) (fun i : Fin m ↦ ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩) =
      ((orHighStateAt hn G ω m hm).M.card : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [runStepSum_zero, orHighStateAt_zero, GreedyState.init_M, Finset.card_empty,
        Nat.cast_zero]
    | succ m ih =>
      intro hm
      rw [or_runStepSum_snoc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hm),
        orHigh_runStepState_prefix hn G ω m (Nat.le_of_succ_le hm),
        orHighStateAt_succ, orHighStepUpd_eq, orHighStepVal_eq]
      set st := orHighStateAt hn G ω m (Nat.le_of_succ_le hm)
      set u : Fin n := ⟨m % n, Nat.mod_lt m hn⟩
      set samps : Fin t → Option (Fin n) := fun i ↦ orSampleNbr G st.Rstart u (ω ⟨m, hm⟩ i)
      have hinv := orHighStateAt_inv hn G ω m (Nat.le_of_succ_le hm)
      dsimp only
      by_cases huL : u ∈ st.L
      · cases hfa : firstAvail st.R samps with
        | none =>
          simp only [huL, Option.isSome_none, Bool.false_eq_true, and_false, ↓reduceIte,
            add_zero]
          split_ifs <;> rfl
        | some v =>
          have hnotmem : (u, v) ∉ st.M := by
            intro hM
            have huM : u ∈ st.M.image Prod.fst := Finset.mem_image.mpr ⟨(u, v), hM, rfl⟩
            rw [hinv.2.1, Finset.mem_sdiff] at huL
            exact huL.2 huM
          simp only [huL, Option.isSome_some, and_self, ↓reduceIte]
          split_ifs <;> simp [Finset.card_insert_of_notMem hnotmem]
      · simp only [huL, false_and, ↓reduceIte, add_zero]
        split_ifs <;> rfl
  exact hgen (k * n) le_rfl

/-- `runStepComp` of `orHighStepVal` equals the sum of conditional expectations along
`orHighStateAt`. -/
theorem orHighStepComp_eq_sum {n k t T : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : OrHighTape n k t T) :
    runStepComp (fun _ : Fin (k * n) ↦ pi fun _ : Fin t ↦ samplerDist n T)
      (orHighStepUpd hn G) (orHighStepVal hn G) (GreedyState.init n) ω =
    ∑ j : Fin (k * n),
      pmfExpect (pi fun _ : Fin t ↦ samplerDist n T)
        (orHighStepVal hn G j (orHighStateAt hn G ω j.1 j.isLt.le)) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ k * n),
      runStepComp (fun _ : Fin m ↦ pi fun _ : Fin t ↦ samplerDist n T)
        (fun (i : Fin m) st x ↦ orHighStepUpd hn G ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ st x)
        (fun (i : Fin m) st x ↦ orHighStepVal hn G ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ st x)
        (GreedyState.init n) (fun i : Fin m ↦ ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩) =
      ∑ i : Fin m,
        pmfExpect (pi fun _ : Fin t ↦ samplerDist n T)
          (orHighStepVal hn G ⟨i.1, lt_of_lt_of_le i.isLt hm⟩
            (orHighStateAt hn G ω i.1 (le_trans i.isLt.le hm))) := by
    intro m
    induction m with
    | zero => intro _; simp only [runStepComp_zero, Finset.univ_eq_empty, Finset.sum_empty]
    | succ m ih =>
      intro hm
      rw [or_runStepComp_snoc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hm),
        orHigh_runStepState_prefix hn G ω m (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc]
      rfl
  exact hgen (k * n) le_rfl

/-- `orHighStateAt.M.card` is monotone non-decreasing, while `.L` and `.R` are antitone. -/
theorem orHighStateAt_mono {n k t T : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : OrHighTape n k t T) {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ k * n) (hm₂ : m₂ ≤ k * n) (hle : m₁ ≤ m₂) :
    (orHighStateAt hn G ω m₁ hm₁).M.card ≤ (orHighStateAt hn G ω m₂ hm₂).M.card ∧
    (orHighStateAt hn G ω m₂ hm₂).L ⊆ (orHighStateAt hn G ω m₁ hm₁).L ∧
    (orHighStateAt hn G ω m₂ hm₂).R ⊆ (orHighStateAt hn G ω m₁ hm₁).R := by
  induction m₂ with
  | zero =>
    have h0 : m₁ = 0 := by omega
    subst h0
    exact ⟨le_rfl, Finset.Subset.rfl, Finset.Subset.rfl⟩
  | succ m₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨le_rfl, Finset.Subset.rfl, Finset.Subset.rfl⟩
    · have hprev := ih (Nat.le_of_succ_le hm₂) (Nat.le_of_lt_succ hlt)
      rw [orHighStateAt_succ, orHighStepUpd_eq]
      dsimp only
      set st := orHighStateAt hn G ω m₂ (Nat.le_of_succ_le hm₂)
      set u : Fin n := ⟨m₂ % n, Nat.mod_lt m₂ hn⟩
      set samps : Fin t → Option (Fin n) := fun i ↦ orSampleNbr G st.Rstart u (ω ⟨m₂, hm₂⟩ i)
      set st' : GreedyState n :=
        if u ∈ st.L then
          match firstAvail st.R samps with
          | some v => ⟨insert (u, v) st.M, st.L.erase u, st.R.erase v, st.Rstart⟩
          | none => st
        else st
      have hst' : st.M.card ≤ st'.M.card ∧ st'.L ⊆ st.L ∧ st'.R ⊆ st.R := by
        dsimp only [st']
        by_cases huL : u ∈ st.L
        · simp only [huL, ↓reduceIte]
          cases firstAvail st.R samps with
          | none => exact ⟨le_rfl, Finset.Subset.rfl, Finset.Subset.rfl⟩
          | some v =>
            exact ⟨Finset.card_le_card (Finset.subset_insert _ _),
              Finset.erase_subset _ _, Finset.erase_subset _ _⟩
        · simp only [huL, ↓reduceIte]
          exact ⟨le_rfl, Finset.Subset.rfl, Finset.Subset.rfl⟩
      by_cases hmod : (m₂ + 1) % n = 0
      · simp only [hmod, ↓reduceIte]
        exact ⟨hprev.1.trans hst'.1, hst'.2.1.trans hprev.2.1, hst'.2.2.trans hprev.2.2⟩
      · simp only [hmod, ↓reduceIte]
        exact ⟨hprev.1.trans hst'.1, hst'.2.1.trans hprev.2.1, hst'.2.2.trans hprev.2.2⟩

/-- Within round `r`, `Rstart` stays fixed to the round-start right set
`(orHighStateAt (r * n)).R`. -/
theorem orHighStateAt_Rstart_eq {n k t T : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : OrHighTape n k t T) (r : Fin k) (u : Fin n) :
    (orHighStateAt hn G ω (r.1 * n + u.1) (by nlinarith [r.isLt, u.isLt])).Rstart =
      (orHighStateAt hn G ω (r.1 * n) (by nlinarith [r.isLt])).R := by
  rcases u with ⟨m, hm⟩
  induction m with
  | zero =>
    simpa using (orHighStateAt_inv hn G ω (r.1 * n) (by nlinarith [r.isLt])).2.2.2.2
      (Nat.mul_mod_left r.1 n)
  | succ m ih =>
    have hprev := ih (by omega)
    have heq : orHighStateAt hn G ω (r.1 * n + (m + 1)) (by nlinarith [r.isLt, hm]) =
        orHighStateAt hn G ω ((r.1 * n + m) + 1) (by nlinarith [r.isLt, hm]) := by congr 1
    rw [heq, orHighStateAt_succ, orHighStepUpd_eq]
    have hmod : (r.1 * n + m + 1) % n ≠ 0 := by
      rw [show r.1 * n + m + 1 = r.1 * n + (m + 1) by omega, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hm]
      omega
    dsimp only
    simp only [hmod, ↓reduceIte]
    split_ifs
    · cases firstAvail _ _ <;> exact hprev
    · exact hprev

/-- Pathwise progress inequality for the high-budget Demand-OR greedy algorithm with `δ = 1/16`
(`or-query-ub.tex:176-186`):
`A(ω) ≥ (1 / 4) * max (μ - 2 |M|) 0 * min 1 (k * s / (|M| + 1)^{1/k})`. -/
theorem orHigh_progress {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hnq : n ≤ q)
    (G : BipartiteGraph n) (ω : OrHighTape n k (q / n) (samplerTrials (1 / 16 : ℝ))) :
    let t := q / n
    let T := samplerTrials (1 / 16 : ℝ)
    let X : ℝ := ((orHighStateAt hn G ω (k * n) le_rfl).M.card : ℝ)
    let μ : ℝ := (maxMatchingSize G : ℝ)
    let s : ℝ := (q : ℝ) / (n : ℝ)
    (1 / 4 : ℝ) * max (μ - 2 * X) 0 * min 1 ((k : ℝ) * s / (X + 1) ^ ((1 : ℝ) / k)) ≤
      runStepComp (fun _ : Fin (k * n) ↦ pi fun _ : Fin t ↦ samplerDist n T)
        (orHighStepUpd hn G) (orHighStepVal hn G) (GreedyState.init n) ω := by
  classical
  dsimp only
  let t := q / n
  let T := samplerTrials (1 / 16 : ℝ)
  let stFin := orHighStateAt hn G ω (k * n) le_rfl
  let X : ℝ := (stFin.M.card : ℝ)
  let μ : ℝ := (maxMatchingSize G : ℝ)
  let s : ℝ := (q : ℝ) / (n : ℝ)
  have ht1 : 1 ≤ t := Nat.div_pos hnq hn
  have hT_ge : 8 * Real.log (1 / (1 / 16 : ℝ)) ≤ (T : ℝ) := eight_mul_log_le_samplerTrials _
  have h1e : (3 / 5 : ℝ) ≤ 1 - (Real.exp 1)⁻¹ := by
    have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv : (Real.exp 1)⁻¹ ≤ 2 / 5 := by
      rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]; linarith
    linarith
  have ht_ge_half : s / 2 ≤ (t : ℝ) := by
    have hdiv : q < n * (t + 1) := by
      have h1 := Nat.div_add_mod q n
      have h2 := Nat.mod_lt q hn
      dsimp only [t]; nlinarith
    have hle : q ≤ 2 * n * t := by nlinarith
    have hle_r : (q : ℝ) ≤ 2 * (n : ℝ) * (t : ℝ) := by exact_mod_cast hle
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    dsimp only [s]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
    linarith
  have hs_nn : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hX1_pos : 0 < X + 1 := by
    have : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    linarith
  rw [orHighStepComp_eq_sum]
  -- Reindex `∑ j : Fin (k * n)` as `∑ u : Fin n, ∑ r : Fin k`.
  let e : Fin k × Fin n ≃ Fin (k * n) :=
    { toFun := fun p ↦ ⟨p.1.1 * n + p.2.1, by nlinarith [p.1.isLt, p.2.isLt]⟩
      invFun := fun j ↦ (⟨j.1 / n, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ j.isLt)⟩,
        ⟨j.1 % n, Nat.mod_lt j.1 hn⟩)
      left_inv := fun ⟨r, u⟩ ↦ by
        ext
        · dsimp only
          rw [mul_comm r.1 n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt u.isLt]; omega
        · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
      right_inv := fun j ↦ by
        ext; dsimp only; rw [Nat.mul_comm (j.1 / n) n]; exact Nat.div_add_mod j.1 n }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  -- Pick a maximum matching `Mstar` and restrict to surviving vertices `U_surv`.
  obtain ⟨Mstar, hMstar_max, hMstar_card⟩ := exists_isMaxMatching G
  have hMstar : IsMatching G Mstar := hMstar_max.1
  have hinvFin := orHighStateAt_inv hn G ω (k * n) le_rfl
  let Usurv : Finset (Fin n) :=
    (Mstar.filter fun e' ↦ e'.1 ∈ stFin.L ∧ e'.2 ∈ stFin.R).image Prod.fst
  have hUsurv_card : max (μ - 2 * X) 0 ≤ (Usurv.card : ℝ) := by
    have hinj : (Usurv.card : ℝ) =
        ((Mstar.filter fun e' ↦ e'.1 ∈ stFin.L ∧ e'.2 ∈ stFin.R).card : ℝ) := by
      exact_mod_cast Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq ↦
        Prod.ext heq (hMstar.2.1 e₁.1 e₁.2 e₂.2 (Finset.mem_filter.mp h₁).1
          (heq ▸ (Finset.mem_filter.mp h₂).1))
    rw [hinj]
    have hsurv := card_surviving_opt_edges hinvFin.1 hMstar
    have hfilt_eq : (Mstar.filter fun e' ↦ e'.1 ∈ stFin.L ∧ e'.2 ∈ stFin.R) =
        (Mstar.filter fun e' ↦
          e'.1 ∉ stFin.M.image Prod.fst ∧ e'.2 ∉ stFin.M.image Prod.snd) := by
      have hLfin : stFin.L = Finset.univ \ stFin.M.image Prod.fst := hinvFin.2.1
      have hRfin : stFin.R = Finset.univ \ stFin.M.image Prod.snd := hinvFin.2.2.1
      ext e'
      simp only [Finset.mem_filter, hLfin, hRfin, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rw [hfilt_eq]
    rw [hMstar_card] at hsurv
    have hsub : μ - 2 * X ≤
        ((Mstar.filter fun e' ↦
          e'.1 ∉ stFin.M.image Prod.fst ∧ e'.2 ∉ stFin.M.image Prod.snd).card : ℝ) := by
      dsimp only [μ, X]
      have hcast : (maxMatchingSize G : ℝ) ≤
          ((Mstar.filter fun e' ↦
            e'.1 ∉ stFin.M.image Prod.fst ∧ e'.2 ∉ stFin.M.image Prod.snd).card : ℝ) +
          2 * (stFin.M.card : ℝ) := by exact_mod_cast hsurv
      linarith
    exact max_le hsub (Nat.cast_nonneg _)
  -- For each `u ∈ Usurv`, bound `∑ r : Fin k, E[orHighStepVal (e (r, u))]`.
  have hvert : ∀ u ∈ Usurv,
      (1 / 4 : ℝ) * min 1 ((k : ℝ) * s / (X + 1) ^ ((1 : ℝ) / k)) ≤
        ∑ r : Fin k, pmfExpect (pi fun _ : Fin t ↦ samplerDist n T)
          (orHighStepVal hn G (e (r, u))
            (orHighStateAt hn G ω (e (r, u)).1 (e (r, u)).isLt.le)) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨⟨u', v⟩, huv, rfl⟩
    rcases Finset.mem_filter.mp huv with ⟨huvM, huLfin, hvRfin⟩
    have huvG : G (u', v) = true := hMstar.1 (u', v) huvM
    let Rof : Fin (k + 1) → Finset (Fin n) := fun r ↦
      (orHighStateAt hn G ω (r.1 * n) (by nlinarith [r.isLt])).R
    let deg : Fin (k + 1) → ℕ := fun r ↦ (leftNeighborsIn G (Rof r) u').card
    have hdeg_pos : ∀ r : Fin (k + 1), 1 ≤ deg r := fun r ↦ by
      have hvR : v ∈ Rof r :=
        (orHighStateAt_mono hn G ω (by nlinarith [r.isLt]) le_rfl (by nlinarith [r.isLt])).2.2
          hvRfin
      exact Finset.card_pos.mpr ⟨v, mem_leftNeighborsIn.mpr ⟨hvR, huvG⟩⟩
    have hdeg_anti : ∀ r : Fin k, deg r.succ ≤ deg r.castSucc := fun r ↦
      Finset.card_le_card fun w hw ↦
        mem_leftNeighborsIn.mpr ⟨(orHighStateAt_mono hn G ω
          (by simp only [Fin.val_castSucc]; nlinarith [r.isLt])
          (by simp only [Fin.val_succ]; nlinarith [r.isLt])
          (by simp only [Fin.val_castSucc, Fin.val_succ]; nlinarith)).2.2
          (mem_leftNeighborsIn.mp hw).1,
          (mem_leftNeighborsIn.mp hw).2⟩
    have hdeg_ratio : (deg 0 : ℝ) / (deg (Fin.last k) : ℝ) ≤ X + 1 := by
      have hsub : leftNeighborsIn G (Rof 0) u' \ leftNeighborsIn G (Rof (Fin.last k)) u' ⊆
          stFin.M.image Prod.snd := by
        intro w hw
        rcases Finset.mem_sdiff.mp hw with ⟨hw0, hwK⟩
        have hwG := (mem_leftNeighborsIn.mp hw0).2
        have hwnotR : w ∉ Rof (Fin.last k) := fun hwR ↦ hwK (mem_leftNeighborsIn.mpr ⟨hwR, hwG⟩)
        have hRlast : Rof (Fin.last k) = stFin.R := by dsimp only [Rof, stFin]; rfl
        rw [hRlast, hinvFin.2.2.1, Finset.mem_sdiff] at hwnotR
        push Not at hwnotR
        exact hwnotR (Finset.mem_univ w)
      have hcard_diff : deg 0 ≤ deg (Fin.last k) + stFin.M.card := by
        have h1 : (leftNeighborsIn G (Rof 0) u' \ leftNeighborsIn G (Rof (Fin.last k)) u').card ≤
            stFin.M.card :=
          (Finset.card_le_card hsub).trans Finset.card_image_le
        have hsub2 : leftNeighborsIn G (Rof (Fin.last k)) u' ⊆ leftNeighborsIn G (Rof 0) u' :=
          fun w hw ↦ mem_leftNeighborsIn.mpr ⟨(orHighStateAt_mono hn G ω
            (by simp) le_rfl (by simp)).2.2 (mem_leftNeighborsIn.mp hw).1,
            (mem_leftNeighborsIn.mp hw).2⟩
        have h2 := Finset.card_sdiff_add_card_eq_card hsub2
        dsimp only [deg]; omega
      have hdk_pos : (0 : ℝ) < (deg (Fin.last k) : ℝ) := by exact_mod_cast hdeg_pos (Fin.last k)
      have hdk_ge1 : (1 : ℝ) ≤ (deg (Fin.last k) : ℝ) := by exact_mod_cast hdeg_pos (Fin.last k)
      rw [div_le_iff₀ hdk_pos]
      have hcast : (deg 0 : ℝ) ≤ (deg (Fin.last k) : ℝ) + X := by
        dsimp only [X]; exact_mod_cast hcard_diff
      nlinarith [Nat.cast_nonneg (α := ℝ) stFin.M.card]
    let fr : Fin k → ℝ := fun r ↦ (deg r.succ : ℝ) / (deg r.castSucc : ℝ)
    have hfr_pos : ∀ r : Fin k, 0 < fr r := fun r ↦
      div_pos (by exact_mod_cast hdeg_pos r.succ) (by exact_mod_cast hdeg_pos r.castSucc)
    have hprod_fr : ∏ r : Fin k, fr r = (deg (Fin.last k) : ℝ) / (deg 0 : ℝ) := by
      have htele : ∀ m : ℕ, (hm : m ≤ k) →
          ∏ r : Fin m, ((deg ⟨r.1 + 1, by omega⟩ : ℝ) / (deg ⟨r.1, by omega⟩ : ℝ)) =
            (deg ⟨m, by omega⟩ : ℝ) / (deg ⟨0, by omega⟩ : ℝ) := by
        intro m
        induction m with
        | zero =>
          intro _
          have h0pos : (deg ⟨0, by omega⟩ : ℝ) ≠ 0 :=
            ne_of_gt (by exact_mod_cast hdeg_pos ⟨0, by omega⟩)
          rw [Fin.prod_univ_zero]
          exact (div_self h0pos).symm
        | succ m ihm =>
          intro hm
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ihm (by omega)]
          have hmpos : (deg ⟨m, by omega⟩ : ℝ) ≠ 0 :=
            ne_of_gt (by exact_mod_cast hdeg_pos ⟨m, by omega⟩)
          field_simp
      exact htele k le_rfl
    have hsum_fr : (k : ℝ) / (X + 1) ^ ((1 : ℝ) / k) ≤ ∑ r : Fin k, fr r := by
      refine sum_availability_ge hk (Nat.cast_nonneg _) fr (fun r ↦ (hfr_pos r).le) ?_
      rw [hprod_fr]
      have h0pos : (0 : ℝ) < (deg 0 : ℝ) := by exact_mod_cast hdeg_pos 0
      have hkpos : (0 : ℝ) < (deg (Fin.last k) : ℝ) := by exact_mod_cast hdeg_pos (Fin.last k)
      rw [div_le_div_iff₀ hX1_pos h0pos, one_mul]
      have hmul : (deg 0 : ℝ) ≤ (X + 1) * (deg (Fin.last k) : ℝ) :=
        (div_le_iff₀ hkpos).mp hdeg_ratio
      dsimp only [X] at hmul
      linarith
    -- Lower-bound each round's conditional step probability by `(1/4) min 1 (s * fr r)`.
    have hround_lb : ∀ r : Fin k, (1 / 4 : ℝ) * min 1 (s * fr r) ≤
        pmfExpect (pi fun _ : Fin t ↦ samplerDist n T)
          (orHighStepVal hn G (e (r, u'))
            (orHighStateAt hn G ω (e (r, u')).1 (e (r, u')).isLt.le)) := by
      intro r
      set st := orHighStateAt hn G ω (e (r, u')).1 (e (r, u')).isLt.le
      have hmod : (e (r, u')).1 % n = u'.1 := by
        dsimp only [e, Equiv.coe_fn_mk]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u'.isLt]
      have hu_eq : (⟨(e (r, u')).1 % n, Nat.mod_lt (e (r, u')).1 hn⟩ : Fin n) = u' := Fin.ext hmod
      have huL : u' ∈ st.L :=
        (orHighStateAt_mono hn G ω (e (r, u')).isLt.le le_rfl (e (r, u')).isLt.le).2.1 huLfin
      have hRs : st.Rstart = Rof r.castSucc := orHighStateAt_Rstart_eq hn G ω r u'
      have hRsub : Rof r.succ ⊆ st.R :=
        (orHighStateAt_mono hn G ω (e (r, u')).isLt.le
          (by simp only [Fin.val_succ]; nlinarith [r.isLt])
          (by dsimp only [e, Equiv.coe_fn_mk]; simp only [Fin.val_succ]; nlinarith [u'.isLt])).2.2
      have hne_Rs : (leftNeighborsIn G st.Rstart u').Nonempty := by
        rw [hRs]; exact Finset.card_pos.mp (hdeg_pos r.castSucc)
      have hexp_eq_prob : pmfExpect (pi fun _ : Fin t ↦ samplerDist n T)
          (orHighStepVal hn G (e (r, u')) st) =
          pmfProb (pi fun _ : Fin t ↦ samplerDist n T)
            {ωs | ∃ i : Fin t, ∃ w ∈ st.R, orSampleNbr G st.Rstart u' (ωs i) = some w} := by
        rw [pmfProb_eq_expect]
        refine pmfExpect_congr_fun _ fun ωs ↦ ?_
        rw [orHighStepVal_eq]
        dsimp only
        simp only [hu_eq, huL, true_and, firstAvail_isSome_iff, Set.mem_ofPred_eq]
      rw [hexp_eq_prob]
      have hprob_ge := prob_exists_orSampleNbr_mem_ge (t := t) G st.Rstart st.R u' hne_Rs
        (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num) hT_ge
      set f_act : ℝ := ((leftNeighborsIn G st.Rstart u' ∩ st.R).card : ℝ) /
        ((leftNeighborsIn G st.Rstart u').card : ℝ)
      have hf_ge : fr r ≤ f_act := by
        dsimp only [fr, f_act, deg]
        rw [hRs]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact_mod_cast Finset.card_le_card (s := leftNeighborsIn G (Rof r.succ) u')
          (t := leftNeighborsIn G (Rof r.castSucc) u' ∩ st.R) fun w hw ↦ by
            have hw1 := mem_leftNeighborsIn.mp hw
            have hwRs : w ∈ Rof r.castSucc :=
              (orHighStateAt_mono hn G ω
                (by simp only [Fin.val_castSucc]; nlinarith [r.isLt])
                (by simp only [Fin.val_succ]; nlinarith [r.isLt])
                (by simp only [Fin.val_castSucc, Fin.val_succ]; nlinarith)).2.2 hw1.1
            exact Finset.mem_inter.mpr ⟨mem_leftNeighborsIn.mpr ⟨hwRs, hw1.2⟩, hRsub hw1.1⟩
      have hf_le1 : f_act ≤ 1 := by
        dsimp only [f_act]
        have hpos : (0 : ℝ) < ((leftNeighborsIn G st.Rstart u').card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hne_Rs
        rw [div_le_one hpos]
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      have h15f_Icc : (15 / 16 : ℝ) * f_act ∈ Set.Icc (0 : ℝ) 1 := by
        have hnn : 0 ≤ f_act := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        exact ⟨by linarith, by linarith⟩
      have hstep1 := one_sub_pow_ge_one_sub_inv_exp_mul_min h15f_Icc.1 h15f_Icc.2 ht1
      have hmin_ge : (1 / 4 : ℝ) * min 1 (s * fr r) ≤
          (1 - (Real.exp 1)⁻¹) * min 1 ((t : ℝ) * ((15 / 16 : ℝ) * f_act)) := by
        have hinner : (15 / 32 : ℝ) * min 1 (s * fr r) ≤
            min 1 ((t : ℝ) * ((15 / 16 : ℝ) * f_act)) := by
          refine le_min ?_ ?_
          · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans (by norm_num)
          · have h1 : (15 / 32 : ℝ) * min 1 (s * fr r) ≤ (15 / 32 : ℝ) * (s * fr r) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
            have h2 : (15 / 32 : ℝ) * (s * fr r) ≤ (t : ℝ) * ((15 / 16 : ℝ) * f_act) := by
              have ha : (s / 2) * fr r ≤ (t : ℝ) * f_act :=
                mul_le_mul ht_ge_half hf_ge (hfr_pos r).le (Nat.cast_nonneg _)
              linarith
            linarith
        have hmin_nn : 0 ≤ min 1 (s * fr r) :=
          le_min zero_le_one (mul_nonneg hs_nn (hfr_pos r).le)
        have h0 : (1 / 4 : ℝ) * min 1 (s * fr r) ≤
            (3 / 5 : ℝ) * ((15 / 32 : ℝ) * min 1 (s * fr r)) := by linarith
        have h1 := mul_le_mul h1e hinner (mul_nonneg (by norm_num) hmin_nn) (by linarith)
        exact h0.trans h1
      have hnorm : (1 - (1 / 16 : ℝ)) * f_act = (15 / 16 : ℝ) * f_act := by ring
      have hstep2 : 1 - (1 - (15 / 16 : ℝ) * f_act) ^ t ≤
          pmfProb (pi fun _ : Fin t ↦ samplerDist n T)
            {ωs | ∃ i : Fin t, ∃ w ∈ st.R, orSampleNbr G st.Rstart u' (ωs i) = some w} := by
        dsimp only [f_act] at hnorm ⊢
        rwa [← hnorm]
      exact hmin_ge.trans (hstep1.trans hstep2)
    calc
      (1 / 4 : ℝ) * min 1 ((k : ℝ) * s / (X + 1) ^ ((1 : ℝ) / k))
          ≤ (1 / 4 : ℝ) * min 1 (∑ r : Fin k, s * fr r) := by
            refine mul_le_mul_of_nonneg_left (min_le_min_left 1 ?_) (by norm_num)
            rw [← Finset.mul_sum]
            have h1 := mul_le_mul_of_nonneg_left hsum_fr hs_nn
            have hL : s * ((k : ℝ) / (X + 1) ^ ((1 : ℝ) / k)) =
                (k : ℝ) * s / (X + 1) ^ ((1 : ℝ) / k) := by ring
            linarith
      _ ≤ (1 / 4 : ℝ) * ∑ r : Fin k, min 1 (s * fr r) :=
            mul_le_mul_of_nonneg_left
              (min_one_sum_le_sum_min_one _ _ fun r _ ↦ mul_nonneg hs_nn (hfr_pos r).le)
              (by norm_num)
      _ = ∑ r : Fin k, (1 / 4 : ℝ) * min 1 (s * fr r) := Finset.mul_sum _ _ _
      _ ≤ ∑ r : Fin k, pmfExpect (pi fun _ : Fin t ↦ samplerDist n T)
            (orHighStepVal hn G (e (r, u'))
              (orHighStateAt hn G ω (e (r, u')).1 (e (r, u')).isLt.le)) :=
            Finset.sum_le_sum fun r _ ↦ hround_lb r
  -- Sum over `u ∈ Usurv ⊆ Finset.univ`.
  have hterm_nn : ∀ u : Fin n,
      0 ≤ ∑ r : Fin k, pmfExpect (pi fun _ : Fin t ↦ samplerDist n T)
        (orHighStepVal hn G (e (r, u)) (orHighStateAt hn G ω (e (r, u)).1 (e (r, u)).isLt.le)) :=
    fun u ↦ Finset.sum_nonneg fun r _ ↦ pmfExpect_nonneg _ fun x ↦ by
      rw [orHighStepVal_eq]; dsimp only; split_ifs <;> norm_num
  have hmin_global_nn : 0 ≤ min 1 ((k : ℝ) * s / (X + 1) ^ ((1 : ℝ) / k)) :=
    le_min zero_le_one
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hs_nn) (Real.rpow_nonneg hX1_pos.le _))
  calc
    (1 / 4 : ℝ) * max (μ - 2 * X) 0 * min 1 ((k : ℝ) * s / (X + 1) ^ ((1 : ℝ) / k))
        ≤ (1 / 4 : ℝ) * (Usurv.card : ℝ) * min 1 ((k : ℝ) * s / (X + 1) ^ ((1 : ℝ) / k)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hUsurv_card (by norm_num))
            hmin_global_nn
    _ = ∑ _u ∈ Usurv, (1 / 4 : ℝ) * min 1 ((k : ℝ) * s / (X + 1) ^ ((1 : ℝ) / k)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ u ∈ Usurv, ∑ r : Fin k, pmfExpect (pi fun _ : Fin t ↦ samplerDist n T)
          (orHighStepVal hn G (e (r, u)) (orHighStateAt hn G ω (e (r, u)).1 (e (r, u)).isLt.le)) :=
          Finset.sum_le_sum hvert
    _ ≤ ∑ u : Fin n, ∑ r : Fin k, pmfExpect (pi fun _ : Fin t ↦ samplerDist n T)
          (orHighStepVal hn G (e (r, u)) (orHighStateAt hn G ω (e (r, u)).1 (e (r, u)).isLt.le)) :=
          Finset.sum_le_univ_sum_of_nonneg hterm_nn

/-- High-budget (`q ≥ n`) expected-size & `2/3`-probability guarantee for Demand-OR greedy
(`δ = 1 / 16`, `O(q log² n)` queries/round). -/
theorem demand_or_high_guarantees {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hnq : n ≤ q)
    (G : BipartiteGraph n) :
    let t := q / n
    let T := samplerTrials (1 / 16 : ℝ)
    let alg := orGreedyHigh (n := n) (k := k) (t := t) (T := T) hn
    let α : ℝ := max 1 ((n : ℝ) / (((k : ℝ) * (q : ℝ)) ^ ((k : ℝ) / (k + 1 : ℝ))))
    (maxMatchingSize G : ℝ) ≤ 48 * α * alg.expectedMatchingSize G ∧
    (2 / 3 : ℝ) ≤ alg.probMatchingGe G ((maxMatchingSize G : ℝ) / (96 * α)) := by
  classical
  set t := q / n
  set T := samplerTrials (1 / 16 : ℝ)
  set alg := orGreedyHigh (n := n) (k := k) (t := t) (T := T) hn
  set μ : ℝ := (maxMatchingSize G : ℝ)
  set s : ℝ := (q : ℝ) / (n : ℝ)
  set z : ℝ := (k : ℝ) * s
  set α : ℝ := max 1 ((n : ℝ) / (((k : ℝ) * (q : ℝ)) ^ ((k : ℝ) / (k + 1 : ℝ))))
  have hq1 : 1 ≤ q := hn.trans hnq
  have ht1 : 1 ≤ t := Nat.div_pos hnq hn
  have hα_eq : α = max 1 ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) /
      (z ^ ((k : ℝ) / (k + 1 : ℝ)))) := by
    dsimp only [α, z, s]
    rw [approx_ratio_form_eq hn hk hq1]
  set p := fun _ : Fin (k * n) ↦ pi fun _ : Fin t ↦ samplerDist n T
  set X : OrHighTape n k t T → ℝ :=
    runStepSum (orHighStepUpd hn G) (orHighStepVal hn G) (GreedyState.init n)
  set A : OrHighTape n k t T → ℝ :=
    runStepComp p (orHighStepUpd hn G) (orHighStepVal hn G) (GreedyState.init n)
  have hX_eq : ∀ ω, X ω = ((orHighStateAt hn G ω (k * n) le_rfl).M.card : ℝ) :=
    orHighStepSum_eq_card hn G
  have heval_eq : ∀ ω, (validMatchingSize G ((alg.alg ω).eval G) : ℝ) = X ω := fun ω ↦ by
    dsimp only [alg]
    rw [orGreedyHigh_alg, DetDemandORAlg.eval_map]
    have h0 : GreedyState.init n = orHighStateAt hn G ω (0 * n) (by omega) := by
      simp [orHighStateAt_zero]
    rw [h0, orHighDetAlgCore_eval_eq hn G ω k 0 (Nat.zero_add k)]
    have hst : orHighStateAt hn G ω ((0 + k) * n) (by simp) =
        orHighStateAt hn G ω (k * n) le_rfl := by congr 1; ring
    rw [hst, validMatchingSize_eq_card (orHighStateAt_inv hn G ω (k * n) le_rfl).1, hX_eq ω]
  have hprog : ∀ ω,
      (1 / 4 : ℝ) * max (μ - 2 * X ω) 0 * min 1 (z / (X ω + 1) ^ ((1 : ℝ) / k)) ≤ A ω := fun ω ↦ by
    have h := orHigh_progress hn hk hnq G ω
    rwa [← hX_eq ω] at h
  have hXnn : ∀ ω, 0 ≤ X ω := fun ω ↦ by rw [hX_eq ω]; exact Nat.cast_nonneg _
  have hAnn : ∀ ω, 0 ≤ A ω := fun ω ↦
    le_trans (mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _))
      (le_min zero_le_one (by have := hXnn ω; positivity))) (hprog ω)
  have hμn : μ ≤ (n : ℝ) := by dsimp only [μ]; exact_mod_cast maxMatchingSize_le_n G
  constructor
  · -- Part 1: Expected-size guarantee.
    have hexp_eq : alg.expectedMatchingSize G = pmfExpect (pi p) X := by
      rw [RandDemandORAlg.expectedMatchingSize_eq]
      dsimp only [alg]
      rw [orGreedyHigh_dist]
      exact pmfExpect_congr_fun _ heval_eq
    rw [hexp_eq, hα_eq]
    have hmin_le := or_expected_size_of_progress (pi p) X A hk (Nat.cast_nonneg _) (by positivity)
      hXnn hAnn (pmfExpect_runStepSum_eq_comp p _ _ _) hprog
    exact approx_factor_of_expected_size hn hk hq1 (Nat.cast_nonneg _) hμn hmin_le
  · -- Part 2: `2/3`-probability guarantee.
    set B : ℝ := μ / (96 * α)
    have hα_ge1 : 1 ≤ α := le_max_left _ _
    have hB_le_min :
        B ≤ (1 / 96 : ℝ) * min μ (min (μ * z) ((μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)))) := by
      -- Directly from `approx_factor_of_expected_size` applied to `m := (1/48) * min ...`!
      set M0 := min μ (min (μ * z) ((μ * z) ^ ((k : ℝ) / (k + 1 : ℝ))))
      have h1 := approx_factor_of_expected_size hn hk hq1 (Nat.cast_nonneg _) hμn
        (m := (1 / 48 : ℝ) * M0) le_rfl
      dsimp only at h1
      rw [← hα_eq] at h1
      dsimp only [B]
      rw [div_le_iff₀ (by positivity : 0 < 96 * α)]
      have hL : (1 / 96 : ℝ) * M0 * (96 * α) = 48 * α * ((1 / 48 : ℝ) * M0) := by ring
      have hM0_nn : 0 ≤ M0 := by dsimp only [M0]; positivity
      nlinarith
    have hprob_eq : alg.probMatchingGe G B = 1 - pmfProb (pi p) {ω | X ω < B} := by
      rw [RandDemandORAlg.probMatchingGe_eq]
      dsimp only [alg]
      rw [orGreedyHigh_dist]
      have hcomp := pmfProb_compl (pi p) {ω | X ω < B}
      have hset : ({ω : OrHighTape n k t T | X ω < B})ᶜ =
          {ω | B ≤ (validMatchingSize G (((orGreedyHigh hn).alg ω).eval G) : ℝ)} := by
        ext ω
        have hev : (validMatchingSize G (((orGreedyHigh hn).alg ω).eval G) : ℝ) = X ω := heval_eq ω
        simp [hev, not_lt]
      rw [hset] at hcomp
      linarith
    rw [hprob_eq]
    suffices hfail : pmfProb (pi p) {ω | X ω < B} ≤ 1 / 3 by linarith
    by_cases hB0 : B ≤ 0
    · have hemp : {ω : OrHighTape n k t T | X ω < B} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact hB0.trans (hXnn ω)
      rw [hemp, pmfProb_empty]; norm_num
    push Not at hB0
    by_cases hB1 : 1 ≤ B
    · -- Case `B ≥ 1`: MGF bound with `λ = 1`, showing `-X + (1 - e⁻¹) A ≥ 2` on `{X < B}`.
      have hmgf := pmfExpect_exp_neg_runStepSum_le_one p (orHighStepUpd hn G) (orHighStepVal hn G)
        (fun j st x ↦ by rw [orHighStepVal_eq]; dsimp only; split_ifs <;> simp)
        (GreedyState.init n) 1
      have hmgf' : pmfExpect (pi p) (fun ω ↦ Real.exp (-X ω + (1 - Real.exp (-1)) * A ω)) ≤ 1 := by
        simpa [X, A, neg_one_mul] using hmgf
      refine (pmfProb_le_exp_neg_of_mgf (pi p) X A hmgf' (c := 2) (E := {ω | X ω < B}) ?_).trans ?_
      · intro ω hω
        have hXlt : X ω < B := hω
        have hB_le_μ : B ≤ μ / 96 := by
          have h1 := hB_le_min.trans
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0 : ℝ) ≤ 1 / 96))
          linarith
        have hμ2 : μ / 2 ≤ max (μ - 2 * X ω) 0 := le_max_of_le_left (by linarith)
        have hA_ge : 6 * B ≤ A ω := by
          have h1 : (1 / 8 : ℝ) * μ * min 1 (z / (B + 1) ^ ((1 : ℝ) / k)) ≤ A ω := by
            have hpow : (X ω + 1) ^ ((1 : ℝ) / k) ≤ (B + 1) ^ ((1 : ℝ) / k) :=
              Real.rpow_le_rpow (by linarith [hXnn ω]) (by linarith) (by positivity)
            have hdiv : z / (B + 1) ^ ((1 : ℝ) / k) ≤ z / (X ω + 1) ^ ((1 : ℝ) / k) :=
              div_le_div_of_nonneg_left (by positivity)
                (Real.rpow_pos_of_pos (by linarith [hXnn ω]) _) hpow
            have hmin := min_le_min_left 1 hdiv
            have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hμ2 (by norm_num : (0 : ℝ) ≤ 1 / 4))
              hmin (le_min zero_le_one (by positivity)) (by positivity)
            have hL : (1 / 4 : ℝ) * (μ / 2) = (1 / 8 : ℝ) * μ := by ring
            rw [hL] at hmul
            exact hmul.trans (hprog ω)
          refine le_trans ?_ h1
          by_cases hmin1 : 1 ≤ z / (B + 1) ^ ((1 : ℝ) / k)
          · rw [min_eq_left hmin1, mul_one]; linarith
          · push Not at hmin1
            rw [min_eq_right hmin1.le]
            have hpow2 : (B + 1) ^ ((1 : ℝ) / k) ≤ 2 * B ^ ((1 : ℝ) / k) := by
              calc
                (B + 1) ^ ((1 : ℝ) / k) ≤ (2 * B) ^ ((1 : ℝ) / k) :=
                  Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
                _ = (2 : ℝ) ^ ((1 : ℝ) / k) * B ^ ((1 : ℝ) / k) :=
                  Real.mul_rpow (by norm_num) hB0.le
                _ ≤ 2 * B ^ ((1 : ℝ) / k) :=
                  mul_le_mul_of_nonneg_right (rpow_inv_nat_le_self (by norm_num) hk) (by positivity)
            have hB_rpow : B ≤ (1 / 96 : ℝ) * (μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)) :=
              hB_le_min.trans (mul_le_mul_of_nonneg_left
                ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num))
            have hB_pow : (96 * B) ^ (((k : ℝ) + 1) / (k : ℝ)) ≤ μ * z := by
              have h1' : 96 * B ≤ (μ * z) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by linarith
              have h2' := Real.rpow_le_rpow (by positivity) h1' (by positivity :
                (0 : ℝ) ≤ ((k : ℝ) + 1) / (k : ℝ))
              rw [← Real.rpow_mul (by positivity)] at h2'
              have hexp : ((k : ℝ) / ((k : ℝ) + 1)) * (((k : ℝ) + 1) / (k : ℝ)) = 1 := by
                have hk0 : (k : ℝ) ≠ 0 := by positivity
                have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
                field_simp
              rwa [hexp, Real.rpow_one] at h2'
            have h96_ge : 96 * B * B ^ ((1 : ℝ) / k) ≤ (96 * B) ^ (((k : ℝ) + 1) / (k : ℝ)) := by
              rw [Real.mul_rpow (by norm_num) hB0.le]
              have h96 : (96 : ℝ) ≤ (96 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)) := by
                conv_lhs => rw [← Real.rpow_one (96 : ℝ)]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (by rw [le_div_iff₀ (by positivity : (0 : ℝ) < k)]; linarith)
              have hBexp : B * B ^ ((1 : ℝ) / k) = B ^ (((k : ℝ) + 1) / (k : ℝ)) := by
                conv_lhs => arg 1; rw [← Real.rpow_one B]
                rw [← Real.rpow_add hB0]; congr 1; field_simp
              rw [mul_assoc, hBexp]
              exact mul_le_mul_of_nonneg_right h96 (by positivity)
            have hμz_ge : 96 * B * B ^ ((1 : ℝ) / k) ≤ μ * z := h96_ge.trans hB_pow
            have hden_pos : 0 < (B + 1) ^ ((1 : ℝ) / k) := Real.rpow_pos_of_pos (by linarith) _
            calc
              6 * B = (1 / 8 : ℝ) * (96 * B * B ^ ((1 : ℝ) / k)) / (2 * B ^ ((1 : ℝ) / k)) := by
                    have hBp : B ^ ((1 : ℝ) / k) ≠ 0 := (Real.rpow_pos_of_pos hB0 _).ne'
                    field_simp; ring
              _ ≤ (1 / 8 : ℝ) * (μ * z) / (2 * B ^ ((1 : ℝ) / k)) :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμz_ge (by norm_num))
                      (by positivity)
              _ ≤ (1 / 8 : ℝ) * (μ * z) / (B + 1) ^ ((1 : ℝ) / k) :=
                    div_le_div_of_nonneg_left (by positivity) hden_pos hpow2
              _ = (1 / 8 : ℝ) * μ * (z / (B + 1) ^ ((1 : ℝ) / k)) := by ring
        have he1 : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by
          rw [Real.exp_neg 1]; exact one_sub_inv_exp_ge_half
        nlinarith [hAnn ω]
      · have he2 : Real.exp (-2) ≤ 1 / 3 := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 2) (by norm_num)]
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        exact he2
    · -- Case `0 < B < 1`: `μ ≥ 1`, so some edge `(u₀, v₀)` exists; `X < B` forces `M = ∅`, which
      -- forces step `u₀` in round `0` to fail on call `0` (probability `≤ 1 / 16 ≤ 1 / 3`).
      push Not at hB1
      have hμ_pos : 0 < maxMatchingSize G := by
        by_contra h0
        have : maxMatchingSize G = 0 := by omega
        have hB_eq : B = 0 := by dsimp only [B, μ]; rw [this]; simp
        linarith
      obtain ⟨Mstar, hMstar_max, hMstar_card⟩ := exists_isMaxMatching G
      have hMstar : IsMatching G Mstar := hMstar_max.1
      have hMne : Mstar.Nonempty := Finset.card_pos.mp (hMstar_card ▸ hμ_pos)
      obtain ⟨⟨u₀, v₀⟩, huv₀⟩ := hMne
      have huvG : G (u₀, v₀) = true := hMstar.1 (u₀, v₀) huv₀
      have hT_ge : 8 * Real.log (1 / (1 / 16 : ℝ)) ≤ (T : ℝ) := eight_mul_log_le_samplerTrials _
      let j₀ : Fin (k * n) := ⟨u₀.1, by nlinarith [u₀.isLt]⟩
      let i₀ : Fin t := ⟨0, ht1⟩
      have hsub : {ω : OrHighTape n k t T | X ω < B} ⊆
          {ω : OrHighTape n k t T | orSampleNbr G Finset.univ u₀ (ω j₀ i₀) = none} := by
        intro ω hω
        have hXlt : ((orHighStateAt hn G ω (k * n) le_rfl).M.card : ℝ) < 1 := by
          rw [← hX_eq ω]; exact lt_trans hω hB1
        have hcardFin : (orHighStateAt hn G ω (k * n) le_rfl).M.card = 0 := by
          have : (orHighStateAt hn G ω (k * n) le_rfl).M.card < 1 := by exact_mod_cast hXlt
          omega
        have hcard_j0 : (orHighStateAt hn G ω j₀.1 j₀.isLt.le).M.card = 0 :=
          Nat.eq_zero_of_le_zero
            ((orHighStateAt_mono hn G ω j₀.isLt.le le_rfl j₀.isLt.le).1.trans_eq hcardFin)
        have hcard_j1 :
            (orHighStateAt hn G ω (j₀.1 + 1) (Nat.succ_le_of_lt j₀.isLt)).M.card = 0 :=
          Nat.eq_zero_of_le_zero
            ((orHighStateAt_mono hn G ω (Nat.succ_le_of_lt j₀.isLt) le_rfl
              (Nat.succ_le_of_lt j₀.isLt)).1.trans_eq hcardFin)
        set st := orHighStateAt hn G ω j₀.1 j₀.isLt.le
        have hinv := orHighStateAt_inv hn G ω j₀.1 j₀.isLt.le
        have hMempty : st.M = ∅ := Finset.card_eq_zero.mp hcard_j0
        have hLuniv : st.L = Finset.univ := by rw [hinv.2.1, hMempty]; simp
        have hRuniv : st.R = Finset.univ := by rw [hinv.2.2.1, hMempty]; simp
        have hRsuniv : st.Rstart = Finset.univ := by
          have := orHighStateAt_Rstart_eq hn G ω ⟨0, hk⟩ u₀
          simpa [j₀, orHighStateAt_zero] using this
        have hmod : (⟨j₀.1 % n, Nat.mod_lt j₀.1 hn⟩ : Fin n) = u₀ :=
          Fin.ext (Nat.mod_eq_of_lt u₀.isLt)
        -- If `orSampleNbr G univ u₀ (ω j₀ i₀) = some w`, then `firstAvail univ ≠ none`, so
        -- step `j₀` inserts an edge, contradicting `hcard_j1 = 0`.
        cases hs : orSampleNbr G Finset.univ u₀ (ω j₀ i₀) with
        | none => exact hs
        | some w =>
          have hfa_isSome :
              (firstAvail st.R (fun i ↦ orSampleNbr G st.Rstart u₀ (ω j₀ i))).isSome := by
            rw [firstAvail_isSome_iff, hRuniv, hRsuniv]
            exact ⟨i₀, w, Finset.mem_univ w, hs⟩
          cases hfa : firstAvail st.R (fun i ↦ orSampleNbr G st.Rstart u₀ (ω j₀ i)) with
          | none => simp [hfa] at hfa_isSome
          | some w' =>
            have hsucc :
                (orHighStateAt hn G ω (j₀.1 + 1) (Nat.succ_le_of_lt j₀.isLt)).M.card = 1 := by
              rw [orHighStateAt_succ, orHighStepUpd_eq]
              dsimp only
              dsimp only [st] at hMempty hLuniv hfa
              rw [hmod, hLuniv, hfa]
              simp only [Finset.mem_univ, ↓reduceIte]
              split_ifs <;> simp [hMempty]
            omega
      -- Marginal probability of coordinate `(j₀, i₀)` under `pi p` equals `samplerDist n T`.
      have hmarg : pmfProb (pi p)
          {ω : OrHighTape n k t T | orSampleNbr G Finset.univ u₀ (ω j₀ i₀) = none} =
          pmfProb (samplerDist n T) {τ | orSampleNbr G Finset.univ u₀ τ = none} := by
        let f0 : SamplerTape n T → ℝ := fun τ ↦
          if orSampleNbr G Finset.univ u₀ τ = none then 1 else 0
        have hstep1 : pmfExpect (pi p) (fun ω ↦ f0 (ω j₀ i₀)) =
            pmfExpect (p j₀) (fun x ↦ f0 (x i₀)) := by
          have hprod : pmfExpect (pi p)
              (fun ω ↦ ∏ j : Fin (k * n), if j = j₀ then f0 (ω j i₀) else (1 : ℝ)) =
              ∏ j : Fin (k * n), pmfExpect (p j) (fun x ↦ if j = j₀ then f0 (x i₀) else 1) :=
            pmfExpect_pi_prod p (fun j x ↦ if j = j₀ then f0 (x i₀) else (1 : ℝ))
          have hL : (fun ω : OrHighTape n k t T ↦
              ∏ j : Fin (k * n), if j = j₀ then f0 (ω j i₀) else (1 : ℝ)) =
              fun ω ↦ f0 (ω j₀ i₀) := by funext ω; simp
          have hR : ∏ j : Fin (k * n), pmfExpect (p j) (fun x ↦ if j = j₀ then f0 (x i₀) else 1) =
              pmfExpect (p j₀) (fun x ↦ f0 (x i₀)) := by
            rw [Finset.prod_eq_single j₀]
            · simp
            · intro j _ hne; simp [hne, pmfExpect_const]
            · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
          rw [← hL, hprod, hR]
        have hstep2 : pmfExpect (p j₀) (fun x ↦ f0 (x i₀)) = pmfExpect (samplerDist n T) f0 := by
          have hprod : pmfExpect (pi fun _ : Fin t ↦ samplerDist n T)
              (fun x ↦ ∏ i : Fin t, if i = i₀ then f0 (x i) else (1 : ℝ)) =
              ∏ i : Fin t, pmfExpect (samplerDist n T) (fun τ ↦ if i = i₀ then f0 τ else 1) :=
            pmfExpect_pi_prod (fun _ : Fin t ↦ samplerDist n T)
              (fun i τ ↦ if i = i₀ then f0 τ else (1 : ℝ))
          have hL : (fun x : Fin t → SamplerTape n T ↦
              ∏ i : Fin t, if i = i₀ then f0 (x i) else (1 : ℝ)) =
              fun x ↦ f0 (x i₀) := by funext x; simp
          have hR : ∏ i : Fin t, pmfExpect (samplerDist n T)
              (fun τ ↦ if i = i₀ then f0 τ else 1) = pmfExpect (samplerDist n T) f0 := by
            rw [Finset.prod_eq_single i₀]
            · simp
            · intro i _ hne; simp [hne, pmfExpect_const]
            · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
          rw [← hL, hprod, hR]
        rw [pmfProb_eq_expect, pmfProb_eq_expect]
        exact hstep1.trans hstep2
      have hfail16 : pmfProb (samplerDist n T) {τ | orSampleNbr G Finset.univ u₀ τ = none} ≤
          1 / 16 := by
        have hne : (leftNeighborsIn G Finset.univ u₀).Nonempty :=
          ⟨v₀, mem_leftNeighborsIn.mpr ⟨Finset.mem_univ v₀, huvG⟩⟩
        have hpSucc := (prob_orSampleNbr_eq_some_and_succ G Finset.univ u₀ hne
          (by norm_num : (0 : ℝ) < 1 / 16) hT_ge).1
        have hcomp := pmfProb_compl (samplerDist n T)
          {τ : SamplerTape n T | (orSampleNbr G Finset.univ u₀ τ).isSome}
        have hset : ({τ : SamplerTape n T | (orSampleNbr G Finset.univ u₀ τ).isSome})ᶜ =
            {τ : SamplerTape n T | orSampleNbr G Finset.univ u₀ τ = none} := by
          ext τ
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
          cases orSampleNbr G Finset.univ u₀ τ <;> simp
        rw [hset] at hcomp
        linarith
      exact ((pmfProb_mono (pi p) hsub).trans (hmarg.le.trans hfail16)).trans (by norm_num)


end Papers.arxiv_2610_18777
