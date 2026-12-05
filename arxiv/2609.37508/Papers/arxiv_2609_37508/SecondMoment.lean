module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_37508.Defs

import Papers.arxiv_2609_37508.CorrelationSieve
import Papers.arxiv_2609_37508.MultiplicativeOrderSum
import Papers.arxiv_2609_37508.TwoSquaresOrder
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# First and Second Moment Bounds for Pan--Zhang Representations

This module formalizes the first-moment lower bound, the divisor bound for the exponent-difference
multiplicity `ν(m) = Papers.arxiv_2609_37508.expDiffCount C m`, the off-diagonal
multiplicative-order sum estimate, and the linear second-moment upper bound for the Pan--Zhang
representation count `Papers.arxiv_2609_37508.panZhangRepCount` (`main.tex`, `arXiv:2609.37508`):

1. `Papers.arxiv_2609_37508.firstMoment_panZhangRepCount_ge`: lower bound
   `c * x ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Papers.arxiv_2609_37508.panZhangRepCount n : ℝ)` for
   `x ≥ x₀`.
2. `Papers.arxiv_2609_37508.expDiffCount_le_card_divisors_filter`: divisor-count bound on
   `Papers.arxiv_2609_37508.expDiffCount C m` via `(c₁, c₂) ↦ c₂ + c₁`.
3. `Papers.arxiv_2609_37508.sum_expDiffCount_dvd_le`: divisor-averaged bound
   `∑ m ∈ (Finset.Icc 1 (C ^ 2)).filter (s ∣ ·), (Papers.arxiv_2609_37508.expDiffCount C m : ℝ) ≤
     K * (C : ℝ) ^ 2 / (s : ℝ) ^ (1 - ε)` for `ε > 0` and `s ≥ 1`.
4. `Papers.arxiv_2609_37508.sum_offDiag_ordTwo_sum_le`: off-diagonal reciprocal odd-divisor sum
   bound `≪ log x` for `x ≥ 2`.
5. `Papers.arxiv_2609_37508.secondMoment_panZhangRepCount_le`: linear upper bound
   `∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Papers.arxiv_2609_37508.panZhangRepCount n : ℝ) ^ 2 ≤ C * x` for
   `x ≥ 2`.

## Main declarations

* `Papers.arxiv_2609_37508.firstMoment_panZhangRepCount_ge`
* `Papers.arxiv_2609_37508.expDiffCount_le_card_divisors_filter`
* `Papers.arxiv_2609_37508.sum_expDiffCount_dvd_le`
* `Papers.arxiv_2609_37508.sum_offDiag_ordTwo_sum_le`
* `Papers.arxiv_2609_37508.secondMoment_panZhangRepCount_le`

## Source correspondence

Corresponds to `main.tex`:

* Section 3: `Papers.arxiv_2609_37508.firstMoment_panZhangRepCount_ge`,
  `Papers.arxiv_2609_37508.expDiffCount_le_card_divisors_filter`,
  `Papers.arxiv_2609_37508.sum_expDiffCount_dvd_le`,
  `Papers.arxiv_2609_37508.sum_offDiag_ordTwo_sum_le`,
  `Papers.arxiv_2609_37508.secondMoment_panZhangRepCount_le`.
-/

@[expose] public section

namespace Papers.arxiv_2609_37508

/-! ### Elementary Exponential, Cutoff, and Divisibility Helpers -/

private lemma two_pow_sq_le_iff_le_floor_sqrt_log {x : ℝ} (hx : 1 ≤ x) (c : ℕ) :
    ((2 ^ (c ^ 2) : ℕ) : ℝ) ≤ x ↔ c ≤ ⌊Real.sqrt (Real.log x / Real.log 2)⌋₊ := by
  have hx_pos : 0 < x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hratio_nn : 0 ≤ Real.log x / Real.log 2 := div_nonneg hlogx_nn hlog2_pos.le
  have hpow_pos : (0 : ℝ) < ((2 ^ (c ^ 2) : ℕ) : ℝ) := by positivity
  have hexp_eq : ((2 ^ (c ^ 2) : ℕ) : ℝ) = Real.exp (((c ^ 2 : ℕ) : ℝ) * Real.log 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
  constructor
  · intro hpow
    have hlog_le : Real.log ((2 ^ (c ^ 2) : ℕ) : ℝ) ≤ Real.log x := Real.log_le_log hpow_pos hpow
    rw [hexp_eq, Real.log_exp, Nat.cast_pow] at hlog_le
    have hsq_le : (c : ℝ) ^ 2 ≤ Real.log x / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hlog_le
    calc (c : ℝ) = Real.sqrt ((c : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg c)).symm
      _ ≤ Real.sqrt (Real.log x / Real.log 2) := Real.sqrt_le_sqrt hsq_le
  · intro hc
    have hsq_le : (c : ℝ) ^ 2 ≤ Real.log x / Real.log 2 := by
      calc (c : ℝ) ^ 2 ≤ (Real.sqrt (Real.log x / Real.log 2)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg c) hc 2
        _ = Real.log x / Real.log 2 := Real.sq_sqrt hratio_nn
    have hmul_le : ((c ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
      push_cast
      exact (le_div_iff₀ hlog2_pos).mp hsq_le
    rw [hexp_eq]
    calc Real.exp (((c ^ 2 : ℕ) : ℝ) * Real.log 2) ≤ Real.exp (Real.log x) :=
          Real.exp_le_exp.mpr hmul_le
      _ = x := Real.exp_log hx_pos

private lemma card_Icc_filter_dvd_le (N k : ℕ) (hk : 1 ≤ k) :
    ((Finset.Icc 1 N).filter (k ∣ ·)).card ≤ N / k := by
  refine (Finset.card_le_card_of_injOn (t := Finset.Icc 1 (N / k)) (fun m ↦ m / k)
    (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)).trans (by simp)
  · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hm) with ⟨hmIcc, hdvd⟩
    rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hmN⟩
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hm1 hdvd) hk, Nat.div_le_div_right hmN⟩)
  · dsimp only at heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).2
    rw [← Nat.div_mul_cancel h1, heq, Nat.div_mul_cancel h2]

private lemma divisors_filter_odd_two_pow_sub_two_pow {a b : ℕ} (hab : a < b) :
    (2 ^ b - 2 ^ a).divisors.filter Odd = (2 ^ (b - a) - 1).divisors.filter Odd := by
  have hfac : 2 ^ b - 2 ^ a = 2 ^ a * (2 ^ (b - a) - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← pow_add, Nat.add_sub_cancel' hab.le]
  have h1 : 0 < 2 ^ (b - a) - 1 := by
    have hpow : 1 < 2 ^ (b - a) := Nat.one_lt_two_pow (by omega)
    omega
  have h2 : 0 < 2 ^ b - 2 ^ a := by
    have hpow : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) hab
    omega
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨fun ⟨⟨hd, _⟩, hd_odd⟩ ↦ ⟨⟨?_, h1.ne'⟩, hd_odd⟩,
    fun ⟨⟨hd, _⟩, hd_odd⟩ ↦ ⟨⟨?_, h2.ne'⟩, hd_odd⟩⟩
  · rw [hfac] at hd
    exact ((Nat.coprime_two_right.mpr hd_odd).pow_right a).dvd_of_dvd_mul_left hd
  · rw [hfac]
    exact hd.trans (dvd_mul_left _ _)

/-! ### First Moment Lower Bound -/

/-- First-moment lower bound for `Papers.arxiv_2609_37508.panZhangRepCount`: there exist `c > 0`
and `x₀ ≥ 4` such that `c * x ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (panZhangRepCount n : ℝ)` for all
`x ≥ x₀`. -/
theorem firstMoment_panZhangRepCount_ge :
    ∃ c > (0 : ℝ), ∃ x₀ : ℝ, 4 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      c * x ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (panZhangRepCount n : ℝ) := by
  obtain ⟨c₁, hc₁, y₀, hy₀, hlandau⟩ := le_sumTwoSquaresCount
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqrt_log2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
  let x₀ : ℝ := max 4 (2 * y₀)
  let c : ℝ := c₁ / (2 * Real.sqrt (Real.log 2))
  refine ⟨c, by positivity, x₀, le_max_left _ _, fun x hx ↦ ?_⟩
  have hy_ge : y₀ ≤ x / 2 := by
    have : 2 * y₀ ≤ x := (le_max_right 4 (2 * y₀)).trans hx
    linarith
  have hx2_2 : 2 ≤ x / 2 := hy₀.trans hy_ge
  have hx_nonneg : 0 ≤ x := by linarith
  have hlog_half_pos : 0 < Real.log (x / 2) := Real.log_pos (by linarith)
  let C : ℕ := ⌊Real.sqrt (Real.log (x / 2) / Real.log 2)⌋₊
  let S : Finset ℕ := (Finset.Icc 1 ⌊x / 2⌋₊).filter IsSumTwoSquares
  let T : Finset (ℕ × ℕ) := S ×ˢ Finset.range (C + 1)
  have hmaps : ∀ p ∈ T, p.1 + 2 ^ (p.2 ^ 2) ∈ Finset.Icc 1 ⌊x⌋₊ := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.mp hp1 with ⟨hp1_Icc, _⟩
    rcases Finset.mem_Icc.mp hp1_Icc with ⟨hm1, hm_le⟩
    have hc_le : p.2 ≤ C := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2)
    have hpow_le : ((2 ^ (p.2 ^ 2) : ℕ) : ℝ) ≤ x / 2 :=
      (two_pow_sq_le_iff_le_floor_sqrt_log (by linarith) p.2).mpr hc_le
    have hpow_fl : 2 ^ (p.2 ^ 2) ≤ ⌊x / 2⌋₊ := Nat.le_floor hpow_le
    have hsum_fl : ⌊x / 2⌋₊ + ⌊x / 2⌋₊ ≤ ⌊x⌋₊ := Nat.le_floor (by
      push_cast
      linarith [Nat.floor_le (by linarith : 0 ≤ x / 2)])
    exact Finset.mem_Icc.mpr
      ⟨hm1.trans (Nat.le_add_right _ _), (Nat.add_le_add hm_le hpow_fl).trans hsum_fl⟩
  have hfiber := Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ ↦ p.1 + 2 ^ (p.2 ^ 2)) hmaps
  have hcard_le_sum : T.card ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, panZhangRepCount n := by
    rw [hfiber]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [panZhangRepCount_def]
    refine Finset.card_le_card fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hpT, hsum⟩
    have hm_s : IsSumTwoSquares p.1 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hpT).1).2
    exact mem_panZhangRepFinset_iff.mpr ⟨hm_s, hsum⟩
  have hT_card : (T.card : ℝ) = (sumTwoSquaresCount (x / 2) : ℝ) * ((C + 1 : ℕ) : ℝ) := by
    dsimp [T, S]
    rw [Finset.card_product, Finset.card_range, sumTwoSquaresCount_def, Nat.cast_mul]
  have hC_ge : Real.sqrt (Real.log (x / 2)) / Real.sqrt (Real.log 2) ≤ ((C + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_div hlog_half_pos.le]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hS_ge := hlandau (x / 2) hy_ge
  have hsqrt_half_ne : Real.sqrt (Real.log (x / 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr hlog_half_pos).ne'
  have hcalc : c * x =
      (c₁ * ((x / 2) / Real.sqrt (Real.log (x / 2)))) *
        (Real.sqrt (Real.log (x / 2)) / Real.sqrt (Real.log 2)) := by
    dsimp [c]
    field_simp [hsqrt_half_ne, hsqrt_log2_pos.ne']
  have hsum_cast : ((T.card : ℝ)) ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (panZhangRepCount n : ℝ) := by
    exact_mod_cast hcard_le_sum
  calc c * x
      = (c₁ * ((x / 2) / Real.sqrt (Real.log (x / 2)))) *
          (Real.sqrt (Real.log (x / 2)) / Real.sqrt (Real.log 2)) := hcalc
    _ ≤ (sumTwoSquaresCount (x / 2) : ℝ) * ((C + 1 : ℕ) : ℝ) :=
        mul_le_mul hS_ge hC_ge (by positivity) (by positivity)
    _ = (T.card : ℝ) := hT_card.symm
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (panZhangRepCount n : ℝ) := hsum_cast

/-! ### Divisor Bounds for Exponent-Difference Multiplicities -/

/-- Divisor upper bound on `Papers.arxiv_2609_37508.expDiffCount C m`: for `1 ≤ m`,
`Papers.arxiv_2609_37508.expDiffCount C m` is at most the number of divisors `r ∣ m` satisfying
`m ≤ r ^ 2` and `r + m / r ≤ 2 * C`. -/
theorem expDiffCount_le_card_divisors_filter (C m : ℕ) (hm : 1 ≤ m) :
    expDiffCount C m ≤
      (m.divisors.filter fun r ↦ m ≤ r ^ 2 ∧ r + m / r ≤ 2 * C).card := by
  rw [expDiffCount_def]
  refine Finset.card_le_card_of_injOn (fun p ↦ p.2 + p.1) (fun p hp ↦ ?_) ?_
  · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hpR, hlt, hdiff⟩
    rcases Finset.mem_product.mp hpR with ⟨hp1, hp2⟩
    have hc1 : p.1 ≤ C := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1)
    have hc2 : p.2 ≤ C := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2)
    have hmul : (p.2 + p.1) * (p.2 - p.1) = m := by
      rw [← hdiff]
      exact (Nat.sq_sub_sq p.2 p.1).symm
    have hr_pos : 0 < p.2 + p.1 := by omega
    have hdvd : p.2 + p.1 ∣ m := ⟨p.2 - p.1, hmul.symm⟩
    have hdiv : m / (p.2 + p.1) = p.2 - p.1 := by
      rw [← hmul, Nat.mul_div_cancel_left _ hr_pos]
    have hle_sq : m ≤ (p.2 + p.1) ^ 2 := by
      calc m = (p.2 + p.1) * (p.2 - p.1) := hmul.symm
        _ ≤ (p.2 + p.1) * (p.2 + p.1) := Nat.mul_le_mul_left _ (by omega)
        _ = (p.2 + p.1) ^ 2 := (sq _).symm
    have hsum_le : p.2 + p.1 + m / (p.2 + p.1) ≤ 2 * C := by
      rw [hdiv]
      omega
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hle_sq, hsum_le⟩)
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₁) with ⟨_, hlt₁, hdiff₁⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₂) with ⟨_, hlt₂, hdiff₂⟩
    dsimp only at heq
    have hmul₁ : (p₁.2 + p₁.1) * (p₁.2 - p₁.1) = m := by
      rw [← hdiff₁]
      exact (Nat.sq_sub_sq p₁.2 p₁.1).symm
    have hmul₂ : (p₂.2 + p₂.1) * (p₂.2 - p₂.1) = m := by
      rw [← hdiff₂]
      exact (Nat.sq_sub_sq p₂.2 p₂.1).symm
    have hr_pos : 0 < p₁.2 + p₁.1 := by omega
    have hsub_eq : p₁.2 - p₁.1 = p₂.2 - p₂.1 := by
      apply Nat.eq_of_mul_eq_mul_left hr_pos
      rw [hmul₁, heq, hmul₂]
    exact Prod.ext (by omega) (by omega)

private lemma sum_expDiffCount_dvd_nat_le (C s : ℕ) (hs : 1 ≤ s) :
    ∑ m ∈ (Finset.Icc 1 (C ^ 2)).filter (s ∣ ·), expDiffCount C m ≤
      ∑ r ∈ Finset.Icc 1 (2 * C), r ^ 2 / r.lcm s := by
  calc ∑ m ∈ (Finset.Icc 1 (C ^ 2)).filter (s ∣ ·), expDiffCount C m
      ≤ ∑ m ∈ (Finset.Icc 1 (C ^ 2)).filter (s ∣ ·),
          (m.divisors.filter fun r ↦ m ≤ r ^ 2 ∧ r + m / r ≤ 2 * C).card := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        exact expDiffCount_le_card_divisors_filter C m
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    _ ≤ ∑ m ∈ (Finset.Icc 1 (C ^ 2)).filter (s ∣ ·),
          ((Finset.Icc 1 (2 * C)).filter fun r ↦ r ∣ m ∧ m ≤ r ^ 2).card := by
        refine Finset.sum_le_sum fun m hm ↦ Finset.card_le_card fun r hr ↦ ?_
        rcases Finset.mem_filter.mp hr with ⟨hr_div, hmr, hsum_r⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr
            ⟨Nat.pos_of_mem_divisors hr_div, (Nat.le_add_right r (m / r)).trans hsum_r⟩,
            Nat.dvd_of_mem_divisors hr_div, hmr⟩
    _ = ∑ m ∈ (Finset.Icc 1 (C ^ 2)).filter (s ∣ ·),
          ∑ r ∈ Finset.Icc 1 (2 * C), if r ∣ m ∧ m ≤ r ^ 2 then 1 else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ by rw [Finset.card_filter]
    _ = ∑ r ∈ Finset.Icc 1 (2 * C),
          ∑ m ∈ (Finset.Icc 1 (C ^ 2)).filter (s ∣ ·), if r ∣ m ∧ m ≤ r ^ 2 then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ r ∈ Finset.Icc 1 (2 * C),
          (((Finset.Icc 1 (C ^ 2)).filter (s ∣ ·)).filter fun m ↦ r ∣ m ∧ m ≤ r ^ 2).card := by
        refine Finset.sum_congr rfl fun r _ ↦ by rw [Finset.card_filter]
    _ ≤ ∑ r ∈ Finset.Icc 1 (2 * C), ((Finset.Icc 1 (r ^ 2)).filter (r.lcm s ∣ ·)).card := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.card_le_card fun m hm ↦ ?_
        rcases Finset.mem_filter.mp hm with ⟨hm_s, hrm, hmr2⟩
        rcases Finset.mem_filter.mp hm_s with ⟨hmIcc, hsm⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmIcc).1, hmr2⟩,
          Nat.lcm_dvd hrm hsm⟩
    _ ≤ ∑ r ∈ Finset.Icc 1 (2 * C), r ^ 2 / r.lcm s := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hlcm1 : 1 ≤ r.lcm s := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
        exact card_Icc_filter_dvd_le (r ^ 2) (r.lcm s) hlcm1

/-- Divisor-averaged upper bound on `Papers.arxiv_2609_37508.expDiffCount C m`: for every `ε > 0`,
there exists `K > 0` such that for all cutoffs `C` and positive integers `s ≥ 1`,
`∑ m ∈ (Finset.Icc 1 (C ^ 2)).filter (s ∣ ·), (Papers.arxiv_2609_37508.expDiffCount C m : ℝ) ≤
  K * (C : ℝ) ^ 2 / (s : ℝ) ^ (1 - ε)`. -/
theorem sum_expDiffCount_dvd_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K > (0 : ℝ), ∀ (C s : ℕ), 1 ≤ s →
      ∑ m ∈ (Finset.Icc 1 (C ^ 2)).filter (s ∣ ·), (expDiffCount C m : ℝ) ≤
        K * (C : ℝ) ^ 2 / (s : ℝ) ^ (1 - ε) := by
  obtain ⟨A, hA_pos, hdiv_bd⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε
  refine ⟨4 * A, by positivity, fun C s hs ↦ ?_⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hstep1_real :
      ∑ m ∈ (Finset.Icc 1 (C ^ 2)).filter (s ∣ ·), (expDiffCount C m : ℝ) ≤
        (∑ r ∈ Finset.Icc 1 (2 * C), (r : ℝ) * (r.gcd s : ℝ)) / (s : ℝ) := by
    have hcast : ∑ m ∈ (Finset.Icc 1 (C ^ 2)).filter (s ∣ ·), (expDiffCount C m : ℝ) ≤
        ∑ r ∈ Finset.Icc 1 (2 * C), ((r ^ 2 / r.lcm s : ℕ) : ℝ) := by
      exact_mod_cast sum_expDiffCount_dvd_nat_le C s hs
    refine hcast.trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hlcm1 : 1 ≤ r.lcm s := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hlcm_pos : (0 : ℝ) < (r.lcm s : ℝ) := Nat.cast_pos.mpr hlcm1
    have hdiv_le : ((r ^ 2 / r.lcm s : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 / (r.lcm s : ℝ) := by
      rw [le_div_iff₀ hlcm_pos]
      exact_mod_cast Nat.div_mul_le_self (r ^ 2) (r.lcm s)
    have hgcd_lcm : (r.gcd s : ℝ) * (r.lcm s : ℝ) = (r : ℝ) * (s : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm r s
    have heq : (r : ℝ) ^ 2 / (r.lcm s : ℝ) = (r : ℝ) * (r.gcd s : ℝ) / (s : ℝ) := by
      rw [div_eq_div_iff hlcm_pos.ne' hs_pos.ne']
      calc (r : ℝ) ^ 2 * (s : ℝ) = (r : ℝ) * ((r : ℝ) * (s : ℝ)) := by ring
        _ = (r : ℝ) * ((r.gcd s : ℝ) * (r.lcm s : ℝ)) := by rw [hgcd_lcm]
        _ = (r : ℝ) * (r.gcd s : ℝ) * (r.lcm s : ℝ) := by ring
    exact hdiv_le.trans_eq heq
  have hgcd_sum :
      ∑ r ∈ Finset.Icc 1 (2 * C), (r : ℝ) * (r.gcd s : ℝ) ≤
        (s.divisors.card : ℝ) * (4 * (C : ℝ) ^ 2) := by
    have htot : ∀ r : ℕ, (r.gcd s : ℝ) =
        ∑ e ∈ s.divisors, if e ∣ r then (e.totient : ℝ) else 0 := fun r ↦ by
      have hdiv_eq : (r.gcd s).divisors = s.divisors.filter (· ∣ r) := by
        ext e
        simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
        have hg0 : r.gcd s ≠ 0 := (Nat.gcd_pos_of_pos_right r hs).ne'
        exact ⟨fun ⟨⟨her, hes⟩, _⟩ ↦ ⟨⟨hes, by omega⟩, her⟩,
          fun ⟨⟨hes, _⟩, her⟩ ↦ ⟨⟨her, hes⟩, hg0⟩⟩
      rw [← Finset.sum_filter, ← hdiv_eq]
      exact_mod_cast (Nat.sum_totient (r.gcd s)).symm
    calc ∑ r ∈ Finset.Icc 1 (2 * C), (r : ℝ) * (r.gcd s : ℝ)
        = ∑ r ∈ Finset.Icc 1 (2 * C),
            ∑ e ∈ s.divisors, if e ∣ r then (r : ℝ) * (e.totient : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [htot r, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
      _ = ∑ e ∈ s.divisors,
            ∑ r ∈ Finset.Icc 1 (2 * C), if e ∣ r then (r : ℝ) * (e.totient : ℝ) else 0 :=
          Finset.sum_comm
      _ = ∑ e ∈ s.divisors,
            (e.totient : ℝ) * ∑ r ∈ (Finset.Icc 1 (2 * C)).filter (e ∣ ·), (r : ℝ) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ ≤ ∑ e ∈ s.divisors, (e.totient : ℝ) * (4 * (C : ℝ) ^ 2 / (e : ℝ)) := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
          have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hsum_nat :
              ∑ r ∈ (Finset.Icc 1 (2 * C)).filter (e ∣ ·), r ≤ (2 * C / e) * (2 * C) := by
            calc ∑ r ∈ (Finset.Icc 1 (2 * C)).filter (e ∣ ·), r
                ≤ ∑ _r ∈ (Finset.Icc 1 (2 * C)).filter (e ∣ ·), (2 * C) :=
                  Finset.sum_le_sum fun r hr ↦
                    (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
              _ = ((Finset.Icc 1 (2 * C)).filter (e ∣ ·)).card * (2 * C) := by simp
              _ ≤ (2 * C / e) * (2 * C) :=
                  Nat.mul_le_mul_right _ (card_Icc_filter_dvd_le (2 * C) e he1)
          have hsum_real :
              ∑ r ∈ (Finset.Icc 1 (2 * C)).filter (e ∣ ·), (r : ℝ) ≤
                ((2 * C / e : ℕ) : ℝ) * (2 * (C : ℝ)) := by
            calc ∑ r ∈ (Finset.Icc 1 (2 * C)).filter (e ∣ ·), (r : ℝ)
                = ((∑ r ∈ (Finset.Icc 1 (2 * C)).filter (e ∣ ·), r : ℕ) : ℝ) :=
                  (Nat.cast_sum _ _).symm
              _ ≤ (((2 * C / e) * (2 * C) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
              _ = ((2 * C / e : ℕ) : ℝ) * (2 * (C : ℝ)) := by push_cast; ring
          have hdiv_real : ((2 * C / e : ℕ) : ℝ) ≤ 2 * (C : ℝ) / (e : ℝ) := by
            rw [le_div_iff₀ he_pos]
            exact_mod_cast Nat.div_mul_le_self (2 * C) e
          calc ∑ r ∈ (Finset.Icc 1 (2 * C)).filter (e ∣ ·), (r : ℝ)
              ≤ ((2 * C / e : ℕ) : ℝ) * (2 * (C : ℝ)) := hsum_real
            _ ≤ (2 * (C : ℝ) / (e : ℝ)) * (2 * (C : ℝ)) :=
                mul_le_mul_of_nonneg_right hdiv_real (by positivity)
            _ = 4 * (C : ℝ) ^ 2 / (e : ℝ) := by ring
      _ ≤ ∑ _e ∈ s.divisors, 4 * (C : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
          have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
          have htot_le : (e.totient : ℝ) ≤ (e : ℝ) := by exact_mod_cast Nat.totient_le e
          calc (e.totient : ℝ) * (4 * (C : ℝ) ^ 2 / (e : ℝ))
              ≤ (e : ℝ) * (4 * (C : ℝ) ^ 2 / (e : ℝ)) :=
                mul_le_mul_of_nonneg_right htot_le (by positivity)
            _ = 4 * (C : ℝ) ^ 2 := mul_div_cancel₀ _ he_pos.ne'
      _ = (s.divisors.card : ℝ) * (4 * (C : ℝ) ^ 2) := by simp
  have hs_rpow : (s : ℝ) ^ ε / (s : ℝ) = ((s : ℝ) ^ (1 - ε))⁻¹ := by
    have hpow_mul : (s : ℝ) ^ ε * (s : ℝ) ^ (1 - ε) = (s : ℝ) := by
      rw [← Real.rpow_add hs_pos, add_sub_cancel, Real.rpow_one]
    have hs1_ne : (s : ℝ) ^ (1 - ε) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
    rw [div_eq_iff hs_pos.ne', inv_mul_eq_div, eq_div_iff hs1_ne, hpow_mul]
  calc ∑ m ∈ (Finset.Icc 1 (C ^ 2)).filter (s ∣ ·), (expDiffCount C m : ℝ)
      ≤ (∑ r ∈ Finset.Icc 1 (2 * C), (r : ℝ) * (r.gcd s : ℝ)) / (s : ℝ) := hstep1_real
    _ ≤ ((s.divisors.card : ℝ) * (4 * (C : ℝ) ^ 2)) / (s : ℝ) :=
        div_le_div_of_nonneg_right hgcd_sum hs_pos.le
    _ ≤ ((A * (s : ℝ) ^ ε) * (4 * (C : ℝ) ^ 2)) / (s : ℝ) := by
        gcongr
        exact hdiv_bd s
    _ = (4 * A) * (C : ℝ) ^ 2 * ((s : ℝ) ^ ε / (s : ℝ)) := by ring
    _ = (4 * A) * (C : ℝ) ^ 2 / (s : ℝ) ^ (1 - ε) := by rw [hs_rpow, div_eq_mul_inv]

/-! ### Off-Diagonal Order Sum and Total Second Moment -/

/-- Off-diagonal reciprocal odd-divisor bound: there exists `C > 0` such that for all `x ≥ 2`,
`∑ p ∈ ((Finset.range (⌊Real.sqrt (Real.log x / Real.log 2)⌋₊ + 1)) ×ˢ
  (Finset.range (⌊Real.sqrt (Real.log x / Real.log 2)⌋₊ + 1))).filter (fun p ↦ p.1 < p.2),
  ∑ d ∈ (2 ^ (p.2 ^ 2 - p.1 ^ 2) - 1).divisors with Odd d, (d : ℝ)⁻¹ ≤ C * Real.log x`. -/
theorem sum_offDiag_ordTwo_sum_le :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ ((Finset.range (⌊Real.sqrt (Real.log x / Real.log 2)⌋₊ + 1)) ×ˢ
        (Finset.range (⌊Real.sqrt (Real.log x / Real.log 2)⌋₊ + 1))).filter
        (fun p ↦ p.1 < p.2),
        ∑ d ∈ ((2 : ℕ) ^ (p.2 ^ 2 - p.1 ^ 2) - 1).divisors with Odd d, (d : ℝ)⁻¹ ≤
          C * Real.log x := by
  obtain ⟨K, hK_pos, hexp_bd⟩ := sum_expDiffCount_dvd_le (by norm_num : (0 : ℝ) < 1 / 2)
  have hsumm := summable_ite_odd_inv_mul_ordTwo_rpow
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let S_inf : ℝ := ∑' d : ℕ,
    if Odd d then (1 : ℝ) / ((d : ℝ) * (ordTwo d : ℝ) ^ (1 - (1 / 2 : ℝ))) else 0
  have hS_nn : 0 ≤ S_inf := tsum_nonneg fun d ↦ by split_ifs <;> positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := K * (S_inf + 1) / Real.log 2
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  let M : ℕ := ⌊Real.sqrt (Real.log x / Real.log 2)⌋₊
  let P : Finset (ℕ × ℕ) :=
    ((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter (fun p ↦ p.1 < p.2)
  let D : Finset ℕ := (Finset.Icc 1 (2 ^ (M ^ 2))).filter Odd
  have hdiv_eq : ∀ p ∈ P,
      ((2 : ℕ) ^ (p.2 ^ 2 - p.1 ^ 2) - 1).divisors.filter Odd =
        D.filter (fun d ↦ ordTwo d ∣ p.2 ^ 2 - p.1 ^ 2) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpR, hlt⟩
    have hc2 : p.2 ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hpR).2)
    have hdiff_pos : 1 ≤ p.2 ^ 2 - p.1 ^ 2 := by
      have hsq : p.1 ^ 2 < p.2 ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
      omega
    have hdiff_le : p.2 ^ 2 - p.1 ^ 2 ≤ M ^ 2 :=
      (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hc2 2)
    have hpow_gt1 : 1 < 2 ^ (p.2 ^ 2 - p.1 ^ 2) := Nat.one_lt_two_pow (by omega)
    have hpow_ne : 2 ^ (p.2 ^ 2 - p.1 ^ 2) - 1 ≠ 0 := by omega
    have hpow_le : 2 ^ (p.2 ^ 2 - p.1 ^ 2) - 1 ≤ 2 ^ (M ^ 2) :=
      (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hdiff_le)
    ext d
    simp only [D, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hd_odd⟩
      refine ⟨⟨⟨hd_odd.pos, (Nat.le_of_dvd (by omega) hdvd).trans hpow_le⟩, hd_odd⟩,
        (dvd_two_pow_sub_one_iff_ordTwo_dvd hd_odd).mp hdvd⟩
    · rintro ⟨⟨_, hd_odd⟩, hord⟩
      exact ⟨⟨(dvd_two_pow_sub_one_iff_ordTwo_dvd hd_odd).mpr hord, hpow_ne⟩, hd_odd⟩
  have hswap :
      ∑ p ∈ P, ∑ d ∈ ((2 : ℕ) ^ (p.2 ^ 2 - p.1 ^ 2) - 1).divisors with Odd d, (d : ℝ)⁻¹ =
        ∑ d ∈ D, (d : ℝ)⁻¹ *
          ((P.filter (fun p ↦ ordTwo d ∣ p.2 ^ 2 - p.1 ^ 2)).card : ℝ) := by
    calc ∑ p ∈ P, ∑ d ∈ ((2 : ℕ) ^ (p.2 ^ 2 - p.1 ^ 2) - 1).divisors with Odd d, (d : ℝ)⁻¹
        = ∑ p ∈ P, ∑ d ∈ D,
            if ordTwo d ∣ p.2 ^ 2 - p.1 ^ 2 then (d : ℝ)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [hdiv_eq p hp, Finset.sum_filter]
      _ = ∑ d ∈ D, ∑ p ∈ P,
            if ordTwo d ∣ p.2 ^ 2 - p.1 ^ 2 then (d : ℝ)⁻¹ else 0 := Finset.sum_comm
      _ = ∑ d ∈ D, (d : ℝ)⁻¹ *
            ((P.filter (fun p ↦ ordTwo d ∣ p.2 ^ 2 - p.1 ^ 2)).card : ℝ) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hfiber_card : ∀ d : ℕ,
      (P.filter (fun p ↦ ordTwo d ∣ p.2 ^ 2 - p.1 ^ 2)).card =
        ∑ m ∈ (Finset.Icc 1 (M ^ 2)).filter (ordTwo d ∣ ·), expDiffCount M m := by
    intro d
    have hmaps : ∀ p ∈ P.filter (fun p ↦ ordTwo d ∣ p.2 ^ 2 - p.1 ^ 2),
        p.2 ^ 2 - p.1 ^ 2 ∈ (Finset.Icc 1 (M ^ 2)).filter (ordTwo d ∣ ·) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hdvd⟩
      rcases Finset.mem_filter.mp hpP with ⟨hpR, hlt⟩
      have hc2 : p.2 ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hpR).2)
      have hsq : p.1 ^ 2 < p.2 ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by omega, (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hc2 2)⟩, hdvd⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_dvd : ordTwo d ∣ m := (Finset.mem_filter.mp hm).2
    rw [expDiffCount_def]
    congr 1
    ext p
    simp only [P, Finset.mem_filter]
    exact ⟨fun ⟨⟨⟨hpR, hlt⟩, _⟩, heq⟩ ↦ ⟨hpR, hlt, heq⟩,
      fun ⟨hpR, hlt, heq⟩ ↦ ⟨⟨⟨hpR, hlt⟩, heq.symm ▸ hm_dvd⟩, heq⟩⟩
  have hsum_bound :
      ∑ d ∈ D, (d : ℝ)⁻¹ *
          ((P.filter (fun p ↦ ordTwo d ∣ p.2 ^ 2 - p.1 ^ 2)).card : ℝ) ≤
        K * (M : ℝ) ^ 2 * S_inf := by
    calc ∑ d ∈ D, (d : ℝ)⁻¹ *
            ((P.filter (fun p ↦ ordTwo d ∣ p.2 ^ 2 - p.1 ^ 2)).card : ℝ)
        = ∑ d ∈ D, (d : ℝ)⁻¹ *
            ∑ m ∈ (Finset.Icc 1 (M ^ 2)).filter (ordTwo d ∣ ·),
              (expDiffCount M m : ℝ) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [hfiber_card d, Nat.cast_sum]
      _ ≤ ∑ d ∈ D, (d : ℝ)⁻¹ *
            (K * (M : ℝ) ^ 2 / (ordTwo d : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
          refine Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hexp_bd M (ordTwo d) (ordTwo_pos_of_odd (Finset.mem_filter.mp hd).2)
      _ = K * (M : ℝ) ^ 2 * ∑ d ∈ D,
            if Odd d then (1 : ℝ) / ((d : ℝ) * (ordTwo d : ℝ) ^ (1 - (1 / 2 : ℝ))) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hd_odd : Odd d := (Finset.mem_filter.mp hd).2
          split_ifs
          ring
      _ ≤ K * (M : ℝ) ^ 2 * S_inf := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hsumm.sum_le_tsum D fun k _ ↦ by split_ifs <;> positivity
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hM_sq : (M : ℝ) ^ 2 ≤ Real.log x / Real.log 2 := by
    have hM_le : (M : ℝ) ≤ Real.sqrt (Real.log x / Real.log 2) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    calc (M : ℝ) ^ 2 ≤ (Real.sqrt (Real.log x / Real.log 2)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2
      _ = Real.log x / Real.log 2 := Real.sq_sqrt (div_nonneg hlogx_nn hlog2_pos.le)
  calc ∑ p ∈ P, ∑ d ∈ ((2 : ℕ) ^ (p.2 ^ 2 - p.1 ^ 2) - 1).divisors with Odd d, (d : ℝ)⁻¹
      = ∑ d ∈ D, (d : ℝ)⁻¹ *
          ((P.filter (fun p ↦ ordTwo d ∣ p.2 ^ 2 - p.1 ^ 2)).card : ℝ) := hswap
    _ ≤ K * (M : ℝ) ^ 2 * S_inf := hsum_bound
    _ ≤ K * (Real.log x / Real.log 2) * (S_inf + 1) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hM_sq hK_pos.le) (by linarith) hS_nn ?_
        exact mul_nonneg hK_pos.le (div_nonneg hlogx_nn hlog2_pos.le)
    _ = C * Real.log x := by
        dsimp [C]
        ring

private def repPairCount (S_set : Finset ℕ) (c₁ c₂ : ℕ) : ℕ :=
  ((S_set ×ˢ S_set).filter (fun m ↦ m.1 + 2 ^ (c₁ ^ 2) = m.2 + 2 ^ (c₂ ^ 2))).card

private lemma repPairCount_symm (S_set : Finset ℕ) (c₁ c₂ : ℕ) :
    repPairCount S_set c₁ c₂ = repPairCount S_set c₂ c₁ := by
  refine Finset.card_bij (fun m _ ↦ (m.2, m.1)) (fun m hm ↦ ?_)
    (fun m₁ _ m₂ _ heq ↦ Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
    (fun m hm ↦ ?_)
  · rcases Finset.mem_filter.mp hm with ⟨hmS, hsum⟩
    rcases Finset.mem_product.mp hmS with ⟨hm1, hm2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm2, hm1⟩, hsum.symm⟩
  · rcases Finset.mem_filter.mp hm with ⟨hmS, hsum⟩
    rcases Finset.mem_product.mp hmS with ⟨hm1, hm2⟩
    exact ⟨(m.2, m.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm2, hm1⟩, hsum.symm⟩, rfl⟩

private lemma repPairCount_self (S_set : Finset ℕ) (c : ℕ) :
    repPairCount S_set c c = S_set.card := by
  refine Finset.card_bij (fun m _ ↦ m.1) (fun m hm ↦ ?_)
    (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_) (fun m hm ↦ ?_)
  · exact (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).1
  · have hsum₁ := (Finset.mem_filter.mp hm₁).2
    have hsum₂ := (Finset.mem_filter.mp hm₂).2
    exact Prod.ext heq (by omega)
  · exact ⟨(m, m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm, hm⟩, rfl⟩, rfl⟩

private lemma sum_repPairCount_split (S_set C_set : Finset ℕ) :
    ∑ p ∈ C_set ×ˢ C_set, repPairCount S_set p.1 p.2 =
      C_set.card * S_set.card +
        2 * ∑ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ p.1 < p.2), repPairCount S_set p.1 p.2 := by
  have hpart1 :
      ∑ p ∈ C_set ×ˢ C_set, repPairCount S_set p.1 p.2 =
        ∑ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ p.1 = p.2), repPairCount S_set p.1 p.2 +
          ∑ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ ¬ p.1 = p.2), repPairCount S_set p.1 p.2 :=
    (Finset.sum_filter_add_sum_filter_not (C_set ×ˢ C_set) (fun p ↦ p.1 = p.2)
      (fun p ↦ repPairCount S_set p.1 p.2)).symm
  have hpart2 :
      ∑ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ ¬ p.1 = p.2), repPairCount S_set p.1 p.2 =
        ∑ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ p.1 < p.2), repPairCount S_set p.1 p.2 +
          ∑ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ p.2 < p.1), repPairCount S_set p.1 p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not ((C_set ×ˢ C_set).filter (fun p ↦ ¬ p.1 = p.2))
      (fun p ↦ p.1 < p.2) (fun p ↦ repPairCount S_set p.1 p.2)]
    congr 1 <;> rw [Finset.filter_filter] <;> refine Finset.sum_congr ?_ fun _ _ ↦ rfl <;>
      ext ⟨c₁, c₂⟩ <;> simp only [Finset.mem_filter]
    · exact ⟨fun ⟨hc, _, hlt⟩ ↦ ⟨hc, hlt⟩, fun ⟨hc, hlt⟩ ↦ ⟨hc, Nat.ne_of_lt hlt, hlt⟩⟩
    · exact ⟨fun ⟨hc, hne, hnlt⟩ ↦ ⟨hc, lt_of_le_of_ne (not_lt.mp hnlt) (Ne.symm hne)⟩,
        fun ⟨hc, hlt⟩ ↦ ⟨hc, hlt.ne', not_lt.mpr hlt.le⟩⟩
  have hgt_eq_lt :
      ∑ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ p.2 < p.1), repPairCount S_set p.1 p.2 =
        ∑ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ p.1 < p.2), repPairCount S_set p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ heq ↦ Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
      (fun p hp ↦ ?_) (fun p _ ↦ repPairCount_symm S_set p.1 p.2)
    · rcases Finset.mem_filter.mp hp with ⟨hpC, hgt⟩
      rcases Finset.mem_product.mp hpC with ⟨hp1, hp2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hgt⟩
    · rcases Finset.mem_filter.mp hp with ⟨hpC, hlt⟩
      rcases Finset.mem_product.mp hpC with ⟨hp1, hp2⟩
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hlt⟩, rfl⟩
  have hdiag_card : ((C_set ×ˢ C_set).filter (fun p ↦ p.1 = p.2)).card = C_set.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun c hc ↦ ?_)
    · exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.symm.trans
        (heq.trans (Finset.mem_filter.mp hp₂).2))
    · exact ⟨(c, c), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, hc⟩, rfl⟩, rfl⟩
  have hdiag_eq :
      ∑ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ p.1 = p.2), repPairCount S_set p.1 p.2 =
        C_set.card * S_set.card := by
    calc ∑ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ p.1 = p.2), repPairCount S_set p.1 p.2
        = ∑ _p ∈ (C_set ×ˢ C_set).filter (fun p ↦ p.1 = p.2), S_set.card := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [(Finset.mem_filter.mp hp).2, repPairCount_self]
      _ = ((C_set ×ˢ C_set).filter (fun p ↦ p.1 = p.2)).card * S_set.card := by simp
      _ = C_set.card * S_set.card := by rw [hdiag_card]
  rw [hpart1, hpart2, hgt_eq_lt, two_mul, hdiag_eq]

private lemma sum_panZhangRepCount_sq_le_sum_repPairCount {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, panZhangRepCount n ^ 2 ≤
      ∑ p ∈ Finset.range (⌊Real.sqrt (Real.log x / Real.log 2)⌋₊ + 1) ×ˢ
        Finset.range (⌊Real.sqrt (Real.log x / Real.log 2)⌋₊ + 1),
        repPairCount ((Finset.range (⌊x⌋₊ + 1)).filter IsSumTwoSquares) p.1 p.2 := by
  have hx_nonneg : 0 ≤ x := by linarith
  let M : ℕ := ⌊Real.sqrt (Real.log x / Real.log 2)⌋₊
  let S_set : Finset ℕ := (Finset.range (⌊x⌋₊ + 1)).filter IsSumTwoSquares
  let C_set : Finset ℕ := Finset.range (M + 1)
  let Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((S_set ×ˢ C_set) ×ˢ (S_set ×ˢ C_set)).filter
      (fun q ↦ q.1.1 + 2 ^ (q.1.2 ^ 2) = q.2.1 + 2 ^ (q.2.2 ^ 2))
  let R : ℕ → Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    fun n ↦ panZhangRepFinset n ×ˢ panZhangRepFinset n
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 ⌊x⌋₊ : Set ℕ) R := by
    intro n₁ _ n₂ _ hne
    refine Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ ?_
    have heq₁ := (mem_panZhangRepFinset_iff.mp (Finset.mem_product.mp hq₁).1).2
    have heq₂ := (mem_panZhangRepFinset_iff.mp (Finset.mem_product.mp hq₂).1).2
    exact hne (heq₁.symm.trans heq₂)
  have hsub : (Finset.Icc 1 ⌊x⌋₊).biUnion R ⊆ Q := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨n, hn, hqR⟩
    have hn_le : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
    rcases Finset.mem_product.mp hqR with ⟨hq1, hq2⟩
    obtain ⟨hm1, hsum1⟩ := mem_panZhangRepFinset_iff.mp hq1
    obtain ⟨hm2, hsum2⟩ := mem_panZhangRepFinset_iff.mp hq2
    have hm1_le : q.1.1 ≤ ⌊x⌋₊ := (Nat.le_add_right _ _).trans (hsum1.trans_le hn_le)
    have hm2_le : q.2.1 ≤ ⌊x⌋₊ := (Nat.le_add_right _ _).trans (hsum2.trans_le hn_le)
    have hm1_mem : q.1.1 ∈ S_set := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm1_le), hm1⟩
    have hm2_mem : q.2.1 ∈ S_set := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm2_le), hm2⟩
    have hc1_le : q.1.2 ≤ M := by
      refine (two_pow_sq_le_iff_le_floor_sqrt_log (by linarith) q.1.2).mp ?_
      have hnat : 2 ^ (q.1.2 ^ 2) ≤ ⌊x⌋₊ := (Nat.le_add_left _ _).trans (hsum1.trans_le hn_le)
      exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hx_nonneg)
    have hc2_le : q.2.2 ≤ M := by
      refine (two_pow_sq_le_iff_le_floor_sqrt_log (by linarith) q.2.2).mp ?_
      have hnat : 2 ^ (q.2.2 ^ 2) ≤ ⌊x⌋₊ := (Nat.le_add_left _ _).trans (hsum2.trans_le hn_le)
      exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hx_nonneg)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hm1_mem, Finset.mem_range.mpr (Nat.lt_succ_of_le hc1_le)⟩,
        Finset.mem_product.mpr ⟨hm2_mem, Finset.mem_range.mpr (Nat.lt_succ_of_le hc2_le)⟩⟩,
      hsum1.trans hsum2.symm⟩
  have hmaps : ∀ q ∈ Q, (q.1.2, q.2.2) ∈ C_set ×ˢ C_set := by
    intro q hq
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hq).1 with ⟨hq1, hq2⟩
    exact Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp hq1).2, (Finset.mem_product.mp hq2).2⟩
  have hQ_eq : Q.card = ∑ p ∈ C_set ×ˢ C_set, repPairCount S_set p.1 p.2 := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    refine Finset.card_bij (fun q _ ↦ (q.1.1, q.2.1)) (fun q hq ↦ ?_)
      (fun q₁ h₁ q₂ h₂ heq ↦ ?_) (fun m hm ↦ ?_)
    · rcases Finset.mem_filter.mp hq with ⟨hqQ, hpeq⟩
      rcases Finset.mem_filter.mp hqQ with ⟨hqP, hsum⟩
      rcases Finset.mem_product.mp hqP with ⟨hq1, hq2⟩
      have h1 : q.1.2 = p.1 := (Prod.ext_iff.mp hpeq).1
      have h2 : q.2.2 = p.2 := (Prod.ext_iff.mp hpeq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp hq1).1, (Finset.mem_product.mp hq2).1⟩, by rwa [← h1, ← h2]⟩
    · have hpeq₁ := (Finset.mem_filter.mp h₁).2
      have hpeq₂ := (Finset.mem_filter.mp h₂).2
      have hm1 : q₁.1.1 = q₂.1.1 := (Prod.ext_iff.mp heq).1
      have hm2 : q₁.2.1 = q₂.2.1 := (Prod.ext_iff.mp heq).2
      have hc1 : q₁.1.2 = q₂.1.2 :=
        (Prod.ext_iff.mp hpeq₁).1.trans (Prod.ext_iff.mp hpeq₂).1.symm
      have hc2 : q₁.2.2 = q₂.2.2 :=
        (Prod.ext_iff.mp hpeq₁).2.trans (Prod.ext_iff.mp hpeq₂).2.symm
      exact Prod.ext (Prod.ext hm1 hc1) (Prod.ext hm2 hc2)
    · rcases Finset.mem_filter.mp hm with ⟨hmS, hsum⟩
      rcases Finset.mem_product.mp hmS with ⟨hm1, hm2⟩
      refine ⟨((m.1, p.1), (m.2, p.2)), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hm1, hp1⟩,
          Finset.mem_product.mpr ⟨hm2, hp2⟩⟩, hsum⟩, rfl⟩, rfl⟩
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, panZhangRepCount n ^ 2
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (R n).card := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [panZhangRepCount_def, sq, Finset.card_product]
    _ = ((Finset.Icc 1 ⌊x⌋₊).biUnion R).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Q.card := Finset.card_le_card hsub
    _ = ∑ p ∈ C_set ×ˢ C_set, repPairCount S_set p.1 p.2 := hQ_eq

/-- Second-moment upper bound for `Papers.arxiv_2609_37508.panZhangRepCount`: there exists `C > 0`
such that `∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (panZhangRepCount n : ℝ) ^ 2 ≤ C * x` for all `x ≥ 2`. -/
theorem secondMoment_panZhangRepCount_le :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (panZhangRepCount n : ℝ) ^ 2 ≤ C * x := by
  obtain ⟨C₁, hC₁_pos, hdiag⟩ := card_filter_range_isSumTwoSquares_le
  obtain ⟨C₂, hC₂_pos, hcorr⟩ := correlation_sumTwoSquares_le_sum_odd_divisors
  obtain ⟨C₃, hC₃_pos, hoff⟩ := sum_offDiag_ordTwo_sum_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqrt_log2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
  let C : ℝ := 2 * C₁ / Real.sqrt (Real.log 2) + 2 * C₂ * C₃
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt_logx_pos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlogx_pos
  let M : ℕ := ⌊Real.sqrt (Real.log x / Real.log 2)⌋₊
  let S_set : Finset ℕ := (Finset.range (⌊x⌋₊ + 1)).filter IsSumTwoSquares
  let C_set : Finset ℕ := Finset.range (M + 1)
  have hnat_bound :
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, panZhangRepCount n ^ 2 ≤
        C_set.card * S_set.card +
          2 * ∑ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ p.1 < p.2), repPairCount S_set p.1 p.2 :=
    (sum_panZhangRepCount_sq_le_sum_repPairCount hx).trans_eq (sum_repPairCount_split S_set C_set)
  have hdiag_real : ((C_set.card * S_set.card : ℕ) : ℝ) ≤
      (2 * C₁ / Real.sqrt (Real.log 2)) * x := by
    rw [Nat.cast_mul, Finset.card_range]
    have hratio1 : 1 ≤ Real.log x / Real.log 2 :=
      (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) hx)
    have hsqrt1 : 1 ≤ Real.sqrt (Real.log x / Real.log 2) :=
      (Real.sqrt_one.symm).trans_le (Real.sqrt_le_sqrt hratio1)
    have hM_le : (M : ℝ) ≤ Real.sqrt (Real.log x / Real.log 2) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (Real.log x) / Real.sqrt (Real.log 2) := by
      push_cast
      rw [mul_div_assoc, ← Real.sqrt_div hlogx_pos.le]
      linarith
    have hS_bd : (S_set.card : ℝ) ≤ C₁ * (x / Real.sqrt (Real.log x)) := hdiag x hx
    have hcalc : (2 * Real.sqrt (Real.log x) / Real.sqrt (Real.log 2)) *
        (C₁ * (x / Real.sqrt (Real.log x))) = (2 * C₁ / Real.sqrt (Real.log 2)) * x := by
      field_simp [hsqrt_logx_pos.ne', hsqrt_log2_pos.ne']
    calc ((M + 1 : ℕ) : ℝ) * (S_set.card : ℝ)
        ≤ (2 * Real.sqrt (Real.log x) / Real.sqrt (Real.log 2)) *
            (C₁ * (x / Real.sqrt (Real.log x))) :=
          mul_le_mul hM1_le hS_bd (Nat.cast_nonneg _) (by positivity)
      _ = (2 * C₁ / Real.sqrt (Real.log 2)) * x := hcalc
  have hoff_real :
      ((∑ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ p.1 < p.2), repPairCount S_set p.1 p.2 : ℕ) : ℝ) ≤
        (C₂ * C₃) * x := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ p.1 < p.2),
        (repPairCount S_set p.1 p.2 : ℝ) ≤
          C₂ * (x / Real.log x) *
            ∑ d ∈ ((2 : ℕ) ^ (p.2 ^ 2 - p.1 ^ 2) - 1).divisors with Odd d, (d : ℝ)⁻¹ := by
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hsq_lt : p.1 ^ 2 < p.2 ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
      let h : ℕ := 2 ^ (p.2 ^ 2) - 2 ^ (p.1 ^ 2)
      have hh_pos : 0 < h := by
        have hpow_lt : 2 ^ (p.1 ^ 2) < 2 ^ (p.2 ^ 2) := Nat.pow_lt_pow_right (by decide) hsq_lt
        omega
      have hpair_le : repPairCount S_set p.1 p.2 ≤
          ((Finset.range (⌊x⌋₊ + 1)).filter fun n ↦
            IsSumTwoSquares n ∧ IsSumTwoSquares (n + h)).card := by
        refine Finset.card_le_card_of_injOn (fun m ↦ m.2) (fun m hm ↦ ?_) ?_
        · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hm) with ⟨hmS, hsum⟩
          rcases Finset.mem_product.mp hmS with ⟨hm1, hm2⟩
          have hpow_le : 2 ^ (p.1 ^ 2) ≤ 2 ^ (p.2 ^ 2) :=
            Nat.pow_le_pow_right (by decide) hsq_lt.le
          have hm1_eq : m.2 + h = m.1 := by dsimp [h]; omega
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hm2).1, (Finset.mem_filter.mp hm2).2,
              hm1_eq ▸ (Finset.mem_filter.mp hm1).2⟩)
        · intro m₁ hm₁ m₂ hm₂ heq
          dsimp only at heq
          have hsum₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).2
          have hsum₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).2
          exact Prod.ext (by omega) heq
      have hcorr_p := hcorr x hx h hh_pos
      have hdiv_same :
          h.divisors.filter Odd = ((2 : ℕ) ^ (p.2 ^ 2 - p.1 ^ 2) - 1).divisors.filter Odd :=
        divisors_filter_odd_two_pow_sub_two_pow hsq_lt
      rw [hdiv_same] at hcorr_p
      exact (Nat.cast_le.mpr hpair_le).trans hcorr_p
    have hoff_x := hoff x hx
    calc ∑ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ p.1 < p.2), (repPairCount S_set p.1 p.2 : ℝ)
        ≤ ∑ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ p.1 < p.2),
            C₂ * (x / Real.log x) *
              ∑ d ∈ ((2 : ℕ) ^ (p.2 ^ 2 - p.1 ^ 2) - 1).divisors with Odd d, (d : ℝ)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = C₂ * (x / Real.log x) *
            ∑ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ p.1 < p.2),
              ∑ d ∈ ((2 : ℕ) ^ (p.2 ^ 2 - p.1 ^ 2) - 1).divisors with Odd d, (d : ℝ)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C₂ * (x / Real.log x) * (C₃ * Real.log x) :=
          mul_le_mul_of_nonneg_left hoff_x (by positivity)
      _ = (C₂ * C₃) * x := by field_simp [hlogx_pos.ne']
  have hcast : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (panZhangRepCount n : ℝ) ^ 2 ≤
      ((C_set.card * S_set.card : ℕ) : ℝ) +
        2 * ((∑ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ p.1 < p.2),
          repPairCount S_set p.1 p.2 : ℕ) : ℝ) := by
    exact_mod_cast hnat_bound
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (panZhangRepCount n : ℝ) ^ 2
      ≤ ((C_set.card * S_set.card : ℕ) : ℝ) +
          2 * ((∑ p ∈ (C_set ×ˢ C_set).filter (fun p ↦ p.1 < p.2),
            repPairCount S_set p.1 p.2 : ℕ) : ℝ) := hcast
    _ ≤ (2 * C₁ / Real.sqrt (Real.log 2)) * x + 2 * ((C₂ * C₃) * x) := by linarith
    _ = C * x := by dsimp [C]; ring

end Papers.arxiv_2609_37508
