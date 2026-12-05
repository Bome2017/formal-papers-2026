module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meisam Mohammady, "A Nonlinear Deficiency
   Identity for the Riemann Zeta Function with Optimal Approximation Rates", arXiv:2604.16530
   (v3), https://arxiv.org/abs/2604.16530. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16530.Asymptotics
public import Papers.arxiv_2604_16530.OptimalityAndSpectral

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Source Discrepancy Counterexamples

This module provides compiling counterexamples on genuine carriers for three mathematical
discrepancies in `main.tex` (`arXiv:2604.16530v3`):

1. **Universal `p = 2` rate on `(2, 3)`**: Section 3.2 (lines 503–508) states
   `B_n^{(2,q)} - ζ(q) = O(n^{-2})` for all `q > 2`. For `2 < q < 3`,
   `min(2, q - 1) = q - 1 < 2`, so the direct target tail `t_n^{(q)} ≍ n^{-(q - 1)}` dominates
   `O(n^{-2})` and `B_n^{(2,q)} - ζ(q) ≠ O(n^{-2})` (proved in general by
   `not_universal_base_two_isBigO_of_lt_three` and instantiated at `q = 5 / 2` by
   `not_universal_base_two_isBigO_five_halves`).
2. **Shifted integral lower bound in Appendix A.1**: Line 614 writes `∫_n^∞ x^{-p} dx ≤ t_n^{(p)}`
   in the proof of `lem:tail` (whereas Section 3.2, line 382, writes the exact lower limit `n + 1`).
   At `p = 2, n = 2`, `x ↦ x^{-2}` is integrable on `(2, ∞)` and
   `∫ x in (2, ∞), x^{-2} = 1 / 2 > π^2 / 6 - 5 / 4 = t_2^{(2)}`
   (`not_appendix_tail_lower_bound`).
3. **Algebraic equation and `(2, 3)` range in Appendix C**: Lines 715–732 state `prop:optimal`
   (`p = q - 1` maximizes `min(2p - 2, q - 1)`) for `q > 2` and derive it from `2p - 2 = q - 1`;
   at `q = 4`, `2(q - 1) - 2 = 4 ≠ 3 = q - 1` (`not_appendix_optimal_eq`), and for every
   `2 < q < 3` (instantiated at `q = 5 / 2`), `p_* = (q + 1) / 2 ∈ (1, q)` strictly exceeds
   `p = q - 1` in convergence rate (`not_appendix_optimal_choice_of_lt_three`,
   `not_appendix_optimal_choice_lt_three`).

## Main declarations

- `Papers.«arxiv-2604.16530».not_universal_base_two_isBigO_of_lt_three`: disproof of
  `B_n^{(2,q)} - ζ(q) = O(n^{-2})` for every `2 < q < 3`.
- `Papers.«arxiv-2604.16530».not_universal_base_two_isBigO_five_halves`: explicit counterexample at
  `q = 5 / 2`.
- `Papers.«arxiv-2604.16530».not_appendix_tail_lower_bound`: disproof at `p = 2, n = 2` of the
  shifted improper integral lower bound `∫ x in (n, ∞), x^{-p} ≤ t_n^{(p)}`.
- `Papers.«arxiv-2604.16530».not_appendix_optimal_eq`: disproof at `q = 4` of
  `2(q - 1) - 2 = q - 1`.
- `Papers.«arxiv-2604.16530».not_appendix_optimal_choice_of_lt_three`: for every `2 < q < 3`,
  `p = q - 1` does not maximize `r(p)` on `(1, q)`.
- `Papers.«arxiv-2604.16530».not_appendix_optimal_choice_lt_three`: explicit counterexample at
  `q = 5 / 2` showing `p = q - 1` is strictly suboptimal on `(1, q)`.

## Source correspondence (`main.tex`, `arXiv:2604.16530v3`)

- Section 3.2 (lines 503–508): `not_universal_base_two_isBigO_of_lt_three`,
  `not_universal_base_two_isBigO_five_halves`.
- Appendix A.1 (`\label{lem:tail}`, line 614): `not_appendix_tail_lower_bound`.
- Appendix C (`\label{prop:optimal}`, lines 715–732): `not_appendix_optimal_eq`,
  `not_appendix_optimal_choice_of_lt_three`, `not_appendix_optimal_choice_lt_three`.
-/

public section

namespace Papers.arxiv_2604_16530

open Asymptotics Filter MeasureTheory Topology

/-- For every `2 < q < 3`, `B_n^{(2,q)} - ζ(q)` is not `O(n^{-2})` as `n → ∞`. -/
theorem not_universal_base_two_isBigO_of_lt_three {q : ℝ} (hq2 : 2 < q) (hq3 : q < 3) :
    ¬ ((fun n : ℕ ↦ correctedDeficiencyEstimator 2 q n - zetaReal q) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ))) := by
  intro hbig
  have hp2 : (1 : ℝ) < 2 := by norm_num
  have hq1 : 1 < q := by linarith
  have hexp := correctedDeficiencyEstimator_sub_zeta_expansion hp2 q
  have hcube : (fun n : ℕ ↦ (zetaTail 2 n) ^ 3) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) := by
    have h3 : (fun n : ℕ ↦ (zetaTail 2 n) ^ 3) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℝ)) := by
      refine ((zetaTail_isBigO hp2).pow 3).congr' EventuallyEq.rfl ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-((2 : ℝ) - 1))) 3, ← Real.rpow_mul hn_pos.le]
      congr 1
      push_cast
      ring
    refine h3.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
      one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hquad : (fun n : ℕ ↦ (zetaTail 2 n) ^ 2) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) := by
    simpa [show -(2 * (2 : ℝ) - 2) = -2 by norm_num] using zetaTail_sq_isBigO hp2
  have hrem := hexp.trans hcube
  have htail_q : (fun n : ℕ ↦ zetaTail q n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) := by
    have hdiff := ((hbig.sub hrem).sub (hquad.const_mul_left
      (-(q * (q - 2) / (2 * 2 ^ 2)) * (zetaReal 2) ^ (q / 2 - 2)))).neg_left
    refine hdiff.congr' ?_ EventuallyEq.rfl
    filter_upwards with n
    ring
  obtain ⟨C, hC⟩ := htail_q.bound
  rw [eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  let C' : ℝ := max C 0 * (q - 1) * 2 ^ (q - 1)
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 - q)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 3 - q)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually_gt_atTop C')
  let n : ℕ := max (max N M) 1
  have hnN : N ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hnM : M ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hn1 : 1 ≤ n := le_max_right _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound_n := hN n hnN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zetaTail_pos hq1 n),
    abs_of_pos (by positivity)] at hbound_n
  have hlow := (zetaTail_bounds hq1 hn1).1
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
  have hn_add_le : ((n + 1 : ℝ)) ^ (q - 1) ≤ (2 * (n : ℝ)) ^ (q - 1) := by
    refine Real.rpow_le_rpow (by positivity) ?_ hq1_pos.le
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    linarith
  have hmul_pow : (2 * (n : ℝ)) ^ (q - 1) = 2 ^ (q - 1) * (n : ℝ) ^ (q - 1) :=
    Real.mul_rpow zero_le_two hn_pos.le
  have hstep1 : 1 ≤ max C 0 * (q - 1) * ((n + 1 : ℝ)) ^ (q - 1) * (n : ℝ) ^ (-2 : ℝ) := by
    have hleC : zetaTail q n ≤ max C 0 * (n : ℝ) ^ (-2 : ℝ) :=
      hbound_n.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    have hden_pos : 0 < (q - 1) * ((n + 1 : ℝ)) ^ (q - 1) := by positivity
    have hlow' : 1 ≤ zetaTail q n * ((q - 1) * ((n + 1 : ℝ)) ^ (q - 1)) := by
      rw [one_div] at hlow
      exact (inv_le_iff_one_le_mul₀ hden_pos).mp hlow
    calc (1 : ℝ) ≤ zetaTail q n * ((q - 1) * ((n + 1 : ℝ)) ^ (q - 1)) := hlow'
      _ ≤ (max C 0 * (n : ℝ) ^ (-2 : ℝ)) * ((q - 1) * ((n + 1 : ℝ)) ^ (q - 1)) :=
          mul_le_mul_of_nonneg_right hleC hden_pos.le
      _ = max C 0 * (q - 1) * ((n + 1 : ℝ)) ^ (q - 1) * (n : ℝ) ^ (-2 : ℝ) := by ring
  have hstep2 : max C 0 * (q - 1) * ((n + 1 : ℝ)) ^ (q - 1) * (n : ℝ) ^ (-2 : ℝ) ≤
      C' * ((n : ℝ) ^ (q - 1) * (n : ℝ) ^ (-2 : ℝ)) := by
    dsimp only [C']
    have hnonneg : 0 ≤ max C 0 * (q - 1) := mul_nonneg (le_max_right C 0) hq1_pos.le
    calc max C 0 * (q - 1) * ((n + 1 : ℝ)) ^ (q - 1) * (n : ℝ) ^ (-2 : ℝ)
        ≤ max C 0 * (q - 1) * (2 ^ (q - 1) * (n : ℝ) ^ (q - 1)) * (n : ℝ) ^ (-2 : ℝ) := by
          gcongr
          rw [← hmul_pow]
          exact hn_add_le
      _ = max C 0 * (q - 1) * 2 ^ (q - 1) * ((n : ℝ) ^ (q - 1) * (n : ℝ) ^ (-2 : ℝ)) := by ring
  have hpow_comb : (n : ℝ) ^ (3 - q) * ((n : ℝ) ^ (q - 1) * (n : ℝ) ^ (-2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    have hexp : 3 - q + (q - 1 + -2) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hgt := hM n hnM
  have htail_pow_pos : 0 < (n : ℝ) ^ (q - 1) * (n : ℝ) ^ (-2 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hn_pos _)
  have hprod : C' * ((n : ℝ) ^ (q - 1) * (n : ℝ) ^ (-2 : ℝ)) < 1 :=
    calc C' * ((n : ℝ) ^ (q - 1) * (n : ℝ) ^ (-2 : ℝ))
        < (n : ℝ) ^ (3 - q) * ((n : ℝ) ^ (q - 1) * (n : ℝ) ^ (-2 : ℝ)) :=
          mul_lt_mul_of_pos_right hgt htail_pow_pos
      _ = 1 := hpow_comb
  linarith

/-- Explicit counterexample at `q = 5 / 2 ∈ (2, 3)` to `B_n^{(2,q)} - ζ(q) = O(n^{-2})`. -/
theorem not_universal_base_two_isBigO_five_halves :
    ¬ ((fun n : ℕ ↦ correctedDeficiencyEstimator 2 (5 / 2 : ℝ) n - zetaReal (5 / 2 : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ))) :=
  not_universal_base_two_isBigO_of_lt_three (by norm_num) (by norm_num)

/-- At `p = 2, n = 2`, `x ↦ x^{-2}` is integrable on `(2, ∞)` and the unshifted improper integral
`∫_2^∞ x^{-2} dx = 1 / 2` strictly exceeds `t_2^{(2)} = π^2 / 6 - 5 / 4`. -/
theorem not_appendix_tail_lower_bound :
    IntegrableOn (fun x : ℝ ↦ x ^ (-(2 : ℝ))) (Set.Ioi (2 : ℝ)) ∧
      ¬ ((∫ x : ℝ in Set.Ioi (2 : ℝ), x ^ (-(2 : ℝ))) ≤ zetaTail 2 2) := by
  refine ⟨integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num), ?_⟩
  rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num), zetaTail_def, zetaReal_two,
    zetaPartialSum_succ, zetaPartialSum_one]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_nonneg : 0 ≤ Real.pi := Real.pi_nonneg
  have hpi_sq : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith
  norm_num at *
  linarith

/-- At `q = 4`, `p = q - 1 = 3` does not satisfy `2p - 2 = q - 1`. -/
theorem not_appendix_optimal_eq :
    let q : ℝ := 4
    let p : ℝ := q - 1
    2 * p - 2 ≠ q - 1 := by
  norm_num

/-- For every `2 < q < 3`, `p = q - 1` lies in `(1, q)` yet fails to maximize
`min(2p - 2, q - 1)` over admissible `p ∈ (1, q)` because `p_* = (q + 1) / 2 ∈ (1, q)` achieves a
strictly larger exponent. -/
theorem not_appendix_optimal_choice_of_lt_three {q : ℝ} (hq2 : 2 < q) (hq3 : q < 3) :
    1 < q - 1 ∧ q - 1 < q ∧
      ¬ (∀ p : ℝ, 1 < p → p < q →
        deficiencyRateExponent p q ≤ deficiencyRateExponent (q - 1) q) := by
  refine ⟨by linarith, by linarith, fun hmax ↦ ?_⟩
  have hpstar := balancingBaseExponent_mem_Ioo hq2
  have hle := hmax (balancingBaseExponent q) hpstar.1 hpstar.2
  have hstar_eq : deficiencyRateExponent (balancingBaseExponent q) q = q - 1 :=
    deficiencyRateExponent_eq_of_ge (by rw [balancingBaseExponent_def])
  have hsub_lt : deficiencyRateExponent (q - 1) q < q - 1 :=
    deficiencyRateExponent_lt_of_lt (by linarith)
  linarith

/-- Explicit counterexample at `q = 5 / 2 ∈ (2, 3)` showing that `p = q - 1` does not maximize
`min(2p - 2, q - 1)` on `(1, q)`. -/
theorem not_appendix_optimal_choice_lt_three :
    deficiencyRateExponent ((5 / 2 : ℝ) - 1) (5 / 2 : ℝ) < (5 / 2 : ℝ) - 1 ∧
      ¬ (∀ p : ℝ, 1 < p → p < (5 / 2 : ℝ) →
        deficiencyRateExponent p (5 / 2 : ℝ) ≤
          deficiencyRateExponent ((5 / 2 : ℝ) - 1) (5 / 2 : ℝ)) := by
  refine ⟨?_, (not_appendix_optimal_choice_of_lt_three (q := 5 / 2)
    (by norm_num) (by norm_num)).2.2⟩
  rw [deficiencyRateExponent_def]
  norm_num

end Papers.arxiv_2604_16530
