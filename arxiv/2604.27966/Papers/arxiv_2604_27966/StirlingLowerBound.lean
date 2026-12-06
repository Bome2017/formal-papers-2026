module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Shiri Chechik, Keerti
   Choudhary, Sarel Cohen, Martin Schirneck, "Simpler and Improved Replacement Path Coverings",
   arXiv:2604.27966, https://arxiv.org/abs/2604.27966. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Rat.Cast.Defs
public import Papers.arxiv_2604_27966.LowerBoundGraph

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stirling's Binomial Lower Bound and Corollary 4 (`arXiv:2604.27966`, Section 5.2)

This module proves Stirling's binomial lower bound (Lemma 15, `lem:Stirling`, `main.tex:1457-1465`)
from Mathlib's `Stirling` library and derives both asymptotic lower-bound regimes of Corollary 4
(`cor:lb`, `main.tex:342-357` and `1434-1503`) with explicit universal constants.

## Main results

* `Papers.arxiv_2604_27966.choose_ge_stirling` and `Papers.arxiv_2604_27966.lemma_stirling`:
  Stirling's binomial lower bound (Lemma 15, `lem:Stirling`, `main.tex:1457-1465`).
* `Papers.arxiv_2604_27966.sum_choose_lower_part1`: explicit closed-form lower bound on
  `∑_{i=0}^{f-1} (L - 2).choose i` for `2 ≤ f ≤ L / 2`.
* `Papers.arxiv_2604_27966.sum_choose_lower_part2`: explicit closed-form lower bound
  `(1 / 8) * 2 ^ L ≤ ∑_{i=0}^{f-1} (L - 2).choose i` for `L ≥ 2` and `f ≥ L / 2`.
* `Papers.arxiv_2604_27966.corollary_lb_part1` and `Papers.arxiv_2604_27966.corollary_lb_part2`:
  Corollary 4 (`cor:lb`, `main.tex:342-357`).
-/

public section

namespace Papers.arxiv_2604_27966

open Filter Topology

/-! ### Robbins' Upper Bound from Mathlib's `Stirling` -/

private theorem log_stirlingSeq_le_log_sqrt_pi_add {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤ 1 / (12 * (n : ℝ)) := by
  have hdiff : ∀ m : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + m)) ≤
        1 / (12 * (n : ℝ)) := by
    intro m
    let f : ℕ → ℝ := fun k ↦ Real.log (Stirling.stirlingSeq (n + k))
    let g : ℕ → ℝ := fun k ↦ 1 / (12 * ((n + k : ℕ) : ℝ))
    have hstep : ∀ k ∈ Finset.range m, f k - f (k + 1) ≤ g k - g (k + 1) := by
      intro k _
      have hrobb := Stirling.log_stirlingSeq_sdiff_le (n + k)
      have hpos1 : (0 : ℝ) < (n + k : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (n + k : ℕ) + 1 := by positivity
      have heq : g k - g (k + 1) = 1 / (12 * ((n + k : ℕ) : ℝ) * (((n + k : ℕ) : ℝ) + 1)) := by
        simp only [g]
        push_cast
        field_simp
        ring
      rw [heq]
      simpa only [f, add_assoc] using hrobb
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    have hg_nonneg : 0 ≤ g m := by simp only [g]; positivity
    have hf0 : f 0 = Real.log (Stirling.stirlingSeq n) := by simp [f]
    have hfm : f m = Real.log (Stirling.stirlingSeq (n + m)) := rfl
    have hg0 : g 0 = 1 / (12 * (n : ℝ)) := by simp [g]
    linarith
  have htend : Tendsto (fun m : ℕ ↦ Real.log (Stirling.stirlingSeq n) -
      Real.log (Stirling.stirlingSeq (n + m))) atTop
      (𝓝 (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) := by
    have h1 : Tendsto (fun m : ℕ ↦ Stirling.stirlingSeq (n + m)) atTop (𝓝 (Real.sqrt Real.pi)) := by
      have hshift : Tendsto (fun m : ℕ ↦ n + m) atTop atTop := by
        simpa only [add_comm] using tendsto_add_atTop_nat n
      exact Stirling.tendsto_stirlingSeq_sqrt_pi.comp hshift
    have h2 : Tendsto (fun m : ℕ ↦ Real.log (Stirling.stirlingSeq (n + m))) atTop
        (𝓝 (Real.log (Real.sqrt Real.pi))) :=
      (Real.continuousAt_log (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))).tendsto.comp h1
    exact tendsto_const_nhds.sub h2
  exact le_of_tendsto htend (Eventually.of_forall hdiff)

private theorem factorial_le_stirling_robbins {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤
      Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n * Real.exp (1 / (12 * (n : ℝ))) := by
  have hn0 : n ≠ 0 := by omega
  have hs_pos : 0 < Stirling.stirlingSeq n := by
    cases n with
    | zero => omega
    | succ m => exact Stirling.stirlingSeq'_pos m
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlog := log_stirlingSeq_le_log_sqrt_pi_add hn
  have hle_exp : Stirling.stirlingSeq n ≤ Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ))) := by
    have h1 : Real.log (Stirling.stirlingSeq n) ≤
        Real.log (Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ)))) := by
      rw [Real.log_mul (ne_of_gt hpi_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
      linarith
    exact (Real.log_le_log_iff hs_pos (by positivity)).mp h1
  have hden_pos : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hfac : (n.factorial : ℝ) =
      Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀ _ (ne_of_gt hden_pos)]
  rw [hfac]
  calc Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n)
      ≤ Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ))) *
          (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) :=
        mul_le_mul_of_nonneg_right hle_exp (le_of_lt hden_pos)
    _ = Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n *
          Real.exp (1 / (12 * (n : ℝ))) := by
        have hsq : Real.sqrt (2 * Real.pi * (n : ℝ)) =
            Real.sqrt Real.pi * Real.sqrt (2 * (n : ℝ)) := by
          rw [← Real.sqrt_mul (le_of_lt Real.pi_pos)]
          congr 1; ring
        rw [hsq]; ring

/-! ### Lemma 15 (`lem:Stirling`, `main.tex:1457-1465`) -/

private theorem sqrt_two_pi_mul_exp_one_ninth_le_sqrt_eight :
    Real.sqrt (2 * Real.pi) * Real.exp (1 / 9 : ℝ) ≤ Real.sqrt 8 := by
  have hexp_le : Real.exp (1 / 9 : ℝ) ≤ 9 / 8 := by
    have h1 : -(1 / 9 : ℝ) + 1 ≤ Real.exp (-(1 / 9 : ℝ)) := Real.add_one_le_exp _
    have h2 : (8 / 9 : ℝ) ≤ (Real.exp (1 / 9 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith
    have h3 : Real.exp (1 / 9 : ℝ) ≤ (8 / 9 : ℝ)⁻¹ := by
      rw [← inv_inv (Real.exp (1 / 9 : ℝ))]
      exact inv_anti₀ (by norm_num) h2
    linarith
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsq : (Real.sqrt (2 * Real.pi) * Real.exp (1 / 9 : ℝ)) ^ 2 ≤ (Real.sqrt 8) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
    have hexp_sq : Real.exp (1 / 9 : ℝ) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by
      nlinarith [Real.exp_pos (1 / 9 : ℝ)]
    nlinarith [Real.pi_pos]
  nlinarith [Real.sqrt_nonneg (2 * Real.pi), Real.exp_pos (1 / 9 : ℝ), Real.sqrt_nonneg 8]

/-- **Lemma 15** (`lem:Stirling`, `main.tex:1457-1465`, integer form):
For all integers `1 ≤ r < k`, letting `x = r / k`,
`choose k r ≥ (1 / √(8 k x (1 - x))) * (1 / x)^r * (1 / (1 - x))^(k - r)`. -/
theorem choose_ge_stirling {k r : ℕ} (hr : 1 ≤ r) (hrk : r < k) :
    (1 / Real.sqrt (8 * (k : ℝ) * ((r : ℝ) / k) * (1 - (r : ℝ) / k))) *
        (1 / ((r : ℝ) / k)) ^ r * (1 / (1 - (r : ℝ) / k)) ^ (k - r) ≤
      (k.choose r : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hkr_pos : (0 : ℝ) < (k - r : ℕ) := Nat.cast_pos.mpr (by omega)
  have h1mx : 1 - (r : ℝ) / k = ((k - r : ℕ) : ℝ) / k := by
    rw [Nat.cast_sub (le_of_lt hrk)]
    field_simp
  have h8eq : 8 * (k : ℝ) * ((r : ℝ) / k) * (1 - (r : ℝ) / k) =
      8 * (r : ℝ) * ((k - r : ℕ) : ℝ) / k := by
    rw [h1mx]; field_simp
  have hinv_x : 1 / ((r : ℝ) / k) = (k : ℝ) / r := by field_simp
  have hinv_1mx : 1 / (1 - (r : ℝ) / k) = (k : ℝ) / ((k - r : ℕ) : ℝ) := by
    rw [h1mx]; field_simp
  rw [h8eq, hinv_x, hinv_1mx]
  by_cases hk2 : k = 2
  · subst hk2
    have hr1 : r = 1 := by omega
    subst hr1
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [h4]
  · by_cases hk3 : k = 3
    · subst hk3
      have h16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h3 : Real.sqrt 3 ≤ 16 / 9 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hrc : r = 1 ∨ r = 2 := by omega
      rcases hrc with rfl | rfl
      · norm_num [h16]; linarith
      · norm_num [h16]; linarith
    · have hk4 : 4 ≤ k := by omega
      have hcomb : (k.choose r : ℝ) =
          (k.factorial : ℝ) / ((r.factorial : ℝ) * ((k - r).factorial : ℝ)) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (le_of_lt hrk)
        have hreal : (k.choose r : ℝ) * (r.factorial : ℝ) * ((k - r).factorial : ℝ) =
            (k.factorial : ℝ) := by exact_mod_cast hnat
        have hden : (r.factorial : ℝ) * ((k - r).factorial : ℝ) ≠ 0 := by positivity
        rw [eq_div_iff hden, ← mul_assoc]
        exact hreal
      have hlow_k := Stirling.le_factorial_stirling k
      have hup_r := factorial_le_stirling_robbins hr
      have hup_kr := factorial_le_stirling_robbins (show 1 ≤ k - r by omega)
      have h12sum : 1 / (12 * (r : ℝ)) + 1 / (12 * ((k - r : ℕ) : ℝ)) ≤ 1 / 9 := by
        by_cases hr1 : r = 1
        · subst hr1
          have hge3 : (3 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k - 1 by omega)
          have h1 : 1 / (12 * ((k - 1 : ℕ) : ℝ)) ≤ 1 / 36 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          norm_num at h1 ⊢
          linarith
        · by_cases hkr1 : k - r = 1
          · have hge3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 3 ≤ r by omega)
            rw [hkr1]
            have h1 : 1 / (12 * (r : ℝ)) ≤ 1 / 36 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
            norm_num at h1 ⊢
            linarith
          · have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
            have hkr2 : (2 : ℝ) ≤ ((k - r : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k - r by omega)
            have h1 : 1 / (12 * (r : ℝ)) ≤ 1 / 24 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            have h2 : 1 / (12 * ((k - r : ℕ) : ℝ)) ≤ 1 / 24 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
      have hconst : Real.sqrt (2 * Real.pi) *
          (Real.exp (1 / (12 * (r : ℝ))) * Real.exp (1 / (12 * ((k - r : ℕ) : ℝ)))) ≤
          Real.sqrt 8 := by
        rw [← Real.exp_add]
        calc Real.sqrt (2 * Real.pi) *
              Real.exp (1 / (12 * (r : ℝ)) + 1 / (12 * ((k - r : ℕ) : ℝ)))
            ≤ Real.sqrt (2 * Real.pi) * Real.exp (1 / 9 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h12sum) (Real.sqrt_nonneg _)
          _ ≤ Real.sqrt 8 := sqrt_two_pi_mul_exp_one_ninth_le_sqrt_eight
      have hden_le : (r.factorial : ℝ) * ((k - r).factorial : ℝ) ≤
          (Real.sqrt (2 * Real.pi * r) * ((r : ℝ) / Real.exp 1) ^ r *
            Real.exp (1 / (12 * (r : ℝ)))) *
          (Real.sqrt (2 * Real.pi * ((k - r : ℕ) : ℝ)) *
            (((k - r : ℕ) : ℝ) / Real.exp 1) ^ (k - r) *
            Real.exp (1 / (12 * ((k - r : ℕ) : ℝ)))) :=
        mul_le_mul hup_r hup_kr (by positivity) (by positivity)
      rw [hcomb]
      have hratio : Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k /
          ((Real.sqrt (2 * Real.pi * r) * ((r : ℝ) / Real.exp 1) ^ r *
            Real.exp (1 / (12 * (r : ℝ)))) *
           (Real.sqrt (2 * Real.pi * ((k - r : ℕ) : ℝ)) *
            (((k - r : ℕ) : ℝ) / Real.exp 1) ^ (k - r) *
            Real.exp (1 / (12 * ((k - r : ℕ) : ℝ))))) ≤
          (k.factorial : ℝ) / ((r.factorial : ℝ) * ((k - r).factorial : ℝ)) := by
        calc _ ≤ (k.factorial : ℝ) /
              ((Real.sqrt (2 * Real.pi * r) * ((r : ℝ) / Real.exp 1) ^ r *
                Real.exp (1 / (12 * (r : ℝ)))) *
               (Real.sqrt (2 * Real.pi * ((k - r : ℕ) : ℝ)) *
                (((k - r : ℕ) : ℝ) / Real.exp 1) ^ (k - r) *
                Real.exp (1 / (12 * ((k - r : ℕ) : ℝ))))) :=
              div_le_div_of_nonneg_right hlow_k (by positivity)
          _ ≤ (k.factorial : ℝ) / ((r.factorial : ℝ) * ((k - r).factorial : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      refine le_trans ?_ hratio
      -- Cancel `exp 1` powers and match `√(2 π)` + `exp(1/(12r)+1/(12(k-r))) ≤ √8`
      have hexp_pow : ((k : ℝ) / Real.exp 1) ^ k /
          (((r : ℝ) / Real.exp 1) ^ r * (((k - r : ℕ) : ℝ) / Real.exp 1) ^ (k - r)) =
          ((k : ℝ) / r) ^ r * ((k : ℝ) / ((k - r : ℕ) : ℝ)) ^ (k - r) := by
        have hk_split : r + (k - r) = k := Nat.add_sub_of_le (le_of_lt hrk)
        have hpk : (k : ℝ) ^ k = (k : ℝ) ^ r * (k : ℝ) ^ (k - r) := by
          rw [← pow_add, hk_split]
        have hpe : (Real.exp 1) ^ k = (Real.exp 1) ^ r * (Real.exp 1) ^ (k - r) := by
          rw [← pow_add, hk_split]
        rw [div_pow, div_pow, div_pow, div_pow, div_pow, hpk, hpe]
        field_simp
      have hsqrt_k : Real.sqrt (2 * Real.pi * k) =
          Real.sqrt (2 * Real.pi) * Real.sqrt k := Real.sqrt_mul (by positivity) k
      have hsqrt_r : Real.sqrt (2 * Real.pi * r) =
          Real.sqrt (2 * Real.pi) * Real.sqrt r := Real.sqrt_mul (by positivity) r
      have hsqrt_kr : Real.sqrt (2 * Real.pi * ((k - r : ℕ) : ℝ)) =
          Real.sqrt (2 * Real.pi) * Real.sqrt ((k - r : ℕ) : ℝ) :=
        Real.sqrt_mul (by positivity) _
      have hsqrt_8 : Real.sqrt (8 * (r : ℝ) * ((k - r : ℕ) : ℝ) / k) =
          Real.sqrt 8 * Real.sqrt r * Real.sqrt ((k - r : ℕ) : ℝ) / Real.sqrt k := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity)]
      rw [hsqrt_k, hsqrt_r, hsqrt_kr, hsqrt_8]
      have hA : Real.sqrt (2 * Real.pi) * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k /
          ((Real.sqrt (2 * Real.pi) * Real.sqrt r * ((r : ℝ) / Real.exp 1) ^ r *
            Real.exp (1 / (12 * (r : ℝ)))) *
           (Real.sqrt (2 * Real.pi) * Real.sqrt ((k - r : ℕ) : ℝ) *
            (((k - r : ℕ) : ℝ) / Real.exp 1) ^ (k - r) *
            Real.exp (1 / (12 * ((k - r : ℕ) : ℝ))))) =
          (Real.sqrt k / (Real.sqrt (2 * Real.pi) *
            (Real.exp (1 / (12 * (r : ℝ))) * Real.exp (1 / (12 * ((k - r : ℕ) : ℝ)))) *
            Real.sqrt r * Real.sqrt ((k - r : ℕ) : ℝ))) *
          (((k : ℝ) / Real.exp 1) ^ k /
            (((r : ℝ) / Real.exp 1) ^ r * (((k - r : ℕ) : ℝ) / Real.exp 1) ^ (k - r))) := by
        have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
        field_simp
      rw [hA, hexp_pow]
      have hB : 1 / (Real.sqrt 8 * Real.sqrt r * Real.sqrt ((k - r : ℕ) : ℝ) / Real.sqrt k) *
          ((k : ℝ) / r) ^ r * ((k : ℝ) / ((k - r : ℕ) : ℝ)) ^ (k - r) =
          (Real.sqrt k / (Real.sqrt 8 * Real.sqrt r * Real.sqrt ((k - r : ℕ) : ℝ))) *
          (((k : ℝ) / r) ^ r * ((k : ℝ) / ((k - r : ℕ) : ℝ)) ^ (k - r)) := by
        field_simp
      rw [hB]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) ?_
      have h1 : Real.sqrt (2 * Real.pi) *
          (Real.exp (1 / (12 * (r : ℝ))) * Real.exp (1 / (12 * ((k - r : ℕ) : ℝ)))) *
          (Real.sqrt r * Real.sqrt ((k - r : ℕ) : ℝ)) ≤
          Real.sqrt 8 * (Real.sqrt r * Real.sqrt ((k - r : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
      linarith

/-- **Lemma 15** (`lem:Stirling`, `main.tex:1457-1465`, verbatim rational-`x` formulation):
For every positive integer `k` and rational `0 < x < 1` such that `x * k = m` is an integer,
`choose k m ≥ (1 / √(8 k x (1 - x))) * (1 / x)^m * (1 / (1 - x))^(k - m)`. -/
theorem lemma_stirling {k m : ℕ} (hk : 1 ≤ k) {x : ℚ} (hx0 : 0 < x) (hx1 : x < 1)
    (hm : (m : ℚ) = x * k) :
    (1 / Real.sqrt (8 * (k : ℝ) * (x : ℝ) * (1 - (x : ℝ)))) *
        (1 / (x : ℝ)) ^ m * (1 / (1 - (x : ℝ))) ^ (k - m) ≤
      (k.choose m : ℝ) := by
  have hk_q : (0 : ℚ) < k := by exact_mod_cast hk
  have hm_pos_q : (0 : ℚ) < m := by rw [hm]; exact mul_pos hx0 hk_q
  have hm_lt_q : (m : ℚ) < k := by rw [hm]; exact mul_lt_of_lt_one_left hk_q hx1
  have hm1 : 1 ≤ m := by
    have : (0 : ℕ) < m := by exact_mod_cast hm_pos_q
    omega
  have hmk : m < k := by exact_mod_cast hm_lt_q
  have hx_eq : (x : ℝ) = (m : ℝ) / k := by
    have hq : x = (m : ℚ) / k := by rw [hm, mul_div_cancel_right₀ _ (ne_of_gt hk_q)]
    rw [hq]; push_cast; rfl
  rw [hx_eq]
  exact choose_ge_stirling hm1 hmk

/-! ### Closed-Form Binomial-Sum Bounds and Corollary 4 (`cor:lb`, `main.tex:342-357`) -/

private theorem one_sub_ge_exp_neg_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have hexp_ge : 1 + 2 * t + 2 * t ^ 2 ≤ Real.exp (2 * t) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * t by linarith) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hprod : 1 ≤ (1 + 2 * t + 2 * t ^ 2) * (1 - t) := by
    have h3 : 2 * t ^ 2 ≤ 1 / 2 := by nlinarith
    nlinarith
  have hmul : 1 ≤ Real.exp (2 * t) * (1 - t) := by
    have h1mt : 0 ≤ 1 - t := by linarith
    calc 1 ≤ (1 + 2 * t + 2 * t ^ 2) * (1 - t) := hprod
      _ ≤ Real.exp (2 * t) * (1 - t) := mul_le_mul_of_nonneg_right hexp_ge h1mt
  have hinv : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (-2 * t)
      = Real.exp (-2 * t) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-2 * t) * (Real.exp (2 * t) * (1 - t)) :=
        mul_le_mul_of_nonneg_left hmul (le_of_lt (Real.exp_pos _))
    _ = (Real.exp (-2 * t) * Real.exp (2 * t)) * (1 - t) := by ring
    _ = 1 - t := by rw [hinv, one_mul]

/-- Closed-form lower bound for `∑_{i=0}^{f-1} (L - 2).choose i` when `2 ≤ f ≤ L / 2`
(`main.tex:1467-1502`), with explicit positive constant `Real.exp (-5 / 2) / Real.sqrt 8`. -/
theorem sum_choose_lower_part1 {f L : ℕ} (hf : 2 ≤ f) (hfL : 2 * f ≤ L) :
    (Real.exp (-5 / 2 : ℝ) / Real.sqrt 8) *
        (Real.sqrt ((f : ℝ) * Real.exp f) * ((L : ℝ) ^ (f - 1) / (f : ℝ) ^ f)) ≤
      ((∑ i ∈ Finset.range f, (L - 2).choose i : ℕ) : ℝ) := by
  have hL4 : 4 ≤ L := by omega
  have hterm : ((L - 2).choose (f - 1) : ℝ) ≤
      ((∑ i ∈ Finset.range f, (L - 2).choose i : ℕ) : ℝ) := by
    have hmem : f - 1 ∈ Finset.range f := Finset.mem_range.mpr (by omega)
    exact_mod_cast Finset.single_le_sum (f := fun i ↦ (L - 2).choose i)
      (fun _ _ ↦ Nat.zero_le _) hmem
  refine le_trans ?_ hterm
  have hstir := choose_ge_stirling (k := L - 2) (r := f - 1) (by omega) (by omega)
  refine le_trans ?_ hstir
  set k : ℕ := L - 2
  set r : ℕ := f - 1
  set x : ℝ := (r : ℝ) / k
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr (by omega)
  have hx_pos : 0 < x := by positivity
  have h1mx_ge : (1 / 2 : ℝ) ≤ 1 - x := by
    have hle : 2 * (r : ℝ) ≤ k := by exact_mod_cast (show 2 * r ≤ k by omega)
    have hx_le : x ≤ 1 / 2 := by
      simp only [x]; rw [div_le_iff₀ hk_pos]; linarith
    linarith
  have h1mx_pos : 0 < 1 - x := by linarith
  have h1mx_le : 1 - x ≤ 1 := by linarith
  -- Factor 1: `(1 / x) ^ r ≥ exp (-2) * (L / r) ^ r`
  have hf1 : Real.exp (-2 : ℝ) * ((L : ℝ) / r) ^ r ≤ (1 / x) ^ r := by
    have hsplit : 1 / x = (1 - 2 / (L : ℝ)) * ((L : ℝ) / r) := by
      simp only [x, k]
      rw [Nat.cast_sub (by omega : 2 ≤ L), Nat.cast_ofNat]
      field_simp
    rw [hsplit, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2L_le : 2 / (L : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hL_pos (by norm_num)]
      have : (4 : ℝ) ≤ L := by exact_mod_cast hL4
      linarith
    have hbase := one_sub_ge_exp_neg_two_mul (by positivity) h2L_le
    calc Real.exp (-2 : ℝ)
        ≤ Real.exp (-(4 * (r : ℝ) / L)) := by
          apply Real.exp_le_exp.mpr
          have h2r : 2 * (r : ℝ) ≤ L := by exact_mod_cast (show 2 * r ≤ L by omega)
          rw [neg_le_neg_iff, div_le_iff₀ hL_pos]
          linarith
      _ = (Real.exp (-2 * (2 / (L : ℝ)))) ^ r := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - 2 / (L : ℝ)) ^ r := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hbase r
  -- Factor 2: `(1 / (1 - x)) ^ (k - r) ≥ exp (-1 / 2) * √(exp f)`
  have hf2 : Real.exp (-1 / 2 : ℝ) * Real.sqrt (Real.exp f) ≤ (1 / (1 - x)) ^ (k - r) := by
    have hinv : Real.exp x ≤ 1 / (1 - x) := by
      have h1 : 1 - x ≤ Real.exp (-x) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
      rw [le_div_iff₀ h1mx_pos]
      calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
        _ = 1 := by rw [← Real.exp_add]; simp
    have hpow : Real.exp ((k - r : ℕ) * x) ≤ (1 / (1 - x)) ^ (k - r) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hinv (k - r)
    have hkr_x : ((r : ℝ) / 2) ≤ ((k - r : ℕ) : ℝ) * x := by
      have hkr_eq : ((k - r : ℕ) : ℝ) = (k : ℝ) * (1 - x) := by
        simp only [x]; rw [Nat.cast_sub (show r ≤ k by omega)]; field_simp
      rw [hkr_eq]
      have hkx : (k : ℝ) * x = r := by simp only [x]; field_simp
      calc (r : ℝ) / 2 = (r : ℝ) * (1 / 2) := by ring
        _ ≤ (r : ℝ) * (1 - x) := mul_le_mul_of_nonneg_left h1mx_ge (le_of_lt hr_pos)
        _ = (k : ℝ) * (1 - x) * x := by rw [← hkx]; ring
    have hsqrt_exp : Real.exp (-1 / 2 : ℝ) * Real.sqrt (Real.exp f) = Real.exp ((r : ℝ) / 2) := by
      have hsq : Real.sqrt (Real.exp f) = Real.exp ((f : ℝ) / 2) := by
        rw [Real.sqrt_eq_iff_mul_self_eq (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)),
          ← Real.exp_add]
        congr 1; ring
      rw [hsq, ← Real.exp_add]
      congr 1
      have hr_cast : (r : ℝ) = (f : ℝ) - 1 := by
        simp only [r]; rw [Nat.cast_sub (by omega : 1 ≤ f), Nat.cast_one]
      rw [hr_cast]; ring
    rw [hsqrt_exp]
    exact (Real.exp_le_exp.mpr hkr_x).trans hpow
  -- Factor 3: `1 / √(8 * r) ≤ 1 / √(8 * k * x * (1 - x))`
  have hf3 : 1 / Real.sqrt (8 * (r : ℝ)) ≤ 1 / Real.sqrt (8 * (k : ℝ) * x * (1 - x)) := by
    have hkx : 8 * (k : ℝ) * x = 8 * (r : ℝ) := by simp only [x]; field_simp
    rw [hkx]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    exact Real.sqrt_le_sqrt (by nlinarith)
  -- Combine with `(1 / √r) * (1 / r)^r ≥ √f / f^f`
  have hrf : Real.sqrt f / (f : ℝ) ^ f ≤ (1 / Real.sqrt r) * (1 / (r : ℝ)) ^ r := by
    have hr_le_f : (r : ℝ) ≤ f := by exact_mod_cast (show r ≤ f by omega)
    have hpow_le : (r : ℝ) ^ r ≤ (f : ℝ) ^ r := pow_le_pow_left₀ (le_of_lt hr_pos) hr_le_f r
    have hsqrt_le : Real.sqrt r ≤ Real.sqrt f := Real.sqrt_le_sqrt hr_le_f
    have hprod : Real.sqrt r * (r : ℝ) ^ r ≤ Real.sqrt f * (f : ℝ) ^ r :=
      mul_le_mul hsqrt_le hpow_le (by positivity) (Real.sqrt_nonneg _)
    have hff : (f : ℝ) ^ f = (f : ℝ) * (f : ℝ) ^ r := by
      rw [← pow_succ', show r + 1 = f by omega]
    have hsqf : Real.sqrt f * Real.sqrt f = f := Real.mul_self_sqrt (le_of_lt hf_pos)
    rw [hff, one_div_pow, one_div_mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc Real.sqrt f * (Real.sqrt r * (r : ℝ) ^ r)
        ≤ Real.sqrt f * (Real.sqrt f * (f : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _)
      _ = (Real.sqrt f * Real.sqrt f) * (f : ℝ) ^ r := by ring
      _ = (f : ℝ) * (f : ℝ) ^ r := by rw [hsqf]
  -- Multiply Factors 1, 2, 3
  have hmul123 :
      (1 / Real.sqrt (8 * (r : ℝ))) * (Real.exp (-2 : ℝ) * ((L : ℝ) / r) ^ r) *
        (Real.exp (-1 / 2 : ℝ) * Real.sqrt (Real.exp f)) ≤
      (1 / Real.sqrt (8 * (k : ℝ) * x * (1 - x))) * (1 / x) ^ r * (1 / (1 - x)) ^ (k - r) := by
    have h12 := mul_le_mul hf3 hf1 (by positivity) (by positivity)
    exact mul_le_mul h12 hf2 (by positivity) (by positivity)
  refine le_trans ?_ hmul123
  have hexp52 : Real.exp (-5 / 2 : ℝ) = Real.exp (-2 : ℝ) * Real.exp (-1 / 2 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hsqrt8r : Real.sqrt (8 * (r : ℝ)) = Real.sqrt 8 * Real.sqrt r :=
    Real.sqrt_mul (by norm_num) _
  have hsqrt_fe : Real.sqrt ((f : ℝ) * Real.exp f) = Real.sqrt f * Real.sqrt (Real.exp f) :=
    Real.sqrt_mul (le_of_lt hf_pos) _
  rw [hexp52, hsqrt8r, hsqrt_fe, div_pow]
  have hr_eq : (1 / (Real.sqrt 8 * Real.sqrt r)) *
      (Real.exp (-2 : ℝ) * ((L : ℝ) ^ r / (r : ℝ) ^ r)) *
      (Real.exp (-1 / 2 : ℝ) * Real.sqrt (Real.exp f)) =
      (Real.exp (-2 : ℝ) * Real.exp (-1 / 2 : ℝ) / Real.sqrt 8) *
      Real.sqrt (Real.exp f) * (L : ℝ) ^ r * ((1 / Real.sqrt r) * (1 / (r : ℝ)) ^ r) := by
    rw [one_div_pow]
    field_simp
  have hl_eq : (Real.exp (-2 : ℝ) * Real.exp (-1 / 2 : ℝ) / Real.sqrt 8) *
      (Real.sqrt f * Real.sqrt (Real.exp f) * ((L : ℝ) ^ r / (f : ℝ) ^ f)) =
      (Real.exp (-2 : ℝ) * Real.exp (-1 / 2 : ℝ) / Real.sqrt 8) *
      Real.sqrt (Real.exp f) * (L : ℝ) ^ r * (Real.sqrt f / (f : ℝ) ^ f) := by
    ring
  rw [hr_eq, hl_eq]
  exact mul_le_mul_of_nonneg_left hrf (by positivity)

/-- Closed-form lower bound `(1 / 8) * 2 ^ L ≤ ∑_{i=0}^{f-1} (L - 2).choose i` when `L ≥ 2` and
`f ≥ L / 2` (`main.tex:1443-1448`). -/
theorem sum_choose_lower_part2 {f L : ℕ} (hL : 2 ≤ L) (hfL : L ≤ 2 * f) :
    (1 / 8 : ℝ) * (2 : ℝ) ^ L ≤ ((∑ i ∈ Finset.range f, (L - 2).choose i : ℕ) : ℝ) := by
  let m := L - 2
  have hnat : 2 ^ m ≤ 2 * ∑ i ∈ Finset.range f, m.choose i := by
    rw [← Nat.sum_range_choose m]
    have h1 : ∑ i ∈ Finset.range (m + 1), m.choose i =
        ∑ i ∈ Finset.range f, m.choose i +
        ∑ i ∈ (Finset.range (m + 1)) \ (Finset.range f), m.choose i := by
      by_cases hfm : f ≤ m + 1
      · exact (Finset.sum_sdiff (Finset.range_mono hfm)).symm.trans (add_comm _ _)
      · have hsub : Finset.range (m + 1) ⊆ Finset.range f := Finset.range_mono (by omega)
        rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.sum_empty, add_zero]
        exact Finset.sum_le_sum_of_subset hsub |>.antisymm (by
          refine Finset.sum_le_sum_of_ne_zero (fun i hi hne ↦ ?_)
          have : i ≤ m := by
            by_contra hgt
            exact hne (Nat.choose_eq_zero_of_lt (by omega))
          exact Finset.mem_range.mpr (by omega))
    rw [h1, two_mul]
    apply Nat.add_le_add_left
    -- Reflect `i ↦ m - i` sending `(range (m + 1)) \ range f` injectively into `range f`
    calc ∑ i ∈ Finset.range (m + 1) \ Finset.range f, m.choose i
        = ∑ i ∈ Finset.range (m + 1) \ Finset.range f, m.choose (m - i) := by
          refine Finset.sum_congr rfl (fun i hi ↦ ?_)
          have him : i ≤ m := by
            have := (Finset.mem_sdiff.mp hi).1
            rw [Finset.mem_range] at this; omega
          exact (Nat.choose_symm him).symm
      _ = ∑ j ∈ (Finset.range (m + 1) \ Finset.range f).image (fun i ↦ m - i), m.choose j := by
          rw [Finset.sum_image]
          intro a ha b hb hab
          dsimp only at hab
          have ha' := Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1
          have hb' := Finset.mem_range.mp (Finset.mem_sdiff.mp hb).1
          omega
      _ ≤ ∑ j ∈ Finset.range f, m.choose j := by
          refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun i hi ↦ ?_)
          have h1' := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
          have h2' := (Finset.mem_sdiff.mp hi).2
          rw [Finset.mem_range] at h2'
          exact Finset.mem_range.mpr (by omega)
  have hreal : ((2 : ℝ) ^ m) ≤ 2 * ((∑ i ∈ Finset.range f, m.choose i : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hpow : (2 : ℝ) ^ L = 4 * (2 : ℝ) ^ m := by
    have : L = m + 2 := by omega
    rw [this, pow_add]; ring
  rw [hpow]
  linarith

/-- **Corollary 4, Part 1** (`cor:lb` clause 1, `main.tex:347-352`):
With explicit universal constant `c = exp (-5 / 2) / √8 > 0`, for all positive integers
`n, f, L` satisfying `2 ≤ f ≤ L / 2` (in particular whenever
`∃ ε > 0, 2 ≤ f ∧ f ≤ (1 - ε) * (L / 2)`), there is an `n`-vertex positively weighted graph whose
every `(L, f)`-RPC has covering value at least `c * min (√(f * exp f) * L^(f - 1) / f^f) n`. -/
theorem corollary_lb_part1 :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n f L : ℕ}, 1 ≤ n → 2 ≤ f → 2 * f ≤ L →
        ∃ W : WeightedDigraph (Fin n),
          ∀ C : ReplacementPathCovering W L f,
            c * min (Real.sqrt ((f : ℝ) * Real.exp f) * ((L : ℝ) ^ (f - 1) / (f : ℝ) ^ f)) (n : ℝ) ≤
              (C.coveringValue : ℝ) := by
  refine ⟨Real.exp (-5 / 2 : ℝ) / Real.sqrt 8, by positivity, fun {n f L} hn hf hfL ↦ ?_⟩
  obtain ⟨W, hW⟩ := theorem_lower_bound hn (by omega : 1 ≤ f) (by omega : 2 ≤ L)
  refine ⟨W, fun C ↦ ?_⟩
  have hlb : (min (∑ i ∈ Finset.range f, (L - 2).choose i) n : ℝ) ≤ (C.coveringValue : ℝ) := by
    exact_mod_cast hW C
  have hc_le1 : Real.exp (-5 / 2 : ℝ) / Real.sqrt 8 ≤ 1 := by
    have h1 : Real.exp (-5 / 2 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have h2 : (1 : ℝ) ≤ Real.sqrt 8 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [div_le_one (by positivity)]
    exact h1.trans h2
  have hsum := sum_choose_lower_part1 hf hfL
  rw [Nat.cast_sum] at hsum
  refine le_trans ?_ hlb
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact min_le_min hsum (by nlinarith)

/-- **Corollary 4, Part 2** (`cor:lb` clause 2, `main.tex:354-355`):
For all positive integers `n, f, L` with `L ≥ 2` and `f ≥ L / 2` (`L ≤ 2 * f`), there is an
`n`-vertex positively weighted graph whose every `(L, f)`-RPC has covering value at least
`(1 / 8) * min (2 ^ L) n`. -/
theorem corollary_lb_part2 :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n f L : ℕ}, 1 ≤ n → 1 ≤ f → 2 ≤ L → L ≤ 2 * f →
        ∃ W : WeightedDigraph (Fin n),
          ∀ C : ReplacementPathCovering W L f,
            c * min ((2 : ℝ) ^ L) (n : ℝ) ≤ (C.coveringValue : ℝ) := by
  refine ⟨1 / 8, by norm_num, fun {n f L} hn hf hL hfL ↦ ?_⟩
  obtain ⟨W, hW⟩ := theorem_lower_bound hn hf hL
  refine ⟨W, fun C ↦ ?_⟩
  have hlb : (min (∑ i ∈ Finset.range f, (L - 2).choose i) n : ℝ) ≤ (C.coveringValue : ℝ) := by
    exact_mod_cast hW C
  have hsum := sum_choose_lower_part2 hL hfL
  rw [Nat.cast_sum] at hsum
  refine le_trans ?_ hlb
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  exact min_le_min hsum (by linarith)

end Papers.arxiv_2604_27966
