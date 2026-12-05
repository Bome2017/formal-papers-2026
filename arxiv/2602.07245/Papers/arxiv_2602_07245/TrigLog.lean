module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Collins, "Computing with
   Continued Logarithms", arXiv:2602.07245, https://arxiv.org/abs/2602.07245. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07245.Bihomographic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trigonometric and Logarithmic Functions on Continued Logarithms

Formalization of Sections 3.3 (`Trigonometric Functions`) and 3.4 (`Logarithms`) of Michael J.
Collins, *Computing with Continued Logarithms* (`arXiv:2602.07245`, 2026):
- Cosine bihomographic recurrence `M^w_n(y) = 1 - w y / (2n(2n-1))` (`eq:cosIter`), alternating
  series bounds `1 - 5 / (4n(2n-1)) < c_n(w) ≤ 1` for `|x| ≤ π / 2` (`w = x^2 < 5/2`), initial
  CL prefix `-1, 0` followed by `⌊log₂((8n^2 - 4n - 5) / 5)⌋` ones, range reductions for `cos`,
  `π = 6 arcsin(1/2)`, `sin(x) = cos(x - π/2)`, and `tan(x) = sin(x) / cos(x)`.
- Logarithm series `log(x) = 2 z g(z^2)` (`z = (x - 1) / (x + 1)`), bihomographic recurrence
  `M^w_n(y) = 1 + (2n-1)/(2n+1) w y` (`eq:logbound`), initial prefix `0` followed by
  `⌊log₂(8(2n+1)/(2n-1))⌋` ones on `1 < x ≤ 2`, range reductions for `x < 1` and `x > 2`, and a
  counterexample to the sign in `(1 - g_n(w))⁻¹ ≥ 8(2n+1)/(2n-1)` at line 404.

## Source correspondence
- Section 3.3 (`eq:cosIter`): `cosStepMatrix`, `cosStep`, `cosHorner`, `cosTail`,
  `tendsto_cosHorner`, `cosTail_succ`, `cosTail_one`, `sq_lt_five_halves_of_abs_le_pi_div_two`,
  `cosTail_bounds`, `cosHatMatrix`, `cosTail_initial_prefix`, `cos_half_turn`, `cos_period_add`,
  `cos_period_sub`, `pi_eq_six_arcsin_half`, `sin_eq_cos_sub_pi_div_two`, `tan_eq_sin_div_cos`,
  `cosHornerWith`, `cosStep_interval_step`, `cosTail_termination`.
- Section 3.4 (`eq:logbound`): `logStepMatrix`, `logStep`, `logHorner`, `logTail`,
  `tendsto_logHorner`, `logTail_succ`, `log_eq_two_mul_cayley_mul_logTail`, `logTail_bounds`,
  `cayley_div_one_sub_le_one_eighth`, `logHatMatrix`, `logTail_initial_prefix`,
  `logTail_erratum_counterexample`, `log_inv_reduction`, `log_div_two_reduction`, `logTail_one`,
  `logHornerWith`, `logStep_interval_step`, `logTail_termination`.

## Formalization Notes
- Section 3.4 (line 404): the compiled text states `(1 - g_n(w))⁻¹ ≥ 8(2n+1)/(2n-1)` for
  `1 ≤ x ≤ 2`, which has the wrong sign since `g_n(w) > 1` on `(0, 1)`. The repaired inequality
  `(g_n(w) - 1)⁻¹ ≥ 8(2n+1)/(2n-1)` is proved in `logTail_initial_prefix` and the counterexample
  at `x = 2, n = 1` is proved in `logTail_erratum_counterexample`. See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2602_07245

open Real Filter Topology

/-! ### Section 3.3: Cosine Recurrence and Tail Series (`eq:cosIter`) -/

/-- Bihomographic matrix `M_n = ((-1, 0, 0, 2n(2n-1)), (0, 0, 0, 2n(2n-1)))` for `cos`
(line 362). -/
def cosStepMatrix (n : ℕ) : Matrix (Fin 2) (Fin 4) ℤ :=
  bihomMat (-1) 0 0 (2 * (n : ℤ) * (2 * (n : ℤ) - 1))
    0 0 0 (2 * (n : ℤ) * (2 * (n : ℤ) - 1))

/-- Homographic cosine step `M^w_n(y) = 1 - w y / (2n(2n-1))` (line 362). -/
noncomputable def cosStep (n : ℕ) (w y : ℝ) : ℝ :=
  1 - w * y / (2 * (n : ℝ) * (2 * (n : ℝ) - 1))

@[simp]
theorem bihomEvalZ_cosStepMatrix {n : ℕ} (hn : 1 ≤ n) (w y : ℝ) :
    bihomEvalZ (cosStepMatrix n) w y = cosStep n w y := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simp only [cosStepMatrix, bihomEvalZ_bihomMat, cosStep, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_sub, zero_mul,
    add_zero, zero_add]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h2n1 : 2 * (n : ℝ) + -1 ≠ 0 := by linarith
  have h2n1' : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hn0, h2n1, h2n1']
  ring

/-- Normalized factorial coefficient `(2n - 2)! / (2(n + k) - 2)!` in `eq:cosIter`. -/
noncomputable def cosCoeff (n k : ℕ) : ℝ :=
  ((2 * n - 2).factorial : ℝ) / (((2 * (n + k) - 2).factorial : ℝ))

private lemma cosCoeff_pos (n k : ℕ) : 0 < cosCoeff n k := by
  unfold cosCoeff
  have : 0 < (2 * n - 2).factorial := Nat.factorial_pos _
  have : 0 < (2 * (n + k) - 2).factorial := Nat.factorial_pos _
  positivity

private lemma cosCoeff_succ_index {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    cosCoeff n (k + 1) = cosCoeff (n + 1) k / (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) := by
  unfold cosCoeff
  have hfac : ((2 * (n + 1) - 2).factorial : ℝ) =
      (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) * ((2 * n - 2).factorial : ℝ) := by
    have hnat : (2 * (n + 1) - 2).factorial = (2 * n) * ((2 * n - 1) * (2 * n - 2).factorial) := by
      have h1 : 2 * (n + 1) - 2 = (2 * n - 1) + 1 := by omega
      have h2 : 2 * n - 1 = (2 * n - 2) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
      have : (2 * n - 2) + 1 + 1 = 2 * n := by omega
      rw [this]
    have hcast : (((2 * (n + 1) - 2).factorial : ℕ) : ℝ) =
        ((2 * n : ℕ) : ℝ) * (((2 * n - 1 : ℕ) : ℝ) * ((2 * n - 2).factorial : ℝ)) := by
      exact_mod_cast hnat
    have hsub : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast, hsub]
    push_cast
    ring
  have hidx : 2 * (n + (k + 1)) - 2 = 2 * (n + 1 + k) - 2 := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden1 : 2 * (n : ℝ) * (2 * (n : ℝ) - 1) ≠ 0 := by nlinarith
  have hden2 : (((2 * (n + 1 + k) - 2).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hidx, hfac, div_div, div_eq_div_iff hden2 (mul_ne_zero hden2 hden1)]
  ring

private lemma cosCoeff_succ_term {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    cosCoeff n (k + 1) =
      cosCoeff n k / ((2 * ((n + k : ℕ) : ℝ) - 1) * (2 * ((n + k : ℕ) : ℝ))) := by
  unfold cosCoeff
  have hfac : ((2 * (n + (k + 1)) - 2).factorial : ℝ) =
      ((2 * ((n + k : ℕ) : ℝ)) * (2 * ((n + k : ℕ) : ℝ) - 1)) *
        ((2 * (n + k) - 2).factorial : ℝ) := by
    have hnat : (2 * (n + (k + 1)) - 2).factorial =
        (2 * (n + k)) * ((2 * (n + k) - 1) * (2 * (n + k) - 2).factorial) := by
      have h1 : 2 * (n + (k + 1)) - 2 = (2 * (n + k) - 1) + 1 := by omega
      have h2 : 2 * (n + k) - 1 = (2 * (n + k) - 2) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
      have : (2 * (n + k) - 2) + 1 + 1 = 2 * (n + k) := by omega
      rw [this]
    have hcast : (((2 * (n + (k + 1)) - 2).factorial : ℕ) : ℝ) =
        ((2 * (n + k) : ℕ) : ℝ) *
          (((2 * (n + k) - 1 : ℕ) : ℝ) * ((2 * (n + k) - 2).factorial : ℝ)) := by
      exact_mod_cast hnat
    have hsub : ((2 * (n + k) - 1 : ℕ) : ℝ) = 2 * ((n + k : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast, hsub]
    push_cast
    ring
  rw [hfac, div_div]
  congr 1
  ring

/-- `r`-step Horner composition `M^w_n(M^w_{n+1}(⋯ M^w_{n+r-1}(1) ⋯))`. -/
noncomputable def cosHorner : ℕ → ℕ → ℝ → ℝ
  | _, 0, _ => 1
  | n, r + 1, w => cosStep n w (cosHorner (n + 1) r w)

/-- Partial-sum expansion of `cosHorner n r w` (`eq:cosIter`, line 366). -/
theorem cosHorner_eq_sum {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (w : ℝ) :
    cosHorner n r w =
      ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k * cosCoeff n k * w ^ k := by
  induction r generalizing n with
  | zero =>
    simp [cosHorner, cosCoeff, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n - 2))]
  | succ r ih =>
    have hc0 : cosCoeff n 0 = 1 := by
      unfold cosCoeff
      simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n - 2))]
    rw [cosHorner, ih (by omega), cosStep]
    rw [Finset.sum_range_succ' (n := r + 1)]
    simp only [pow_zero, one_mul, hc0]
    rw [sub_eq_add_neg, add_comm 1]
    congr 1
    rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [cosCoeff_succ_index hn k, pow_succ', pow_succ']
    ring

/-- Infinite alternating tail series `c_n(w)` (`eq:cosIter`, line 366). -/
noncomputable def cosTail (n : ℕ) (w : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * cosCoeff n k * w ^ k

private lemma summable_cosTail_terms {n : ℕ} (hn : 1 ≤ n) (w : ℝ) :
    Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * cosCoeff n k * w ^ k) := by
  have hcomp : Summable (fun k : ℕ ↦ ((2 * n - 2).factorial : ℝ) *
      (|w| ^ k / ((k.factorial : ℕ) : ℝ))) :=
    ((Real.summable_pow_div_factorial |w|).mul_left _)
  refine Summable.of_norm_bounded hcomp fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (cosCoeff_pos n k), abs_pow]
  unfold cosCoeff
  have hfac_le : k.factorial ≤ (2 * (n + k) - 2).factorial := by
    apply Nat.factorial_le
    omega
  have hfac_leR : (k.factorial : ℝ) ≤ (((2 * (n + k) - 2).factorial : ℕ) : ℝ) := by
    exact_mod_cast hfac_le
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hdiv : ((2 * n - 2).factorial : ℝ) / (((2 * (n + k) - 2).factorial : ℕ) : ℝ) ≤
      ((2 * n - 2).factorial : ℝ) / (k.factorial : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hfac_pos hfac_leR
  calc (((2 * n - 2).factorial : ℝ) / (((2 * (n + k) - 2).factorial : ℕ) : ℝ)) * |w| ^ k
      ≤ (((2 * n - 2).factorial : ℝ) / (k.factorial : ℝ)) * |w| ^ k :=
        mul_le_mul_of_nonneg_right hdiv (pow_nonneg (abs_nonneg w) k)
    _ = ((2 * n - 2).factorial : ℝ) * (|w| ^ k / (k.factorial : ℝ)) := by ring

/-- Limit of finite Horner compositions equals `cosTail n w` (`eq:cosIter`). -/
theorem tendsto_cosHorner {n : ℕ} (hn : 1 ≤ n) (w : ℝ) :
    Tendsto (fun r ↦ cosHorner n r w) atTop (𝓝 (cosTail n w)) := by
  simp_rw [cosHorner_eq_sum hn]
  exact ((summable_cosTail_terms hn w).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- Recursive identity `c_n(w) = M^w_n(c_{n+1}(w))` (line 368). -/
theorem cosTail_succ {n : ℕ} (hn : 1 ≤ n) (w : ℝ) :
    cosTail n w = cosStep n w (cosTail (n + 1) w) := by
  have hlim₁ := tendsto_cosHorner hn w
  have hlim₂ : Tendsto (fun r ↦ cosHorner n (r + 1) w) atTop (𝓝 (cosTail n w)) :=
    hlim₁.comp (tendsto_add_atTop_nat 1)
  have hlim₃ : Tendsto (fun r ↦ cosStep n w (cosHorner (n + 1) r w)) atTop
      (𝓝 (cosStep n w (cosTail (n + 1) w))) := by
    unfold cosStep
    exact tendsto_const_nhds.sub
      ((tendsto_const_nhds.mul (tendsto_cosHorner (by omega) w)).div_const _)
  exact tendsto_nhds_unique hlim₂ hlim₃

/-- Base identity `c_1(x^2) = cos x` (line 368). -/
theorem cosTail_one (x : ℝ) : cosTail 1 (x ^ 2) = Real.cos x := by
  rw [Real.cos_eq_tsum]
  unfold cosTail cosCoeff
  congr 1
  ext k
  have hidx : 2 * (1 + k) - 2 = 2 * k := by omega
  rw [hidx, pow_mul]
  simp only [Nat.mul_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_div]
  ring

/-! ### Alternating Bounds, Initial Prefix, and Range Reductions for `cos` (Lines 370–376) -/

/-- If `|x| ≤ π / 2`, then `w = x^2 < 5 / 2` (line 370). -/
theorem sq_lt_five_halves_of_abs_le_pi_div_two {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    x ^ 2 < 5 / 2 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have habs : |x| < 1.575 := by linarith
  have hsq : |x| ^ 2 < 1.575 ^ 2 := by nlinarith [abs_nonneg x]
  rw [sq_abs] at hsq
  linarith

private lemma cosTail_term_anti {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 5 / 2)
    (k : ℕ) :
    cosCoeff n (k + 1) * w ^ (k + 1) ≤ cosCoeff n k * w ^ k := by
  rw [cosCoeff_succ_term (by omega) k, pow_succ]
  have hnk : (2 : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + k by omega)
  have hden_ge : (12 : ℝ) ≤ (2 * ((n + k : ℕ) : ℝ) - 1) * (2 * ((n + k : ℕ) : ℝ)) := by
    nlinarith
  have hden_pos : 0 < (2 * ((n + k : ℕ) : ℝ) - 1) * (2 * ((n + k : ℕ) : ℝ)) := by linarith
  have hratio : w / ((2 * ((n + k : ℕ) : ℝ) - 1) * (2 * ((n + k : ℕ) : ℝ))) ≤ 1 := by
    rw [div_le_one hden_pos]
    linarith
  have hrew :
      (cosCoeff n k / ((2 * ((n + k : ℕ) : ℝ) - 1) * (2 * ((n + k : ℕ) : ℝ)))) *
        (w ^ k * w) =
      (cosCoeff n k * w ^ k) *
        (w / ((2 * ((n + k : ℕ) : ℝ) - 1) * (2 * ((n + k : ℕ) : ℝ)))) := by
    ring
  rw [hrew]
  exact mul_le_of_le_one_right (mul_nonneg (cosCoeff_pos n k).le (pow_nonneg hw0 k)) hratio

/-- Alternating series bounds `1 - 5 / (4n(2n-1)) < c_n(w) ≤ 1` for `n ≥ 2` and `0 ≤ w < 5 / 2`,
with strict upper bound `c_n(w) < 1` when `0 < w` (line 370). -/
theorem cosTail_bounds {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 5 / 2) :
    1 - 5 / (4 * (n : ℝ) * (2 * (n : ℝ) - 1)) < cosTail n w ∧
    cosTail n w ≤ 1 ∧
    (0 < w → cosTail n w < 1) := by
  set u : ℕ → ℝ := fun k ↦ cosCoeff n k * w ^ k
  have hu_anti : ∀ k, u (k + 1) ≤ u k := cosTail_term_anti hn hw0 hw
  have hc0 : cosCoeff n 0 = 1 := by
    unfold cosCoeff
    simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n - 2))]
  have hu0 : u 0 = 1 := by simp [u, hc0]
  have hu1 : u 1 = w / (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) := by
    have hc1 := cosCoeff_succ_term (by omega : 1 ≤ n) 0
    simp only [u, pow_one, hc1, hc0, Nat.add_zero]
    ring
  have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * u k)
      atTop (𝓝 (cosTail n w)) := by
    simp only [u, ← mul_assoc]
    exact (summable_cosTail_terms (by omega) w).hasSum.tendsto_sum_nat
  have hodd_le : ∀ M : ℕ, ∑ k ∈ Finset.range (2 * M + 1), (-1 : ℝ) ^ k * u k ≤ u 0 := by
    intro M
    induction M with
    | zero =>
      simp only [mul_zero, zero_add, Finset.sum_range_one, pow_zero, one_mul, le_rfl]
    | succ M ih =>
      have hstep : ∑ k ∈ Finset.range (2 * (M + 1) + 1), (-1 : ℝ) ^ k * u k =
          (∑ k ∈ Finset.range (2 * M + 1), (-1 : ℝ) ^ k * u k) -
            (u (2 * M + 1) - u (2 * M + 2)) := by
        rw [show 2 * (M + 1) + 1 = (2 * M + 1 + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        have h1 : (-1 : ℝ) ^ (2 * M + 1) = -1 := Odd.neg_one_pow ⟨M, rfl⟩
        have h2 : (-1 : ℝ) ^ (2 * M + 1 + 1) = 1 :=
          Even.neg_one_pow ⟨M + 1, by omega⟩
        rw [h1, h2]
        ring
      linarith [hu_anti (2 * M + 1)]
  have heven_ge : ∀ M : ℕ, u 0 - u 1 ≤ ∑ k ∈ Finset.range (2 * M + 2), (-1 : ℝ) ^ k * u k := by
    intro M
    induction M with
    | zero =>
      simp only [mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, pow_zero, one_mul, pow_one, neg_one_mul]
      linarith
    | succ M ih =>
      have hstep : ∑ k ∈ Finset.range (2 * (M + 1) + 2), (-1 : ℝ) ^ k * u k =
          (∑ k ∈ Finset.range (2 * M + 2), (-1 : ℝ) ^ k * u k) +
            (u (2 * M + 2) - u (2 * M + 3)) := by
        rw [show 2 * (M + 1) + 2 = (2 * M + 2 + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        have h1 : (-1 : ℝ) ^ (2 * M + 2) = 1 := Even.neg_one_pow ⟨M + 1, by omega⟩
        have h2 : (-1 : ℝ) ^ (2 * M + 2 + 1) = -1 := Odd.neg_one_pow ⟨M + 1, by omega⟩
        rw [h1, h2]
        ring
      linarith [hu_anti (2 * M + 2)]
  have hodd_tendsto : Tendsto (fun M : ℕ ↦ 2 * M + 1) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
  have heven_tendsto : Tendsto (fun M : ℕ ↦ 2 * M + 2) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
  have hupper0 : cosTail n w ≤ u 0 :=
    le_of_tendsto_of_tendsto (hlim.comp hodd_tendsto) tendsto_const_nhds
      (Eventually.of_forall hodd_le)
  have hlower1 : u 0 - u 1 ≤ cosTail n w :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hlim.comp heven_tendsto)
      (Eventually.of_forall heven_ge)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < 4 * (n : ℝ) * (2 * (n : ℝ) - 1) := by nlinarith
  have hlow_strict : 1 - 5 / (4 * (n : ℝ) * (2 * (n : ℝ) - 1)) < u 0 - u 1 := by
    rw [hu0, hu1]
    have hrew : w / (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) =
        (2 * w) / (4 * (n : ℝ) * (2 * (n : ℝ) - 1)) := by
      rw [div_eq_div_iff (by nlinarith) hden_pos.ne']
      ring
    rw [hrew]
    have : (2 * w) / (4 * (n : ℝ) * (2 * (n : ℝ) - 1)) <
        5 / (4 * (n : ℝ) * (2 * (n : ℝ) - 1)) :=
      div_lt_div_of_pos_right (by linarith) hden_pos
    linarith
  refine ⟨lt_of_lt_of_le hlow_strict hlower1, by linarith, fun hw_pos ↦ ?_⟩
  have hodd3_le : ∀ M : ℕ, ∑ k ∈ Finset.range (2 * (M + 1) + 1), (-1 : ℝ) ^ k * u k ≤
      u 0 - u 1 + u 2 := by
    intro M
    induction M with
    | zero =>
      simp only [zero_add, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, one_mul, mul_one,
        pow_one, neg_one_mul]
      have hsq1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
      rw [hsq1, one_mul]
      linarith
    | succ M ih =>
      have hstep : ∑ k ∈ Finset.range (2 * (M + 1 + 1) + 1), (-1 : ℝ) ^ k * u k =
          (∑ k ∈ Finset.range (2 * (M + 1) + 1), (-1 : ℝ) ^ k * u k) -
            (u (2 * (M + 1) + 1) - u (2 * (M + 1) + 2)) := by
        rw [show 2 * (M + 1 + 1) + 1 = (2 * (M + 1) + 1 + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        have h1 : (-1 : ℝ) ^ (2 * (M + 1) + 1) = -1 := Odd.neg_one_pow ⟨M + 1, rfl⟩
        have h2 : (-1 : ℝ) ^ (2 * (M + 1) + 1 + 1) = 1 :=
          Even.neg_one_pow ⟨M + 2, by omega⟩
        rw [h1, h2]
        ring
      linarith [hu_anti (2 * (M + 1) + 1)]
  have hodd3_tendsto : Tendsto (fun M : ℕ ↦ 2 * (M + 1) + 1) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
  have hupper2 : cosTail n w ≤ u 0 - u 1 + u 2 :=
    le_of_tendsto_of_tendsto (hlim.comp hodd3_tendsto) tendsto_const_nhds
      (Eventually.of_forall hodd3_le)
  have hsub_pos : 0 < u 1 - u 2 := by
    have hc2 := cosCoeff_succ_term (by omega : 1 ≤ n) 1
    have hu2 : u 2 = u 1 * (w / ((2 * ((n + 1 : ℕ) : ℝ) - 1) * (2 * ((n + 1 : ℕ) : ℝ)))) := by
      simp only [u, hc2, pow_succ]
      ring
    have hu1_pos : 0 < u 1 := mul_pos (cosCoeff_pos n 1) (pow_pos hw_pos 1)
    have hden2_ge : (30 : ℝ) ≤ (2 * ((n + 1 : ℕ) : ℝ) - 1) * (2 * ((n + 1 : ℕ) : ℝ)) := by
      push_cast; nlinarith
    have hrat2 : w / ((2 * ((n + 1 : ℕ) : ℝ) - 1) * (2 * ((n + 1 : ℕ) : ℝ))) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    rw [hu2]
    nlinarith
  linarith

/-- Transition matrix `M̂_n = prod₁^[k] (prod₀ (prod_{-1} M_n))` emitting `-1, 0` followed by
`k = ⌊log₂((8n^2 - 4n - 5) / 5)⌋` ones for `cos` (lines 370–375). -/
def cosHatMatrix (n : ℕ) : Matrix (Fin 2) (Fin 4) ℤ :=
  prod₁^[Nat.log 2 ((8 * n ^ 2 - 4 * n - 5) / 5)] (prod₀ (prodNeg₁ (cosStepMatrix n)))

/-- Initial continued logarithm prefix of `c_n(w)` for `n ≥ 2` and `0 < w < 5 / 2` (lines 370–375):
`c_n(w) ∈ (0, 1)` emits `-1` to `(c_n(w))⁻¹ ∈ (1, 1 + 5 / (8n^2 - 4n - 5)] ⊂ (1, 2)`, followed by
`0` and `k = Nat.log 2 ((8n^2 - 4n - 5) / 5)` ones, leaving tail `M̂_n(w, c_{n+1}(w))`. -/
theorem cosTail_initial_prefix {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw0 : 0 < w) (hw : w < 5 / 2) :
    let k := Nat.log 2 ((8 * n ^ 2 - 4 * n - 5) / 5)
    let prefixBits : List (Fin 2) := 0 :: List.replicate k 1
    0 < cosTail n w ∧
    cosTail n w < 1 ∧
    impatientStep (cosTail n w) = (cosTail n w)⁻¹ ∧
    1 < (cosTail n w)⁻¹ ∧
    (cosTail n w)⁻¹ ≤ 1 + 5 / (8 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 5) ∧
    (cosTail n w)⁻¹ < 2 ∧
    (∀ (i : ℕ) (hi : i < prefixBits.length),
      dynCLStream ((cosTail n w)⁻¹) i = prefixBits[i]) ∧
    (evalDynCLWith prefixBits (bihomEvalZ (cosHatMatrix n) w (cosTail (n + 1) w)))⁻¹ =
      cosTail n w := by
  obtain ⟨hlow, _, hlt1_fn⟩ := cosTail_bounds hn hw0.le hw
  have hlt1 : cosTail n w < 1 := hlt1_fn hw0
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpoly_ge : (19 : ℝ) ≤ 8 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 5 := by nlinarith
  have hpoly_pos : 0 < 8 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 5 := by linarith
  have hden_eq : 4 * (n : ℝ) * (2 * (n : ℝ) - 1) = 8 * (n : ℝ) ^ 2 - 4 * (n : ℝ) := by ring
  have hlow_pos : 0 < 1 - 5 / (4 * (n : ℝ) * (2 * (n : ℝ) - 1)) := by
    rw [hden_eq, sub_pos, div_lt_one (by linarith)]
    linarith
  have hgt0 : 0 < cosTail n w := lt_trans hlow_pos hlow
  have himp : impatientStep (cosTail n w) = (cosTail n w)⁻¹ := by
    simp only [impatientStep_def, not_le.mpr (lt_trans hlt1 one_lt_two),
      not_lt.mpr hlt1.le, hgt0, hlt1, and_self, ↓reduceIte]
  have hinv_gt1 : 1 < (cosTail n w)⁻¹ := (one_lt_inv₀ hgt0).mpr hlt1
  have hinv_le : (cosTail n w)⁻¹ ≤ 1 + 5 / (8 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 5) := by
    have hfrac : 1 - 5 / (4 * (n : ℝ) * (2 * (n : ℝ) - 1)) =
        (8 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 5) / (8 * (n : ℝ) ^ 2 - 4 * (n : ℝ)) := by
      rw [hden_eq, one_sub_div (show 8 * (n : ℝ) ^ 2 - 4 * (n : ℝ) ≠ 0 by linarith)]
    rw [hfrac] at hlow
    have hinv_lt : (cosTail n w)⁻¹ <
        ((8 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 5) / (8 * (n : ℝ) ^ 2 - 4 * (n : ℝ)))⁻¹ :=
      inv_strictAnti₀ (div_pos hpoly_pos (by linarith)) hlow
    rw [inv_div] at hinv_lt
    have hrew : (8 * (n : ℝ) ^ 2 - 4 * (n : ℝ)) / (8 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 5) =
        1 + 5 / (8 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 5) := by
      rw [add_comm 1, ← div_add_same hpoly_pos.ne']
      congr 1
      ring
    linarith
  have hinv_lt2 : (cosTail n w)⁻¹ < 2 := by
    have : 5 / (8 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 5) < 1 := by
      rw [div_lt_one hpoly_pos]; linarith
    linarith
  have hsub_pos : 0 < (cosTail n w)⁻¹ - 1 := by linarith
  have hsub_le : (cosTail n w)⁻¹ - 1 ≤ 5 / (8 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 5) := by linarith
  have hrem_ge : (8 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 5) / 5 ≤ ((cosTail n w)⁻¹ - 1)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hsub_pos]
    simpa [inv_div] using hsub_le
  set k := Nat.log 2 ((8 * n ^ 2 - 4 * n - 5) / 5)
  have hnat_ge19 : 19 ≤ 8 * n ^ 2 - 4 * n - 5 := by
    have hsq : 19 + 4 * n + 5 ≤ 8 * n ^ 2 := by nlinarith
    omega
  have hpow_le_nat : 2 ^ k ≤ (8 * n ^ 2 - 4 * n - 5) / 5 :=
    Nat.pow_log_le_self 2 (by omega)
  have hpow_le_real : (2 : ℝ) ^ k ≤ (8 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 5) / 5 := by
    have hcast : ((2 ^ k : ℕ) : ℝ) ≤ (((8 * n ^ 2 - 4 * n - 5) / 5 : ℕ) : ℝ) := by
      exact_mod_cast hpow_le_nat
    have hdiv_le : (((8 * n ^ 2 - 4 * n - 5) / 5 : ℕ) : ℝ) ≤
        ((8 * n ^ 2 - 4 * n - 5 : ℕ) : ℝ) / 5 := Nat.cast_div_le
    have hsub_cast : ((8 * n ^ 2 - 4 * n - 5 : ℕ) : ℝ) =
        8 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 5 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    push_cast at hcast
    linarith
  have hrem_ge_pow : (2 : ℝ) ^ k ≤ ((cosTail n w)⁻¹ - 1)⁻¹ := le_trans hpow_le_real hrem_ge
  have hstep0 : dynStep ((cosTail n w)⁻¹) = ((cosTail n w)⁻¹ - 1)⁻¹ :=
    (dynStep_of_gt_one_lt_two hinv_gt1 hinv_lt2).2.1
  have hbit0 : dynBit ((cosTail n w)⁻¹) = 0 :=
    (dynStep_of_gt_one_lt_two hinv_gt1 hinv_lt2).1
  set r := ((cosTail n w)⁻¹ - 1)⁻¹ / (2 : ℝ) ^ k
  have hr_ge1 : 1 ≤ r := (one_le_div (by positivity)).mpr hrem_ge_pow
  have hrem_eq : ((cosTail n w)⁻¹ - 1)⁻¹ = (2 : ℝ) ^ k * r := by
    simp only [r]
    field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
  obtain ⟨_, hones⟩ := dynOrbit_two_pow_mul hr_ge1 k
  have horb_shift : ∀ m : ℕ,
      dynOrbit (m + 1) ((cosTail n w)⁻¹) = dynOrbit m (((cosTail n w)⁻¹ - 1)⁻¹) := by
    intro m
    rw [dynOrbit_succ, hstep0]
  have hrec := cosTail_succ (by omega : 1 ≤ n) w
  have hden2n : 0 < 2 * (n : ℝ) * (2 * (n : ℝ) - 1) := by nlinarith
  have hden_neg1 : bihomDen ((prodNeg₁ (cosStepMatrix n)).map (Int.cast : ℤ → ℝ))
      w (cosTail (n + 1) w) ≠ 0 := by
    rw [map_prodNeg₁_int, bihomDen_prodNeg₁]
    simp only [cosStepMatrix, bihomNum_def, bihomMat_def, Matrix.map_apply, Matrix.of_apply,
      Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, add_zero]
    have heval : (-1 : ℝ) * w * cosTail (n + 1) w +
        ((2 * (n : ℤ) * (2 * (n : ℤ) - 1) : ℤ) : ℝ) =
        (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) * cosStep n w (cosTail (n + 1) w) := by
      simp only [cosStep, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_sub,
        Int.cast_one]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have h2n1 : 2 * (n : ℝ) + -1 ≠ 0 := by linarith
      have h2n1' : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hn0, h2n1, h2n1']
      ring
    rw [heval, ← hrec]
    exact mul_ne_zero hden2n.ne' hgt0.ne'
  have hneg1_eval : bihomEvalZ (prodNeg₁ (cosStepMatrix n)) w (cosTail (n + 1) w) =
      (cosTail n w)⁻¹ := by
    simp only [bihomEvalZ_def, map_prodNeg₁_int, bihomEval_prodNeg₁]
    rw [← bihomEvalZ_def, bihomEvalZ_cosStepMatrix (by omega), ← hrec]
  have hhat_eval : bihomEvalZ (cosHatMatrix n) w (cosTail (n + 1) w) =
      ((cosTail n w)⁻¹ - 1)⁻¹ / (2 : ℝ) ^ k := by
    simp only [cosHatMatrix, bihomEvalZ_def, map_iterate_prod₁_int, map_prod₀_int,
      bihomEval_iterate_prod₁, bihomEval_prod₀ _ hden_neg1 (by
        rw [← bihomEvalZ_def, hneg1_eval]
        linarith)]
    rw [← bihomEvalZ_def, hneg1_eval]
  refine ⟨hgt0, hlt1, himp, hinv_gt1, hinv_le, hinv_lt2, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => simp [dynCLStream_def, dynOrbit_zero, hbit0]
    | succ i =>
      simp only [List.length_cons, List.length_replicate] at hi
      have hi' : i < k := Nat.lt_of_succ_lt_succ hi
      simp only [dynCLStream_def, horb_shift i, hrem_eq, List.getElem_cons_succ,
        List.getElem_replicate]
      exact hones i hi'
  · simp only [evalDynCLWith_cons, zero_ne_one, ↓reduceIte]
    rw [hhat_eval]
    have hrep : ∀ (m : ℕ) (t : ℝ), evalDynCLWith (List.replicate m 1) t = (2 : ℝ) ^ m * t := by
      intro m t
      induction m with
      | zero => simp [evalDynCLWith_nil]
      | succ m ihm => simp [List.replicate_succ, evalDynCLWith_cons, ihm, pow_succ', mul_assoc]
    rw [hrep]
    have hpow_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hcancel : (2 : ℝ) ^ k * (((cosTail n w)⁻¹ - 1)⁻¹ / (2 : ℝ) ^ k) =
        ((cosTail n w)⁻¹ - 1)⁻¹ := mul_div_cancel₀ _ hpow_ne
    rw [hcancel, inv_inv]
    calc (1 + ((cosTail n w)⁻¹ - 1))⁻¹ = ((cosTail n w)⁻¹)⁻¹ := by ring_nf
      _ = cosTail n w := inv_inv _

/-- Reflection identity `cos x = -cos(π - x)` for `π / 2 ≤ |x| ≤ π` (line 376). -/
theorem cos_half_turn (x : ℝ) : Real.cos x = -Real.cos (Real.pi - x) := by
  rw [Real.cos_pi_sub, neg_neg]

/-- Periodicity `cos x = cos(x + 2π)` (line 376). -/
theorem cos_period_add (x : ℝ) : Real.cos x = Real.cos (x + 2 * Real.pi) :=
  (Real.cos_add_two_pi x).symm

/-- Periodicity `cos x = cos(x - 2π)` (line 376). -/
theorem cos_period_sub (x : ℝ) : Real.cos x = Real.cos (x - 2 * Real.pi) :=
  (Real.cos_sub_two_pi x).symm

/-- Computation of `π` via `π = 6 arcsin(1 / 2)` (line 376). -/
theorem pi_eq_six_arcsin_half : Real.pi = 6 * Real.arcsin (1 / 2) := by
  have hhalf : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [hhalf]
  ring

/-- Definition `sin x = cos(x - π / 2)` (line 376). -/
theorem sin_eq_cos_sub_pi_div_two (x : ℝ) : Real.sin x = Real.cos (x - Real.pi / 2) :=
  (Real.cos_sub_pi_div_two x).symm

/-- Definition `tan x = sin x / cos x` (line 376). -/
theorem tan_eq_sin_div_cos (x : ℝ) : Real.tan x = Real.sin x / Real.cos x :=
  Real.tan_eq_sin_div_cos x

/-- `r`-step Horner composition for `cos` with terminal value `K`. -/
noncomputable def cosHornerWith : ℕ → ℕ → ℝ → ℝ → ℝ
  | _, 0, _, K => K
  | n, r + 1, w, K => cosStep n w (cosHornerWith (n + 1) r w K)

/-- One-step interval propagation for `cos`: if `|c_{n+1}(w) - K'| < 2n(2n - 1) ε / w`, then
`|c_n(w) - M^w_n(K')| < ε`. -/
theorem cosStep_interval_step {n : ℕ} (hn : 2 ≤ n) {w ε K' : ℝ} (hw0 : 0 < w)
    (hbound : |cosTail (n + 1) w - K'| < (2 * (n : ℝ) * (2 * (n : ℝ) - 1) * ε) / w) :
    |cosTail n w - cosStep n w K'| < ε := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2nm1 : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hden_pos : 0 < 2 * (n : ℝ) * (2 * (n : ℝ) - 1) := by nlinarith
  have hrec := cosTail_succ (by omega : 1 ≤ n) w
  have hdiff : cosTail n w - cosStep n w K' =
      -(w / (2 * (n : ℝ) * (2 * (n : ℝ) - 1))) * (cosTail (n + 1) w - K') := by
    rw [hrec]
    simp only [cosStep]
    ring
  have habs : |cosTail n w - cosStep n w K'| =
      (w / (2 * (n : ℝ) * (2 * (n : ℝ) - 1))) * |cosTail (n + 1) w - K'| := by
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (div_pos hw0 hden_pos)]
  rw [habs]
  calc (w / (2 * (n : ℝ) * (2 * (n : ℝ) - 1))) * |cosTail (n + 1) w - K'|
      < (w / (2 * (n : ℝ) * (2 * (n : ℝ) - 1))) *
          ((2 * (n : ℝ) * (2 * (n : ℝ) - 1) * ε) / w) :=
        mul_lt_mul_of_pos_left hbound (div_pos hw0 hden_pos)
    _ = ε := by
        field_simp [hw0.ne', h2nm1]

private lemma cosHornerWith_interval (r n : ℕ) (hn : 2 ≤ n) {w ε K : ℝ} (hw0 : 0 < w)
    (hε : 0 < ε) (hbound : |cosTail (n + r) w - K| < ((12 : ℝ) / w) ^ r * ε) :
    |cosTail n w - cosHornerWith n r w K| < ε := by
  induction r generalizing n ε with
  | zero =>
    simpa [cosHornerWith] using hbound
  | succ r ih =>
    have hidx : n + (r + 1) = (n + 1) + r := by omega
    rw [hidx, pow_succ, mul_assoc] at hbound
    have hstep_ih :=
      ih (n + 1) (by omega) (mul_pos (div_pos (by norm_num) hw0) hε) hbound
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h12 : (12 : ℝ) ≤ 2 * (n : ℝ) * (2 * (n : ℝ) - 1) := by nlinarith
    have hstep_bound :
        |cosTail (n + 1) w - cosHornerWith (n + 1) r w K| <
          (2 * (n : ℝ) * (2 * (n : ℝ) - 1) * ε) / w := by
      refine lt_of_lt_of_le hstep_ih ?_
      have hrew : ((12 : ℝ) / w) * ε = (12 * ε) / w := by ring
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ hw0.le
      nlinarith
    simpa [cosHornerWith] using cosStep_interval_step hn hw0 hstep_bound

/-- Termination theorem for `cos` (lines 316, 370): for any `n ≥ 2`, `0 < w < 5 / 2`, and
`ε > 0`, there exists a finite recursion depth `r` confining `c_n(w)` within `< ε` of
`cosHornerWith n r w 1`. -/
theorem cosTail_termination {n : ℕ} (hn : 2 ≤ n) {w ε : ℝ} (hw0 : 0 < w) (hw : w < 5 / 2)
    (hε : 0 < ε) :
    ∃ r : ℕ, |cosTail n w - cosHornerWith n r w 1| < ε := by
  have hgt1 : (1 : ℝ) < 12 / w := by
    rw [one_lt_div hw0]
    linarith
  have htend : Tendsto (fun r : ℕ ↦ ((12 : ℝ) / w) ^ r) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hgt1
  obtain ⟨r, hr⟩ := (tendsto_atTop_atTop.mp htend) (1 / ε + 1)
  refine ⟨r, cosHornerWith_interval r n hn hw0 hε ?_⟩
  obtain ⟨hlow, hup, _⟩ := cosTail_bounds (by omega : 2 ≤ n + r) hw0.le hw
  have hnr : (2 : ℝ) ≤ ((n + r : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + r by omega)
  have hden_ge : (24 : ℝ) ≤ 4 * ((n + r : ℕ) : ℝ) * (2 * ((n + r : ℕ) : ℝ) - 1) := by nlinarith
  have hfrac_le : 5 / (4 * ((n + r : ℕ) : ℝ) * (2 * ((n + r : ℕ) : ℝ) - 1)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have habs_le : |cosTail (n + r) w - 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hr_self : 1 / ε + 1 ≤ ((12 : ℝ) / w) ^ r := hr r le_rfl
  have hmul : (1 / ε + 1) * ε ≤ ((12 : ℝ) / w) ^ r * ε :=
    mul_le_mul_of_nonneg_right hr_self hε.le
  have h1_lt : (1 : ℝ) < (1 / ε + 1) * ε := by
    have : (1 / ε + 1) * ε = 1 + ε := by
      field_simp [hε.ne']
    linarith
  linarith

/-! ### Section 3.4: Logarithm Recurrence and Tail Series (`eq:logbound`) -/

/-- Bihomographic matrix `M_n = ((2n-1, 0, 0, 2n+1), (0, 0, 0, 2n+1))` for `log` (line 393). -/
def logStepMatrix (n : ℕ) : Matrix (Fin 2) (Fin 4) ℤ :=
  bihomMat (2 * (n : ℤ) - 1) 0 0 (2 * (n : ℤ) + 1)
    0 0 0 (2 * (n : ℤ) + 1)

/-- Homographic logarithm step `M^w_n(y) = 1 + (2n - 1) / (2n + 1) w y` (line 391). -/
noncomputable def logStep (n : ℕ) (w y : ℝ) : ℝ :=
  1 + ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 1)) * w * y

@[simp]
theorem bihomEvalZ_logStepMatrix (n : ℕ) (w y : ℝ) :
    bihomEvalZ (logStepMatrix n) w y = logStep n w y := by
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [logStepMatrix, bihomEvalZ_bihomMat, logStep, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast, Int.cast_one, Int.cast_add, Int.cast_zero, zero_mul,
    add_zero, zero_add]
  field_simp [h2n1]
  ring

/-- `r`-step Horner composition `M^w_n(M^w_{n+1}(⋯ M^w_{n+r-1}(1) ⋯))`. -/
noncomputable def logHorner : ℕ → ℕ → ℝ → ℝ
  | _, 0, _ => 1
  | n, r + 1, w => logStep n w (logHorner (n + 1) r w)

/-- Partial-sum expansion of `logHorner n r w` (line 396). -/
theorem logHorner_eq_sum (n r : ℕ) (w : ℝ) :
    logHorner n r w =
      1 + ∑ k ∈ Finset.range r,
        ((2 * (n : ℝ) - 1) / (2 * ((n + k : ℕ) : ℝ) + 1)) * w ^ (k + 1) := by
  induction r generalizing n with
  | zero => simp [logHorner]
  | succ r ih =>
    rw [logHorner, ih (n + 1), logStep, Finset.sum_range_succ']
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [mul_add, mul_one]
    rw [add_comm (∑ k ∈ Finset.range r,
      ((2 * (n : ℝ) - 1) / (2 * ((n + (k + 1) : ℕ) : ℝ) + 1)) * w ^ (k + 1 + 1))
      ((2 * (n : ℝ) - 1) / (2 * ((n + 0 : ℕ) : ℝ) + 1) * w ^ (0 + 1))]
    congr 2
    · simp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hidx : ((n + 1 + k : ℕ) : ℝ) = ((n + (k + 1) : ℕ) : ℝ) := by
      congr 1; omega
    rw [hidx, pow_succ']
    push_cast
    field_simp [h2n1]
    ring

/-- Infinite tail series `g_n(w) = 1 + ∑_{k=1}^∞ (2n - 1) / (2n + 2k - 1) w^k` (line 396). -/
noncomputable def logTail (n : ℕ) (w : ℝ) : ℝ :=
  1 + ∑' k : ℕ, ((2 * (n : ℝ) - 1) / (2 * ((n + k : ℕ) : ℝ) + 1)) * w ^ (k + 1)

private lemma summable_logTail_terms {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : |w| < 1) :
    Summable (fun k : ℕ ↦ ((2 * (n : ℝ) - 1) / (2 * ((n + k : ℕ) : ℝ) + 1)) * w ^ (k + 1)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2nm1 : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hgeom : Summable (fun k : ℕ ↦ |w| ^ k) :=
    summable_geometric_of_lt_one (abs_nonneg w) hw
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by positivity)]
  have hcoeff : (2 * (n : ℝ) - 1) / (2 * ((n + k : ℕ) : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    push_cast
    linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hpow : |w| ^ (k + 1) ≤ |w| ^ k := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg w) k) hw.le
  simpa using mul_le_mul hcoeff hpow (pow_nonneg (abs_nonneg w) _) zero_le_one

/-- Limit of finite Horner compositions equals `logTail n w` (line 396). -/
theorem tendsto_logHorner {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : |w| < 1) :
    Tendsto (fun r ↦ logHorner n r w) atTop (𝓝 (logTail n w)) := by
  simp_rw [logHorner_eq_sum]
  exact tendsto_const_nhds.add (summable_logTail_terms hn hw).hasSum.tendsto_sum_nat

/-- Recursive identity `g_n(w) = M^w_n(g_{n+1}(w))` (line 398). -/
theorem logTail_succ {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : |w| < 1) :
    logTail n w = logStep n w (logTail (n + 1) w) := by
  have hlim₁ := tendsto_logHorner hn hw
  have hlim₂ : Tendsto (fun r ↦ logHorner n (r + 1) w) atTop (𝓝 (logTail n w)) :=
    hlim₁.comp (tendsto_add_atTop_nat 1)
  have hlim₃ : Tendsto (fun r ↦ logStep n w (logHorner (n + 1) r w)) atTop
      (𝓝 (logStep n w (logTail (n + 1) w))) := by
    unfold logStep
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_logHorner (by omega) hw))
  exact tendsto_nhds_unique hlim₂ hlim₃

/-- Base identity `log x = 2 z g_1(z^2)` where `z = (x - 1) / (x + 1)` for `x > 0`
(lines 382–388). -/
theorem log_eq_two_mul_cayley_mul_logTail {x : ℝ} (hx : 0 < x) :
    let z := (x - 1) / (x + 1)
    Real.log x = 2 * z * logTail 1 (z ^ 2) := by
  intro z
  have hx1 : 0 < x + 1 := by linarith
  have hz_abs : |z| < 1 := by
    rw [abs_lt]
    constructor
    · rw [lt_div_iff₀ hx1]; linarith
    · rw [div_lt_iff₀ hx1]; linarith
  have h1z : 1 + z = 2 * x / (x + 1) := by
    simp only [z]; field_simp [hx1.ne']; ring
  have h1mz : 1 - z = 2 / (x + 1) := by
    simp only [z]; field_simp [hx1.ne']; ring
  have hquot : (1 + z) / (1 - z) = x := by
    rw [h1z, h1mz]
    field_simp [hx1.ne']
  have hlog : Real.log (1 + z) - Real.log (1 - z) = Real.log x := by
    rw [← Real.log_div (by rw [h1z]; positivity) (by rw [h1mz]; positivity), hquot]
  have hsum := Real.hasSum_log_sub_log_of_abs_lt_one hz_abs
  rw [hlog] at hsum
  by_cases hz0 : z = 0
  · have hx_eq1 : x = 1 := by
      simp only [z, div_eq_zero_iff] at hz0
      rcases hz0 with h | h <;> linarith
    simp [hx_eq1, hz0, logTail]
  · have hsum' : HasSum (fun k : ℕ ↦ 2 * (1 / (2 * (k : ℝ) + 1)) * z ^ (2 * k + 1))
        ((Real.log x - 2 * z) +
          ∑ k ∈ Finset.range 1, 2 * (1 / (2 * (k : ℝ) + 1)) * z ^ (2 * k + 1)) := by
      simpa [Finset.sum_range_one] using hsum
    have hsplit := (hasSum_nat_add_iff 1).mpr hsum'
    have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz0
    have hdiv := hsplit.div_const (2 * z)
    have hcongr : (fun k : ℕ ↦
        ((2 * ((1 : ℕ) : ℝ) - 1) / (2 * ((1 + k : ℕ) : ℝ) + 1)) * (z ^ 2) ^ (k + 1)) =
        (fun k : ℕ ↦ 2 * (1 / (2 * ((k + 1 : ℕ) : ℝ) + 1)) * z ^ (2 * (k + 1) + 1) / (2 * z)) := by
      ext k
      have hden : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      have hidx : ((1 + k : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by congr 1; omega
      have hpow : z ^ (2 * (k + 1) + 1) = z ^ (2 * (k + 1)) * z := pow_succ _ _
      rw [hidx, ← pow_mul, hpow]
      field_simp [hden, two_ne_zero, hz0]
      ring
    unfold logTail
    rw [hcongr, hdiv.tsum_eq]
    field_simp [h2z]
    ring

/-! ### Logarithm Bounds, Initial Prefix, and Line-404 Erratum (Lines 399–408) -/

/-- Bounds `1 ≤ g_n(w) ≤ 1 + (2n - 1) / (2n + 1) * (w / (1 - w))` for `n ≥ 1` and `0 ≤ w < 1`
(`eq:logbound`, line 400). -/
theorem logTail_bounds {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    1 ≤ logTail n w ∧
    logTail n w ≤ 1 + ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 1)) * (w / (1 - w)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2nm1 : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hw_abs : |w| < 1 := abs_lt.mpr ⟨by linarith, hw1⟩
  have hsum := summable_logTail_terms hn hw_abs
  have hgeom : HasSum (fun k : ℕ ↦ w ^ (k + 1)) (w / (1 - w)) := by
    simpa [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one hw0 hw1).mul_left w
  have hnonneg : 0 ≤ ∑' k : ℕ, ((2 * (n : ℝ) - 1) / (2 * ((n + k : ℕ) : ℝ) + 1)) * w ^ (k + 1) :=
    tsum_nonneg fun k ↦ by positivity
  have hterm_le : ∀ k : ℕ,
      ((2 * (n : ℝ) - 1) / (2 * ((n + k : ℕ) : ℝ) + 1)) * w ^ (k + 1) ≤
        ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 1)) * w ^ (k + 1) := by
    intro k
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hw0 _)
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    push_cast
    linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hupper :
      ∑' k : ℕ, ((2 * (n : ℝ) - 1) / (2 * ((n + k : ℕ) : ℝ) + 1)) * w ^ (k + 1) ≤
        ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 1)) * (w / (1 - w)) := by
    rw [← hgeom.tsum_eq, ← tsum_mul_left]
    exact hsum.tsum_le_tsum hterm_le (hgeom.summable.mul_left _)
  refine ⟨by unfold logTail; linarith, by unfold logTail; linarith⟩

/-- For `1 ≤ x ≤ 2`, `w = ((x - 1) / (x + 1))^2` satisfies `0 ≤ w ≤ 1 / 9` and
`w / (1 - w) ≤ 1 / 8` (line 402). -/
theorem cayley_div_one_sub_le_one_eighth {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    let w := ((x - 1) / (x + 1)) ^ 2
    0 ≤ w ∧ w ≤ 1 / 9 ∧ w / (1 - w) ≤ 1 / 8 := by
  intro w
  have hx_pos : 0 < x + 1 := by linarith
  have hz0 : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) hx_pos.le
  have hz_le : (x - 1) / (x + 1) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hx_pos (by norm_num)]
    linarith
  have hw0 : 0 ≤ w := sq_nonneg _
  have hw_le : w ≤ 1 / 9 := by
    have : ((x - 1) / (x + 1)) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by nlinarith
    linarith
  have hw_div : w / (1 - w) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact ⟨hw0, hw_le, hw_div⟩

/-- Transition matrix `M̂_n = prod₁^[k] (prod₀ M_n)` emitting `0` followed by
`k = ⌊log₂(8(2n+1)/(2n-1))⌋` ones for `log` (line 406). -/
def logHatMatrix (n : ℕ) : Matrix (Fin 2) (Fin 4) ℤ :=
  prod₁^[Nat.log 2 ((8 * (2 * n + 1)) / (2 * n - 1))] (prod₀ (logStepMatrix n))

/-- Initial continued logarithm prefix of `g_n(w)` for `n ≥ 1` and `1 < x ≤ 2`
(`w = ((x - 1) / (x + 1))^2`, lines 402–406): `1 < g_n(w) < 2`,
`(g_n(w) - 1)⁻¹ ≥ 8(2n + 1) / (2n - 1)`, and the binary CL begins with `0` followed by
`k = Nat.log 2 ((8 * (2 * n + 1)) / (2 * n - 1))` ones, leaving tail `M̂_n(w, g_{n+1}(w))`. -/
theorem logTail_initial_prefix {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx1 : 1 < x) (hx2 : x ≤ 2) :
    let w := ((x - 1) / (x + 1)) ^ 2
    let k := Nat.log 2 ((8 * (2 * n + 1)) / (2 * n - 1))
    let prefixBits : List (Fin 2) := 0 :: List.replicate k 1
    1 < logTail n w ∧
    logTail n w < 2 ∧
    (8 * (2 * (n : ℝ) + 1)) / (2 * (n : ℝ) - 1) ≤ (logTail n w - 1)⁻¹ ∧
    (∀ (i : ℕ) (hi : i < prefixBits.length), dynCLStream (logTail n w) i = prefixBits[i]) ∧
    evalDynCLWith prefixBits (bihomEvalZ (logHatMatrix n) w (logTail (n + 1) w)) = logTail n w := by
  intro w k prefixBits
  obtain ⟨hw0, hw_le, hw_div⟩ := cayley_div_one_sub_le_one_eighth hx1.le hx2
  have hw1 : w < 1 := by linarith
  obtain ⟨_, hle_up⟩ := logTail_bounds hn hw0 hw1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2nm1 : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hw_pos : 0 < w := by
    have : 0 < (x - 1) / (x + 1) := div_pos (by linarith) (by linarith)
    positivity
  have hsum := summable_logTail_terms hn (abs_lt.mpr ⟨by linarith, hw1⟩)
  have hgt1 : 1 < logTail n w := by
    unfold logTail
    have h0_pos : 0 < ((2 * (n : ℝ) - 1) / (2 * ((n + 0 : ℕ) : ℝ) + 1)) * w ^ (0 + 1) := by
      positivity
    have hle0 := hsum.le_tsum 0 (fun j _ ↦ by positivity)
    linarith
  have hle_eighth : logTail n w ≤ 1 + ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 1)) * (1 / 8) := by
    have hmul : ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 1)) * (w / (1 - w)) ≤
        ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 1)) * (1 / 8) :=
      mul_le_mul_of_nonneg_left hw_div (by positivity)
    linarith
  have hlt2 : logTail n w < 2 := by
    have hrat_lt : (2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  have hsub_pos : 0 < logTail n w - 1 := by linarith
  have hsub_le : logTail n w - 1 ≤ (2 * (n : ℝ) - 1) / (8 * (2 * (n : ℝ) + 1)) := by
    have hrew : ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 1)) * (1 / 8) =
        (2 * (n : ℝ) - 1) / (8 * (2 * (n : ℝ) + 1)) := by
      rw [div_mul_div_comm]
      ring
    linarith
  have hinv_ge : (8 * (2 * (n : ℝ) + 1)) / (2 * (n : ℝ) - 1) ≤ (logTail n w - 1)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hsub_pos]
    simpa [inv_div] using hsub_le
  have hdiv_ne0 : (8 * (2 * n + 1)) / (2 * n - 1) ≠ 0 := by
    have h1 : 1 ≤ 2 * n - 1 := by omega
    have h2 : 2 * n - 1 ≤ 8 * (2 * n + 1) := by omega
    exact (Nat.div_pos h2 h1).ne'
  have hpow_le_nat : 2 ^ k ≤ (8 * (2 * n + 1)) / (2 * n - 1) :=
    Nat.pow_log_le_self 2 hdiv_ne0
  have hpow_le_real : (2 : ℝ) ^ k ≤ (8 * (2 * (n : ℝ) + 1)) / (2 * (n : ℝ) - 1) := by
    have hcast : ((2 ^ k : ℕ) : ℝ) ≤ (((8 * (2 * n + 1)) / (2 * n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hpow_le_nat
    have hdiv_le : (((8 * (2 * n + 1)) / (2 * n - 1) : ℕ) : ℝ) ≤
        ((8 * (2 * n + 1) : ℕ) : ℝ) / ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have hsub_cast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    push_cast at hcast hdiv_le
    rw [hsub_cast] at hdiv_le
    linarith
  have hrem_ge : (2 : ℝ) ^ k ≤ (logTail n w - 1)⁻¹ := le_trans hpow_le_real hinv_ge
  have hstep0 : dynStep (logTail n w) = (logTail n w - 1)⁻¹ :=
    (dynStep_of_gt_one_lt_two hgt1 hlt2).2.1
  have hbit0 : dynBit (logTail n w) = 0 :=
    (dynStep_of_gt_one_lt_two hgt1 hlt2).1
  set r := (logTail n w - 1)⁻¹ / (2 : ℝ) ^ k
  have hr_ge1 : 1 ≤ r := (one_le_div (by positivity)).mpr hrem_ge
  have hrem_eq : (logTail n w - 1)⁻¹ = (2 : ℝ) ^ k * r := by
    simp only [r]
    field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
  obtain ⟨_, hones⟩ := dynOrbit_two_pow_mul hr_ge1 k
  have horb_shift : ∀ m : ℕ, dynOrbit (m + 1) (logTail n w) = dynOrbit m ((logTail n w - 1)⁻¹) := by
    intro m
    rw [dynOrbit_succ, hstep0]
  have hrec := logTail_succ hn (abs_lt.mpr ⟨by linarith, hw1⟩)
  have hden_ne : bihomDen ((logStepMatrix n).map (Int.cast : ℤ → ℝ)) w (logTail (n + 1) w) ≠ 0 := by
    simp only [logStepMatrix, bihomDen_def, bihomMat_def, Matrix.map_apply, Matrix.of_apply,
      Int.cast_zero, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_one,
      zero_mul, add_zero]
    positivity
  have hne1 : bihomEval ((logStepMatrix n).map (Int.cast : ℤ → ℝ)) w (logTail (n + 1) w) ≠ 1 := by
    rw [← bihomEvalZ_def, bihomEvalZ_logStepMatrix, ← hrec]
    linarith
  have hhat_eval :
      bihomEvalZ (logHatMatrix n) w (logTail (n + 1) w) = (logTail n w - 1)⁻¹ / (2 : ℝ) ^ k := by
    simp only [logHatMatrix, bihomEvalZ_def, map_iterate_prod₁_int, map_prod₀_int,
      bihomEval_iterate_prod₁, bihomEval_prod₀ _ hden_ne hne1]
    rw [← bihomEvalZ_def, bihomEvalZ_logStepMatrix, ← hrec]
  refine ⟨hgt1, hlt2, hinv_ge, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => simp [prefixBits, dynCLStream_def, dynOrbit_zero, hbit0]
    | succ i =>
      simp only [prefixBits, List.length_cons, List.length_replicate] at hi
      have hi' : i < k := Nat.lt_of_succ_lt_succ hi
      simp only [prefixBits, dynCLStream_def, horb_shift i, hrem_eq, List.getElem_cons_succ,
        List.getElem_replicate]
      exact hones i hi'
  · simp only [prefixBits, evalDynCLWith_cons, zero_ne_one, ↓reduceIte]
    rw [hhat_eval]
    have hrep : ∀ (m : ℕ) (t : ℝ), evalDynCLWith (List.replicate m 1) t = (2 : ℝ) ^ m * t := by
      intro m t
      induction m with
      | zero => simp [evalDynCLWith_nil]
      | succ m ihm => simp [List.replicate_succ, evalDynCLWith_cons, ihm, pow_succ', mul_assoc]
    rw [hrep]
    have hpow_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hcancel : (2 : ℝ) ^ k * ((logTail n w - 1)⁻¹ / (2 : ℝ) ^ k) = (logTail n w - 1)⁻¹ :=
      mul_div_cancel₀ _ hpow_ne
    rw [hcancel, inv_inv]
    ring

/-- Counterexample for the compiled sign at Section 3.4 (line 404): at `x = 2` (`w = 1 / 9`) and
`n = 1`, `g_1(1/9) > 1`, so `(1 - g_1(1/9))⁻¹ < 0 < 8(2·1 + 1)/(2·1 - 1) = 24`. -/
theorem logTail_erratum_counterexample :
    let x : ℝ := 2
    let w := ((x - 1) / (x + 1)) ^ 2
    (1 - logTail 1 w)⁻¹ < 0 ∧
    ¬ ((8 * (2 * (1 : ℝ) + 1)) / (2 * (1 : ℝ) - 1) ≤ (1 - logTail 1 w)⁻¹) := by
  intro x w
  obtain ⟨hgt1, _, _, _, _⟩ := logTail_initial_prefix (n := 1) le_rfl
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 2)
  change 1 < logTail 1 w at hgt1
  have hneg : 1 - logTail 1 w < 0 := by linarith
  have hinv_neg : (1 - logTail 1 w)⁻¹ < 0 := inv_lt_zero.mpr hneg
  refine ⟨hinv_neg, ?_⟩
  norm_num
  linarith

/-- Range reduction `log x = -log(x⁻¹)` for `0 < x < 1` (line 408). -/
theorem log_inv_reduction {x : ℝ} (hx : 0 < x) : Real.log x = -Real.log x⁻¹ := by
  have hmul : Real.log (x * x⁻¹) = Real.log x + Real.log x⁻¹ :=
    Real.log_mul hx.ne' (inv_ne_zero hx.ne')
  rw [mul_inv_cancel₀ hx.ne', Real.log_one] at hmul
  linarith

/-- Range reduction `log x = log 2 + log(x / 2)` for `x > 2` (line 408). -/
theorem log_div_two_reduction {x : ℝ} (hx : 0 < x) :
    Real.log x = Real.log 2 + Real.log (x / 2) := by
  rw [Real.log_div hx.ne' (by norm_num)]
  ring

/-- Base series identity `g_1(w) = g(w) = 1 + ∑_{k=1}^∞ w^k / (2k + 1)` (line 398). -/
theorem logTail_one (w : ℝ) :
    logTail 1 w = 1 + ∑' k : ℕ, w ^ (k + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
  unfold logTail
  refine congrArg (1 + ·) (tsum_congr fun k ↦ ?_)
  have hidx : ((1 + k : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    congr 1; omega
  rw [hidx]
  norm_num
  ring

/-- `r`-step Horner composition for `log` with terminal value `K`. -/
noncomputable def logHornerWith : ℕ → ℕ → ℝ → ℝ → ℝ
  | _, 0, _, K => K
  | n, r + 1, w, K => logStep n w (logHornerWith (n + 1) r w K)

/-- One-step interval propagation for `log`: if
`|g_{n+1}(w) - K'| < (2n + 1) ε / ((2n - 1) w)`, then `|g_n(w) - M^w_n(K')| < ε`. -/
theorem logStep_interval_step {n : ℕ} (hn : 1 ≤ n) {w ε K' : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hbound : |logTail (n + 1) w - K'| < ((2 * (n : ℝ) + 1) * ε) / ((2 * (n : ℝ) - 1) * w)) :
    |logTail n w - logStep n w K'| < ε := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2nm1 : 0 < 2 * (n : ℝ) - 1 := by linarith
  have h2np1 : 0 < 2 * (n : ℝ) + 1 := by linarith
  have hw_abs : |w| < 1 := abs_lt.mpr ⟨by linarith, hw1⟩
  have hrec := logTail_succ hn hw_abs
  have hcoeff_pos : 0 < ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 1)) * w := by positivity
  have hdiff : logTail n w - logStep n w K' =
      (((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 1)) * w) * (logTail (n + 1) w - K') := by
    rw [hrec]
    simp only [logStep]
    ring
  have habs : |logTail n w - logStep n w K'| =
      (((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 1)) * w) * |logTail (n + 1) w - K'| := by
    rw [hdiff, abs_mul, abs_of_pos hcoeff_pos]
  rw [habs]
  calc (((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 1)) * w) * |logTail (n + 1) w - K'|
      < (((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 1)) * w) *
          (((2 * (n : ℝ) + 1) * ε) / ((2 * (n : ℝ) - 1) * w)) :=
        mul_lt_mul_of_pos_left hbound hcoeff_pos
    _ = ε := by
        field_simp [h2nm1.ne', h2np1.ne', hw0.ne']

private lemma logHornerWith_interval (r n : ℕ) (hn : 1 ≤ n) {w ε K : ℝ} (hw0 : 0 < w)
    (hw1 : w < 1) (hε : 0 < ε) (hbound : |logTail (n + r) w - K| < (w⁻¹) ^ r * ε) :
    |logTail n w - logHornerWith n r w K| < ε := by
  induction r generalizing n ε with
  | zero =>
    simpa [logHornerWith] using hbound
  | succ r ih =>
    have hidx : n + (r + 1) = (n + 1) + r := by omega
    rw [hidx, pow_succ, mul_assoc] at hbound
    have hstep_ih :=
      ih (n + 1) (by omega) (mul_pos (inv_pos.mpr hw0) hε) hbound
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2nm1 : 0 < 2 * (n : ℝ) - 1 := by linarith
    have h2np1 : 0 < 2 * (n : ℝ) + 1 := by linarith
    have hratio_ge1 : (1 : ℝ) ≤ (2 * (n : ℝ) + 1) / (2 * (n : ℝ) - 1) := by
      rw [one_le_div h2nm1]
      linarith
    have hstep_bound :
        |logTail (n + 1) w - logHornerWith (n + 1) r w K| <
          ((2 * (n : ℝ) + 1) * ε) / ((2 * (n : ℝ) - 1) * w) := by
      refine lt_of_lt_of_le hstep_ih ?_
      have hrew : ((2 * (n : ℝ) + 1) * ε) / ((2 * (n : ℝ) - 1) * w) =
          ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) - 1)) * (w⁻¹ * ε) := by
        field_simp [h2nm1.ne', hw0.ne']
      rw [hrew]
      exact le_mul_of_one_le_left (mul_nonneg (inv_nonneg.mpr hw0.le) hε.le) hratio_ge1
    simpa [logHornerWith] using logStep_interval_step hn hw0 hw1 hstep_bound

/-- Termination theorem for `log` (line 316): for any `n ≥ 1`, `0 < w < 1`, and `ε > 0`,
there exists a finite recursion depth `r` confining `g_n(w)` within `< ε` of
`logHornerWith n r w 1`. -/
theorem logTail_termination {n : ℕ} (hn : 1 ≤ n) {w ε : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hε : 0 < ε) :
    ∃ r : ℕ, |logTail n w - logHornerWith n r w 1| < ε := by
  have hgt1 : (1 : ℝ) < w⁻¹ := (one_lt_inv₀ hw0).mpr hw1
  have htend : Tendsto (fun r : ℕ ↦ (w⁻¹) ^ r) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hgt1
  obtain ⟨r, hr⟩ := (tendsto_atTop_atTop.mp htend) ((w / (1 - w) + 1) / ε)
  refine ⟨r, logHornerWith_interval r n hn hw0 hw1 hε ?_⟩
  obtain ⟨hlow, hup⟩ := logTail_bounds (by omega : 1 ≤ n + r) hw0.le hw1
  have hnr : (1 : ℝ) ≤ ((n + r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + r by omega)
  have hratio_le1 :
      (2 * ((n + r : ℕ) : ℝ) - 1) / (2 * ((n + r : ℕ) : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hw_div_nonneg : 0 ≤ w / (1 - w) := div_nonneg hw0.le (by linarith)
  have habs_le : |logTail (n + r) w - 1| ≤ w / (1 - w) := by
    rw [abs_le]
    constructor
    · linarith
    · nlinarith
  have hr_self : (w / (1 - w) + 1) / ε ≤ (w⁻¹) ^ r := hr r le_rfl
  have hmul : ((w / (1 - w) + 1) / ε) * ε ≤ (w⁻¹) ^ r * ε :=
    mul_le_mul_of_nonneg_right hr_self hε.le
  have hrew : ((w / (1 - w) + 1) / ε) * ε = w / (1 - w) + 1 := by
    field_simp [hε.ne']
  linarith

end Papers.arxiv_2602_07245
