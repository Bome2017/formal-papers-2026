module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Keerti Choudhary, Sarel Cohen,
   Martin Schirneck, "Near-Optimal Replacement Path Coverings", arXiv:2608.07124,
   https://arxiv.org/abs/2608.07124. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2608_07124.LowerBound
public import Papers.arxiv_2608_07124.UpperBound

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replacement Path Coverings: Stirling Asymptotics, Theorem 3, and Comparison

Formalization of Lemma 7, Theorem 3, and
the Subsection 3.2 comparison lemma (lines 645–665) of Bilò, Choudhary, Cohen, and Schirneck,
*Near-Optimal Replacement Path Coverings* (`arXiv:2608.07124`), together with concrete
intended-domain non-vacuity witnesses (including the `L = 4, f = 2` Figure 1 instance).

Using Mathlib's `Mathlib.Analysis.SpecialFunctions.Stirling` (`Stirling.le_factorial_stirling`
and `Stirling.stirlingSeq'_antitone`), we derive explicit non-asymptotic two-sided Stirling bounds
for binomial coefficients `Nat.choose N k`, deduce Theorem 3 with explicit constant
`√(2π) / (e² · √(1 + C))` whenever `f ≤ C · L`, and prove
`(L + f)^(L + f) / (L^L · f^f) ≥ e^f · (L / f)^f`
via monotonicity of `h(t) = (1 + t) · ln(1 + t) - t`.

## Main results

* `Papers.arxiv_2608_07124.choose_ge_stirling`,
  `Papers.arxiv_2608_07124.choose_le_stirling`: explicit two-sided Stirling bounds on
  `Nat.choose N k`.
* `Papers.arxiv_2608_07124.choose_add_sub_one_lower_bound`: Lemma 7.
* `Papers.arxiv_2608_07124.lower_bound`: Theorem 3.
* `Papers.arxiv_2608_07124.lower_bound_comparison`: Subsection 3.2 comparison lemma
  `(L + f)^(L + f) / (L^L · f^f) ≥ e^f · (L / f)^f`.
* `Papers.arxiv_2608_07124.lower_bound_exp_form`,
  `Papers.arxiv_2608_07124.lower_bound_gain_ratio`: Subsection 3.2 comparison corollaries.
* `Papers.arxiv_2608_07124.witness_figure1_lower_bound`,
  `Papers.arxiv_2608_07124.witness_upper_bound_nontrivial`: concrete non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2608_07124

section StirlingBounds

/-- Non-asymptotic Stirling upper bound for positive integers:
`n! ≤ e · √n · (n / e)^n` for all `n ≥ 1`, derived directly from
`Stirling.stirlingSeq'_antitone` and `Stirling.stirlingSeq_one`. -/
theorem factorial_le_stirling {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hanti : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hanti
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hdenom_pos : 0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) *
      (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
  rw [div_le_iff₀ hdenom_pos] at hanti
  have hsqrt : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) =
      Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  have hsimp : Real.exp 1 / Real.sqrt 2 *
      (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) =
      Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) *
        (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    rw [hsqrt]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  exact hanti.trans_eq hsimp

/-- Explicit Stirling lower bound on binomial coefficients: for `1 ≤ k < N`,
`Nat.choose N k ≥ (√(2π) / e²) · √(N / (k · (N - k))) · N^N / (k^k · (N - k)^(N - k))`. -/
theorem choose_ge_stirling {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) :
    (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) *
        Real.sqrt ((N : ℝ) / ((k : ℝ) * ((N - k : ℕ) : ℝ))) *
        ((N : ℝ) ^ N / ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k))) ≤
      (N.choose k : ℝ) := by
  have hm : 1 ≤ N - k := by omega
  have hsum : k + (N - k) = N := Nat.add_sub_of_le (le_of_lt hkN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_eq : (N.choose k : ℝ) * ((k.factorial : ℝ) * ((N - k).factorial : ℝ)) =
      (N.factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (le_of_lt hkN)
    have hcast : ((N.choose k * k.factorial * (N - k).factorial : ℕ) : ℝ) = (N.factorial : ℝ) :=
      by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hN_lo : Real.sqrt (2 * Real.pi * (N : ℝ)) * ((N : ℝ) / Real.exp 1) ^ N ≤
      (N.factorial : ℝ) :=
    Stirling.le_factorial_stirling N
  have hk_hi : (k.factorial : ℝ) ≤
      Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k :=
    factorial_le_stirling hk
  have hm_hi : ((N - k).factorial : ℝ) ≤
      Real.exp 1 * Real.sqrt ((N - k : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) / Real.exp 1) ^ (N - k) :=
    factorial_le_stirling hm
  have hdenom_pos : 0 < (k.factorial : ℝ) * ((N - k).factorial : ℝ) := by positivity
  have hdenom_le : (k.factorial : ℝ) * ((N - k).factorial : ℝ) ≤
      (Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) *
      (Real.exp 1 * Real.sqrt ((N - k : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) / Real.exp 1) ^ (N - k)) :=
    mul_le_mul hk_hi hm_hi (by positivity) (by positivity)
  have hdiv : (Real.sqrt (2 * Real.pi * (N : ℝ)) * ((N : ℝ) / Real.exp 1) ^ N) /
      ((Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) *
       (Real.exp 1 * Real.sqrt ((N - k : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) / Real.exp 1) ^ (N - k))) ≤
      (N.factorial : ℝ) / ((k.factorial : ℝ) * ((N - k).factorial : ℝ)) := by
    apply div_le_div₀ (by positivity) hN_lo hdenom_pos hdenom_le
  have hchoose_eq : (N.choose k : ℝ) =
      (N.factorial : ℝ) / ((k.factorial : ℝ) * ((N - k).factorial : ℝ)) := by
    rw [eq_div_iff (ne_of_gt hdenom_pos)]
    exact hfact_eq
  rw [hchoose_eq]
  refine le_trans (le_of_eq ?_) hdiv
  have hsqrtN : Real.sqrt (2 * Real.pi * (N : ℝ)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ) :=
    Real.sqrt_mul (by positivity) _
  have hsqrt_div : Real.sqrt ((N : ℝ) / ((k : ℝ) * ((N - k : ℕ) : ℝ))) =
      Real.sqrt (N : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt ((N - k : ℕ) : ℝ)) := by
    rw [Real.sqrt_div (le_of_lt hN_pos), Real.sqrt_mul (le_of_lt hk_pos)]
  have hexp_pow : (Real.exp 1) ^ k * (Real.exp 1) ^ (N - k) = (Real.exp 1) ^ N := by
    rw [← pow_add, hsum]
  rw [hsqrtN, hsqrt_div, div_pow, div_pow, div_pow]
  have h1 : Real.sqrt (k : ℝ) ≠ 0 := by positivity
  have h2 : Real.sqrt ((N - k : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : Real.exp 1 ≠ 0 := by positivity
  have h4 : (k : ℝ) ^ k ≠ 0 := by positivity
  have h5 : ((N - k : ℕ) : ℝ) ^ (N - k) ≠ 0 := by positivity
  field_simp
  exact hexp_pow.symm

/-- Explicit Stirling upper bound on binomial coefficients: for `1 ≤ k < N`,
`Nat.choose N k ≤ (e / (2π)) · √(N / (k · (N - k))) · N^N / (k^k · (N - k)^(N - k))`. -/
theorem choose_le_stirling {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) :
    (N.choose k : ℝ) ≤
      (Real.exp 1 / (2 * Real.pi)) *
        Real.sqrt ((N : ℝ) / ((k : ℝ) * ((N - k : ℕ) : ℝ))) *
        ((N : ℝ) ^ N / ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k))) := by
  have hm : 1 ≤ N - k := by omega
  have hsum : k + (N - k) = N := Nat.add_sub_of_le (le_of_lt hkN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_eq : (N.choose k : ℝ) * ((k.factorial : ℝ) * ((N - k).factorial : ℝ)) =
      (N.factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (le_of_lt hkN)
    have hcast : ((N.choose k * k.factorial * (N - k).factorial : ℕ) : ℝ) = (N.factorial : ℝ) :=
      by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hN_hi : (N.factorial : ℝ) ≤
      Real.exp 1 * Real.sqrt (N : ℝ) * ((N : ℝ) / Real.exp 1) ^ N :=
    factorial_le_stirling (by omega)
  have hk_lo : Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k ≤
      (k.factorial : ℝ) :=
    Stirling.le_factorial_stirling k
  have hm_lo : Real.sqrt (2 * Real.pi * ((N - k : ℕ) : ℝ)) *
      (((N - k : ℕ) : ℝ) / Real.exp 1) ^ (N - k) ≤ ((N - k).factorial : ℝ) :=
    Stirling.le_factorial_stirling (N - k)
  have hdenom_lo :
      (Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) *
      (Real.sqrt (2 * Real.pi * ((N - k : ℕ) : ℝ)) *
        (((N - k : ℕ) : ℝ) / Real.exp 1) ^ (N - k)) ≤
      (k.factorial : ℝ) * ((N - k).factorial : ℝ) :=
    mul_le_mul hk_lo hm_lo (by positivity) (by positivity)
  have hdenom_pos : 0 < (k.factorial : ℝ) * ((N - k).factorial : ℝ) := by positivity
  have hlo_pos : 0 < (Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) *
      (Real.sqrt (2 * Real.pi * ((N - k : ℕ) : ℝ)) *
        (((N - k : ℕ) : ℝ) / Real.exp 1) ^ (N - k)) := by positivity
  have hchoose_eq : (N.choose k : ℝ) =
      (N.factorial : ℝ) / ((k.factorial : ℝ) * ((N - k).factorial : ℝ)) := by
    rw [eq_div_iff (ne_of_gt hdenom_pos)]
    exact hfact_eq
  rw [hchoose_eq]
  have hdiv : (N.factorial : ℝ) / ((k.factorial : ℝ) * ((N - k).factorial : ℝ)) ≤
      (Real.exp 1 * Real.sqrt (N : ℝ) * ((N : ℝ) / Real.exp 1) ^ N) /
      ((Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) *
       (Real.sqrt (2 * Real.pi * ((N - k : ℕ) : ℝ)) *
         (((N - k : ℕ) : ℝ) / Real.exp 1) ^ (N - k))) :=
    div_le_div₀ (by positivity) hN_hi hlo_pos hdenom_lo
  refine hdiv.trans (le_of_eq ?_)
  have hsqrtk : Real.sqrt (2 * Real.pi * (k : ℝ)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (k : ℝ) :=
    Real.sqrt_mul (by positivity) _
  have hsqrtm : Real.sqrt (2 * Real.pi * ((N - k : ℕ) : ℝ)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt ((N - k : ℕ) : ℝ) :=
    Real.sqrt_mul (by positivity) _
  have hsqrt_div : Real.sqrt ((N : ℝ) / ((k : ℝ) * ((N - k : ℕ) : ℝ))) =
      Real.sqrt (N : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt ((N - k : ℕ) : ℝ)) := by
    rw [Real.sqrt_div (le_of_lt hN_pos), Real.sqrt_mul (le_of_lt hk_pos)]
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hexp_pow : (Real.exp 1) ^ k * (Real.exp 1) ^ (N - k) = (Real.exp 1) ^ N := by
    rw [← pow_add, hsum]
  rw [hsqrtk, hsqrtm, hsqrt_div, div_pow, div_pow, div_pow]
  have h1 : Real.sqrt (k : ℝ) ≠ 0 := by positivity
  have h2 : Real.sqrt ((N - k : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : Real.exp 1 ≠ 0 := by positivity
  have h4 : (k : ℝ) ^ k ≠ 0 := by positivity
  have h5 : ((N - k : ℕ) : ℝ) ^ (N - k) ≠ 0 := by positivity
  have h6 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have h7 : 2 * Real.pi ≠ 0 := by positivity
  field_simp
  rw [mul_assoc, hexp_pow, Real.sq_sqrt (by positivity), mul_comm]

/-- Identity `\binom{L + f - 1}{f} = \frac{L}{L + f} \binom{L + f}{f}` (line 621). -/
theorem choose_add_sub_one_eq_mul_choose {L f : ℕ} (hL : 1 ≤ L) :
    ((L + f - 1).choose f : ℝ) = (L : ℝ) / ((L : ℝ) + (f : ℝ)) * ((L + f).choose f : ℝ) := by
  have hnat : (L + f) * (L + f - 1).choose f = L * (L + f).choose f := by
    have h1 : (L + f - 1).choose f * f.factorial * (L - 1).factorial = (L + f - 1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (n := L + f - 1) (k := f) (by omega)
      rwa [show L + f - 1 - f = L - 1 by omega] at this
    have h2 : (L + f).choose f * f.factorial * L.factorial = (L + f).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (n := L + f) (k := f) (by omega)
      rwa [show L + f - f = L by omega] at this
    have hfac1 : (L + f) * (L + f - 1).factorial = (L + f).factorial := by
      have hpos : L + f = (L + f - 1) + 1 := by omega
      conv_rhs => rw [hpos, Nat.factorial_succ]
      rw [← hpos]
    have hfac2 : L * (L - 1).factorial = L.factorial := by
      have hpos : L = (L - 1) + 1 := by omega
      conv_rhs => rw [hpos, Nat.factorial_succ]
      rw [← hpos]
    have hmul : ((L + f) * (L + f - 1).choose f) * (f.factorial * (L - 1).factorial) =
        (L * (L + f).choose f) * (f.factorial * (L - 1).factorial) := by
      calc
        ((L + f) * (L + f - 1).choose f) * (f.factorial * (L - 1).factorial)
            = (L + f) * ((L + f - 1).choose f * f.factorial * (L - 1).factorial) := by ring
        _ = (L + f) * (L + f - 1).factorial := by rw [h1]
        _ = (L + f).factorial := hfac1
        _ = (L + f).choose f * f.factorial * L.factorial := h2.symm
        _ = (L + f).choose f * f.factorial * (L * (L - 1).factorial) := by rw [← hfac2]
        _ = (L * (L + f).choose f) * (f.factorial * (L - 1).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
  have hcast : (((L + f : ℕ) : ℝ) * ((L + f - 1).choose f : ℝ)) =
      (L : ℝ) * ((L + f).choose f : ℝ) := by exact_mod_cast hnat
  push_cast at hcast
  have hsum_pos : (0 : ℝ) < (L : ℝ) + (f : ℝ) := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hsum_pos), mul_comm]
  exact hcast

/-- Explicit-constant version of **Lemma 7:** for positive
integers `f, L` and any `C > 0` with `f ≤ C · L`,
`\binom{L + f - 1}{f} ≥ (√(2π) / (e² · √(1 + C))) · (1 / √f) · (L + f)^(L + f) / (f^f · L^L)`. -/
theorem choose_add_sub_one_ge_explicit {f L : ℕ} (hf : 1 ≤ f) (hL : 1 ≤ L)
    {C : ℝ} (hC : 0 < C) (hfL : (f : ℝ) ≤ C * (L : ℝ)) :
    (Real.sqrt (2 * Real.pi) / ((Real.exp 1) ^ 2 * Real.sqrt (1 + C))) *
        (1 / Real.sqrt (f : ℝ)) * optimalCoveringRatio L f ≤
      ((L + f - 1).choose f : ℝ) := by
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_pos : (0 : ℝ) < (L : ℝ) + (f : ℝ) := by linarith
  have hst := choose_ge_stirling (N := L + f) (k := f) hf (by omega)
  have hsub : L + f - f = L := Nat.add_sub_cancel L f
  rw [hsub, Nat.cast_add] at hst
  rw [choose_add_sub_one_eq_mul_choose hL]
  have hmul := mul_le_mul_of_nonneg_left hst (by positivity : 0 ≤ (L : ℝ) / ((L : ℝ) + (f : ℝ)))
  -- Simplify `(L / (L + f)) * √((L + f) / (f * L)) = √(L / (L + f)) * (1 / √f)`.
  have hfactor : (L : ℝ) / ((L : ℝ) + (f : ℝ)) *
      Real.sqrt (((L : ℝ) + (f : ℝ)) / ((f : ℝ) * (L : ℝ))) =
      Real.sqrt ((L : ℝ) / ((L : ℝ) + (f : ℝ))) * (1 / Real.sqrt (f : ℝ)) := by
    rw [Real.sqrt_div (le_of_lt hsum_pos), Real.sqrt_mul (le_of_lt hf_pos),
      Real.sqrt_div (le_of_lt hL_pos)]
    have hsqL : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hL_pos)
    have hsqS : Real.sqrt ((L : ℝ) + (f : ℝ)) * Real.sqrt ((L : ℝ) + (f : ℝ)) =
        (L : ℝ) + (f : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hsum_pos)
    have hne1 : Real.sqrt (L : ℝ) ≠ 0 := by positivity
    have hne2 : Real.sqrt (f : ℝ) ≠ 0 := by positivity
    have hne3 : Real.sqrt ((L : ℝ) + (f : ℝ)) ≠ 0 := by positivity
    have hne4 : (L : ℝ) + (f : ℝ) ≠ 0 := ne_of_gt hsum_pos
    field_simp
    nlinarith [hsqL, hsqS]
  have hratio : 1 / Real.sqrt (1 + C) ≤ Real.sqrt ((L : ℝ) / ((L : ℝ) + (f : ℝ))) := by
    rw [one_div, ← Real.sqrt_inv]
    apply Real.sqrt_le_sqrt
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hsum_pos]
    nlinarith
  have hconst_pos : 0 ≤ Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 := by positivity
  have hrat_pos : 0 ≤ optimalCoveringRatio L f := le_of_lt (optimalCoveringRatio_pos hL hf)
  calc
    (Real.sqrt (2 * Real.pi) / ((Real.exp 1) ^ 2 * Real.sqrt (1 + C))) *
        (1 / Real.sqrt (f : ℝ)) * optimalCoveringRatio L f
        = (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) *
            ((1 / Real.sqrt (1 + C)) * (1 / Real.sqrt (f : ℝ))) *
            optimalCoveringRatio L f := by ring
    _ ≤ (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) *
          (Real.sqrt ((L : ℝ) / ((L : ℝ) + (f : ℝ))) * (1 / Real.sqrt (f : ℝ))) *
          optimalCoveringRatio L f := by
        apply mul_le_mul_of_nonneg_right _ hrat_pos
        apply mul_le_mul_of_nonneg_left _ hconst_pos
        exact mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = (L : ℝ) / ((L : ℝ) + (f : ℝ)) *
          ((Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) *
            Real.sqrt (((L : ℝ) + (f : ℝ)) / ((f : ℝ) * (L : ℝ))) *
            (((L : ℝ) + (f : ℝ)) ^ (L + f) / ((f : ℝ) ^ f * (L : ℝ) ^ L))) := by
        rw [← hfactor, optimalCoveringRatio_eq_div]
        ring
    _ ≤ (L : ℝ) / ((L : ℝ) + (f : ℝ)) * ((L + f).choose f : ℝ) := hmul

/-- **Lemma 7:** For positive integers `f = O(L)`,
`\binom{L + f - 1}{f} = \Omega(\frac{1}{\sqrt{f}} \cdot \frac{(L + f)^{L + f}}{f^f L^L})`.
Stated with explicit uniform constant `c > 0` depending only on the `f ≤ C · L` ratio bound `C`. -/
theorem choose_add_sub_one_lower_bound {C : ℝ} (hC : 0 < C) :
    ∃ c > 0, ∀ {f L : ℕ}, 1 ≤ f → 1 ≤ L → (f : ℝ) ≤ C * (L : ℝ) →
      c * (1 / Real.sqrt (f : ℝ)) *
          (((L + f : ℝ) ^ (L + f)) / ((f : ℝ) ^ f * (L : ℝ) ^ L)) ≤
        ((L + f - 1).choose f : ℝ) :=
  ⟨Real.sqrt (2 * Real.pi) / ((Real.exp 1) ^ 2 * Real.sqrt (1 + C)), by positivity,
    fun hf hL hfL => choose_add_sub_one_ge_explicit hf hL hC hfL⟩

/-- Section 1 remark (line 338): for all positive integers `f, L`,
`(L + f)^(L + f) / (L^L · f^f) ≤ (e² / √(2π)) · √f · \binom{L + f}{f}`. -/
theorem optimalCoveringRatio_le_sqrt_mul_choose {f L : ℕ} (hf : 1 ≤ f) (hL : 1 ≤ L) :
    optimalCoveringRatio L f ≤
      ((Real.exp 1) ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (f : ℝ) *
        ((L + f).choose f : ℝ) := by
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hst := choose_ge_stirling (N := L + f) (k := f) hf (by omega)
  have hsub : L + f - f = L := Nat.add_sub_cancel L f
  rw [hsub, Nat.cast_add] at hst
  have hsqrt_ge : 1 / Real.sqrt (f : ℝ) ≤
      Real.sqrt (((L : ℝ) + (f : ℝ)) / ((f : ℝ) * (L : ℝ))) := by
    rw [one_div, ← Real.sqrt_inv]
    apply Real.sqrt_le_sqrt
    rw [inv_eq_one_div, div_le_div_iff₀ hf_pos (by positivity)]
    nlinarith
  have h1 : (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) * (1 / Real.sqrt (f : ℝ)) *
      optimalCoveringRatio L f ≤ ((L + f).choose f : ℝ) := by
    have hconst : 0 ≤ Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt_ge hconst)
      (le_of_lt (optimalCoveringRatio_pos hL hf))
    exact hmul.trans hst
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) * (1 / Real.sqrt (f : ℝ)) := by
    positivity
  have hmul2 := mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ ((Real.exp 1) ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (f : ℝ))
  have hcancel : ((Real.exp 1) ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (f : ℝ) *
      ((Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) * (1 / Real.sqrt (f : ℝ)) *
        optimalCoveringRatio L f) = optimalCoveringRatio L f := by
    have h1 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have h2 : Real.exp 1 ≠ 0 := by positivity
    have h3 : Real.sqrt (f : ℝ) ≠ 0 := by positivity
    field_simp
  linarith

end StirlingBounds

section MainLowerBoundTheorem

/-- Explicit-constant form of **Theorem 3** on the layered graph
`lowerWeightedDigraph L f`. -/
theorem lower_bound_explicit {f L : ℕ} (hf : 1 ≤ f) (hL : 2 ≤ L)
    {C : ℝ} (hC : 0 < C) (hfL : (f : ℝ) ≤ C * (L : ℝ))
    {𝒢 : Finset (Digraph (LowerVertex L f))}
    (h𝒢 : IsRPC (lowerWeightedDigraph L f) L f 𝒢) :
    (Real.sqrt (2 * Real.pi) / ((Real.exp 1) ^ 2 * Real.sqrt (1 + C))) *
        (1 / Real.sqrt (f : ℝ)) *
        (((L + f : ℝ) ^ (L + f)) / ((L : ℝ) ^ L * (f : ℝ) ^ f)) ≤
      (𝒢.card : ℝ) := by
  have hcard : ((L + f - 1).choose f : ℝ) ≤ (𝒢.card : ℝ) := by
    exact_mod_cast rpc_card_ge_choose hL h𝒢
  have hst := choose_add_sub_one_ge_explicit hf (by omega : 1 ≤ L) hC hfL
  rw [← optimalCoveringRatio_eq_div_comm]
  exact hst.trans hcard

/-- **Theorem 3:** For every constant `C > 0`, there exists `c > 0` such that
for all positive integers `f, L` with `L ≥ 2` and `f ≤ C · L`, there exists a finite weighted
directed graph `G` (with nonnegative edge weights) for which any `(L, f)`-replacement path covering
`𝒢` must have covering value at least
`c · (1 / √f) · (L + f)^(L + f) / (L^L · f^f)`. -/
theorem lower_bound {C : ℝ} (hC : 0 < C) :
    ∃ c > 0, ∀ {f L : ℕ}, 1 ≤ f → 2 ≤ L → (f : ℝ) ≤ C * (L : ℝ) →
      ∃ (V : Type) (_ : Fintype V) (G : WeightedDigraph V),
        (∀ u v, 0 ≤ G.weight u v) ∧
        ∀ 𝒢 : Finset (Digraph V), IsRPC G L f 𝒢 →
          c * (1 / Real.sqrt (f : ℝ)) *
              (((L + f : ℝ) ^ (L + f)) / ((L : ℝ) ^ L * (f : ℝ) ^ f)) ≤
            (𝒢.card : ℝ) := by
  refine ⟨Real.sqrt (2 * Real.pi) / ((Real.exp 1) ^ 2 * Real.sqrt (1 + C)), by positivity,
    fun {f L} hf hL hfL => ?_⟩
  exact ⟨LowerVertex L f, instFintypeLowerVertex L f, lowerWeightedDigraph L f,
    lowerWeightedDigraph_weight_nonneg L f,
    fun 𝒢 h𝒢 => lower_bound_explicit hf hL hC hfL h𝒢⟩

end MainLowerBoundTheorem

section ComparisonWithPreviousLowerBounds

/-- Auxiliary calculus inequality (Subsection 3.2, lines 661–664):
`h(t) = (1 + t) · ln(1 + t) - t ≥ 0` for all `t ≥ 0`, proved via `h(0) = 0` and
`h'(t) = ln(1 + t) ≥ 0`. -/
theorem one_add_mul_log_ge {t : ℝ} (ht : 0 ≤ t) :
    t ≤ (1 + t) * Real.log (1 + t) := by
  let h : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) - x
  have hderiv : ∀ x : ℝ, 0 ≤ x → HasDerivAt h (Real.log (1 + x)) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
      (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x) |>.congr_deriv (by ring)
    have hdlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      have := HasDerivAt.log hd1 h1x
      simpa using this
    have hdmul : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 + y))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x :=
      hd1.mul hdlog
    have hdsub := hdmul.sub (hasDerivAt_id x)
    refine hdsub.congr_deriv ?_
    field_simp [h1x]
    ring
  have hcont : ContinuousOn h (Set.Ici 0) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (interior (Set.Ici (0 : ℝ))) := fun x hx =>
    (hderiv x (le_of_lt (by simpa [interior_Ici] using hx))).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv h x := by
    intro x hx
    have hxpos : 0 < x := by simpa [interior_Ici] using hx
    rw [(hderiv x (le_of_lt hxpos)).deriv]
    exact Real.log_nonneg (by linarith)
  have hmono : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hnonneg
  have h0le := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  have hh0 : h 0 = 0 := by simp [h]
  dsimp only [h] at h0le hh0
  linarith

/-- **Lemma 8 (Subsection 3.2, lines 645–665):** For all positive integers `f, L`,
`\frac{(L + f)^{L + f}}{L^L f^f} \ge e^f \cdot \left(\frac{L}{f}\right)^f`. -/
theorem lower_bound_comparison {f L : ℕ} (hf : 1 ≤ f) (hL : 1 ≤ L) :
    Real.exp (f : ℝ) * ((L : ℝ) / (f : ℝ)) ^ f ≤
      ((L + f : ℝ) ^ (L + f)) / ((L : ℝ) ^ L * (f : ℝ) ^ f) := by
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1pos : 0 < 1 + (f : ℝ) / (L : ℝ) := by positivity
  -- Step 1: `(1 + f/L) · ln(1 + f/L) ≥ f/L`.
  have hineq := one_add_mul_log_ge (t := (f : ℝ) / (L : ℝ)) (by positivity)
  -- Step 2: Multiply by `L` and exponentiate to get `(1 + f/L)^(L + f) ≥ e^f`.
  have hlog_ge : (f : ℝ) ≤ ((L + f : ℕ) : ℝ) * Real.log (1 + (f : ℝ) / (L : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hineq (le_of_lt hL_pos)
    have hlhs : (L : ℝ) * ((f : ℝ) / (L : ℝ)) = (f : ℝ) := mul_div_cancel₀ _ (ne_of_gt hL_pos)
    have hrhs : (L : ℝ) * ((1 + (f : ℝ) / (L : ℝ)) * Real.log (1 + (f : ℝ) / (L : ℝ))) =
        ((L + f : ℕ) : ℝ) * Real.log (1 + (f : ℝ) / (L : ℝ)) := by
      push_cast
      have hfactor : (L : ℝ) * (1 + (f : ℝ) / (L : ℝ)) = (L : ℝ) + (f : ℝ) := by
        field_simp
      rw [← mul_assoc, hfactor]
    linarith
  have hexp_le : Real.exp (f : ℝ) ≤ (1 + (f : ℝ) / (L : ℝ)) ^ (L + f) := by
    calc
      Real.exp (f : ℝ) ≤ Real.exp (((L + f : ℕ) : ℝ) * Real.log (1 + (f : ℝ) / (L : ℝ))) :=
        Real.exp_le_exp.mpr hlog_ge
      _ = (Real.exp (Real.log (1 + (f : ℝ) / (L : ℝ)))) ^ (L + f) := by
        rw [Real.exp_nat_mul]
      _ = (1 + (f : ℝ) / (L : ℝ)) ^ (L + f) := by
        rw [Real.exp_log h1pos]
  -- Step 3: Multiply by `M = (L / f)^f` and apply the factorization identity (line 654).
  have hfac : (1 + (f : ℝ) / (L : ℝ)) ^ (L + f) * ((L : ℝ) / (f : ℝ)) ^ f =
      ((L + f : ℝ) ^ (L + f)) / ((L : ℝ) ^ L * (f : ℝ) ^ f) := by
    have h1 : 1 + (f : ℝ) / (L : ℝ) = ((L : ℝ) + (f : ℝ)) / (L : ℝ) := by
      field_simp
    rw [h1, div_pow, div_pow, pow_add (L : ℝ) L f]
    have hLne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
    have hfne : (f : ℝ) ≠ 0 := ne_of_gt hf_pos
    field_simp
  rw [← hfac]
  exact mul_le_mul_of_nonneg_right hexp_le (by positivity)

/-- Subsection 3.2 corollary (lines 667–668): combining Theorem 3 with Lemma 8 expresses the
lower bound in terms of `M = (L / f)^f` as `Ω((e^f / √f) · M)`. -/
theorem lower_bound_exp_form {C : ℝ} (hC : 0 < C) :
    ∃ c > 0, ∀ {f L : ℕ}, 1 ≤ f → 2 ≤ L → (f : ℝ) ≤ C * (L : ℝ) →
      ∀ 𝒢 : Finset (Digraph (LowerVertex L f)), IsRPC (lowerWeightedDigraph L f) L f 𝒢 →
        c * (Real.exp (f : ℝ) / Real.sqrt (f : ℝ)) * ((L : ℝ) / (f : ℝ)) ^ f ≤ (𝒢.card : ℝ) := by
  refine ⟨Real.sqrt (2 * Real.pi) / ((Real.exp 1) ^ 2 * Real.sqrt (1 + C)), by positivity,
    fun {f L} hf hL hfL 𝒢 h𝒢 => ?_⟩
  have h1 := lower_bound_explicit hf hL hC hfL h𝒢
  have h2 := lower_bound_comparison hf (by omega : 1 ≤ L)
  have hcoef : 0 ≤ (Real.sqrt (2 * Real.pi) / ((Real.exp 1) ^ 2 * Real.sqrt (1 + C))) *
      (1 / Real.sqrt (f : ℝ)) := by positivity
  calc
    (Real.sqrt (2 * Real.pi) / ((Real.exp 1) ^ 2 * Real.sqrt (1 + C))) *
        (Real.exp (f : ℝ) / Real.sqrt (f : ℝ)) * ((L : ℝ) / (f : ℝ)) ^ f
        = ((Real.sqrt (2 * Real.pi) / ((Real.exp 1) ^ 2 * Real.sqrt (1 + C))) *
            (1 / Real.sqrt (f : ℝ))) * (Real.exp (f : ℝ) * ((L : ℝ) / (f : ℝ)) ^ f) := by ring
    _ ≤ ((Real.sqrt (2 * Real.pi) / ((Real.exp 1) ^ 2 * Real.sqrt (1 + C))) *
          (1 / Real.sqrt (f : ℝ))) *
          (((L + f : ℝ) ^ (L + f)) / ((L : ℝ) ^ L * (f : ℝ) ^ f)) :=
        mul_le_mul_of_nonneg_left h2 hcoef
    _ ≤ (𝒢.card : ℝ) := h1

/-- Subsection 3.2 gain identity (lines 670–672): the ratio of the new lower bound `(e^f / √f) · M`
to the prior bound `(√(f · e^f) / L) · M` equals `√(e^f) · L / f`. -/
theorem lower_bound_gain_ratio {f L : ℕ} (hf : 1 ≤ f) (hL : 1 ≤ L) :
    let M : ℝ := ((L : ℝ) / (f : ℝ)) ^ f
    ((Real.exp (f : ℝ) / Real.sqrt (f : ℝ)) * M) /
      ((Real.sqrt ((f : ℝ) * Real.exp (f : ℝ)) / (L : ℝ)) * M) =
      Real.sqrt (Real.exp (f : ℝ)) * (L : ℝ) / (f : ℝ) := by
  intro M
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ne : M ≠ 0 := by positivity
  have hsqrt_mul : Real.sqrt ((f : ℝ) * Real.exp (f : ℝ)) =
      Real.sqrt (f : ℝ) * Real.sqrt (Real.exp (f : ℝ)) :=
    Real.sqrt_mul (le_of_lt hf_pos) _
  have hsqf : Real.sqrt (f : ℝ) * Real.sqrt (f : ℝ) = (f : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hf_pos)
  have hsqe : Real.sqrt (Real.exp (f : ℝ)) * Real.sqrt (Real.exp (f : ℝ)) = Real.exp (f : ℝ) :=
    Real.mul_self_sqrt (le_of_lt (Real.exp_pos _))
  rw [hsqrt_mul]
  have h1 : Real.sqrt (f : ℝ) ≠ 0 := by positivity
  have h2 : Real.sqrt (Real.exp (f : ℝ)) ≠ 0 := by positivity
  have h3 : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
  have h4 : (f : ℝ) ≠ 0 := ne_of_gt hf_pos
  field_simp
  nlinarith [hsqf, hsqe]

end ComparisonWithPreviousLowerBounds

section NonVacuityWitnesses

/-- Concrete intended-domain non-vacuity witness matching Figure 1 (`L = 4, f = 2`):
`lowerWeightedDigraph 4 2` has `11` vertices, `10 = Nat.choose 5 2` `s`-`t` paths, admits an
`(4, 2)`-replacement path covering, and every `(4, 2)`-RPC for it has cardinality at least `10`. -/
theorem witness_figure1_lower_bound :
    Fintype.card (LowerVertex 4 2) = 11 ∧
      Fintype.card (LevelSeq 4 2) = 10 ∧
      (∃ 𝒢 : Finset (Digraph (LowerVertex 4 2)),
        IsRPC (lowerWeightedDigraph 4 2) 4 2 𝒢) ∧
      (∀ 𝒢 : Finset (Digraph (LowerVertex 4 2)),
        IsRPC (lowerWeightedDigraph 4 2) 4 2 𝒢 → 10 ≤ 𝒢.card) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_lowerVertex]
  · rw [card_levelSeq 4 2 (by decide)]
    decide
  · obtain ⟨𝒢, h𝒢, _⟩ := exists_rpc_upper_bound (lowerWeightedDigraph 4 2)
      (L := 4) (f := 2) (by decide) (by decide) (by rw [card_lowerVertex]; decide)
    exact ⟨𝒢, h𝒢⟩
  · intro 𝒢 h𝒢
    have h := rpc_card_ge_choose (L := 4) (f := 2) (by decide) h𝒢
    have h10 : (4 + 2 - 1).choose 2 = 10 := by decide
    omega

/-- Concrete non-degenerate joint-hypothesis witness for Theorem 2 (`upper_bound`) on
`lowerWeightedDigraph 2 1` (`4` vertices, `L = 2, f = 1, c = 1`). -/
theorem witness_upper_bound_nontrivial :
    let G := lowerWeightedDigraph 2 1
    let k := rpcSampleCount (Fintype.card (LowerVertex 2 1)) 2 1 1
    let μ := randomizedRPC G 2 1 k
    Fintype.card (LowerVertex 2 1) = 4 ∧
      (∀ 𝒢 ∈ μ.support, (∀ H ∈ 𝒢, H ≤ G.toDigraph) ∧ 𝒢.card ≤ k) ∧
      1 - (4 : ℝ) ^ (-1 : ℝ) ≤ (μ.toOuterMeasure {𝒢 | IsRPC G 2 1 𝒢}).toReal := by
  have hcard : Fintype.card (LowerVertex 2 1) = 4 := by rw [card_lowerVertex]
  obtain ⟨_, hsupp, hprob⟩ := upper_bound (lowerWeightedDigraph 2 1)
    (L := 2) (f := 1) (c := 1) (by decide) (by decide) (by omega) one_pos
  refine ⟨hcard, hsupp, ?_⟩
  simpa only [hcard, Nat.cast_ofNat] using hprob

end NonVacuityWitnesses

end Papers.arxiv_2608_07124
