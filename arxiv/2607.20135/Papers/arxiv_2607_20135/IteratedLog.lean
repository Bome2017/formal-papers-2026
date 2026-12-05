module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Dogon and Thomas Vidick,
   "Polynomial Hilbert-Schmidt stability of the lamplighter group",
   arXiv:2607.20135 (v1), https://arxiv.org/abs/2607.20135.
   Original paper copyright (c) 2026 Alon Dogon and Thomas Vidick, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Discrete Iterated Logarithm

This module develops the discrete iterated natural logarithm `Nat.iteratedLog`, together with its
unfolding equation, monotonicity, and exponential upper bound used in Linial's deterministic
LOCAL color-reduction round bound in Section 5 (`\label{sec:marker-efficient}`) of
Dogon–Vidick (`arXiv:2607.20135v1`).

## Main declarations

- `Nat.ceil_log_lt_self`: strict decrease `⌈Real.log N⌉₊ < N` for `2 < N`.
- `Nat.iteratedLog`: discrete iterated natural logarithm $\log^* N$.
- `Nat.iteratedLog_def`, `Nat.iteratedLog_of_le_two`, `Nat.iteratedLog_zero`,
  `Nat.iteratedLog_one`, `Nat.iteratedLog_two`, `Nat.iteratedLog_of_gt_two`: unfolding API.
- `Nat.monotone_iteratedLog`: monotonicity of `Nat.iteratedLog`.
- `Nat.iteratedLog_pow_two_mul_add_one_le`, `Nat.iteratedLog_pow_two_mul_add_one_le_add_two`,
  `Nat.exists_iteratedLog_pow_two_mul_add_one_le`: exponential upper bounds on
  `Nat.iteratedLog (2 ^ (2 * ℓ + 1))`.

## Source correspondence

From `main_v1.tex` (`arXiv:2607.20135v1`):

- `\label{sec:marker-efficient}`: `Nat.iteratedLog` and its properties.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20135

namespace Nat

open _root_.Nat

/-- Strict decrease `⌈Real.log N⌉₊ < N` for every natural number `N > 2`. -/
theorem ceil_log_lt_self {N : ℕ} (hN : 2 < N) : ⌈Real.log (N : ℝ)⌉₊ < N := by
  have hpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hle : Real.log (N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
    rw [Real.log_le_iff_le_exp hpos]
    have hcast : (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [hcast]
    exact Real.add_one_le_exp _
  exact lt_of_le_of_lt (Nat.ceil_le.mpr hle) (by omega)

/-- The discrete iterated natural logarithm $\log^* N$: the number of iterations of
$N \mapsto \lceil \log N \rceil_+$ required to reach at most $2$. -/
noncomputable def iteratedLog (N : ℕ) : ℕ :=
  if h : N ≤ 2 then 0
  else 1 + iteratedLog ⌈Real.log (N : ℝ)⌉₊
termination_by N
decreasing_by exact ceil_log_lt_self (not_le.mp h)

/-- Unfolding equation for `Nat.iteratedLog`. -/
theorem iteratedLog_def (N : ℕ) :
    iteratedLog N = if N ≤ 2 then 0 else 1 + iteratedLog ⌈Real.log (N : ℝ)⌉₊ := by
  conv_lhs => rw [iteratedLog]
  split_ifs <;> rfl

/-- `Nat.iteratedLog N = 0` whenever `N ≤ 2`. -/
theorem iteratedLog_of_le_two {N : ℕ} (hN : N ≤ 2) : iteratedLog N = 0 := by
  rw [iteratedLog_def]
  split_ifs
  rfl

@[simp, grind =]
theorem iteratedLog_zero : iteratedLog 0 = 0 :=
  iteratedLog_of_le_two (by omega)

@[simp, grind =]
theorem iteratedLog_one : iteratedLog 1 = 0 :=
  iteratedLog_of_le_two (by omega)

@[simp, grind =]
theorem iteratedLog_two : iteratedLog 2 = 0 :=
  iteratedLog_of_le_two le_rfl

/-- Recursive step `Nat.iteratedLog N = 1 + Nat.iteratedLog ⌈Real.log N⌉₊` for `2 < N`. -/
theorem iteratedLog_of_gt_two {N : ℕ} (hN : 2 < N) :
    iteratedLog N = 1 + iteratedLog ⌈Real.log (N : ℝ)⌉₊ := by
  rw [iteratedLog_def]
  split_ifs with h
  · omega
  · rfl

/-- `Nat.iteratedLog` is monotone on `ℕ`. -/
theorem monotone_iteratedLog : Monotone iteratedLog := by
  intro a b hab
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases ha : a ≤ 2
    · rw [iteratedLog_of_le_two ha]
      exact Nat.zero_le _
    · have ha' : 2 < a := not_le.mp ha
      have hb' : 2 < b := lt_of_lt_of_le ha' hab
      rw [iteratedLog_of_gt_two ha', iteratedLog_of_gt_two hb']
      have hceil : ⌈Real.log (a : ℝ)⌉₊ ≤ ⌈Real.log (b : ℝ)⌉₊ :=
        Nat.ceil_mono (Real.log_le_log (by positivity) (by exact_mod_cast hab))
      exact Nat.add_le_add_left (ih _ (ceil_log_lt_self hb') hceil) 1

private lemma two_mul_add_one_le_exp {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    2 * (ℓ : ℝ) + 1 ≤ Real.exp (ℓ : ℝ) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    push_cast
    have h1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]
    nlinarith
  | succ k hk ih =>
    push_cast
    rw [Real.exp_add]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlin : 2 * ((k : ℝ) + 1) + 1 ≤ 2 * (2 * (k : ℝ) + 1) := by linarith
    have hmul : 2 * (2 * (k : ℝ) + 1) ≤ 2 * Real.exp (k : ℝ) := by linarith
    have hexp : 2 * Real.exp (k : ℝ) ≤ Real.exp (k : ℝ) * Real.exp 1 := by
      nlinarith [Real.exp_pos (k : ℝ)]
    exact hlin.trans (hmul.trans hexp)

/-- Exponential bound on the discrete iterated logarithm:
`Nat.iteratedLog (2 ^ (2 * ℓ + 1)) ≤ Nat.iteratedLog ℓ + 2` for every `ℓ : ℕ`. -/
theorem iteratedLog_pow_two_mul_add_one_le (ℓ : ℕ) :
    iteratedLog (2 ^ (2 * ℓ + 1)) ≤ iteratedLog ℓ + 2 := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · simp
  rcases eq_or_ne ℓ 1 with rfl | hℓ1
  · have h8gt : 2 < (8 : ℕ) := by omega
    have hceil8 : ⌈Real.log ((8 : ℕ) : ℝ)⌉₊ ≤ 3 := by
      rw [Nat.ceil_le, Real.log_le_iff_le_exp (by positivity)]
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hexp3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      push_cast
      rw [hexp3]
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by positivity) he 3
    have hceil3 : ⌈Real.log ((3 : ℕ) : ℝ)⌉₊ ≤ 2 := by
      have h := ceil_log_lt_self (show 2 < 3 by omega)
      omega
    have h3 : iteratedLog 3 ≤ 1 := by
      rw [iteratedLog_of_gt_two (by omega)]
      have := monotone_iteratedLog hceil3
      rw [iteratedLog_two] at this
      omega
    calc iteratedLog (2 ^ (2 * 1 + 1)) = iteratedLog 8 := rfl
      _ = 1 + iteratedLog ⌈Real.log ((8 : ℕ) : ℝ)⌉₊ := iteratedLog_of_gt_two h8gt
      _ ≤ 1 + iteratedLog 3 := Nat.add_le_add_left (monotone_iteratedLog hceil8) 1
      _ ≤ 2 := by omega
      _ = iteratedLog 1 + 2 := by simp
  · have hℓ2 : 2 ≤ ℓ := by omega
    have hpow_gt : 2 < 2 ^ (2 * ℓ + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ < 2 ^ (2 * ℓ + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hceil1 : ⌈Real.log ((2 ^ (2 * ℓ + 1) : ℕ) : ℝ)⌉₊ ≤ 2 * ℓ + 1 := by
      rw [Nat.ceil_le, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hlog2 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        linarith [Real.exp_one_gt_d9]
      exact mul_le_of_le_one_right (by positivity) hlog2
    have h2l_gt : 2 < 2 * ℓ + 1 := by omega
    have hceil2 : ⌈Real.log ((2 * ℓ + 1 : ℕ) : ℝ)⌉₊ ≤ ℓ := by
      rw [Nat.ceil_le, Real.log_le_iff_le_exp (by positivity)]
      simpa [Nat.cast_add, Nat.cast_mul] using two_mul_add_one_le_exp hℓ2
    calc iteratedLog (2 ^ (2 * ℓ + 1))
        = 1 + iteratedLog ⌈Real.log ((2 ^ (2 * ℓ + 1) : ℕ) : ℝ)⌉₊ :=
          iteratedLog_of_gt_two hpow_gt
      _ ≤ 1 + iteratedLog (2 * ℓ + 1) :=
          Nat.add_le_add_left (monotone_iteratedLog hceil1) 1
      _ = 1 + (1 + iteratedLog ⌈Real.log ((2 * ℓ + 1 : ℕ) : ℝ)⌉₊) := by
          rw [iteratedLog_of_gt_two h2l_gt]
      _ ≤ 1 + (1 + iteratedLog ℓ) :=
          Nat.add_le_add_left (Nat.add_le_add_left (monotone_iteratedLog hceil2) 1) 1
      _ = iteratedLog ℓ + 2 := by omega

/-- Shifted exponential bound `Nat.iteratedLog (2 ^ (2 * ℓ + 1)) ≤ Nat.iteratedLog (ℓ + 2) + 2`. -/
theorem iteratedLog_pow_two_mul_add_one_le_add_two (ℓ : ℕ) :
    iteratedLog (2 ^ (2 * ℓ + 1)) ≤ iteratedLog (ℓ + 2) + 2 :=
  (iteratedLog_pow_two_mul_add_one_le ℓ).trans
    (Nat.add_le_add_right (monotone_iteratedLog (Nat.le_add_right ℓ 2)) 2)

/-- Uniform additive bound on `Nat.iteratedLog (2 ^ (2 * ℓ + 1))` in terms of both
`Nat.iteratedLog ℓ` and `Nat.iteratedLog (ℓ + 2)`. -/
theorem exists_iteratedLog_pow_two_mul_add_one_le :
    ∃ C : ℕ, ∀ ℓ : ℕ,
      iteratedLog (2 ^ (2 * ℓ + 1)) ≤ iteratedLog ℓ + C ∧
      iteratedLog (2 ^ (2 * ℓ + 1)) ≤ iteratedLog (ℓ + 2) + C :=
  ⟨2, fun ℓ ↦ ⟨iteratedLog_pow_two_mul_add_one_le ℓ,
    iteratedLog_pow_two_mul_add_one_le_add_two ℓ⟩⟩

end Nat

end Papers.arxiv_2607_20135
