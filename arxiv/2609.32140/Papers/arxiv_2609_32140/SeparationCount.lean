module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, "Unit fractions with semiprime
   denominators: an elementary proof of Erdős Problem #306", arXiv:2609.32140,
   https://arxiv.org/abs/2609.32140. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2609_32140.ElementaryTools
public import Papers.arxiv_2609_32140.GraphDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation Threshold, Negligible Weight, and Invisible Test-Prime Divisor Count

This module formalizes Section 8.1 (`\subsection{Separation}`) of Shisheng Li, *Unit fractions
with semiprime denominators: an elementary proof of Erdős Problem #306* (`arXiv:2609.32140`).

## Main declarations

- `delta`, `delta_def`, `delta_pos`: the separation threshold `δ = 1 / (400 * log y)`.
- `eps`, `eps_def`, `eps_pos`, `eps_le_one`: the column weight threshold
  `ε = exp (-|W| * δ ^ 2 / 8)`.
- `exists_eps_le_exp_bound`: exponential decay `ε ≤ exp (-y ^ 2 / (2 * 10 ^ 7 * log ^ 3 y))` for
  all sufficiently large `y`.
- `exists_pow_mul_eps_le`: super-polynomial decay `y ^ k * ε ≤ C` for every `k : ℕ` and `C > 0`
  once `y` is sufficiently large.
- `card_invisible_testPrimes_le`: divisor-counting upper bound showing that for any large-side
  prime `u ∈ U(Y)` (`Y ≤ y ^ 9`) and `s` not divisible by `u`, the number of invisible test primes
  `w ∈ W` with `‖s * w⁻¹ / u‖ ≤ δ` is at most `5 * (4 * δ * y ^ 2 + 2) ≤ |W| / 2`.

## Source correspondence

- `delta` and `eps` formalize `\delta` and `\varepsilon` from Section 8.1 (`\subsection{Separation}`
  of `\S\ref{sec:tools}`).
- `exists_eps_le_exp_bound` formalizes the displayed upper bound on `\varepsilon` in Section 8.1,
  and `exists_pow_mul_eps_le` formalizes the observation that `\varepsilon` is smaller than any
  negative power of `y`.
- `card_invisible_testPrimes_le` formalizes Lemma `\ref{lem:count}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_32140

open Finset

/-! ### Separation threshold and negligible column weight -/

/-- Separation threshold `δ = 1 / (400 * log y)` below which a phase counts as almost an
integer. -/
noncomputable def delta (y : ℕ) : ℝ := 1 / (400 * Real.log y)

/-- Definitional unfolding lemma for `delta`. -/
theorem delta_def (y : ℕ) : delta y = 1 / (400 * Real.log y) := rfl

/-- Positivity of the separation threshold `delta y` for `y ≥ 2`. -/
theorem delta_pos {y : ℕ} (hy : 2 ≤ y) : 0 < delta y := by
  rw [delta_def]
  have hy1 : (1 : ℝ) < y := by exact_mod_cast (by omega : 1 < y)
  have hlog : 0 < Real.log (y : ℝ) := Real.log_pos hy1
  positivity

/-- Negligible column-weight threshold `ε = exp (-|W| * δ ^ 2 / 8)`. -/
noncomputable def eps (y : ℕ) : ℝ := Real.exp (-(((testPrimes y).card : ℝ) * delta y ^ 2 / 8))

/-- Definitional unfolding lemma for `eps`. -/
theorem eps_def (y : ℕ) :
    eps y = Real.exp (-(((testPrimes y).card : ℝ) * delta y ^ 2 / 8)) := rfl

/-- Positivity of `eps y` for every `y`. -/
theorem eps_pos (y : ℕ) : 0 < eps y := by
  rw [eps_def]
  exact Real.exp_pos _

/-- Upper bound `eps y ≤ 1` for every `y`. -/
theorem eps_le_one (y : ℕ) : eps y ≤ 1 := by
  rw [eps_def, Real.exp_le_one_iff]
  have hnonneg : 0 ≤ ((testPrimes y).card : ℝ) * delta y ^ 2 / 8 := by positivity
  linarith

/-- Exponential upper bound `eps y ≤ exp (-y ^ 2 / (2 * 10 ^ 7 * log ^ 3 y))` for all sufficiently
large `y`. -/
theorem exists_eps_le_exp_bound :
    ∃ y₀ : ℕ, 12 ≤ y₀ ∧ ∀ y : ℕ, y₀ ≤ y →
      eps y ≤ Real.exp (-((y : ℝ) ^ 2 / (2 * 10 ^ 7 * Real.log y ^ 3))) := by
  obtain ⟨y₀, hy₀, hcard⟩ := exists_card_testPrimes_ge
  refine ⟨y₀, hy₀, fun y hy ↦ ?_⟩
  have hy12 : 12 ≤ y := le_trans hy₀ hy
  have hy1 : (1 : ℝ) < y := by exact_mod_cast (by omega : 1 < y)
  have hlog : 0 < Real.log (y : ℝ) := Real.log_pos hy1
  have hW := hcard y hy
  rw [eps_def, delta_def, Real.exp_le_exp, neg_le_neg_iff]
  have hmul :
      ((y : ℝ) ^ 2 / (8 * Real.log (y : ℝ))) * (1 / (400 * Real.log (y : ℝ))) ^ 2 / 8 ≤
        ((testPrimes y).card : ℝ) * (1 / (400 * Real.log (y : ℝ))) ^ 2 / 8 := by
    gcongr
  have hconst :
      (y : ℝ) ^ 2 / (2 * 10 ^ 7 * Real.log (y : ℝ) ^ 3) ≤
        ((y : ℝ) ^ 2 / (8 * Real.log (y : ℝ))) * (1 / (400 * Real.log (y : ℝ))) ^ 2 / 8 := by
    have heq :
        ((y : ℝ) ^ 2 / (8 * Real.log (y : ℝ))) * (1 / (400 * Real.log (y : ℝ))) ^ 2 / 8 =
          (y : ℝ) ^ 2 / (10240000 * Real.log (y : ℝ) ^ 3) := by
      field_simp
      ring
    rw [heq]
    have hdenom : 10240000 * Real.log (y : ℝ) ^ 3 ≤ 2 * 10 ^ 7 * Real.log (y : ℝ) ^ 3 := by
      have hlog3 : 0 < Real.log (y : ℝ) ^ 3 := pow_pos hlog 3
      linarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom
  exact le_trans hconst hmul

private lemma log_le_four_mul_rpow_quarter {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
  have hu : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht _
  have h1 : Real.log (t ^ (1 / 4 : ℝ)) ≤ t ^ (1 / 4 : ℝ) - 1 := Real.log_le_sub_one_of_pos hu
  rw [Real.log_rpow ht] at h1
  linarith

/-- Super-polynomial decay of `eps y`: for any `C > 0` and `k : ℕ`, we have `y ^ k * eps y ≤ C`
for all sufficiently large `y`. -/
theorem exists_pow_mul_eps_le (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ y₀ : ℕ, 12 ≤ y₀ ∧ ∀ y : ℕ, y₀ ≤ y → (y : ℝ) ^ k * eps y ≤ C := by
  obtain ⟨y₁, hy₁, hy₁_bound⟩ := exists_eps_le_exp_bound
  set A : ℝ := 128 * 10 ^ 7
  set M : ℝ := ((Nat.factorial (k + 1) : ℕ) : ℝ) * A ^ (k + 1) / C
  refine ⟨max y₁ (Nat.ceil (M ^ 4)), le_trans hy₁ (le_max_left _ _), fun y hy ↦ ?_⟩
  have hy_y1 : y₁ ≤ y := le_trans (le_max_left _ _) hy
  have hy_ceil : Nat.ceil (M ^ 4) ≤ y := le_trans (le_max_right _ _) hy
  have hy12 : 12 ≤ y := le_trans hy₁ hy_y1
  have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr (by omega)
  have hy1_gt : (1 : ℝ) < y := by exact_mod_cast (by omega : 1 < y)
  have hlog_pos : 0 < Real.log (y : ℝ) := Real.log_pos hy1_gt
  set u : ℝ := (y : ℝ) ^ (1 / 4 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hy_pos _
  have hu1 : 1 ≤ u := Real.one_le_rpow hy1_gt.le (by norm_num)
  have hu4 : u ^ 4 = (y : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
    norm_num
  have hM_le_u : M ≤ u := by
    have hM4_le : M ^ 4 ≤ (y : ℝ) := Nat.ceil_le.mp hy_ceil
    rw [← hu4] at hM4_le
    exact le_of_pow_le_pow_left₀ (by norm_num) hu_pos.le hM4_le
  have hlog_le : Real.log (y : ℝ) ≤ 4 * u := log_le_four_mul_rpow_quarter hy_pos
  have hlog_cube : Real.log (y : ℝ) ^ 3 ≤ 64 * u ^ 3 := by
    have hpow := pow_le_pow_left₀ hlog_pos.le hlog_le 3
    linarith
  have hexp_arg : u ^ 5 / A ≤ (y : ℝ) ^ 2 / (2 * 10 ^ 7 * Real.log (y : ℝ) ^ 3) := by
    have hdenom_pos : 0 < 2 * 10 ^ 7 * Real.log (y : ℝ) ^ 3 := by positivity
    have hdenom_le : 2 * 10 ^ 7 * Real.log (y : ℝ) ^ 3 ≤ A * u ^ 3 := by
      dsimp only [A]
      linarith
    have hy2 : (y : ℝ) ^ 2 = u ^ 8 := by
      calc
        (y : ℝ) ^ 2 = (u ^ 4) ^ 2 := by rw [hu4]
        _ = u ^ 8 := by ring
    calc
      u ^ 5 / A = u ^ 8 / (A * u ^ 3) := by field_simp
      _ = (y : ℝ) ^ 2 / (A * u ^ 3) := by rw [hy2]
      _ ≤ (y : ℝ) ^ 2 / (2 * 10 ^ 7 * Real.log (y : ℝ) ^ 3) :=
        div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le
  have heps_le : eps y ≤ Real.exp (-(u ^ 5 / A)) := by
    refine le_trans (hy₁_bound y hy_y1) ?_
    exact Real.exp_le_exp.mpr (neg_le_neg hexp_arg)
  set x : ℝ := u ^ 5 / A
  have hx_pos : 0 < x := by positivity
  have hpow_fact : x ^ (k + 1) / ((Nat.factorial (k + 1) : ℕ) : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx_pos.le (k + 1)
  have hfact_pos : (0 : ℝ) < ((Nat.factorial (k + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  have hterm_pos : 0 < x ^ (k + 1) / ((Nat.factorial (k + 1) : ℕ) : ℝ) :=
    div_pos (pow_pos hx_pos _) hfact_pos
  have hexp_inv : Real.exp (-x) ≤ ((Nat.factorial (k + 1) : ℕ) : ℝ) / x ^ (k + 1) := by
    rw [Real.exp_neg, ← one_div]
    calc
      1 / Real.exp x ≤ 1 / (x ^ (k + 1) / ((Nat.factorial (k + 1) : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le hterm_pos hpow_fact
      _ = ((Nat.factorial (k + 1) : ℕ) : ℝ) / x ^ (k + 1) := one_div_div _ _
  have hyk_eq : (y : ℝ) ^ k = u ^ (4 * k) := by
    calc
      (y : ℝ) ^ k = (u ^ 4) ^ k := by rw [hu4]
      _ = u ^ (4 * k) := by rw [← pow_mul]
  have hu_pow_ge : u ≤ u ^ (k + 5) := by
    calc
      u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ (k + 5) := pow_le_pow_right₀ hu1 (by omega)
  calc
    (y : ℝ) ^ k * eps y ≤ (y : ℝ) ^ k * Real.exp (-x) :=
      mul_le_mul_of_nonneg_left heps_le (by positivity)
    _ ≤ (y : ℝ) ^ k * (((Nat.factorial (k + 1) : ℕ) : ℝ) / x ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left hexp_inv (by positivity)
    _ = ((Nat.factorial (k + 1) : ℕ) : ℝ) * A ^ (k + 1) / u ^ (k + 5) := by
      rw [hyk_eq]
      dsimp only [x]
      rw [div_pow, ← pow_mul]
      have hpow_split : u ^ (5 * (k + 1)) = u ^ (4 * k) * u ^ (k + 5) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow_split]
      field_simp
    _ ≤ ((Nat.factorial (k + 1) : ℕ) : ℝ) * A ^ (k + 1) / u :=
      div_le_div_of_nonneg_left (by positivity) hu_pos hu_pow_ge
    _ ≤ ((Nat.factorial (k + 1) : ℕ) : ℝ) * A ^ (k + 1) / M :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hM_le_u
    _ = C := by
      have hApow_ne : A ^ (k + 1) ≠ 0 := by positivity
      dsimp only [M]
      field_simp [hApow_ne]

/-! ### Divisor-counting bound on invisible test primes -/

private lemma card_invisible_testPrimes_first_bound {y Y u : ℕ} (hy : 12 ≤ y) (hYu : Y ≤ y ^ 9)
    (hu : u ∈ largeSide y Y) {s : ℤ} (hs : ¬ ((u : ℤ) ∣ s)) :
    (((testPrimes y).filter
      (fun w : ℕ ↦ nint ((s : ℝ) * (((w : ZMod u)⁻¹).val : ℝ) / u) ≤ delta y)).card : ℝ) ≤
      5 * (4 * delta y * (y : ℝ) ^ 2 + 2) := by
  have hu_mem := mem_largeSide_iff.mp hu
  have hu_gt : y ^ 8 < u := hu_mem.1
  have hu_le : u ≤ Y := hu_mem.2.1
  have hu_prime : u.Prime := hu_mem.2.2
  have hu_pos : 0 < u := hu_prime.pos
  have : NeZero u := ⟨hu_prime.ne_zero⟩
  have hy2 : 2 ≤ y := by omega
  have hdelta_pos : 0 < delta y := delta_pos hy2
  let s₀ : ℤ := ((freqRangeEquivZMod hu_pos).symm (s : ZMod u)).1
  have hs₀_abs : |(s₀ : ℝ)| ≤ (u : ℝ) / 2 := by
    have hmem := (mem_freqRange_iff_real hu_pos s₀).mp
      ((freqRangeEquivZMod hu_pos).symm (s : ZMod u)).2
    exact abs_le.mpr ⟨by linarith, hmem.2⟩
  have hs₀_cast : (s₀ : ZMod u) = (s : ZMod u) := by
    rw [← freqRangeEquivZMod_apply hu_pos, (freqRangeEquivZMod hu_pos).apply_symm_apply]
  have hs₀_ndvd : ¬ ((u : ℤ) ∣ s₀) := by
    intro hdvd
    apply hs
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd ⊢
    rwa [← hs₀_cast]
  let tFn : ℕ → ℤ := fun w ↦ ((freqRangeEquivZMod hu_pos).symm ((s : ZMod u) * (w : ZMod u)⁻¹)).1
  let ellFn : ℕ → ℤ := fun w ↦ (tFn w * (w : ℤ) - s₀) / (u : ℤ)
  let S_inv : Finset ℕ := (testPrimes y).filter
    (fun w : ℕ ↦ nint ((s : ℝ) * (((w : ZMod u)⁻¹).val : ℝ) / u) ≤ delta y)
  have hw_props : ∀ w ∈ S_inv,
      tFn w * (w : ℤ) = s₀ + (u : ℤ) * ellFn w ∧
        |(ellFn w : ℝ)| ≤ 2 * delta y * (y : ℝ) ^ 2 + 1 / 2 := by
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨hw_test, hw_nint⟩ := hw
    have hw_mem := mem_testPrimes_iff.mp hw_test
    have hw_le : w ≤ 2 * y ^ 2 := hw_mem.2.1
    have hw_prime : w.Prime := hw_mem.2.2
    have hw_lt_u : w < u := by
      have hpow : 2 * y ^ 2 ≤ y ^ 8 := by
        calc
          2 * y ^ 2 ≤ y * y ^ 2 := Nat.mul_le_mul_right _ hy2
          _ = y ^ 3 := by ring
          _ ≤ y ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hcop : Nat.Coprime w u := (Nat.coprime_primes hw_prime hu_prime).mpr hw_lt_u.ne
    have ht_abs_half : |(tFn w : ℝ)| ≤ (u : ℝ) / 2 := by
      have hmem := (mem_freqRange_iff_real hu_pos (tFn w)).mp
        ((freqRangeEquivZMod hu_pos).symm ((s : ZMod u) * (w : ZMod u)⁻¹)).2
      exact abs_le.mpr ⟨by linarith, hmem.2⟩
    have ht_cast : (tFn w : ZMod u) = (s : ZMod u) * (w : ZMod u)⁻¹ := by
      rw [← freqRangeEquivZMod_apply hu_pos, (freqRangeEquivZMod hu_pos).apply_symm_apply]
    have hnint_eq :
        nint ((s : ℝ) * (((w : ZMod u)⁻¹).val : ℝ) / u) = |(tFn w : ℝ)| / (u : ℝ) := by
      let w_inv : ℕ := ((w : ZMod u)⁻¹).val
      have hdvd_t : (u : ℤ) ∣ s * (w_inv : ℤ) - tFn w := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_zmod_val, ht_cast, sub_self]
      obtain ⟨q, hq⟩ := hdvd_t
      have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
      have hdiv_eq : (s : ℝ) * (w_inv : ℝ) / (u : ℝ) = (tFn w : ℝ) / (u : ℝ) + (q : ℝ) := by
        have hq_r : (s : ℝ) * (w_inv : ℝ) - (tFn w : ℝ) = (u : ℝ) * (q : ℝ) := by exact_mod_cast hq
        field_simp
        linarith
      rw [hdiv_eq, nint_add_int, nint_div_of_abs_le_half hu_pos ht_abs_half]
    have ht_abs_delta : |(tFn w : ℝ)| ≤ delta y * (u : ℝ) := by
      have hu_r_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu_pos
      rw [hnint_eq, div_le_iff₀ hu_r_pos] at hw_nint
      exact hw_nint
    have hell_eq : tFn w * (w : ℤ) = s₀ + (u : ℤ) * ellFn w := by
      have hinv : (w : ZMod u)⁻¹ * (w : ZMod u) = 1 := by
        rw [mul_comm]
        exact ZMod.coe_mul_inv_eq_one w hcop
      have hdvd_ell : (u : ℤ) ∣ tFn w * (w : ℤ) - s₀ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
          ht_cast, hs₀_cast, mul_assoc, hinv, mul_one, sub_self]
      obtain ⟨q, hq⟩ := hdvd_ell
      have hu_z_ne : (u : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hu_pos.ne'
      have hell_q : ellFn w = q := by
        dsimp only [ellFn]
        rw [hq, Int.mul_ediv_cancel_left q hu_z_ne]
      rw [hell_q]
      linarith
    have hell_abs : |(ellFn w : ℝ)| ≤ 2 * delta y * (y : ℝ) ^ 2 + 1 / 2 := by
      have hu_r_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu_pos
      have hell_r : (u : ℝ) * (ellFn w : ℝ) = (tFn w : ℝ) * (w : ℝ) - (s₀ : ℝ) := by
        exact_mod_cast (by linarith : (u : ℤ) * ellFn w = tFn w * (w : ℤ) - s₀)
      have hw_r_le : (w : ℝ) ≤ 2 * (y : ℝ) ^ 2 := by exact_mod_cast hw_le
      have hw_abs : |(w : ℝ)| = (w : ℝ) := abs_of_nonneg (Nat.cast_nonneg w)
      have hprod_le :
          (u : ℝ) * |(ellFn w : ℝ)| ≤ (u : ℝ) * (2 * delta y * (y : ℝ) ^ 2 + 1 / 2) := by
        calc
          (u : ℝ) * |(ellFn w : ℝ)| = |(u : ℝ)| * |(ellFn w : ℝ)| := by rw [abs_of_pos hu_r_pos]
          _ = |(u : ℝ) * (ellFn w : ℝ)| := (abs_mul _ _).symm
          _ = |(tFn w : ℝ) * (w : ℝ) - (s₀ : ℝ)| := by rw [hell_r]
          _ ≤ |(tFn w : ℝ) * (w : ℝ)| + |(s₀ : ℝ)| := abs_sub _ _
          _ = |(tFn w : ℝ)| * |(w : ℝ)| + |(s₀ : ℝ)| := by rw [abs_mul]
          _ = |(tFn w : ℝ)| * (w : ℝ) + |(s₀ : ℝ)| := by rw [hw_abs]
          _ ≤ (delta y * (u : ℝ)) * (2 * (y : ℝ) ^ 2) + (u : ℝ) / 2 :=
              add_le_add (mul_le_mul ht_abs_delta hw_r_le (Nat.cast_nonneg w) (by positivity))
                hs₀_abs
          _ = (u : ℝ) * (2 * delta y * (y : ℝ) ^ 2 + 1 / 2) := by ring
      exact le_of_mul_le_mul_left hprod_le hu_r_pos
    exact ⟨hell_eq, hell_abs⟩
  let K : ℤ := ⌊2 * delta y * (y : ℝ) ^ 2 + 1 / 2⌋
  have hK_nonneg : 0 ≤ K := Int.floor_nonneg.mpr (by positivity)
  have hell_mem_Icc : ∀ w ∈ S_inv, ellFn w ∈ Finset.Icc (-K) K := by
    intro w hw
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hw_props w hw).2
    rw [Finset.mem_Icc]
    refine ⟨?_, Int.le_floor.mpr hhi⟩
    have hneg : ((-ellFn w : ℤ) : ℝ) ≤ 2 * delta y * (y : ℝ) ^ 2 + 1 / 2 := by
      push_cast
      linarith
    have hneg_le : -ellFn w ≤ K := Int.le_floor.mpr hneg
    omega
  have hfiber_le : ∀ ℓ ∈ Finset.Icc (-K) K, (S_inv.filter (fun w ↦ ellFn w = ℓ)).card ≤ 5 := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    set N : ℤ := s₀ + (u : ℤ) * ℓ
    have hN_ne : N ≠ 0 := by
      intro h0
      apply hs₀_ndvd
      exact ⟨-ℓ, by linarith⟩
    have hN_pos : 0 < N.natAbs := Int.natAbs_pos.mpr hN_ne
    have hN_le : N.natAbs ≤ y ^ 11 := by
      have hK_real : (K : ℝ) ≤ 2 * delta y * (y : ℝ) ^ 2 + 1 / 2 := Int.floor_le _
      have hℓ_abs : |(ℓ : ℝ)| ≤ (K : ℝ) :=
        abs_le.mpr ⟨by exact_mod_cast hℓ.1, by exact_mod_cast hℓ.2⟩
      have hlog_ge1 : 1 ≤ Real.log (y : ℝ) := by
        have hexp_le : Real.exp 1 ≤ (y : ℝ) := by
          have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have h2 : (3 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 3 ≤ y)
          linarith
        simpa using Real.log_le_log (Real.exp_pos 1) hexp_le
      have hdelta_y2 : 2 * delta y * (y : ℝ) ^ 2 + 1 ≤ (y : ℝ) ^ 2 := by
        rw [delta_def]
        have h200 : (200 : ℝ) ≤ 400 * Real.log (y : ℝ) := by linarith
        have hdiv : (y : ℝ) ^ 2 / (400 * Real.log (y : ℝ)) ≤ (y : ℝ) ^ 2 / 200 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h200
        have hy144 : (144 : ℝ) ≤ (y : ℝ) ^ 2 := by
          have : (12 : ℝ) ≤ y := by exact_mod_cast hy
          nlinarith
        have hmul_eq :
            2 * (1 / (400 * Real.log (y : ℝ))) * (y : ℝ) ^ 2 =
              2 * ((y : ℝ) ^ 2 / (400 * Real.log (y : ℝ))) := by
          ring
        linarith
      have hu_le_y9 : (u : ℝ) ≤ (y : ℝ) ^ 9 := by exact_mod_cast le_trans hu_le hYu
      have hN_cast : (N.natAbs : ℝ) = |(N : ℝ)| := by
        have h : ((N.natAbs : ℕ) : ℤ) = |N| := Int.natCast_natAbs N
        calc
          (N.natAbs : ℝ) = (((N.natAbs : ℕ) : ℤ) : ℝ) := (Int.cast_natCast N.natAbs).symm
          _ = ((|N| : ℤ) : ℝ) := congrArg Int.cast h
          _ = |(N : ℝ)| := Int.cast_abs
      have hu_abs : |(u : ℝ)| = (u : ℝ) := abs_of_nonneg (Nat.cast_nonneg u)
      have hN_real : (N.natAbs : ℝ) ≤ (y : ℝ) ^ 11 := by
        calc
          (N.natAbs : ℝ) = |(N : ℝ)| := hN_cast
          _ = |(s₀ : ℝ) + (u : ℝ) * (ℓ : ℝ)| := by push_cast [N]; rfl
          _ ≤ |(s₀ : ℝ)| + |(u : ℝ) * (ℓ : ℝ)| := abs_add_le _ _
          _ = |(s₀ : ℝ)| + (u : ℝ) * |(ℓ : ℝ)| := by rw [abs_mul, hu_abs]
          _ ≤ (u : ℝ) / 2 + (u : ℝ) * (2 * delta y * (y : ℝ) ^ 2 + 1 / 2) :=
              add_le_add hs₀_abs
                (mul_le_mul_of_nonneg_left (le_trans hℓ_abs hK_real) (Nat.cast_nonneg u))
          _ = (u : ℝ) * (2 * delta y * (y : ℝ) ^ 2 + 1) := by ring
          _ ≤ (y : ℝ) ^ 9 * (y : ℝ) ^ 2 :=
              mul_le_mul hu_le_y9 hdelta_y2 (by positivity) (by positivity)
          _ = (y : ℝ) ^ 11 := by ring
      exact_mod_cast hN_real
    set F := S_inv.filter (fun w ↦ ellFn w = ℓ)
    have hF_prime : ∀ w ∈ F, Prime w := fun w hw ↦
      Nat.prime_iff.mp
        (mem_testPrimes_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).2.2
    have hF_dvd : ∀ w ∈ F, w ∣ N.natAbs := by
      intro w hw
      have hw_S : w ∈ S_inv := (Finset.mem_filter.mp hw).1
      have hw_ell : ellFn w = ℓ := (Finset.mem_filter.mp hw).2
      have htw : tFn w * (w : ℤ) = N := by
        dsimp only [N]
        rw [← hw_ell]
        exact (hw_props w hw_S).1
      have hdvd_z : (w : ℤ) ∣ N := ⟨tFn w, by linarith⟩
      simpa using Int.natAbs_dvd_natAbs.mpr hdvd_z
    have hprod_dvd : ∏ w ∈ F, w ∣ N.natAbs := Finset.prod_primes_dvd N.natAbs hF_prime hF_dvd
    have hprod_le : ∏ w ∈ F, w ≤ y ^ 11 := le_trans (Nat.le_of_dvd hN_pos hprod_dvd) hN_le
    have hprod_ge : (y ^ 2) ^ F.card ≤ ∏ w ∈ F, w := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod fun w hw ↦ ?_
      exact (mem_testPrimes_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).1.le
    by_contra hlt
    have h6 : 6 ≤ F.card := by omega
    have hy2_pos : 1 ≤ y ^ 2 := Nat.one_le_pow 2 y (by omega)
    have hy12_le : y ^ 12 ≤ y ^ 11 := by
      calc
        y ^ 12 = (y ^ 2) ^ 6 := by ring
        _ ≤ (y ^ 2) ^ F.card := Nat.pow_le_pow_right hy2_pos h6
        _ ≤ ∏ w ∈ F, w := hprod_ge
        _ ≤ y ^ 11 := hprod_le
    have hy11_lt : y ^ 11 < y ^ 12 := by
      calc
        y ^ 11 < 2 * y ^ 11 := by
          have : 0 < y ^ 11 := pow_pos (by omega) 11
          omega
        _ ≤ y * y ^ 11 := Nat.mul_le_mul_right _ hy2
        _ = y ^ 12 := by ring
    omega
  have hcard_nat : S_inv.card ≤ 5 * (Finset.Icc (-K) K).card :=
    Finset.card_le_mul_card_image_of_maps_to hell_mem_Icc 5 hfiber_le
  have hIcc_card : ((Finset.Icc (-K) K).card : ℝ) ≤ 4 * delta y * (y : ℝ) ^ 2 + 2 := by
    rw [Int.card_Icc]
    have hnn : 0 ≤ K + 1 - -K := by omega
    have htoNat : ((K + 1 - -K).toNat : ℤ) = K + 1 - -K := Int.toNat_of_nonneg hnn
    have hcast : (((K + 1 - -K).toNat : ℕ) : ℝ) = ((K + 1 - -K : ℤ) : ℝ) := by
      exact_mod_cast htoNat
    rw [hcast]
    push_cast
    have hK_real : (K : ℝ) ≤ 2 * delta y * (y : ℝ) ^ 2 + 1 / 2 := Int.floor_le _
    linarith
  have hcard_real : (S_inv.card : ℝ) ≤ 5 * ((Finset.Icc (-K) K).card : ℝ) := by
    exact_mod_cast hcard_nat
  linarith

private lemma exists_five_mul_delta_bound_le_half_card :
    ∃ y₀ : ℕ, 12 ≤ y₀ ∧ ∀ y : ℕ, y₀ ≤ y →
      5 * (4 * delta y * (y : ℝ) ^ 2 + 2) ≤ ((testPrimes y).card : ℝ) / 2 := by
  obtain ⟨y₁, hy₁, hy₁_card⟩ := exists_card_testPrimes_ge
  refine ⟨max y₁ 256, le_trans hy₁ (le_max_left _ _), fun y hy ↦ ?_⟩
  have hy_y1 : y₁ ≤ y := le_trans (le_max_left _ _) hy
  have hy256 : 256 ≤ y := le_trans (le_max_right _ _) hy
  have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr (by omega)
  have hy1_gt : (1 : ℝ) < y := by exact_mod_cast (by omega : 1 < y)
  have hlog_pos : 0 < Real.log (y : ℝ) := Real.log_pos hy1_gt
  set u : ℝ := (y : ℝ) ^ (1 / 4 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hy_pos _
  have hu4 : u ^ 4 = (y : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
    norm_num
  have hu_ge4 : 4 ≤ u := by
    have hy256_r : (4 : ℝ) ^ 4 ≤ (y : ℝ) := by exact_mod_cast hy256
    rw [← hu4] at hy256_r
    exact le_of_pow_le_pow_left₀ (by norm_num) hu_pos.le hy256_r
  have hlog_le : Real.log (y : ℝ) ≤ 4 * u := log_le_four_mul_rpow_quarter hy_pos
  have h800_log : 800 * Real.log (y : ℝ) ≤ (y : ℝ) ^ 2 := by
    have hu7 : (3200 : ℝ) ≤ u ^ 7 := by
      have hpow : (4 : ℝ) ^ 7 ≤ u ^ 7 := pow_le_pow_left₀ (by norm_num) hu_ge4 7
      linarith
    have hy2_eq : (y : ℝ) ^ 2 = u ^ 7 * u := by
      calc
        (y : ℝ) ^ 2 = (u ^ 4) ^ 2 := by rw [hu4]
        _ = u ^ 7 * u := by ring
    have hmul : 3200 * u ≤ u ^ 7 * u := mul_le_mul_of_nonneg_right hu7 hu_pos.le
    linarith
  have h10_le : (10 : ℝ) ≤ (y : ℝ) ^ 2 / (80 * Real.log (y : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h_eq1 :
      5 * (4 * delta y * (y : ℝ) ^ 2 + 2) = (y : ℝ) ^ 2 / (20 * Real.log (y : ℝ)) + 10 := by
    rw [delta_def]
    field_simp
    ring
  have h_eq2 :
      (y : ℝ) ^ 2 / (20 * Real.log (y : ℝ)) + (y : ℝ) ^ 2 / (80 * Real.log (y : ℝ)) =
        (y : ℝ) ^ 2 / (16 * Real.log (y : ℝ)) := by
    field_simp
    ring
  have hcard_half : (y : ℝ) ^ 2 / (16 * Real.log (y : ℝ)) ≤ ((testPrimes y).card : ℝ) / 2 := by
    have hcard := hy₁_card y hy_y1
    have hdiv :
        ((y : ℝ) ^ 2 / (8 * Real.log (y : ℝ))) / 2 =
          (y : ℝ) ^ 2 / (16 * Real.log (y : ℝ)) := by
      ring
    linarith
  linarith

/-- Divisor-counting upper bound on invisible test primes: for all sufficiently large `y`, any
`u ∈ largeSide y Y` with `Y ≤ y ^ 9`, and any integer `s` not divisible by `u`, the number of
test primes `w ∈ testPrimes y` satisfying `nint (s * w⁻¹ / u) ≤ delta y` is at most
`5 * (4 * delta y * y ^ 2 + 2)`, which in turn is at most `(testPrimes y).card / 2`. -/
theorem card_invisible_testPrimes_le :
    ∃ y₀ : ℕ, 12 ≤ y₀ ∧ ∀ y : ℕ, y₀ ≤ y → ∀ Y u : ℕ, Y ≤ y ^ 9 → u ∈ largeSide y Y →
      ∀ s : ℤ, ¬ ((u : ℤ) ∣ s) →
        (((testPrimes y).filter
          (fun w : ℕ ↦ nint ((s : ℝ) * (((w : ZMod u)⁻¹).val : ℝ) / u) ≤ delta y)).card : ℝ) ≤
          5 * (4 * delta y * (y : ℝ) ^ 2 + 2) ∧
        5 * (4 * delta y * (y : ℝ) ^ 2 + 2) ≤ ((testPrimes y).card : ℝ) / 2 := by
  obtain ⟨y₀, hy₀, hsecond⟩ := exists_five_mul_delta_bound_le_half_card
  refine ⟨y₀, hy₀, fun y hy Y u hYu hu s hs ↦ ?_⟩
  have hy12 : 12 ≤ y := le_trans hy₀ hy
  exact ⟨card_invisible_testPrimes_first_bound hy12 hYu hu hs, hsecond y hy⟩

end Papers.arxiv_2609_32140
