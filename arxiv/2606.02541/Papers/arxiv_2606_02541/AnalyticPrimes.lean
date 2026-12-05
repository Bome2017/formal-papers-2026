module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Zach Hunter, "Three-color van
   der Waerden numbers grow super-exponentially", arXiv:2606.02541,
   https://arxiv.org/abs/2606.02541. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Chebyshev

import PaperLib.NumberTheory.Analytic.ChebyshevWindow
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum.Prime

/-!
# Analytic Prime and Least-Common-Multiple Estimates for arXiv:2606.02541

This module proves the analytic number theory bounds required by the super-exponential and
many-color van der Waerden lower-bound constructions of Jacob Fox and Zach Hunter
(`arXiv:2606.02541`), all proved under standard Lean axioms:

- **LCM growth bound** (`eventually_lcmUpto_ceil_inv_lt`): for all sufficiently small `ε > 0`,
  `Nat.lcmUpto ⌈1 / ε⌉₊ < (2.8 : ℝ) ^ (1 / ε)`, proved from the classical Prime Number Theorem for
  `Chebyshev.psi` (`Chebyshev.exists_abs_psi_sub_self_le_exp_sqrt_log`) and
  `Chebyshev.psi_eq_log_lcmUpto`.
- **Dense-interval primes** (`denseIntervalPrimes`, `eventually_denseIntervalPrimes_bounds`):
  for sufficiently large `k`, the primes in `(⌈k / 101⌉₊, k]` satisfy
  `0.99 * k / log k ≤ |Q| ≤ k / log k` and `∑ p ∈ Q, 1 / p < 4.7 / log k`, proved via the
  rational Prime Number Theorem (`Nat.tendsto_primeCounting_floor_div_div_log`) and Abel
  summation (`sum_mul_eq_sub_sub_integral_mul'`).
- **Dyadic primes for super-exponential iteration** (`exists_primes_in_dyadic_two_pow`): for
  sufficiently large `k` and every `b ≤ log k`, `[2 ^ (0.9 * k), 2 ^ (0.9 * k + 1)]` contains
  `b` distinct primes.
- **Uniform prime family for the master power bound** (`exists_k0_primes_for_masterpower`): for
  sufficiently large `k` and every `m ≥ 1`, `[(2 * m) ^ (k / 3), (2 * m) ^ (k / 3 + 1)]`
  contains at least `m + 1` distinct primes.
- **Short top-interval prime** (`exists_prime_in_short_top_interval`): for every `ε > 0` and
  sufficiently large `k`, `[(1 - ε / 10) * k, k]` contains a prime.
- **Two distinct primes in `[N, 2 * N - 2]`** (`exists_two_primes_in_Icc_sub_two`): for every
  `N ≥ 9`, `[N, 2 * N - 2]` contains two distinct primes, proved from
  `Nat.four_le_card_primesInIcc_half_of_ge_twentynine` for `N ≥ 16` and explicit witnesses for
  `9 ≤ N ≤ 15`.

## Main declarations

- `eventually_lcmUpto_ceil_inv_lt`
- `denseIntervalPrimes`, `denseIntervalPrimes_def`, `mem_denseIntervalPrimes`
- `eventually_denseIntervalPrimes_bounds`
- `exists_primes_in_dyadic_two_pow`
- `exists_k0_primes_for_masterpower`
- `exists_prime_in_short_top_interval`
- `exists_two_primes_in_Icc_sub_two`

## Source correspondence

- `main_5_.tex`:
  - Section 2.1 (interval dense sets): `denseIntervalPrimes`,
    `eventually_denseIntervalPrimes_bounds`
  - Section 2.2 (cyclic reduction): `eventually_lcmUpto_ceil_inv_lt`
  - Section 5 (van der Waerden lower bounds): `exists_primes_in_dyadic_two_pow`,
    `exists_k0_primes_for_masterpower`, `exists_prime_in_short_top_interval`
  - Section 6 (product van der Waerden bound): `exists_two_primes_in_Icc_sub_two`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2606_02541

/-! ### Least Common Multiple Bound via Chebyshev's Function -/

private lemma log_two_point_eight_gt : (1.02 : ℝ) < Real.log (2.8 : ℝ) := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : (0.98 : ℝ) ≤ Real.exp (-0.02) := by
    linarith [Real.add_one_le_exp (-0.02 : ℝ)]
  have h3 : Real.exp (0.02 : ℝ) ≤ 50 / 49 := by
    rw [Real.exp_neg] at h2
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 0.98) h2
    rw [inv_inv] at hinv
    linarith
  have hexp : Real.exp (1.02 : ℝ) < 2.8 := by
    rw [show (1.02 : ℝ) = 1 + 0.02 by norm_num, Real.exp_add]
    have hmul : Real.exp 1 * Real.exp 0.02 < 2.7182818286 * (50 / 49) := by
      calc Real.exp 1 * Real.exp 0.02
          ≤ Real.exp 1 * (50 / 49) := mul_le_mul_of_nonneg_left h3 (Real.exp_pos 1).le
        _ < 2.7182818286 * (50 / 49) := mul_lt_mul_of_pos_right h1 (by norm_num)
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos 1.02) hexp
  rwa [Real.log_exp] at hlog

private lemma exists_psi_le_mul {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → Chebyshev.psi x ≤ (1 + δ) * x := by
  obtain ⟨c, C, hc, hC, hpsi⟩ := Chebyshev.exists_abs_psi_sub_self_le_exp_sqrt_log
  set s₀ : ℝ := max 0 (Real.log (C / δ) / c)
  refine ⟨max 2 (Real.exp (s₀ ^ 2)), le_max_left _ _, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx_exp : Real.exp (s₀ ^ 2) ≤ x := (le_max_right _ _).trans hx
  have hlog : s₀ ^ 2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (s₀ ^ 2)) hx_exp
    rwa [Real.log_exp] at h
  have hs : Real.log (C / δ) / c ≤ Real.sqrt (Real.log x) := by
    calc Real.log (C / δ) / c ≤ s₀ := le_max_right _ _
      _ = Real.sqrt (s₀ ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
      _ ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt hlog
  have hmul : Real.log (C / δ) ≤ c * Real.sqrt (Real.log x) := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hs
  have hexp : Real.exp (-c * Real.sqrt (Real.log x)) ≤ δ / C := by
    calc Real.exp (-c * Real.sqrt (Real.log x))
        ≤ Real.exp (-Real.log (C / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ / C := by rw [Real.exp_neg, Real.exp_log (div_pos hC hδ), inv_div]
  have herr : Chebyshev.psi x - x ≤ δ * x := by
    calc Chebyshev.psi x - x
        ≤ |Chebyshev.psi x - x| := le_abs_self _
      _ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := hpsi x hx2
      _ = x * (C * Real.exp (-c * Real.sqrt (Real.log x))) := by ring
      _ ≤ x * (C * (δ / C)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hC.le) (by linarith)
      _ = δ * x := by rw [mul_div_cancel₀ δ hC.ne', mul_comm]
  linarith

/-- For all sufficiently small `ε > 0`, the least common multiple `Nat.lcmUpto ⌈1 / ε⌉₊`
satisfies `(Nat.lcmUpto ⌈1 / ε⌉₊ : ℝ) < (2.8 : ℝ) ^ (1 / ε)`. -/
theorem eventually_lcmUpto_ceil_inv_lt :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (Nat.lcmUpto ⌈1 / ε⌉₊ : ℝ) < (2.8 : ℝ) ^ (1 / ε) := by
  obtain ⟨X₀, _, hX₀⟩ := exists_psi_le_mul (by norm_num : (0 : ℝ) < 0.01)
  set M₀ : ℝ := max X₀ 200
  have hM₀_pos : 0 < M₀ := by positivity
  refine ⟨1 / M₀, by positivity, fun ε hε hle ↦ ?_⟩
  set m : ℕ := ⌈1 / ε⌉₊
  have h_inv : M₀ ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    have hmul := mul_le_mul_of_nonneg_left hle hM₀_pos.le
    rw [mul_one_div_cancel hM₀_pos.ne'] at hmul
    linarith
  have hm_ge : M₀ ≤ (m : ℝ) := h_inv.trans (Nat.le_ceil _)
  have hm_X₀ : X₀ ≤ (m : ℝ) := (le_max_left _ _).trans hm_ge
  have hm_200 : 200 ≤ (m : ℝ) := (le_max_right _ _).trans hm_ge
  have hpsi : Chebyshev.psi (m : ℝ) ≤ 1.01 * (m : ℝ) := by
    have h := hX₀ (m : ℝ) hm_X₀
    linarith
  have hm_lt : (m : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hlog_28_pos : 0 < Real.log (2.8 : ℝ) :=
    Real.log_pos (by norm_num)
  have hlog_eq : Real.log (Nat.lcmUpto m : ℝ) = Chebyshev.psi (m : ℝ) :=
    (Chebyshev.psi_eq_log_lcmUpto m).symm
  have hlog_lt : Real.log (Nat.lcmUpto m : ℝ) < Real.log ((2.8 : ℝ) ^ (1 / ε)) := by
    rw [hlog_eq, Real.log_rpow (by norm_num : (0 : ℝ) < 2.8)]
    calc Chebyshev.psi (m : ℝ)
        ≤ 1.01 * (m : ℝ) := hpsi
      _ < 1.02 * ((m : ℝ) - 1) := by linarith
      _ < Real.log (2.8 : ℝ) * ((m : ℝ) - 1) :=
          mul_lt_mul_of_pos_right log_two_point_eight_gt hm1_pos
      _ < Real.log (2.8 : ℝ) * (1 / ε) :=
          mul_lt_mul_of_pos_left (by linarith) hlog_28_pos
      _ = (1 / ε) * Real.log (2.8 : ℝ) := mul_comm _ _
  have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto m : ℝ) :=
    Nat.cast_pos.mpr (Nat.lcmUpto_pos m)
  exact (Real.log_lt_log_iff hlcm_pos (Real.rpow_pos_of_pos (by norm_num) _)).mp hlog_lt

/-! ### Prime Count and Reciprocal Sum in `(⌈k / 101⌉₊, k]` -/

/-- The finite set of primes in `(⌈k / 101⌉₊, k]`. -/
noncomputable def denseIntervalPrimes (k : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌈(k : ℝ) / 101⌉₊ k).filter Nat.Prime

/-- Unfolded definition of `denseIntervalPrimes`. -/
theorem denseIntervalPrimes_def (k : ℕ) :
    denseIntervalPrimes k = (Finset.Ioc ⌈(k : ℝ) / 101⌉₊ k).filter Nat.Prime := rfl

/-- Membership characterization for `denseIntervalPrimes`. -/
@[simp]
theorem mem_denseIntervalPrimes {k p : ℕ} :
    p ∈ denseIntervalPrimes k ↔ ⌈(k : ℝ) / 101⌉₊ < p ∧ p ≤ k ∧ p.Prime := by
  simp [denseIntervalPrimes, Finset.mem_filter, Finset.mem_Ioc, and_assoc]

private lemma tendsto_natCast_div_log_atTop :
    Tendsto (fun k : ℕ ↦ (k : ℝ) / Real.log (k : ℝ)) atTop atTop := by
  have hsqrt : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * Real.sqrt (k : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hsqrt
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
    have hsq_eq : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    have hlog_eq : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
      conv_lhs => rw [← hsq_eq, Real.log_pow]
      ring
    rw [hlog_eq]
    linarith [Real.log_le_sub_one_of_pos hsq_pos]
  rw [le_div_iff₀ hlog_pos]
  calc (1 / 2 : ℝ) * Real.sqrt (k : ℝ) * Real.log (k : ℝ)
      ≤ (1 / 2 : ℝ) * Real.sqrt (k : ℝ) * (2 * Real.sqrt (k : ℝ)) := by gcongr
    _ = (Real.sqrt (k : ℝ)) ^ 2 := by ring
    _ = (k : ℝ) := Real.sq_sqrt hk_pos.le

private lemma tendsto_log_div_log_const_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / Real.log (c * (k : ℝ))) atTop (𝓝 1) := by
  have hlog_atTop : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun k : ℕ ↦ Real.log c * (Real.log (k : ℝ))⁻¹ + 1)
      atTop (𝓝 (Real.log c * 0 + 1)) :=
    ((tendsto_inv_atTop_zero.comp hlog_atTop).const_mul (Real.log c)).add tendsto_const_nhds
  rw [mul_zero, zero_add] at hinv
  have hinv2 := hinv.inv₀ one_ne_zero
  rw [inv_one] at hinv2
  refine hinv2.congr' ?_
  have hck : ∀ᶠ k : ℕ in atTop, 2 ≤ c * (k : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop 2, hck] with k hk2 hck2
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogk_ne : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.log_mul hc.ne' hk_pos.ne']
  field_simp [hlogk_ne]

private lemma tendsto_primeCounting_floor_mul_div_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun k : ℕ ↦ (Nat.primeCounting ⌊c * (k : ℝ)⌋₊ : ℝ) / ((k : ℝ) / Real.log (k : ℝ)))
      atTop (𝓝 c) := by
  have h1 :
      Tendsto
        (fun k : ℕ ↦
          (Nat.primeCounting ⌊c * (k : ℝ)⌋₊ : ℝ) / (c * (k : ℝ) / Real.log (c * (k : ℝ))))
        atTop (𝓝 1) :=
    Nat.tendsto_primeCounting_floor_div_div_log.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hprod := (h1.mul (tendsto_log_div_log_const_mul hc)).const_mul c
  simp only [mul_one] at hprod
  refine hprod.congr' ?_
  have hck : ∀ᶠ k : ℕ in atTop, 2 ≤ c * (k : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop 2, hck] with k hk2 hck2
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hlogk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlogck : Real.log (c * (k : ℝ)) ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp [hc.ne', hk_ne, hlogk, hlogck]

private lemma abs_primeCounting_ceil_sub_floor_le_one (u : ℝ) :
    |(Nat.primeCounting ⌈u⌉₊ : ℝ) - (Nat.primeCounting ⌊u⌋₊ : ℝ)| ≤ 1 := by
  have hlo : ⌊u⌋₊ ≤ ⌈u⌉₊ := Nat.floor_le_ceil u
  have hhi : ⌈u⌉₊ ≤ ⌊u⌋₊ + 1 := Nat.ceil_le.mpr (by exact_mod_cast (Nat.lt_floor_add_one u).le)
  have hsub1 : Nat.primeCounting ⌊u⌋₊ ≤ Nat.primeCounting ⌈u⌉₊ :=
    Nat.monotone_primeCounting hlo
  have hsub2 : Nat.primeCounting ⌈u⌉₊ ≤ Nat.primeCounting (⌊u⌋₊ + 1) :=
    Nat.monotone_primeCounting hhi
  have hsucc : Nat.primeCounting (⌊u⌋₊ + 1) - Nat.primeCounting ⌊u⌋₊ ≤ 1 := by
    rw [← Nat.card_primes_Ioc_eq_primeCounting_sub (Nat.le_succ ⌊u⌋₊)]
    calc ((Finset.Ioc ⌊u⌋₊ (⌊u⌋₊ + 1)).filter Nat.Prime).card
        ≤ (Finset.Ioc ⌊u⌋₊ (⌊u⌋₊ + 1)).card := Finset.card_filter_le _ _
      _ = 1 := by rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
  have hle_nat : Nat.primeCounting ⌈u⌉₊ ≤ Nat.primeCounting ⌊u⌋₊ + 1 := by omega
  have h1 : (Nat.primeCounting ⌊u⌋₊ : ℝ) ≤ (Nat.primeCounting ⌈u⌉₊ : ℝ) := by exact_mod_cast hsub1
  have h2 : (Nat.primeCounting ⌈u⌉₊ : ℝ) ≤ (Nat.primeCounting ⌊u⌋₊ : ℝ) + 1 := by
    exact_mod_cast hle_nat
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_card_denseIntervalPrimes_div :
    Tendsto
      (fun k : ℕ ↦ ((denseIntervalPrimes k).card : ℝ) / ((k : ℝ) / Real.log (k : ℝ)))
      atTop (𝓝 (100 / 101)) := by
  have hmain :
      Tendsto (fun k : ℕ ↦ (Nat.primeCounting k : ℝ) / ((k : ℝ) / Real.log (k : ℝ)))
        atTop (𝓝 1) := by
    simpa only [one_mul, Nat.floor_natCast] using
      tendsto_primeCounting_floor_mul_div_div_log one_pos
  have hfloor :
      Tendsto
        (fun k : ℕ ↦
          (Nat.primeCounting ⌊(1 / 101 : ℝ) * (k : ℝ)⌋₊ : ℝ) / ((k : ℝ) / Real.log (k : ℝ)))
        atTop (𝓝 (1 / 101)) :=
    tendsto_primeCounting_floor_mul_div_div_log (by norm_num)
  have herr :
      Tendsto
        (fun k : ℕ ↦
          ((Nat.primeCounting ⌈(1 / 101 : ℝ) * (k : ℝ)⌉₊ : ℝ) -
            (Nat.primeCounting ⌊(1 / 101 : ℝ) * (k : ℝ)⌋₊ : ℝ)) /
            ((k : ℝ) / Real.log (k : ℝ)))
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp tendsto_natCast_div_log_atTop)
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hq_pos : 0 < (k : ℝ) / Real.log (k : ℝ) :=
      div_pos (by linarith) (Real.log_pos (by linarith))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hq_pos, Function.comp_apply, ← one_div]
    exact div_le_div_of_nonneg_right
      (abs_primeCounting_ceil_sub_floor_le_one ((1 / 101 : ℝ) * (k : ℝ))) hq_pos.le
  have hceil :
      Tendsto
        (fun k : ℕ ↦
          (Nat.primeCounting ⌈(k : ℝ) / 101⌉₊ : ℝ) / ((k : ℝ) / Real.log (k : ℝ)))
        atTop (𝓝 (1 / 101)) := by
    have hsum := hfloor.add herr
    rw [add_zero] at hsum
    refine hsum.congr fun k ↦ ?_
    rw [one_div_mul_eq_div, ← add_div]
    congr 2
    ring
  have hdiff := hmain.sub hceil
  rw [show (1 : ℝ) - 1 / 101 = 100 / 101 by norm_num] at hdiff
  refine hdiff.congr fun k ↦ ?_
  have hle_k : ⌈(k : ℝ) / 101⌉₊ ≤ k :=
    Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg k) (by norm_num))
  have hpi_le : Nat.primeCounting ⌈(k : ℝ) / 101⌉₊ ≤ Nat.primeCounting k :=
    Nat.monotone_primeCounting hle_k
  rw [denseIntervalPrimes_def, Nat.card_primes_Ioc_eq_primeCounting_sub hle_k, Nat.cast_sub hpi_le,
    sub_div]

private lemma log_101_lt : Real.log (101 : ℝ) < 4.62 := by
  have h100 : Real.log (100 : ℝ) = 2 * (Real.log 2 + Real.log 5) := by
    rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_ten_eq]
    push_cast
    ring
  have hmul : Real.log (101 : ℝ) = Real.log (100 : ℝ) + Real.log (101 / 100 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    congr 1
    norm_num
  have hdiv : Real.log (101 / 100 : ℝ) ≤ 0.01 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100)]
  linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

private lemma eventually_sum_inv_denseIntervalPrimes_lt :
    ∀ᶠ k : ℕ in atTop,
      ∑ p ∈ denseIntervalPrimes k, (1 : ℝ) / (p : ℝ) < 4.7 / Real.log (k : ℝ) := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp Nat.tendsto_primeCounting_floor_div_div_log) 0.001 (by norm_num))
  set T₀ : ℝ := max T₁ 101
  have hlog_ev : ∀ᶠ k : ℕ in atTop, 1000 * Real.log (101 : ℝ) ≤ Real.log (k : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hk_ev : ∀ᶠ k : ℕ in atTop, 101 * T₀ ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (101 * T₀)
  filter_upwards [hk_ev, hlog_ev] with k hk_lo hk_log
  set a : ℕ := ⌈(k : ℝ) / 101⌉₊
  have ha_ge_T₀ : T₀ ≤ (a : ℝ) := by
    have hdiv : T₀ ≤ (k : ℝ) / 101 := by linarith
    exact hdiv.trans (Nat.le_ceil _)
  have ha_ge_101 : (101 : ℝ) ≤ (a : ℝ) := (le_max_right _ _).trans ha_ge_T₀
  have ha_ge2 : (2 : ℝ) ≤ (a : ℝ) := by linarith
  have ha_le_k : a ≤ k := Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg k) (by norm_num))
  have hak_real : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast ha_le_k
  have hk_ge_T₀ : T₀ ≤ (k : ℝ) := ha_ge_T₀.trans hak_real
  have hlog101_pos : 0 < Real.log (101 : ℝ) := Real.log_pos (by norm_num)
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hloga_ge : 0.999 * Real.log (k : ℝ) ≤ Real.log (a : ℝ) := by
    have hdiv_le : (k : ℝ) / 101 ≤ (a : ℝ) := Nat.le_ceil _
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hlog_cmp := Real.log_le_log (by positivity) hdiv_le
    rw [Real.log_div hk_pos.ne' (by norm_num)] at hlog_cmp
    linarith
  have hloga_pos : 0 < Real.log (a : ℝ) := by linarith
  have hpi_bound : ∀ t : ℝ, T₀ ≤ t →
      (0.999 : ℝ) * (t / Real.log t) ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ (1.001 : ℝ) * (t / Real.log t) := by
    intro t ht
    have ht1 : T₁ ≤ t := (le_max_left _ _).trans ht
    have ht101 : (101 : ℝ) ≤ t := (le_max_right _ _).trans ht
    have hdist := hT₁ t ht1
    rw [Real.dist_eq] at hdist
    have hq_pos : 0 < t / Real.log t := div_pos (by linarith) (Real.log_pos (by linarith))
    have h1 := (abs_lt.mp hdist).1
    have h2 := (abs_lt.mp hdist).2
    constructor
    · have hle : 0.999 ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t / Real.log t) := by linarith
      exact (le_div_iff₀ hq_pos).mp hle
    · have hle : (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t / Real.log t) ≤ 1.001 := by linarith
      exact (div_le_iff₀ hq_pos).mp hle
  let c : ℕ → ℝ := fun p ↦ if p.Prime then 1 else 0
  have hsum_c : ∀ n : ℕ, (∑ j ∈ Finset.Icc 0 n, c j) = (Nat.primeCounting n : ℝ) := by
    intro n
    simp only [c, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Nat.primesLE_eq_filter_Icc_zero, Nat.primesLE_card_eq_primeCounting]
  have hf_diff : ∀ t ∈ Set.Icc (a : ℝ) (k : ℝ), DifferentiableAt ℝ (fun u : ℝ ↦ u⁻¹) t :=
    fun t ht ↦ differentiableAt_inv (by linarith [ht.1])
  have hinv_sq_cont : ContinuousOn (fun u : ℝ ↦ -(u ^ 2)⁻¹) (Set.Icc (a : ℝ) (k : ℝ)) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact pow_ne_zero 2 ht0))
  have hf_deriv_eq : Set.EqOn (fun u : ℝ ↦ -(u ^ 2)⁻¹) (deriv (fun u : ℝ ↦ u⁻¹))
      (Set.Icc (a : ℝ) (k : ℝ)) := fun t ht ↦
    ((hasDerivAt_inv (by linarith [ht.1])).deriv).symm
  have hf_int :
      MeasureTheory.IntegrableOn (deriv (fun u : ℝ ↦ u⁻¹)) (Set.Icc (a : ℝ) (k : ℝ)) :=
    hinv_sq_cont.integrableOn_Icc.congr_fun hf_deriv_eq measurableSet_Icc
  have hAbel := sum_mul_eq_sub_sub_integral_mul' c ha_le_k hf_diff hf_int
  have hsum_eq :
      ∑ p ∈ denseIntervalPrimes k, (1 : ℝ) / (p : ℝ) =
        ∑ p ∈ Finset.Ioc a k, (p : ℝ)⁻¹ * c p := by
    rw [denseIntervalPrimes_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [c]
    split_ifs <;> simp [one_div]
  have hint_eq :
      - ∫ t in Set.Ioc (a : ℝ) (k : ℝ), deriv (fun u : ℝ ↦ u⁻¹) t * ∑ j ∈ Finset.Icc 0 ⌊t⌋₊, c j =
        ∫ t in (a : ℝ)..(k : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2 := by
    rw [← intervalIntegral.integral_of_le hak_real, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hak_real] at ht
    rw [← hf_deriv_eq ht, hsum_c ⌊t⌋₊]
    ring
  have h_id :
      ∑ p ∈ denseIntervalPrimes k, (1 : ℝ) / (p : ℝ) =
        (k : ℝ)⁻¹ * (Nat.primeCounting k : ℝ) - (a : ℝ)⁻¹ * (Nat.primeCounting a : ℝ) +
          ∫ t in (a : ℝ)..(k : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2 := by
    rw [hsum_eq, hAbel, hsum_c k, hsum_c a, sub_eq_add_neg, hint_eq]
  have hbdy :
      (k : ℝ)⁻¹ * (Nat.primeCounting k : ℝ) - (a : ℝ)⁻¹ * (Nat.primeCounting a : ℝ) ≤
        (0.002 / 0.999 : ℝ) / Real.log (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
    have hpk := (hpi_bound (k : ℝ) hk_ge_T₀).2
    have hpa := (hpi_bound (a : ℝ) ha_ge_T₀).1
    rw [Nat.floor_natCast] at hpk hpa
    have hk_term : (k : ℝ)⁻¹ * (Nat.primeCounting k : ℝ) ≤ 1.001 / Real.log (k : ℝ) := by
      calc (k : ℝ)⁻¹ * (Nat.primeCounting k : ℝ)
          ≤ (k : ℝ)⁻¹ * ((1.001 : ℝ) * ((k : ℝ) / Real.log (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hpk (inv_nonneg.mpr hk_pos.le)
        _ = 1.001 / Real.log (k : ℝ) := by field_simp [hk_pos.ne']
    have ha_term : 0.999 / Real.log (a : ℝ) ≤ (a : ℝ)⁻¹ * (Nat.primeCounting a : ℝ) := by
      calc 0.999 / Real.log (a : ℝ)
          = (a : ℝ)⁻¹ * ((0.999 : ℝ) * ((a : ℝ) / Real.log (a : ℝ))) := by
            field_simp [ha_pos.ne']
        _ ≤ (a : ℝ)⁻¹ * (Nat.primeCounting a : ℝ) :=
            mul_le_mul_of_nonneg_left hpa (inv_nonneg.mpr ha_pos.le)
    have hlog_inv : 1.001 / Real.log (k : ℝ) ≤ 1.001 / Real.log (a : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hloga_pos (Real.log_le_log ha_pos hak_real)
    calc (k : ℝ)⁻¹ * (Nat.primeCounting k : ℝ) - (a : ℝ)⁻¹ * (Nat.primeCounting a : ℝ)
        ≤ 1.001 / Real.log (a : ℝ) - 0.999 / Real.log (a : ℝ) := by linarith
      _ = 0.002 / Real.log (a : ℝ) := by ring
      _ ≤ 0.002 / (0.999 * Real.log (k : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hloga_ge
      _ = (0.002 / 0.999 : ℝ) / Real.log (k : ℝ) := by ring
  have hint_bound :
      ∫ t in (a : ℝ)..(k : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2 ≤
        (1.001 : ℝ) * (Real.log (Real.log (k : ℝ)) - Real.log (Real.log (a : ℝ))) := by
    have hlhs_int :
        IntervalIntegrable (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2)
          MeasureTheory.volume (a : ℝ) (k : ℝ) := by
      have hsq_cont : ContinuousOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (Set.Icc (a : ℝ) (k : ℝ)) := by
        intro t ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact pow_ne_zero 2 ht0))
      have hmul_int :=
        integrableOn_mul_sum_Icc (m := 0) c (Nat.cast_nonneg a) hsq_cont.integrableOn_Icc
      have hcongr :
          MeasureTheory.IntegrableOn
            (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2) (Set.Icc (a : ℝ) (k : ℝ)) := by
        refine hmul_int.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
        dsimp only
        rw [hsum_c ⌊t⌋₊, div_eq_inv_mul]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hak_real).mpr hcongr
    have hrhs_cont :
        ContinuousOn (fun t : ℝ ↦ (1.001 : ℝ) / (t * Real.log t)) (Set.Icc (a : ℝ) (k : ℝ)) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact mul_ne_zero ht0 hlt0))
    have hrhs_int :
        IntervalIntegrable (fun t : ℝ ↦ (1.001 : ℝ) / (t * Real.log t))
          MeasureTheory.volume (a : ℝ) (k : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hak_real).mpr hrhs_cont.integrableOn_Icc
    have hmono := intervalIntegral.integral_mono_on hak_real hlhs_int hrhs_int fun t ht ↦ by
      have ht_T₀ : T₀ ≤ t := ha_ge_T₀.trans ht.1
      have ht_pos : 0 < t := by linarith [ht.1]
      have hpi := (hpi_bound t ht_T₀).2
      calc (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2
          ≤ ((1.001 : ℝ) * (t / Real.log t)) / t ^ 2 :=
            div_le_div_of_nonneg_right hpi (sq_nonneg t)
        _ = (1.001 : ℝ) / (t * Real.log t) := by field_simp [ht_pos.ne']
    have hftc :
        ∫ t in (a : ℝ)..(k : ℝ), (1.001 : ℝ) / (t * Real.log t) =
          (1.001 : ℝ) * (Real.log (Real.log (k : ℝ)) - Real.log (Real.log (a : ℝ))) := by
      have h1_int :
          IntervalIntegrable (fun t : ℝ ↦ (t * Real.log t)⁻¹)
            MeasureTheory.volume (a : ℝ) (k : ℝ) := by
        have hc : ContinuousOn (fun t : ℝ ↦ (t * Real.log t)⁻¹) (Set.Icc (a : ℝ) (k : ℝ)) := by
          intro t ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
          exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact mul_ne_zero ht0 hlt0))
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hak_real).mpr hc.integrableOn_Icc
      have hd : ∀ t ∈ Set.uIcc (a : ℝ) (k : ℝ),
          HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u)) (t * Real.log t)⁻¹ t := by
        intro t ht
        rw [Set.uIcc_of_le hak_real] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
        convert (Real.hasDerivAt_log hlt0).comp t (Real.hasDerivAt_log ht0) using 1 <;>
          first | rfl | rw [mul_inv, mul_comm]
      have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hd h1_int
      have hmul_eq :
          ∫ t in (a : ℝ)..(k : ℝ), (1.001 : ℝ) / (t * Real.log t) =
            (1.001 : ℝ) * ∫ t in (a : ℝ)..(k : ℝ), (t * Real.log t)⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [div_eq_mul_inv]
      rw [hmul_eq, heval]
    exact hmono.trans_eq hftc
  have hloglog :
      Real.log (Real.log (k : ℝ)) - Real.log (Real.log (a : ℝ)) <
        4.62 / (0.999 * Real.log (k : ℝ)) := by
    rw [← Real.log_div hlogk_pos.ne' hloga_pos.ne']
    have h1 : Real.log (Real.log (k : ℝ) / Real.log (a : ℝ)) ≤
        Real.log (k : ℝ) / Real.log (a : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hlogk_pos hloga_pos)
    have h2 : Real.log (k : ℝ) / Real.log (a : ℝ) - 1 =
        (Real.log (k : ℝ) - Real.log (a : ℝ)) / Real.log (a : ℝ) := by
      field_simp [hloga_pos.ne']
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hdiff_log : Real.log (k : ℝ) - Real.log (a : ℝ) ≤ Real.log (101 : ℝ) := by
      have h := Real.log_le_log (by positivity) (Nat.le_ceil ((k : ℝ) / 101))
      rw [Real.log_div hk_pos.ne' (by norm_num)] at h
      linarith
    have h3 : (Real.log (k : ℝ) - Real.log (a : ℝ)) / Real.log (a : ℝ) ≤
        Real.log (101 : ℝ) / (0.999 * Real.log (k : ℝ)) :=
      calc (Real.log (k : ℝ) - Real.log (a : ℝ)) / Real.log (a : ℝ)
          ≤ Real.log (101 : ℝ) / Real.log (a : ℝ) :=
            div_le_div_of_nonneg_right hdiff_log hloga_pos.le
        _ ≤ Real.log (101 : ℝ) / (0.999 * Real.log (k : ℝ)) :=
            div_le_div_of_nonneg_left hlog101_pos.le (by positivity) hloga_ge
    have h4 : Real.log (101 : ℝ) / (0.999 * Real.log (k : ℝ)) <
        4.62 / (0.999 * Real.log (k : ℝ)) :=
      div_lt_div_of_pos_right log_101_lt (by positivity)
    linarith
  have hcomb :
      (0.002 / 0.999 : ℝ) / Real.log (k : ℝ) +
        (1.001 : ℝ) * (4.62 / (0.999 * Real.log (k : ℝ))) < 4.7 / Real.log (k : ℝ) := by
    rw [show (0.002 / 0.999 : ℝ) / Real.log (k : ℝ) +
        (1.001 : ℝ) * (4.62 / (0.999 * Real.log (k : ℝ))) =
        ((0.002 + 1.001 * 4.62) / 0.999) / Real.log (k : ℝ) by ring]
    exact div_lt_div_of_pos_right (by norm_num) hlogk_pos
  have hint_strict :
      (1.001 : ℝ) * (Real.log (Real.log (k : ℝ)) - Real.log (Real.log (a : ℝ))) <
        (1.001 : ℝ) * (4.62 / (0.999 * Real.log (k : ℝ))) :=
    mul_lt_mul_of_pos_left hloglog (by norm_num)
  linarith

/-- For all sufficiently large `k`, the dense-interval prime set `denseIntervalPrimes k` has
cardinality in `[0.99 * k / log k, k / log k]` and reciprocal sum `< 4.7 / log k`. -/
theorem eventually_denseIntervalPrimes_bounds :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (0.99 : ℝ) * (k : ℝ) / Real.log (k : ℝ) ≤ ((denseIntervalPrimes k).card : ℝ) ∧
      ((denseIntervalPrimes k).card : ℝ) ≤ (k : ℝ) / Real.log (k : ℝ) ∧
      ∑ p ∈ denseIntervalPrimes k, (1 : ℝ) / (p : ℝ) < 4.7 / Real.log (k : ℝ) := by
  have hcard_ev := (Metric.tendsto_nhds.mp tendsto_card_denseIntervalPrimes_div)
    (1 / 20000 : ℝ) (by norm_num)
  have hev : ∀ᶠ k : ℕ in atTop,
      (0.99 : ℝ) * (k : ℝ) / Real.log (k : ℝ) ≤ ((denseIntervalPrimes k).card : ℝ) ∧
      ((denseIntervalPrimes k).card : ℝ) ≤ (k : ℝ) / Real.log (k : ℝ) ∧
      ∑ p ∈ denseIntervalPrimes k, (1 : ℝ) / (p : ℝ) < 4.7 / Real.log (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hcard_ev, eventually_sum_inv_denseIntervalPrimes_lt]
      with k hk2 hdist hsum
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hq_pos : 0 < (k : ℝ) / Real.log (k : ℝ) :=
      div_pos (by linarith) (Real.log_pos (by linarith))
    rw [Real.dist_eq] at hdist
    have hlo_ratio : (0.99 : ℝ) ≤
        ((denseIntervalPrimes k).card : ℝ) / ((k : ℝ) / Real.log (k : ℝ)) := by
      linarith [(abs_lt.mp hdist).1]
    have hhi_ratio :
        ((denseIntervalPrimes k).card : ℝ) / ((k : ℝ) / Real.log (k : ℝ)) ≤ 1 := by
      linarith [(abs_lt.mp hdist).2]
    refine ⟨?_, ?_, hsum⟩
    · rw [mul_div_assoc]
      exact (le_div_iff₀ hq_pos).mp hlo_ratio
    · simpa only [one_mul] using (div_le_iff₀ hq_pos).mp hhi_ratio
  exact eventually_atTop.mp hev

/-! ### Primes in `[2 ^ (0.9 * k), 2 ^ (0.9 * k + 1)]` -/

private lemma ten_mul_sq_le_two_pow {n : ℕ} (hn : 10 ≤ n) : 10 * n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 10 * (m + 1) ^ 2 ≤ 2 * (10 * m ^ 2) := by nlinarith
    calc 10 * (m + 1) ^ 2 ≤ 2 * (10 * m ^ 2) := h1
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

/-- For all sufficiently large `k` and every `b ≤ log k`, there exists a set `S` of `b` primes in
`[2 ^ (0.9 * k), 2 ^ (0.9 * k + 1)]`. -/
theorem exists_primes_in_dyadic_two_pow :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ b : ℕ, (b : ℝ) ≤ Real.log (k : ℝ) →
      ∃ S : Finset ℕ, S.card = b ∧
        ∀ q ∈ S, q.Prime ∧
          (2 : ℝ) ^ ((0.9 : ℝ) * (k : ℝ)) ≤ (q : ℝ) ∧
          (q : ℝ) ≤ (2 : ℝ) ^ ((0.9 : ℝ) * (k : ℝ) + 1) := by
  obtain ⟨X₀, _, hX₀⟩ := Nat.isShortIntervalPrimeAsymptotic_one (1 / 2) (by norm_num)
  refine ⟨max 20 (2 * (⌈X₀⌉₊ + 10)), fun k hk b hb ↦ ?_⟩
  have hk20 : 20 ≤ k := (le_max_left _ _).trans hk
  have hkX : 2 * (⌈X₀⌉₊ + 10) ≤ k := (le_max_right _ _).trans hk
  set n : ℕ := k / 2
  have hn10 : 10 ≤ n := by omega
  have hkn : k ≤ 2 * n + 1 := by omega
  have hn_ceil : ⌈X₀⌉₊ ≤ n := by omega
  set x : ℝ := (2 : ℝ) ^ ((0.9 : ℝ) * (k : ℝ))
  have hx_pow_n : ((2 ^ n : ℕ) : ℝ) ≤ x := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h2n_r : 2 * (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * n ≤ k)
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hx_ge_X₀ : X₀ ≤ x := by
    have h1 : X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil X₀
    have h2 : (⌈X₀⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ceil
    have h3 : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    linarith
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  have htwo_pow_ge2 : (2 : ℝ) ≤ x := by
    have h2n : (2 : ℕ) ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2n_r : (2 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast h2n
    linarith
  have hbound := hX₀ x hx_ge_X₀ x (by rw [Real.rpow_one]) le_rfl
  set P : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊x + x⌋₊).filter Nat.Prime
  have hP_lo : (1 / 2 : ℝ) * (x / Real.log x) ≤ (P.card : ℝ) := by
    linarith [(abs_le.mp hbound).1]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_le : Real.log x ≤ (k : ℝ) := by
    dsimp only [x]
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hlogk_le : Real.log (k : ℝ) ≤ (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    linarith [Real.log_le_sub_one_of_pos hk_pos]
  have hk2_le_x : 2 * (k : ℝ) ^ 2 ≤ x := by
    have h1 : (k : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast hkn
    have h2 : 2 * (k : ℝ) ^ 2 ≤ 10 * (n : ℝ) ^ 2 := by
      have hn_r : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
      nlinarith
    have h3 : 10 * (n : ℝ) ^ 2 ≤ ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast ten_mul_sq_le_two_pow hn10
    linarith
  have hb_le_card : (b : ℝ) ≤ (P.card : ℝ) := by
    have hlogk_nn : 0 ≤ Real.log (k : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have hbm : (b : ℝ) * Real.log x ≤ x / 2 := by
      calc (b : ℝ) * Real.log x ≤ Real.log (k : ℝ) * (k : ℝ) :=
            mul_le_mul hb hlogx_le hlogx_pos.le hlogk_nn
        _ ≤ (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hlogk_le (Nat.cast_nonneg k)
        _ = (k : ℝ) ^ 2 := by ring
        _ ≤ x / 2 := by linarith
    have hb_div : (b : ℝ) ≤ (1 / 2 : ℝ) * (x / Real.log x) := by
      rw [show (1 / 2 : ℝ) * (x / Real.log x) = (x / 2) / Real.log x by ring]
      exact (le_div_iff₀ hlogx_pos).mpr hbm
    exact hb_div.trans hP_lo
  have hcard : b ≤ P.card := by exact_mod_cast hb_le_card
  obtain ⟨S, hSP, hScard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨S, hScard, fun q hq ↦ ?_⟩
  obtain ⟨hq_prime, hq_lo, hq_hi⟩ :=
    (Nat.mem_primes_Ioc_floor_iff hx_pos.le hx_pos.le).mp (hSP hq)
  have h2x_eq : x + x = (2 : ℝ) ^ ((0.9 : ℝ) * (k : ℝ) + 1) := by
    dsimp only [x]
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    ring
  exact ⟨hq_prime, hq_lo.le, hq_hi.trans_eq h2x_eq⟩

/-! ### Uniform Prime Family for the Master Power Bound -/

private lemma eight_mul_le_three_mul_two_pow {n : ℕ} (hn : 8 ≤ n) :
    8 * n ≤ 3 * 2 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hsub : m + 1 - 2 = (m - 2) + 1 := by omega
    rw [hsub, pow_succ']
    have h1 : 8 * (m + 1) ≤ 2 * (8 * m) := by omega
    omega

/-- There exists `k₀ : ℕ` such that for every `k ≥ k₀` and every `m ≥ 1`, the interval
`[(2 * m) ^ (k / 3), (2 * m) ^ (k / 3 + 1)]` contains at least `m + 1` distinct primes. -/
theorem exists_k0_primes_for_masterpower :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ m : ℕ, 1 ≤ m →
      ∃ p : Fin (m + 1) → ℕ, Function.Injective p ∧
        ∀ i : Fin (m + 1), (p i).Prime ∧
          (2 * (m : ℝ)) ^ ((k : ℝ) / 3) ≤ (p i : ℝ) ∧
          (p i : ℝ) ≤ (2 * (m : ℝ)) ^ ((k : ℝ) / 3 + 1) := by
  obtain ⟨X₀, _, hX₀⟩ := Nat.isShortIntervalPrimeAsymptotic_one (1 / 2) (by norm_num)
  refine ⟨max 24 (3 * (⌈X₀⌉₊ + 10)), fun k hk m hm ↦ ?_⟩
  have hk24 : 24 ≤ k := (le_max_left _ _).trans hk
  have hkX : 3 * (⌈X₀⌉₊ + 10) ≤ k := (le_max_right _ _).trans hk
  set n : ℕ := k / 3
  have hn8 : 8 ≤ n := by omega
  have hkn : k ≤ 3 * n + 2 := by omega
  have hn_ceil : ⌈X₀⌉₊ ≤ n := by omega
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2m_ge2 : (2 : ℝ) ≤ 2 * (m : ℝ) := by linarith
  have h2m_pos : 0 < 2 * (m : ℝ) := by linarith
  set x : ℝ := (2 * (m : ℝ)) ^ ((k : ℝ) / 3)
  have hx_ge_pow_n : ((2 ^ n : ℕ) : ℝ) ≤ x := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    have hbase : (2 : ℝ) ^ (n : ℝ) ≤ (2 * (m : ℝ)) ^ (n : ℝ) :=
      Real.rpow_le_rpow (by norm_num) h2m_ge2 (Nat.cast_nonneg n)
    have hexp : (2 * (m : ℝ)) ^ (n : ℝ) ≤ (2 * (m : ℝ)) ^ ((k : ℝ) / 3) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have h3n : (3 : ℝ) * (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 * n ≤ k)
      linarith
    exact hbase.trans hexp
  have hx_ge_X₀ : X₀ ≤ x := by
    have h1 : X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil X₀
    have h2 : (⌈X₀⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ceil
    have h3 : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    linarith
  have hx_pos : 0 < x := Real.rpow_pos_of_pos h2m_pos _
  have hbound := hX₀ x hx_ge_X₀ x (by rw [Real.rpow_one]) le_rfl
  set P : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊x + x⌋₊).filter Nat.Prime
  have hP_lo : (1 / 2 : ℝ) * (x / Real.log x) ≤ (P.card : ℝ) := by
    linarith [(abs_le.mp hbound).1]
  have hlog2m_pos : 0 < Real.log (2 * (m : ℝ)) := Real.log_pos (by linarith)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogx_eq : Real.log x = ((k : ℝ) / 3) * Real.log (2 * (m : ℝ)) := by
    dsimp only [x]
    exact Real.log_rpow h2m_pos _
  have hlogx_pos : 0 < Real.log x := by
    rw [hlogx_eq]
    positivity
  have hlog2m_le : Real.log (2 * (m : ℝ)) ≤ 2 * (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos h2m_pos]
  have hx_split :
      x = (2 * (m : ℝ)) ^ ((k : ℝ) / 3 - 2) * (2 * (m : ℝ)) ^ (2 : ℕ) := by
    dsimp only [x]
    rw [← Real.rpow_natCast (2 * (m : ℝ)) 2, ← Real.rpow_add h2m_pos]
    congr 1
    norm_num
  have hpow_sub_ge : ((2 ^ (n - 2) : ℕ) : ℝ) ≤ (2 * (m : ℝ)) ^ ((k : ℝ) / 3 - 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    have hbase : (2 : ℝ) ^ ((n - 2 : ℕ) : ℝ) ≤ (2 * (m : ℝ)) ^ ((n - 2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow (by norm_num) h2m_ge2 (Nat.cast_nonneg _)
    have hexp : (2 * (m : ℝ)) ^ ((n - 2 : ℕ) : ℝ) ≤ (2 * (m : ℝ)) ^ ((k : ℝ) / 3 - 2) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have hsub_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
      have h3n : (3 : ℝ) * (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 * n ≤ k)
      linarith
    exact hbase.trans hexp
  have hk_le_pow : 2 * (k : ℝ) / 3 ≤ (2 * (m : ℝ)) ^ ((k : ℝ) / 3 - 2) := by
    have h8 : 8 * (n : ℝ) ≤ 3 * ((2 ^ (n - 2) : ℕ) : ℝ) := by
      exact_mod_cast eight_mul_le_three_mul_two_pow hn8
    have hk_r : (k : ℝ) ≤ 3 * (n : ℝ) + 2 := by exact_mod_cast hkn
    have hn_r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
    have h2k : 2 * (k : ℝ) ≤ 8 * (n : ℝ) := by linarith
    linarith
  have hm1_le_card : ((m : ℝ) + 1) ≤ (P.card : ℝ) := by
    have hm1_2m : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
    have hmul : 2 * ((m : ℝ) + 1) * Real.log x ≤ x := by
      calc 2 * ((m : ℝ) + 1) * Real.log x
          ≤ 2 * (2 * (m : ℝ)) * (((k : ℝ) / 3) * (2 * (m : ℝ))) := by
            gcongr
            rw [hlogx_eq]
            exact mul_le_mul_of_nonneg_left hlog2m_le (by positivity)
        _ = (2 * (k : ℝ) / 3) * (2 * (m : ℝ)) ^ (2 : ℕ) := by ring
        _ ≤ (2 * (m : ℝ)) ^ ((k : ℝ) / 3 - 2) * (2 * (m : ℝ)) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right hk_le_pow (sq_nonneg _)
        _ = x := hx_split.symm
    have hdiv : (m : ℝ) + 1 ≤ (1 / 2 : ℝ) * (x / Real.log x) := by
      rw [show (1 / 2 : ℝ) * (x / Real.log x) = x / (2 * Real.log x) by ring,
        le_div_iff₀ (by positivity)]
      linarith
    exact hdiv.trans hP_lo
  have hcard : m + 1 ≤ P.card := by exact_mod_cast hm1_le_card
  let p : Fin (m + 1) → ℕ := fun i ↦ (P.equivFin.symm (i.castLE hcard)).1
  have hp_inj : Function.Injective p := by
    intro i j hij
    have h1 := Subtype.ext hij
    have h2 := P.equivFin.symm.injective h1
    exact Fin.castLE_injective hcard h2
  refine ⟨p, hp_inj, fun i ↦ ?_⟩
  have hmem : p i ∈ P := (P.equivFin.symm (i.castLE hcard)).2
  obtain ⟨hp_prime, hp_lo, hp_hi⟩ :=
    (Nat.mem_primes_Ioc_floor_iff hx_pos.le hx_pos.le).mp hmem
  have h2x_le : x + x ≤ (2 * (m : ℝ)) ^ ((k : ℝ) / 3 + 1) := by
    rw [Real.rpow_add h2m_pos, Real.rpow_one]
    change x + x ≤ x * (2 * (m : ℝ))
    nlinarith [hx_pos]
  exact ⟨hp_prime, hp_lo.le, hp_hi.trans h2x_le⟩

/-! ### Prime in `[(1 - ε / 10) * k, k]` and Two Primes in `[N, 2 * N - 2]` -/

/-- For every `ε > 0` and all sufficiently large `k`, there exists a prime `p` with
`(1 - ε / 10) * k ≤ p ≤ k`. -/
theorem exists_prime_in_short_top_interval {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ p : ℕ, p.Prime ∧ (1 - ε / 10) * (k : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (k : ℝ) := by
  by_cases hbig : 10 ≤ ε
  · refine ⟨2, fun k hk ↦ ⟨2, Nat.prime_two, ?_, ?_⟩⟩
    · have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hnonpos : 1 - ε / 10 ≤ 0 := by linarith
      nlinarith
    · exact_mod_cast hk
  · push Not at hbig
    set c : ℝ := 1 - ε / 10
    have hc_pos : 0 < c := by dsimp only [c]; linarith
    have hc_lt1 : c < 1 := by dsimp only [c]; linarith
    have h1 :
        Tendsto (fun k : ℕ ↦ (Nat.primeCounting k : ℝ) / ((k : ℝ) / Real.log (k : ℝ)))
          atTop (𝓝 1) := by
      simpa only [one_mul, Nat.floor_natCast] using
        tendsto_primeCounting_floor_mul_div_div_log one_pos
    have h2 := tendsto_primeCounting_floor_mul_div_div_log hc_pos
    have hdiff :
        Tendsto
          (fun k : ℕ ↦
            ((Nat.primeCounting k : ℝ) - (Nat.primeCounting ⌊c * (k : ℝ)⌋₊ : ℝ)) /
              ((k : ℝ) / Real.log (k : ℝ)))
          atTop (𝓝 (ε / 10)) := by
      have hs := h1.sub h2
      rw [show (1 : ℝ) - c = ε / 10 by dsimp only [c]; ring] at hs
      exact hs.congr fun k ↦ (sub_div _ _ _).symm
    have hratio := (Metric.tendsto_nhds.mp hdiff) (ε / 20) (by linarith)
    have hq_ev : ∀ᶠ k : ℕ in atTop, 20 / ε ≤ (k : ℝ) / Real.log (k : ℝ) :=
      tendsto_natCast_div_log_atTop.eventually_ge_atTop (20 / ε)
    have hev : ∀ᶠ k : ℕ in atTop,
        ∃ p : ℕ, p.Prime ∧ c * (k : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (k : ℝ) := by
      filter_upwards [eventually_ge_atTop 2, hratio, hq_ev] with k hk2 hdist hq
      have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hq_pos : 0 < (k : ℝ) / Real.log (k : ℝ) :=
        div_pos (by linarith) (Real.log_pos (by linarith))
      rw [Real.dist_eq] at hdist
      have hlo : ε / 20 ≤
          ((Nat.primeCounting k : ℝ) - (Nat.primeCounting ⌊c * (k : ℝ)⌋₊ : ℝ)) /
            ((k : ℝ) / Real.log (k : ℝ)) := by
        linarith [(abs_lt.mp hdist).1]
      have hge1 : (1 : ℝ) ≤ (Nat.primeCounting k : ℝ) - (Nat.primeCounting ⌊c * (k : ℝ)⌋₊ : ℝ) := by
        have hmul := (le_div_iff₀ hq_pos).mp hlo
        have heps_mul : (ε / 20) * (20 / ε) = 1 := by field_simp [hε.ne']
        nlinarith
      have hpi_lt : Nat.primeCounting ⌊c * (k : ℝ)⌋₊ < Nat.primeCounting k := by
        have h_lt : (Nat.primeCounting ⌊c * (k : ℝ)⌋₊ : ℝ) < (Nat.primeCounting k : ℝ) := by
          linarith
        exact_mod_cast h_lt
      have hfloor_le : ⌊c * (k : ℝ)⌋₊ ≤ k := by
        refine Nat.floor_le_of_le ?_
        nlinarith [hk_real]
      have hcard_pos : 0 < ((Finset.Ioc ⌊c * (k : ℝ)⌋₊ k).filter Nat.Prime).card := by
        rw [Nat.card_primes_Ioc_eq_primeCounting_sub hfloor_le]
        omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hcp_lt : c * (k : ℝ) < (p : ℝ) := (Nat.floor_lt (by positivity)).mp hp.1.1
      exact ⟨p, hp.2, hcp_lt.le, by exact_mod_cast hp.1.2⟩
    exact eventually_atTop.mp hev

/-- For every `N ≥ 9`, there exist two distinct primes `p₁ ≠ p₂` in `[N, 2 * N - 2]`. -/
theorem exists_two_primes_in_Icc_sub_two {N : ℕ} (hN : 9 ≤ N) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
      N ≤ p₁ ∧ p₁ ≤ 2 * N - 2 ∧ N ≤ p₂ ∧ p₂ ≤ 2 * N - 2 := by
  by_cases h16 : 16 ≤ N
  · have h29 : 29 ≤ 2 * N - 2 := by omega
    have hcard := Nat.four_le_card_primesInIcc_half_of_ge_twentynine h29
    rw [show (2 * N - 2) / 2 + 1 = N by omega] at hcard
    have h1lt : 1 < (Nat.primesInIcc N (2 * N - 2)).card := by omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp h1lt
    obtain ⟨h1_lo, h1_hi, h1_pr⟩ := Nat.mem_primesInIcc.mp hp₁
    obtain ⟨h2_lo, h2_hi, h2_pr⟩ := Nat.mem_primesInIcc.mp hp₂
    exact ⟨p₁, p₂, h1_pr, h2_pr, hne, h1_lo, h1_hi, h2_lo, h2_hi⟩
  · by_cases h11 : N ≤ 11
    · exact ⟨11, 13, by norm_num, by norm_num, by decide, by omega, by omega, by omega, by omega⟩
    · by_cases h13 : N ≤ 13
      · exact ⟨13, 17, by norm_num, by norm_num, by decide, by omega, by omega, by omega, by omega⟩
      · exact ⟨17, 19, by norm_num, by norm_num, by decide, by omega, by omega, by omega, by omega⟩

end Papers.arxiv_2606_02541
