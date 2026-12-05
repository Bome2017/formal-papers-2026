module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A. Herman, Stephen Doro,
   "Statistics of a multi-factor function from its Fourier transform", arXiv:2605.02248,
   https://arxiv.org/abs/2605.02248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02248.BooleanCubeGroupedMoments
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Binomial Distribution Statistics from the Boolean-Cube Fourier Transform

Formalizes Section 4.3 (`\label{Sec:BinomialDist_Stats}`, lines 662–740) of Matthew A. Herman
and Stephen Doro, *Statistics of a multi-factor function from its Fourier transform*
(`arXiv:2605.02248`), under standard Lean axioms:

1. **Classical `ProbabilityTheory.binomial` central moments (`Tab:CentralMoments BinomDist`)**:
   `binomCentralMoment`, exact $(p, q)$ formulas for $m = 2, \ldots, 6$ derived via
   `ProbabilityTheory.integral_binomial` and falling-factorial binomial identities, and
   specialization to `fairCoinProb` ($p = q = 1/2$).
2. **Direct-effect Fourier spectrum (`Eq:DirectEffect_fhat=d`)**: `directEffectSpectrum`,
   little-endian binary index characterization via `lsbBinaryEquiv`, `directEffectFn`,
   `IsFourierPair` and real-valuedness, and explicit primal sum and degree formulas.
3. **Fourier-domain central moments (`Eq:var_binom`–`Eq:mu6_binom`)**: $\sigma^2 = n d^2$,
   $\mu_3 = \mu_5 = 0$ (both from `odd_moments_zero_of_odd_interactionDeg` and from index
   non-annihilation), intermediate and expanded formulas for $\mu_4$ and $\mu_6$ derived from
   `BooleanCubeGroupedMoments`, and `eq_mu6_binom_literal_mismatch` recording the repeated
   $90 \sum_{p \neq l < m}$ source typo at line 718 alongside the sharp $84 \binom{n}{3}$ term.
4. **Comparison at $d = 1/2$ and Table 2 (`Tab:StandMoments BinomDist`)**: all-order identity
   `centralMoment m (directEffectFn n (1 / 2)) = (binomCentralMoment m n fairCoinProb : ℂ)` and
   positive-variance-guarded standardized moments (`skewness`, `kurtosis`, `hyperskewness`,
   `hyperkurtosis`).

## Main declarations

* `Papers.arxiv_2605_02248.binomCentralMoment`, `Papers.arxiv_2605_02248.fairCoinProb`:
  central moments of `ProbabilityTheory.binomial n p` and the symmetric coin parameter $1/2$.
* `Papers.arxiv_2605_02248.directEffectSpectrum`, `Papers.arxiv_2605_02248.directEffectFn`:
  constant degree-$1$ Fourier spectrum and its inverse Boolean-cube DFT.
* `Papers.arxiv_2605_02248.centralMoment_six_directEffectFn`,
  `Papers.arxiv_2605_02248.eq_mu6_binom_literal_mismatch`:
  sharp sixth central moment and $n = 3, d = 1$ discrepancy against literal `Eq:mu6_f_Z2n`.
* `Papers.arxiv_2605_02248.centralMoment_directEffectFn_half_eq_binomCentralMoment`,
  `Papers.arxiv_2605_02248.kurtosis_directEffectFn`,
  `Papers.arxiv_2605_02248.hyperkurtosis_directEffectFn`:
  $d = 1/2$ binomial bridge and Table 2 standardized moments.

## Source correspondence (`Statistics_multi-factor_fnc_from_Fourier_transform_arXiv.tex`)

* Section 4.3 (`\label{Sec:BinomialDist_Stats}`, lines 662–740):
  - `\label{Tab:CentralMoments BinomDist}` (lines 666–681): `binomCentralMoment`,
    `binomCentralMoment_two` through `binomCentralMoment_six`, `fairCoinProb`,
    `binomCentralMoment_two_fairCoin` through `binomCentralMoment_six_fairCoin`.
  - `\label{Eq:DirectEffect_fhat=d}` (lines 684–693): `directEffectSpectrum`,
    `interactionDeg_eq_one_iff_lsbBinaryEquiv`, `directEffectFn`, `isFourierPair_directEffectFn`,
    `star_directEffectFn_eq_self`, `directEffectFn_eq_sum`, `directEffectFn_eq_ofReal_deg`.
  - `\label{Eq:var_binom}`–`\label{Eq:mu6_binom}` (lines 695–722):
    `variance_directEffectFn`, `centralMoment_two_directEffectFn`,
    `odd_moments_zero_directEffectFn`, `centralMoment_three_directEffectFn`,
    `centralMoment_four_directEffectFn_intermediate`, `centralMoment_four_directEffectFn`,
    `centralMoment_five_directEffectFn`, `centralMoment_six_directEffectFn_intermediate`,
    `centralMoment_six_directEffectFn`, `eqMu6LiteralRHS_directEffectSpectrum_sub`,
    `eq_mu6_binom_literal_mismatch`.
  - Comparison at $d = 1/2$ and `\label{Tab:StandMoments BinomDist}` (lines 724–739):
    `centralMoment_directEffectFn_half_eq_binomCentralMoment`,
    `variance_directEffectFn_half_eq_binomCentralMoment_two`,
    `centralMoment_two_directEffectFn_half_eq` through
    `centralMoment_six_directEffectFn_half_eq`, `skewness_directEffectFn`,
    `kurtosis_directEffectFn`, `hyperskewness_directEffectFn`, `hyperkurtosis_directEffectFn`.

## Formalization Notes

* At line 718 of `Eq:mu6_binom`, the paper repeats the literal `90 ∑_{p ≠ l < m}` index notation
  typo from `Eq:mu6_f_Z2n` (line 645), before simplifying on lines 719–720 to $84 \binom{n}{3}$
  (which corresponds to the sharp strictly ordered $l < m < p$ sum with $90 - 6 = 84$). See
  `eqMu6LiteralRHS_directEffectSpectrum_sub` and `eq_mu6_binom_literal_mismatch` ($183 \ne 363$
  at $n = 3, d = 1$, reusing `eq_mu6_z2n_literal_counterexample`).
-/

public section

namespace Papers.arxiv_2605_02248

open scoped BigOperators BooleanCubeOrder

/-! ### Classical `ProbabilityTheory.binomial` Central Moments (`Tab:CentralMoments BinomDist`) -/

section ClassicalBinomial

/-- The $m$-th central moment of the classical binomial distribution $\mathrm{Bin}(n, p)$:
$\mathbb{E}_{K \sim \mathrm{Bin}(n, p)}[(K - n p)^m]$. -/
noncomputable def binomCentralMoment (m n : ℕ) (p : unitInterval) : ℝ :=
  ∫ k : ℕ, ((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ m ∂(ProbabilityTheory.binomial n p)

theorem binomCentralMoment_def (m n : ℕ) (p : unitInterval) :
    binomCentralMoment m n p =
      ∫ k : ℕ, ((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ m ∂(ProbabilityTheory.binomial n p) := by rfl

/-- Finite-sum expansion of `binomCentralMoment` over $k \in \{0, \ldots, n\}$ via
`ProbabilityTheory.integral_binomial`. -/
theorem binomCentralMoment_eq_sum (m n : ℕ) (p : unitInterval) :
    binomCentralMoment m n p =
      ∑ k ∈ Finset.Iic n,
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) *
          ((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ m := by
  rw [binomCentralMoment_def, ProbabilityTheory.integral_binomial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_eq_mul]

/-- The symmetric fair-coin probability parameter $p = 1/2 \in [0, 1]$. -/
@[expose]
noncomputable def fairCoinProb : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp]
theorem fairCoinProb_coe : (fairCoinProb : ℝ) = 1 / 2 := by rfl

private lemma choose_mul_descFactorial :
    ∀ r k n : ℕ, r ≤ k → n.choose k * k.descFactorial r = n.descFactorial r * (n - r).choose (k - r)
  | 0, _, _, _ => by simp
  | _ + 1, 0, _, h => by omega
  | _ + 1, _ + 1, 0, _ => by simp
  | r + 1, k + 1, n + 1, h => by
    have ih := choose_mul_descFactorial r k n (Nat.le_of_succ_le_succ h)
    calc (n + 1).choose (k + 1) * (k + 1).descFactorial (r + 1)
        = ((n + 1).choose (k + 1) * (k + 1)) * k.descFactorial r := by
            rw [Nat.succ_descFactorial_succ]; ring
      _ = (n + 1) * (n.choose k * k.descFactorial r) := by
            rw [← Nat.add_one_mul_choose_eq]; ring
      _ = (n + 1) * (n.descFactorial r * (n - r).choose (k - r)) := by rw [ih]
      _ = (n + 1).descFactorial (r + 1) * ((n + 1) - (r + 1)).choose ((k + 1) - (r + 1)) := by
            rw [Nat.succ_descFactorial_succ, Nat.succ_sub_succ, Nat.succ_sub_succ, mul_assoc]

private lemma binom_sum_descFactorial (n r : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.Iic n,
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (k.descFactorial r : ℝ)) =
      (n.descFactorial r : ℝ) * p ^ r := by
  by_cases hr : r ≤ n
  · have hsub : Finset.Icc r n ⊆ Finset.Iic n := fun k hk ↦
      Finset.mem_Iic.mpr (Finset.mem_Icc.mp hk).2
    rw [← Finset.sum_subset hsub]
    · have hsum_eq :
          (∑ k ∈ Finset.Icc r n,
            (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (k.descFactorial r : ℝ)) =
            (n.descFactorial r : ℝ) * p ^ r *
              ∑ j ∈ Finset.Iic (n - r),
                ((n - r).choose j : ℝ) * p ^ j * (1 - p) ^ (n - r - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij' (fun k _ ↦ k - r) (fun j _ ↦ j + r)
          (fun k hk ↦ Finset.mem_Iic.mpr (Nat.sub_le_sub_right (Finset.mem_Icc.mp hk).2 r))
          (fun j hj ↦ Finset.mem_Icc.mpr
            ⟨Nat.le_add_left r j, by have := Finset.mem_Iic.mp hj; omega⟩)
          (fun k hk ↦ Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1)
          (fun j _ ↦ Nat.add_sub_cancel j r) fun k hk ↦ ?_
        have hk' := Finset.mem_Icc.mp hk
        have hch : (n.choose k : ℝ) * (k.descFactorial r : ℝ) =
            (n.descFactorial r : ℝ) * ((n - r).choose (k - r) : ℝ) := by
          exact_mod_cast choose_mul_descFactorial r k n hk'.1
        have hp : p ^ k = p ^ r * p ^ (k - r) := by
          rw [← pow_add, Nat.add_sub_cancel' hk'.1]
        have hq : n - k = n - r - (k - r) := by omega
        rw [hq]
        calc (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - r - (k - r)) * (k.descFactorial r : ℝ)
            = ((n.choose k : ℝ) * (k.descFactorial r : ℝ)) * p ^ k *
                (1 - p) ^ (n - r - (k - r)) := by ring
          _ = ((n.descFactorial r : ℝ) * ((n - r).choose (k - r) : ℝ)) *
                (p ^ r * p ^ (k - r)) * (1 - p) ^ (n - r - (k - r)) := by rw [hch, hp]
          _ = (n.descFactorial r : ℝ) * p ^ r *
                (((n - r).choose (k - r) : ℝ) * p ^ (k - r) *
                  (1 - p) ^ (n - r - (k - r))) := by ring
      have hpow : (∑ j ∈ Finset.Iic (n - r),
          ((n - r).choose j : ℝ) * p ^ j * (1 - p) ^ (n - r - j)) = 1 := by
        rw [← Nat.range_succ_eq_Iic]
        have hadd := (add_pow p (1 - p) (n - r)).symm
        have h1 : p + (1 - p) = 1 := by ring
        rw [h1, one_pow] at hadd
        calc (∑ j ∈ Finset.range (n - r + 1),
            ((n - r).choose j : ℝ) * p ^ j * (1 - p) ^ (n - r - j))
            = ∑ m ∈ Finset.range (n - r + 1),
                p ^ m * (1 - p) ^ (n - r - m) * ((n - r).choose m : ℝ) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 1 := hadd
      rw [hsum_eq, hpow, mul_one]
    · intro k hk hnot
      have hkr : k < r := by
        rw [Finset.mem_Iic] at hk; rw [Finset.mem_Icc] at hnot; omega
      rw [Nat.descFactorial_of_lt hkr, Nat.cast_zero, mul_zero]
  · rw [Nat.descFactorial_of_lt (Nat.lt_of_not_ge hr), Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkr : k < r := Nat.lt_of_le_of_lt (Finset.mem_Iic.mp hk) (Nat.lt_of_not_ge hr)
    rw [Nat.descFactorial_of_lt hkr, Nat.cast_zero, mul_zero]

private lemma descFactorial_cast_succ (n r : ℕ) :
    (n.descFactorial (r + 1) : ℝ) = ((n : ℝ) - (r : ℝ)) * (n.descFactorial r : ℝ) := by
  by_cases h : r ≤ n
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h]
  · have h1 : n < r := Nat.lt_of_not_ge h
    rw [Nat.descFactorial_of_lt (Nat.lt_succ_of_lt h1), Nat.descFactorial_of_lt h1,
      Nat.cast_zero, mul_zero]

private lemma descFactorial_cast_one (k : ℕ) : (k.descFactorial 1 : ℝ) = (k : ℝ) := by simp

private lemma descFactorial_cast_two (k : ℕ) :
    (k.descFactorial 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  rw [descFactorial_cast_succ, descFactorial_cast_one, Nat.cast_one]; ring

private lemma descFactorial_cast_three (k : ℕ) :
    (k.descFactorial 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
  rw [descFactorial_cast_succ, descFactorial_cast_two, show ((2 : ℕ) : ℝ) = 2 by norm_num]; ring

private lemma descFactorial_cast_four (k : ℕ) :
    (k.descFactorial 4 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
  rw [descFactorial_cast_succ, descFactorial_cast_three, show ((3 : ℕ) : ℝ) = 3 by norm_num]; ring

private lemma descFactorial_cast_five (k : ℕ) :
    (k.descFactorial 5 : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * ((k : ℝ) - 4) := by
  rw [descFactorial_cast_succ, descFactorial_cast_four, show ((4 : ℕ) : ℝ) = 4 by norm_num]; ring

private lemma descFactorial_cast_six (k : ℕ) :
    (k.descFactorial 6 : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * ((k : ℝ) - 4) * ((k : ℝ) - 5) := by
  rw [descFactorial_cast_succ, descFactorial_cast_five, show ((5 : ℕ) : ℝ) = 5 by norm_num]; ring

private def binomRawSum (m n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Iic n, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (k : ℝ) ^ m

private lemma binom_sum_const_mul (n : ℕ) (p c : ℝ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Iic n, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (c * f k)) =
      c * ∑ k ∈ Finset.Iic n, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * f k := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma binomRawSum_zero (n : ℕ) (p : ℝ) : binomRawSum 0 n p = 1 := by
  simpa [binomRawSum] using binom_sum_descFactorial n 0 p

private lemma binomRawSum_one (n : ℕ) (p : ℝ) : binomRawSum 1 n p = (n : ℝ) * p := by
  simpa [binomRawSum] using binom_sum_descFactorial n 1 p

private lemma binomRawSum_two (n : ℕ) (p : ℝ) :
    binomRawSum 2 n p = (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 + (n : ℝ) * p := by
  have hlin : ∀ k : ℕ, (k : ℝ) ^ 2 = (k.descFactorial 2 : ℝ) + (k.descFactorial 1 : ℝ) := fun k ↦ by
    rw [descFactorial_cast_two, descFactorial_cast_one]; ring
  simp only [binomRawSum, hlin, mul_add, Finset.sum_add_distrib, binom_sum_descFactorial]
  rw [descFactorial_cast_two, descFactorial_cast_one]; ring

private lemma binomRawSum_three (n : ℕ) (p : ℝ) :
    binomRawSum 3 n p =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * p ^ 3 +
        3 * (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 + (n : ℝ) * p := by
  have hlin : ∀ k : ℕ, (k : ℝ) ^ 3 =
      (k.descFactorial 3 : ℝ) + 3 * (k.descFactorial 2 : ℝ) + (k.descFactorial 1 : ℝ) := fun k ↦ by
    rw [descFactorial_cast_three, descFactorial_cast_two, descFactorial_cast_one]; ring
  simp only [binomRawSum, hlin, mul_add, Finset.sum_add_distrib, binom_sum_const_mul,
    binom_sum_descFactorial]
  rw [descFactorial_cast_three, descFactorial_cast_two, descFactorial_cast_one]; ring

private lemma binomRawSum_four (n : ℕ) (p : ℝ) :
    binomRawSum 4 n p =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * p ^ 4 +
        6 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * p ^ 3 +
        7 * (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 + (n : ℝ) * p := by
  have hlin : ∀ k : ℕ, (k : ℝ) ^ 4 =
      (k.descFactorial 4 : ℝ) + 6 * (k.descFactorial 3 : ℝ) +
        7 * (k.descFactorial 2 : ℝ) + (k.descFactorial 1 : ℝ) := fun k ↦ by
    rw [descFactorial_cast_four, descFactorial_cast_three, descFactorial_cast_two,
      descFactorial_cast_one]; ring
  simp only [binomRawSum, hlin, mul_add, Finset.sum_add_distrib, binom_sum_const_mul,
    binom_sum_descFactorial]
  rw [descFactorial_cast_four, descFactorial_cast_three, descFactorial_cast_two,
    descFactorial_cast_one]; ring

private lemma binomRawSum_five (n : ℕ) (p : ℝ) :
    binomRawSum 5 n p =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * p ^ 5 +
        10 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * p ^ 4 +
        25 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * p ^ 3 +
        15 * (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 + (n : ℝ) * p := by
  have hlin : ∀ k : ℕ, (k : ℝ) ^ 5 =
      (k.descFactorial 5 : ℝ) + 10 * (k.descFactorial 4 : ℝ) + 25 * (k.descFactorial 3 : ℝ) +
        15 * (k.descFactorial 2 : ℝ) + (k.descFactorial 1 : ℝ) := fun k ↦ by
    rw [descFactorial_cast_five, descFactorial_cast_four, descFactorial_cast_three,
      descFactorial_cast_two, descFactorial_cast_one]; ring
  simp only [binomRawSum, hlin, mul_add, Finset.sum_add_distrib, binom_sum_const_mul,
    binom_sum_descFactorial]
  rw [descFactorial_cast_five, descFactorial_cast_four, descFactorial_cast_three,
    descFactorial_cast_two, descFactorial_cast_one]; ring

private lemma binomRawSum_six (n : ℕ) (p : ℝ) :
    binomRawSum 6 n p =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) - 5) *
          p ^ 6 +
        15 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * p ^ 5 +
        65 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * p ^ 4 +
        90 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * p ^ 3 +
        31 * (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 + (n : ℝ) * p := by
  have hlin : ∀ k : ℕ, (k : ℝ) ^ 6 =
      (k.descFactorial 6 : ℝ) + 15 * (k.descFactorial 5 : ℝ) + 65 * (k.descFactorial 4 : ℝ) +
        90 * (k.descFactorial 3 : ℝ) + 31 * (k.descFactorial 2 : ℝ) +
        (k.descFactorial 1 : ℝ) := fun k ↦ by
    rw [descFactorial_cast_six, descFactorial_cast_five, descFactorial_cast_four,
      descFactorial_cast_three, descFactorial_cast_two, descFactorial_cast_one]; ring
  simp only [binomRawSum, hlin, mul_add, Finset.sum_add_distrib, binom_sum_const_mul,
    binom_sum_descFactorial]
  rw [descFactorial_cast_six, descFactorial_cast_five, descFactorial_cast_four,
    descFactorial_cast_three, descFactorial_cast_two, descFactorial_cast_one]; ring

/-- Second central moment (variance) of $\mathrm{Bin}(n, p)$ in Table 1
(`Tab:CentralMoments BinomDist`): $\mu_2 = n p q$. -/
theorem binomCentralMoment_two (n : ℕ) (p : unitInterval) :
    binomCentralMoment 2 n p = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  rw [binomCentralMoment_eq_sum]
  set μ : ℝ := (n : ℝ) * (p : ℝ)
  have hexp : ∀ k : ℕ,
      ((k : ℝ) - μ) ^ 2 = (k : ℝ) ^ 2 + (-2 * μ) * (k : ℝ) ^ 1 + μ ^ 2 * (k : ℝ) ^ 0 :=
    fun k ↦ by ring
  simp_rw [hexp, mul_add, Finset.sum_add_distrib, binom_sum_const_mul]
  change binomRawSum 2 n (p : ℝ) + (-2 * μ) * binomRawSum 1 n (p : ℝ) +
    μ ^ 2 * binomRawSum 0 n (p : ℝ) = _
  rw [binomRawSum_two, binomRawSum_one, binomRawSum_zero]
  dsimp only [μ]; ring

/-- Third central moment of $\mathrm{Bin}(n, p)$ in Table 1
(`Tab:CentralMoments BinomDist`): $\mu_3 = n p q (q - p)$. -/
theorem binomCentralMoment_three (n : ℕ) (p : unitInterval) :
    binomCentralMoment 3 n p =
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * ((1 - (p : ℝ)) - (p : ℝ)) := by
  rw [binomCentralMoment_eq_sum]
  set μ : ℝ := (n : ℝ) * (p : ℝ)
  have hexp : ∀ k : ℕ, ((k : ℝ) - μ) ^ 3 =
      (k : ℝ) ^ 3 + (-3 * μ) * (k : ℝ) ^ 2 + (3 * μ ^ 2) * (k : ℝ) ^ 1 +
        (-μ ^ 3) * (k : ℝ) ^ 0 := fun k ↦ by ring
  simp_rw [hexp, mul_add, Finset.sum_add_distrib, binom_sum_const_mul]
  change binomRawSum 3 n (p : ℝ) + (-3 * μ) * binomRawSum 2 n (p : ℝ) +
    (3 * μ ^ 2) * binomRawSum 1 n (p : ℝ) + (-μ ^ 3) * binomRawSum 0 n (p : ℝ) = _
  rw [binomRawSum_three, binomRawSum_two, binomRawSum_one, binomRawSum_zero]
  dsimp only [μ]; ring

/-- Fourth central moment of $\mathrm{Bin}(n, p)$ in Table 1
(`Tab:CentralMoments BinomDist`): $\mu_4 = 3(n p q)^2 + n (p q - 6 (p q)^2)$. -/
theorem binomCentralMoment_four (n : ℕ) (p : unitInterval) :
    binomCentralMoment 4 n p =
      3 * ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ^ 2 +
        (n : ℝ) * ((p : ℝ) * (1 - (p : ℝ)) - 6 * ((p : ℝ) * (1 - (p : ℝ))) ^ 2) := by
  rw [binomCentralMoment_eq_sum]
  set μ : ℝ := (n : ℝ) * (p : ℝ)
  have hexp : ∀ k : ℕ, ((k : ℝ) - μ) ^ 4 =
      (k : ℝ) ^ 4 + (-4 * μ) * (k : ℝ) ^ 3 + (6 * μ ^ 2) * (k : ℝ) ^ 2 +
        (-4 * μ ^ 3) * (k : ℝ) ^ 1 + μ ^ 4 * (k : ℝ) ^ 0 := fun k ↦ by ring
  simp_rw [hexp, mul_add, Finset.sum_add_distrib, binom_sum_const_mul]
  change binomRawSum 4 n (p : ℝ) + (-4 * μ) * binomRawSum 3 n (p : ℝ) +
    (6 * μ ^ 2) * binomRawSum 2 n (p : ℝ) + (-4 * μ ^ 3) * binomRawSum 1 n (p : ℝ) +
    μ ^ 4 * binomRawSum 0 n (p : ℝ) = _
  rw [binomRawSum_four, binomRawSum_three, binomRawSum_two, binomRawSum_one, binomRawSum_zero]
  dsimp only [μ]; ring

/-- Fifth central moment of $\mathrm{Bin}(n, p)$ in Table 1
(`Tab:CentralMoments BinomDist`): $\mu_5 = (10(n p q)^2 + n (p q - 12(p q)^2))(q - p)$. -/
theorem binomCentralMoment_five (n : ℕ) (p : unitInterval) :
    binomCentralMoment 5 n p =
      (10 * ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ^ 2 +
        (n : ℝ) * ((p : ℝ) * (1 - (p : ℝ)) - 12 * ((p : ℝ) * (1 - (p : ℝ))) ^ 2)) *
        ((1 - (p : ℝ)) - (p : ℝ)) := by
  rw [binomCentralMoment_eq_sum]
  set μ : ℝ := (n : ℝ) * (p : ℝ)
  have hexp : ∀ k : ℕ, ((k : ℝ) - μ) ^ 5 =
      (k : ℝ) ^ 5 + (-5 * μ) * (k : ℝ) ^ 4 + (10 * μ ^ 2) * (k : ℝ) ^ 3 +
        (-10 * μ ^ 3) * (k : ℝ) ^ 2 + (5 * μ ^ 4) * (k : ℝ) ^ 1 +
        (-μ ^ 5) * (k : ℝ) ^ 0 := fun k ↦ by ring
  simp_rw [hexp, mul_add, Finset.sum_add_distrib, binom_sum_const_mul]
  change binomRawSum 5 n (p : ℝ) + (-5 * μ) * binomRawSum 4 n (p : ℝ) +
    (10 * μ ^ 2) * binomRawSum 3 n (p : ℝ) + (-10 * μ ^ 3) * binomRawSum 2 n (p : ℝ) +
    (5 * μ ^ 4) * binomRawSum 1 n (p : ℝ) + (-μ ^ 5) * binomRawSum 0 n (p : ℝ) = _
  rw [binomRawSum_five, binomRawSum_four, binomRawSum_three, binomRawSum_two,
    binomRawSum_one, binomRawSum_zero]
  dsimp only [μ]; ring

/-- Sixth central moment of $\mathrm{Bin}(n, p)$ in Table 1
(`Tab:CentralMoments BinomDist`):
$\mu_6 = 15(n p q)^3 + n^2(25(p q)^2 - 130(p q)^3) + n(120(p q)^3 - 30(p q)^2 + p q)$. -/
theorem binomCentralMoment_six (n : ℕ) (p : unitInterval) :
    binomCentralMoment 6 n p =
      15 * ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ^ 3 +
        (n : ℝ) ^ 2 * (25 * ((p : ℝ) * (1 - (p : ℝ))) ^ 2 -
          130 * ((p : ℝ) * (1 - (p : ℝ))) ^ 3) +
        (n : ℝ) * (120 * ((p : ℝ) * (1 - (p : ℝ))) ^ 3 -
          30 * ((p : ℝ) * (1 - (p : ℝ))) ^ 2 + (p : ℝ) * (1 - (p : ℝ))) := by
  rw [binomCentralMoment_eq_sum]
  set μ : ℝ := (n : ℝ) * (p : ℝ)
  have hexp : ∀ k : ℕ, ((k : ℝ) - μ) ^ 6 =
      (k : ℝ) ^ 6 + (-6 * μ) * (k : ℝ) ^ 5 + (15 * μ ^ 2) * (k : ℝ) ^ 4 +
        (-20 * μ ^ 3) * (k : ℝ) ^ 3 + (15 * μ ^ 4) * (k : ℝ) ^ 2 +
        (-6 * μ ^ 5) * (k : ℝ) ^ 1 + μ ^ 6 * (k : ℝ) ^ 0 := fun k ↦ by ring
  simp_rw [hexp, mul_add, Finset.sum_add_distrib, binom_sum_const_mul]
  change binomRawSum 6 n (p : ℝ) + (-6 * μ) * binomRawSum 5 n (p : ℝ) +
    (15 * μ ^ 2) * binomRawSum 4 n (p : ℝ) + (-20 * μ ^ 3) * binomRawSum 3 n (p : ℝ) +
    (15 * μ ^ 4) * binomRawSum 2 n (p : ℝ) + (-6 * μ ^ 5) * binomRawSum 1 n (p : ℝ) +
    μ ^ 6 * binomRawSum 0 n (p : ℝ) = _
  rw [binomRawSum_six, binomRawSum_five, binomRawSum_four, binomRawSum_three,
    binomRawSum_two, binomRawSum_one, binomRawSum_zero]
  dsimp only [μ]; ring

/-- Fair-coin Table 1 specialization ($p = q = 1/2$): $\sigma^2 = n / 4$. -/
theorem binomCentralMoment_two_fairCoin (n : ℕ) :
    binomCentralMoment 2 n fairCoinProb = (n : ℝ) / 4 := by
  rw [binomCentralMoment_two, fairCoinProb_coe]; ring

/-- Fair-coin Table 1 specialization ($p = q = 1/2$): $\mu_3 = 0$. -/
theorem binomCentralMoment_three_fairCoin (n : ℕ) :
    binomCentralMoment 3 n fairCoinProb = 0 := by
  rw [binomCentralMoment_three, fairCoinProb_coe]; ring

/-- Fair-coin Table 1 specialization ($p = q = 1/2$): $\mu_4 = (3 n^2 - 2 n) / 16$. -/
theorem binomCentralMoment_four_fairCoin (n : ℕ) :
    binomCentralMoment 4 n fairCoinProb = (3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) / 16 := by
  rw [binomCentralMoment_four, fairCoinProb_coe]; ring

/-- Fair-coin Table 1 specialization ($p = q = 1/2$): $\mu_5 = 0$. -/
theorem binomCentralMoment_five_fairCoin (n : ℕ) :
    binomCentralMoment 5 n fairCoinProb = 0 := by
  rw [binomCentralMoment_five, fairCoinProb_coe]; ring

/-- Fair-coin Table 1 specialization ($p = q = 1/2$): $\mu_6 = (15 n^3 - 30 n^2 + 16 n) / 64$. -/
theorem binomCentralMoment_six_fairCoin (n : ℕ) :
    binomCentralMoment 6 n fairCoinProb =
      (15 * (n : ℝ) ^ 3 - 30 * (n : ℝ) ^ 2 + 16 * (n : ℝ)) / 64 := by
  rw [binomCentralMoment_six, fairCoinProb_coe]; ring

end ClassicalBinomial

/-! ### Direct-Effect Fourier Spectrum (`Eq:DirectEffect_fhat=d`) -/

section DirectEffectSpectrum

/-- Direct-effect Fourier spectrum (`Eq:DirectEffect_fhat=d`, lines 684–693): assigns $d \in
\mathbb{R}$ to every degree-$1$ index $j \in \mathbb{Z}_2^n$ (equivalently $j = 2^{\ell - 1}$ in
little-endian binary encoding) and $0$ otherwise. -/
def directEffectSpectrum (n : ℕ) (d : ℝ) : BooleanCube n → ℂ :=
  fun j ↦ if interactionDeg j = 1 then (d : ℂ) else 0

theorem directEffectSpectrum_def (n : ℕ) (d : ℝ) :
    directEffectSpectrum n d = fun j ↦ if interactionDeg j = 1 then (d : ℂ) else 0 := by rfl

@[simp, grind =]
theorem directEffectSpectrum_apply (n : ℕ) (d : ℝ) (j : BooleanCube n) :
    directEffectSpectrum n d j = if interactionDeg j = 1 then (d : ℂ) else 0 := by rfl

/-- Little-endian binary characterization of degree-$1$ indices (`Eq:DirectEffect_fhat=d`, L689):
$\deg(j) = 1$ iff the decimal value of $j$ under `lsbBinaryEquiv` is a power of $2$. (See also
`interactionDeg_eq_one_iff`, `filter_interactionDeg_eq_one`, and
`card_filter_interactionDeg_eq_one` in `BooleanCubeGroupedMoments`.) -/
theorem interactionDeg_eq_one_iff_lsbBinaryEquiv {n : ℕ} (j : BooleanCube n) :
    interactionDeg j = 1 ↔
      ∃ ℓ : Fin n, ((lsbBinaryEquiv n j : Fin (2 ^ n)) : ℕ) = 2 ^ (ℓ : ℕ) := by
  rw [interactionDeg_eq_one_iff]
  refine exists_congr fun ℓ ↦ ?_
  constructor
  · rintro rfl
    exact lsbBinaryEquiv_single ℓ
  · intro h
    apply (lsbBinaryEquiv n).injective
    exact Fin.ext (h.trans (lsbBinaryEquiv_single ℓ).symm)

theorem directEffectSpectrum_zero (n : ℕ) (d : ℝ) : directEffectSpectrum n d 0 = 0 := by
  simp [directEffectSpectrum_apply]

theorem directEffectSpectrum_single {n : ℕ} (d : ℝ) (ℓ : Fin n) :
    directEffectSpectrum n d (Pi.single ℓ (1 : ZMod 2)) = (d : ℂ) := by
  simp [directEffectSpectrum_apply]

theorem directEffectSpectrum_eq_zero_of_interactionDeg_ne_one {n : ℕ} (d : ℝ)
    {j : BooleanCube n} (hj : interactionDeg j ≠ 1) :
    directEffectSpectrum n d j = 0 := by
  simp [directEffectSpectrum_apply, hj]

theorem directEffectSpectrum_lsb_pow {n : ℕ} (d : ℝ) (ℓ : Fin n) :
    directEffectSpectrum n d
      ((lsbBinaryEquiv n).symm ⟨2 ^ (ℓ : ℕ), Nat.pow_lt_pow_right (by decide) ℓ.isLt⟩) =
        (d : ℂ) := by
  have hdeg : interactionDeg ((lsbBinaryEquiv n).symm
      ⟨2 ^ (ℓ : ℕ), Nat.pow_lt_pow_right (by decide) ℓ.isLt⟩) = 1 :=
    (interactionDeg_eq_one_iff_lsbBinaryEquiv _).mpr ⟨ℓ, by simp⟩
  simp [directEffectSpectrum_apply, hdeg]

theorem star_directEffectSpectrum_eq_self (n : ℕ) (d : ℝ) :
    star (directEffectSpectrum n d) = directEffectSpectrum n d := by
  ext j
  simp only [Pi.star_apply, directEffectSpectrum_apply]
  split_ifs <;> simp

/-- Primal Boolean-cube function $\boldsymbol{f} = \mathcal{F}^{-1}(\hat{\boldsymbol{f}})$
corresponding to $n$ independent binary factors with equal direct effect $d \in \mathbb{R}$. -/
noncomputable def directEffectFn (n : ℕ) (d : ℝ) : BooleanCube n → ℂ :=
  inverseDFT (directEffectSpectrum n d)

theorem directEffectFn_def (n : ℕ) (d : ℝ) :
    directEffectFn n d = inverseDFT (directEffectSpectrum n d) := by rfl

@[simp, grind =]
theorem directEffectFn_apply (n : ℕ) (d : ℝ) (i : BooleanCube n) :
    directEffectFn n d i = inverseDFT (directEffectSpectrum n d) i := by rfl

@[simp]
theorem forwardDFT_directEffectFn (n : ℕ) (d : ℝ) :
    forwardDFT (directEffectFn n d) = directEffectSpectrum n d :=
  forwardDFT_inverseDFT (directEffectSpectrum n d)

theorem isFourierPair_directEffectFn (n : ℕ) (d : ℝ) :
    IsFourierPair (directEffectFn n d) (directEffectSpectrum n d) :=
  (isFourierPair_iff _ _).mpr (forwardDFT_directEffectFn n d).symm

/-- `directEffectFn n d` is real-valued ($\overline{\boldsymbol{f}} = \boldsymbol{f}$). -/
theorem star_directEffectFn_eq_self (n : ℕ) (d : ℝ) :
    star (directEffectFn n d) = directEffectFn n d :=
  star_inverseDFT_eq_self_of_star_eq (star_directEffectSpectrum_eq_self n d)

private lemma single_injective (n : ℕ) :
    Function.Injective (fun ℓ : Fin n ↦ Pi.single ℓ (1 : ZMod 2)) := by
  intro ℓ₁ ℓ₂ heq
  by_contra hne
  have h1 := congr_fun heq ℓ₁
  simp [Pi.single_eq_of_ne hne] at h1

private lemma sylvesterHadamard_single (n : ℕ) (ℓ : Fin n) (i : BooleanCube n) :
    sylvesterHadamard n (Pi.single ℓ (1 : ZMod 2)) i = if i ℓ = 1 then -1 else 1 := by
  rw [sylvesterHadamard_apply, Finset.prod_eq_single ℓ]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro hm; exact absurd (Finset.mem_univ ℓ) hm

/-- Explicit primal formula for `directEffectFn`:
$f_i = \sum_{\ell=0}^{n-1} d \cdot (-1)^{i_\ell}$. -/
theorem directEffectFn_eq_sum (n : ℕ) (d : ℝ) (i : BooleanCube n) :
    directEffectFn n d i = ∑ ℓ : Fin n, ((d * (if i ℓ = 1 then -1 else 1) : ℝ) : ℂ) := by
  rw [directEffectFn_apply, inverseDFT_booleanCube_apply]
  let S₁ : Finset (BooleanCube n) := Finset.univ.filter fun j ↦ interactionDeg j = 1
  have hsub : S₁ ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [show S₁ = Finset.univ.image (fun ℓ : Fin n ↦ Pi.single ℓ (1 : ZMod 2)) from
      filter_interactionDeg_eq_one n, Finset.sum_image (fun a _ b _ h ↦ single_injective n h)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [sylvesterHadamard_single, directEffectSpectrum_single]
    push_cast
    ring
  · intro j _ hj
    have hne : interactionDeg j ≠ 1 := by simpa [S₁] using hj
    rw [directEffectSpectrum_eq_zero_of_interactionDeg_ne_one d hne, mul_zero]

/-- Degree formula for `directEffectFn`: $f_i = d \cdot (n - 2 \deg(i))$. -/
theorem directEffectFn_eq_ofReal_deg (n : ℕ) (d : ℝ) (i : BooleanCube n) :
    directEffectFn n d i = ((d * ((n : ℝ) - 2 * (interactionDeg i : ℝ)) : ℝ) : ℂ) := by
  rw [directEffectFn_eq_sum, ← Complex.ofReal_sum]
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  have hterm : ∀ ℓ : Fin n,
      (if i ℓ = 1 then (-1 : ℝ) else 1) = 1 - 2 * (if i ℓ = 1 then (1 : ℝ) else 0) :=
    fun ℓ ↦ by split_ifs <;> norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hset : lociEquiv n i = Finset.univ.filter fun ℓ ↦ i ℓ = 1 := by
    ext ℓ; simp [mem_lociEquiv]
  have hdeg : (∑ ℓ : Fin n, if i ℓ = 1 then (1 : ℝ) else 0) = (interactionDeg i : ℝ) := by
    rw [interactionDeg_def, hset, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> simp
  rw [hdeg]

end DirectEffectSpectrum

/-! ### Central Moments of `directEffectFn` (`Eq:var_binom`–`Eq:mu6_binom`) -/

section DirectEffectMoments

private def degOneSet (n : ℕ) : Finset (BooleanCube n) :=
  Finset.univ.filter fun j ↦ interactionDeg j = 1

private lemma zero_notMem_degOneSet (n : ℕ) : (0 : BooleanCube n) ∉ degOneSet n := by
  simp [degOneSet]

private lemma degOneSet_subset_nonDC (n : ℕ) : degOneSet n ⊆ nonDC n := by
  intro j hj
  rw [mem_nonDC]
  intro h0
  exact zero_notMem_degOneSet n (h0 ▸ hj)

private lemma card_degOneSet (n : ℕ) : (degOneSet n).card = n :=
  card_filter_interactionDeg_eq_one n

private lemma directEffectSpectrum_eq_ite_degOneSet (n : ℕ) (d : ℝ) (j : BooleanCube n) :
    directEffectSpectrum n d j = if j ∈ degOneSet n then (d : ℂ) else 0 := by
  simp [directEffectSpectrum_apply, degOneSet]

private lemma sum_ne_zero_of_strict_deg_one {n k : ℕ} (hk : 0 < k)
    {t : Fin k → BooleanCube n} (ht : t ∈ strictNonDCTuples n k)
    (hdeg : ∀ i, interactionDeg (t i) = 1) : ∑ i : Fin k, t i ≠ 0 := by
  have hinj : Function.Injective t := ((mem_strictNonDCTuples t).mp ht).2.injective
  choose ℓ hℓ using fun i ↦ (interactionDeg_eq_one_iff (t i)).mp (hdeg i)
  have hℓ_inj : Function.Injective ℓ := fun a b hab ↦ hinj (by rw [hℓ a, hℓ b, hab])
  let i₀ : Fin k := ⟨0, hk⟩
  have hfilt : (Finset.univ.filter fun q : Fin k ↦ ℓ i₀ ∈ lociEquiv n (t q)) = {i₀} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hℓ q,
      lociEquiv_single]
    exact ⟨fun h ↦ hℓ_inj h.symm, fun h ↦ h ▸ rfl⟩
  have hmem : ℓ i₀ ∈ lociEquiv n (∑ q : Fin k, t q) := by
    rw [mem_lociEquiv_sum_iff, hfilt, Finset.card_singleton]
    exact odd_one
  intro h0
  rw [h0, lociEquiv_zero] at hmem
  simp at hmem

private lemma prod_directEffectSpectrum_eq_zero_of_annih {n k : ℕ} (hk : 0 < k) (d : ℝ)
    {t : Fin k → BooleanCube n} (ht : t ∈ annihStrictTuples n k) :
    ∏ i : Fin k, directEffectSpectrum n d (t i) = 0 := by
  have ht' := (mem_annihStrictTuples t).mp ht
  have hst : t ∈ strictNonDCTuples n k := (mem_strictNonDCTuples t).mpr ⟨ht'.1, ht'.2.1⟩
  by_contra hprod
  have hdeg : ∀ i : Fin k, interactionDeg (t i) = 1 := fun i ↦ by
    by_contra hne
    exact hprod (Finset.prod_eq_zero (Finset.mem_univ i)
      (directEffectSpectrum_eq_zero_of_interactionDeg_ne_one d hne))
  exact sum_ne_zero_of_strict_deg_one hk hst hdeg ht'.2.2

private lemma sum_strictNonDCTuples_prod_sq_directEffect (n k : ℕ) (d : ℝ) :
    (∑ t ∈ strictNonDCTuples n k, ∏ i : Fin k, directEffectSpectrum n d (t i) ^ 2) =
      (Nat.choose n k : ℂ) * (d : ℂ) ^ (2 * k) := by
  have hterm : ∀ t ∈ strictNonDCTuples n k,
      (∏ i : Fin k, directEffectSpectrum n d (t i) ^ 2) =
        if ∀ i : Fin k, t i ∈ degOneSet n then (d : ℂ) ^ (2 * k) else 0 := fun t _ ↦ by
    split_ifs with hall
    · have h1 : ∀ i : Fin k, directEffectSpectrum n d (t i) ^ 2 = (d : ℂ) ^ 2 := fun i ↦ by
        rw [directEffectSpectrum_eq_ite_degOneSet,
          ite_eq_left_iff.mpr (fun hn ↦ absurd (hall i) hn)]
      rw [Finset.prod_congr rfl fun i _ ↦ h1 i, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul]
    · have hex : ∃ i : Fin k, t i ∉ degOneSet n := by
        by_contra hno
        exact hall fun i ↦ by by_contra hi; exact hno ⟨i, hi⟩
      rcases hex with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [directEffectSpectrum_eq_ite_degOneSet, ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
        sq_eq_zero_iff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, card_strictNonDCTuples_subset (degOneSet n)
      (zero_notMem_degOneSet n), card_degOneSet]

private lemma sum_strictNonDCTuples_two_sq_directEffect (n : ℕ) (d : ℝ) :
    (∑ t ∈ strictNonDCTuples n 2,
        directEffectSpectrum n d (t 0) ^ 2 * directEffectSpectrum n d (t 1) ^ 2) =
      (Nat.choose n 2 : ℂ) * (d : ℂ) ^ 4 := by
  have h := sum_strictNonDCTuples_prod_sq_directEffect n 2 d
  simpa [Fin.prod_univ_two] using h

private lemma sum_strictNonDCTuples_three_sq_directEffect (n : ℕ) (d : ℝ) :
    (∑ t ∈ strictNonDCTuples n 3,
        directEffectSpectrum n d (t 0) ^ 2 * directEffectSpectrum n d (t 1) ^ 2 *
          directEffectSpectrum n d (t 2) ^ 2) =
      (Nat.choose n 3 : ℂ) * (d : ℂ) ^ 6 := by
  have h := sum_strictNonDCTuples_prod_sq_directEffect n 3 d
  simpa [Fin.prod_univ_three, mul_assoc] using h

private lemma choose_two_cast (n : ℕ) :
    2 * (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 2
  have h' : (n.descFactorial 2 : ℝ) = (Nat.factorial 2 : ℝ) * (Nat.choose n 2 : ℝ) := by
    exact_mod_cast h
  rw [descFactorial_cast_two] at h'
  norm_num at h'
  linarith

private lemma choose_three_cast (n : ℕ) :
    6 * (Nat.choose n 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  have h' : (n.descFactorial 3 : ℝ) = (Nat.factorial 3 : ℝ) * (Nat.choose n 3 : ℝ) := by
    exact_mod_cast h
  rw [descFactorial_cast_three] at h'
  norm_num at h'
  linarith

/-- Footnote 11 specialization to `directEffectFn`: since `directEffectSpectrum` is supported on
degree-$1$ (odd) indices, the mean and all odd-order raw and central moments vanish. -/
theorem odd_moments_zero_directEffectFn (n : ℕ) (d : ℝ) :
    mean (directEffectFn n d) = 0 ∧
      ∀ m : ℕ, Odd m →
        rawMoment m (directEffectFn n d) = 0 ∧ centralMoment m (directEffectFn n d) = 0 := by
  refine odd_moments_zero_of_odd_interactionDeg (directEffectFn n d) fun j hj ↦ ?_
  rw [forwardDFT_directEffectFn, directEffectSpectrum_apply] at hj
  by_cases h1 : interactionDeg j = 1
  · rw [h1]; exact odd_one
  · simp [h1] at hj

/-- Mean of `directEffectFn`: $\mu(\boldsymbol{f}) = 0$. -/
theorem mean_directEffectFn (n : ℕ) (d : ℝ) : mean (directEffectFn n d) = 0 :=
  (odd_moments_zero_directEffectFn n d).1

/-- Second central moment of `directEffectFn` (`Eq:var_binom`): $\mu_2 = n d^2$. -/
theorem centralMoment_two_directEffectFn (n : ℕ) (d : ℝ) :
    centralMoment 2 (directEffectFn n d) = (((n : ℝ) * d ^ 2 : ℝ) : ℂ) := by
  rw [(isFourierPair_directEffectFn n d).centralMoment_two_booleanCube]
  have hcongr : (∑ j ∈ nonDC n, directEffectSpectrum n d j ^ 2) =
      ∑ j ∈ nonDC n, if j ∈ degOneSet n then (d : ℂ) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [directEffectSpectrum_eq_ite_degOneSet]
    split_ifs <;> norm_num
  rw [hcongr, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (degOneSet_subset_nonDC n),
    Finset.sum_const, card_degOneSet, nsmul_eq_mul]
  push_cast
  ring

/-- Variance of `directEffectFn` (`Eq:var_binom`, L697): $\sigma^2 = n d^2$. -/
theorem variance_directEffectFn (n : ℕ) (d : ℝ) :
    variance (directEffectFn n d) = (n : ℝ) * d ^ 2 := by
  apply Complex.ofReal_inj.mp
  rw [← centralMoment_two_eq_variance_of_star_eq (star_directEffectFn_eq_self n d),
    centralMoment_two_directEffectFn]

/-- Standard deviation of `directEffectFn`: $\sigma = \sqrt{n d^2}$. -/
theorem stdDev_directEffectFn (n : ℕ) (d : ℝ) :
    stdDev (directEffectFn n d) = Real.sqrt ((n : ℝ) * d ^ 2) := by
  rw [stdDev_def, variance_directEffectFn]

/-- Positivity guard for Table 2 standardized moments: for $n > 0$ and $d \neq 0$,
$\sigma(\boldsymbol{f}) > 0$. -/
theorem stdDev_directEffectFn_pos {n : ℕ} {d : ℝ} (hn : 0 < n) (hd : d ≠ 0) :
    0 < stdDev (directEffectFn n d) := by
  rw [stdDev_directEffectFn, Real.sqrt_pos]
  exact mul_pos (Nat.cast_pos.mpr hn) (sq_pos_of_ne_zero hd)

/-- Third central moment of `directEffectFn` (`Eq:mu3_binom`, L701): $\mu_3 = 0$, derived from
`centralMoment_three_booleanCube` via non-annihilation of distinct degree-$1$ indices. -/
theorem centralMoment_three_directEffectFn (n : ℕ) (d : ℝ) :
    centralMoment 3 (directEffectFn n d) = 0 := by
  rw [(isFourierPair_directEffectFn n d).centralMoment_three_booleanCube]
  suffices h : (∑ t ∈ annihStrictTuples n 3,
      directEffectSpectrum n d (t 0) * directEffectSpectrum n d (t 1) *
        directEffectSpectrum n d (t 2)) = 0 by rw [h, mul_zero]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have hp := prod_directEffectSpectrum_eq_zero_of_annih (by decide : 0 < 3) d ht
  simpa [Fin.prod_univ_three, mul_assoc] using hp

/-- Intermediate fourth central moment step (L707):
$\mu_4 = (n d^2)^2 + 4 \binom{n}{2} d^4$. -/
theorem centralMoment_four_directEffectFn_intermediate (n : ℕ) (d : ℝ) :
    centralMoment 4 (directEffectFn n d) =
      (((n : ℝ) * d ^ 2 : ℝ) : ℂ) ^ 2 + 4 * (Nat.choose n 2 : ℂ) * (d : ℂ) ^ 4 := by
  rw [(isFourierPair_directEffectFn n d).centralMoment_four_eq_mu2_sq_add,
    centralMoment_two_directEffectFn, sum_strictNonDCTuples_two_sq_directEffect]
  have h4 : (∑ t ∈ annihStrictTuples n 4,
      directEffectSpectrum n d (t 0) * directEffectSpectrum n d (t 1) *
        directEffectSpectrum n d (t 2) * directEffectSpectrum n d (t 3)) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hp := prod_directEffectSpectrum_eq_zero_of_annih (by decide : 0 < 4) d ht
    simpa [Fin.prod_univ_four, mul_assoc] using hp
  rw [h4, mul_zero, add_zero]
  ring

/-- Fourth central moment of `directEffectFn` (`Eq:mu4_binom`, L707):
$\mu_4 = (3 n^2 - 2 n) d^4$. -/
theorem centralMoment_four_directEffectFn (n : ℕ) (d : ℝ) :
    centralMoment 4 (directEffectFn n d) =
      (((3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) * d ^ 4 : ℝ) : ℂ) := by
  rw [centralMoment_four_directEffectFn_intermediate]
  have hc := congrArg (Complex.ofReal) (choose_two_cast n)
  push_cast at hc ⊢
  linear_combination 2 * (d : ℂ) ^ 4 * hc

/-- Fifth central moment of `directEffectFn` (`Eq:mu5_binom`, L712): $\mu_5 = 0$, derived from
`centralMoment_five_booleanCube` via non-annihilation of distinct degree-$1$ indices. -/
theorem centralMoment_five_directEffectFn (n : ℕ) (d : ℝ) :
    centralMoment 5 (directEffectFn n d) = 0 := by
  rw [(isFourierPair_directEffectFn n d).centralMoment_five_booleanCube]
  have h3 : ∀ t ∈ annihStrictTuples n 3,
      directEffectSpectrum n d (t 0) * directEffectSpectrum n d (t 1) *
        directEffectSpectrum n d (t 2) = 0 := fun t ht ↦ by
    have hp := prod_directEffectSpectrum_eq_zero_of_annih (by decide : 0 < 3) d ht
    simpa [Fin.prod_univ_three, mul_assoc] using hp
  have hs1 : (∑ t ∈ annihStrictTuples n 3, ∑ q ∈ Finset.univ.image t,
      directEffectSpectrum n d (t 0) * directEffectSpectrum n d (t 1) *
        directEffectSpectrum n d (t 2) * directEffectSpectrum n d q ^ 2) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun q _ ↦ by rw [h3 t ht, zero_mul]
  have hs2 : (∑ t ∈ annihStrictTuples n 3, ∑ q ∈ nonDC n \ Finset.univ.image t,
      directEffectSpectrum n d (t 0) * directEffectSpectrum n d (t 1) *
        directEffectSpectrum n d (t 2) * directEffectSpectrum n d q ^ 2) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun q _ ↦ by rw [h3 t ht, zero_mul]
  have hs3 : (∑ t ∈ annihStrictTuples n 5, ∏ i : Fin 5, directEffectSpectrum n d (t i)) = 0 :=
    Finset.sum_eq_zero fun t ht ↦
      prod_directEffectSpectrum_eq_zero_of_annih (by decide : 0 < 5) d ht
  rw [hs1, hs2, hs3]
  ring

/-- Intermediate sixth central moment step (L720), derived from the sharp
`centralMoment_six_booleanCube` via Remark 6 (`centralMoment_six_eq_mu2_cube_add`):
$\mu_6 = (n d^2)^3 + 24 \binom{n}{2} d^6 + 84 \binom{n}{3} d^6$. -/
theorem centralMoment_six_directEffectFn_intermediate (n : ℕ) (d : ℝ) :
    centralMoment 6 (directEffectFn n d) =
      (((n : ℝ) * d ^ 2 : ℝ) : ℂ) ^ 3 +
        24 * (Nat.choose n 2 : ℂ) * (d : ℂ) ^ 6 +
        84 * (Nat.choose n 3 : ℂ) * (d : ℂ) ^ 6 := by
  rw [(isFourierPair_directEffectFn n d).centralMoment_six_eq_mu2_cube_add,
    centralMoment_two_directEffectFn, sum_strictNonDCTuples_three_sq_directEffect]
  have hp2 :
      (∑ t ∈ strictNonDCTuples n 2, ∑ p ∈ Finset.univ.image t,
        directEffectSpectrum n d (t 0) ^ 2 * directEffectSpectrum n d (t 1) ^ 2 *
          directEffectSpectrum n d p ^ 2) =
        2 * ((Nat.choose n 2 : ℂ) * (d : ℂ) ^ 6) := by
    have hinner : ∀ t ∈ strictNonDCTuples n 2,
        (∑ p ∈ Finset.univ.image t,
          directEffectSpectrum n d (t 0) ^ 2 * directEffectSpectrum n d (t 1) ^ 2 *
            directEffectSpectrum n d p ^ 2) =
          2 * (directEffectSpectrum n d (t 0) ^ 2 * directEffectSpectrum n d (t 1) ^ 2 *
            (d : ℂ) ^ 2) := fun t ht ↦ by
      rw [sum_image_strictNonDCTuples_two ht]
      rw [directEffectSpectrum_eq_ite_degOneSet, directEffectSpectrum_eq_ite_degOneSet]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_strictNonDCTuples_two_sq_directEffect]
    ring
  have h4 : ∀ t ∈ annihStrictTuples n 4,
      directEffectSpectrum n d (t 0) * directEffectSpectrum n d (t 1) *
        directEffectSpectrum n d (t 2) * directEffectSpectrum n d (t 3) = 0 := fun t ht ↦ by
    have hp := prod_directEffectSpectrum_eq_zero_of_annih (by decide : 0 < 4) d ht
    simpa [Fin.prod_univ_four, mul_assoc] using hp
  have hs4a : (∑ t ∈ annihStrictTuples n 4, ∑ r ∈ Finset.univ.image t,
      directEffectSpectrum n d (t 0) * directEffectSpectrum n d (t 1) *
        directEffectSpectrum n d (t 2) * directEffectSpectrum n d (t 3) *
        directEffectSpectrum n d r ^ 2) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun r _ ↦ by rw [h4 t ht, zero_mul]
  have hs4b : (∑ t ∈ annihStrictTuples n 4, ∑ r ∈ nonDC n \ Finset.univ.image t,
      directEffectSpectrum n d (t 0) * directEffectSpectrum n d (t 1) *
        directEffectSpectrum n d (t 2) * directEffectSpectrum n d (t 3) *
        directEffectSpectrum n d r ^ 2) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun r _ ↦ by rw [h4 t ht, zero_mul]
  have hs6 : (∑ t ∈ annihStrictTuples n 6, ∏ i : Fin 6, directEffectSpectrum n d (t i)) = 0 :=
    Finset.sum_eq_zero fun t ht ↦
      prod_directEffectSpectrum_eq_zero_of_annih (by decide : 0 < 6) d ht
  rw [hp2, hs4a, hs4b, hs6]
  ring

/-- Sixth central moment of `directEffectFn` (`Eq:mu6_binom`, L721):
$\mu_6 = (15 n^3 - 30 n^2 + 16 n) d^6$. -/
theorem centralMoment_six_directEffectFn (n : ℕ) (d : ℝ) :
    centralMoment 6 (directEffectFn n d) =
      (((15 * (n : ℝ) ^ 3 - 30 * (n : ℝ) ^ 2 + 16 * (n : ℝ)) * d ^ 6 : ℝ) : ℂ) := by
  rw [centralMoment_six_directEffectFn_intermediate]
  have hc2 := congrArg (Complex.ofReal) (choose_two_cast n)
  have hc3 := congrArg (Complex.ofReal) (choose_three_cast n)
  push_cast at hc2 hc3 ⊢
  linear_combination 12 * (d : ℂ) ^ 6 * hc2 + 14 * (d : ℂ) ^ 6 * hc3

/-- Exact discrepancy between the literal `90 ∑_{p ≠ l < m}` formula repeated at line 718 of
`Eq:mu6_binom` and the true sixth central moment `centralMoment 6 (directEffectFn n d)`:
`eqMu6LiteralRHS (directEffectSpectrum n d) - centralMoment 6 (directEffectFn n d) =
180 * Nat.choose n 3 * d^6`. -/
theorem eqMu6LiteralRHS_directEffectSpectrum_sub (n : ℕ) (d : ℝ) :
    eqMu6LiteralRHS (directEffectSpectrum n d) - centralMoment 6 (directEffectFn n d) =
      ((180 * (Nat.choose n 3 : ℝ) * d ^ 6 : ℝ) : ℂ) := by
  rw [eqMu6LiteralRHS_sub_centralMoment_six (isFourierPair_directEffectFn n d),
    sum_strictNonDCTuples_three_sq_directEffect]
  push_cast
  ring

/-- Counterexample witness at $n = 3, d = 1$ linking `Eq:mu6_binom` line 718 directly to
`eq_mu6_z2n_literal_counterexample`: the literal $90 \sum_{p \neq l < m}$ expression gives
$363 \ne 183 = \mu_6$. -/
theorem eq_mu6_binom_literal_mismatch :
    centralMoment 6 (directEffectFn 3 1) = 183 ∧
      eqMu6LiteralRHS (directEffectSpectrum 3 1) = 363 ∧
      centralMoment 6 (directEffectFn 3 1) ≠ eqMu6LiteralRHS (directEffectSpectrum 3 1) := by
  have hspec : directEffectSpectrum 3 1 =
      fun j : BooleanCube 3 ↦ if interactionDeg j = 1 then (1 : ℂ) else 0 := by
    funext j; simp [directEffectSpectrum_apply]
  have hfn : directEffectFn 3 1 =
      inverseDFT (fun j : BooleanCube 3 ↦ if interactionDeg j = 1 then (1 : ℂ) else 0) := by
    rw [directEffectFn_def, hspec]
  rcases eq_mu6_z2n_literal_counterexample with ⟨_, _, h183, h363, hne⟩
  exact ⟨hfn ▸ h183, hspec ▸ h363, hfn ▸ hspec ▸ hne⟩

end DirectEffectMoments

/-! ### Comparison at $d = 1/2$ and Table 2 Standardized Moments (`Tab:StandMoments BinomDist`) -/

section ComparisonAndTable2

/-- Pointwise evaluation of `directEffectFn n (1 / 2)` as the centered binomial count
$n/2 - \deg(i)$. -/
theorem directEffectFn_half_apply (n : ℕ) (i : BooleanCube n) :
    directEffectFn n (1 / 2) i = (((n : ℝ) / 2 - (interactionDeg i : ℝ) : ℝ) : ℂ) := by
  rw [directEffectFn_eq_ofReal_deg]
  congr 1
  ring

/-- Complementing all bits via `i + (fun _ ↦ 1)` identifies `directEffectFn n (1 / 2)` directly
with the centered binomial deviation `deg(i) - n * (1/2)`. -/
theorem directEffectFn_half_flip_apply (n : ℕ) (i : BooleanCube n) :
    directEffectFn n (1 / 2) (i + fun _ ↦ 1) =
      (((interactionDeg i : ℝ) - (n : ℝ) * (fairCoinProb : ℝ) : ℝ) : ℂ) := by
  rw [directEffectFn_half_apply, fairCoinProb_coe]
  have hdeg : interactionDeg (i + fun _ ↦ (1 : ZMod 2)) = n - interactionDeg i := by
    have hcomp : lociEquiv n (i + fun _ ↦ 1) = Finset.univ \ lociEquiv n i := by
      ext ℓ
      simp only [mem_lociEquiv, multiFactorGroup_add_apply, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      have hbit : i ℓ = 0 ∨ i ℓ = 1 := by
        generalize hx : i ℓ = x
        fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
      rcases hbit with hi | hi <;> simp [hi]
    rw [interactionDeg_def, interactionDeg_def, hcomp,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hle : interactionDeg i ≤ n := interactionDeg_le i
  rw [hdeg, Nat.cast_sub hle]
  congr 1
  ring

/-- All-order bridge at $d = 1/2$ (Section 4.3, line 724): every central moment of
`directEffectFn n (1 / 2)` on `BooleanCube n` coincides with the corresponding central moment of
`ProbabilityTheory.binomial n fairCoinProb`. -/
theorem centralMoment_directEffectFn_half_eq_binomCentralMoment (m n : ℕ) :
    centralMoment m (directEffectFn n (1 / 2)) = (binomCentralMoment m n fairCoinProb : ℂ) := by
  rw [centralMoment_def, mean_directEffectFn, binomCentralMoment_eq_sum, fairCoinProb_coe,
    card_booleanCube]
  simp_rw [sub_zero]
  let flip : BooleanCube n ≃ BooleanCube n := Equiv.addRight (fun _ ↦ (1 : ZMod 2))
  have hsum_cube :
      (∑ i : BooleanCube n, directEffectFn n (1 / 2) i ^ m) =
        ∑ i : BooleanCube n,
          ((((interactionDeg i : ℝ) - (n : ℝ) * (1 / 2 : ℝ)) ^ m : ℝ) : ℂ) := by
    rw [← Equiv.sum_comp flip]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change directEffectFn n (1 / 2) (i + fun _ ↦ 1) ^ m = _
    rw [directEffectFn_half_flip_apply, fairCoinProb_coe, ← Complex.ofReal_pow]
  have hsum_deg :
      (∑ i : BooleanCube n, ((interactionDeg i : ℝ) - (n : ℝ) * (1 / 2 : ℝ)) ^ m) =
        ∑ k ∈ Finset.Iic n,
          (n.choose k : ℝ) * ((k : ℝ) - (n : ℝ) * (1 / 2 : ℝ)) ^ m := by
    rw [← Equiv.sum_comp (lociEquiv n).symm]
    have hcard_eq :
        (∑ S : Finset (Fin n), ((S.card : ℝ) - (n : ℝ) * (1 / 2 : ℝ)) ^ m) =
          ∑ k ∈ Finset.Iic n,
            (n.choose k : ℝ) * ((k : ℝ) - (n : ℝ) * (1 / 2 : ℝ)) ^ m := by
      have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))), S.card ∈ Finset.Iic n :=
        fun S _ ↦ Finset.mem_Iic.mpr (by simpa using S.card_le_univ)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfilt : Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = k) =
          (Finset.univ : Finset (Fin n)).powersetCard k := by
        ext S; simp [Finset.mem_powersetCard]
      have hcongr : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = k),
          ((S.card : ℝ) - (n : ℝ) * (1 / 2 : ℝ)) ^ m) =
          ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = k),
            ((k : ℝ) - (n : ℝ) * (1 / 2 : ℝ)) ^ m :=
        Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
      rw [hcongr, Finset.sum_const, hfilt, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    refine (Finset.sum_congr rfl fun S _ ↦ ?_).trans hcard_eq
    simp [interactionDeg_def]
  rw [hsum_cube, ← Complex.ofReal_sum, hsum_deg, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Finset.mem_Iic.mp hk
  have hpow : (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ)) ^ (n - k) = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hkn, one_div,
      inv_pow, Nat.cast_pow, Nat.cast_ofNat]
  calc (((2 ^ n : ℕ) : ℝ)⁻¹ * ((n.choose k : ℝ) * ((k : ℝ) - (n : ℝ) * (1 / 2 : ℝ)) ^ m))
      = (n.choose k : ℝ) * ((2 ^ n : ℕ) : ℝ)⁻¹ * ((k : ℝ) - (n : ℝ) * (1 / 2 : ℝ)) ^ m := by ring
    _ = (n.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ)) ^ (n - k) *
          ((k : ℝ) - (n : ℝ) * (1 / 2 : ℝ)) ^ m := by rw [← hpow]; ring

/-- Comparison at $d = 1/2$ (`Eq:var_binom` vs Table 1): variance agrees with
`binomCentralMoment 2 n fairCoinProb`. -/
theorem variance_directEffectFn_half_eq_binomCentralMoment_two (n : ℕ) :
    variance (directEffectFn n (1 / 2)) = binomCentralMoment 2 n fairCoinProb := by
  rw [variance_directEffectFn, binomCentralMoment_two_fairCoin]
  ring

/-- Comparison at $d = 1/2$ for $m = 2$. -/
theorem centralMoment_two_directEffectFn_half_eq (n : ℕ) :
    centralMoment 2 (directEffectFn n (1 / 2)) = (binomCentralMoment 2 n fairCoinProb : ℂ) :=
  centralMoment_directEffectFn_half_eq_binomCentralMoment 2 n

/-- Comparison at $d = 1/2$ for $m = 3$. -/
theorem centralMoment_three_directEffectFn_half_eq (n : ℕ) :
    centralMoment 3 (directEffectFn n (1 / 2)) = (binomCentralMoment 3 n fairCoinProb : ℂ) :=
  centralMoment_directEffectFn_half_eq_binomCentralMoment 3 n

/-- Comparison at $d = 1/2$ for $m = 4$. -/
theorem centralMoment_four_directEffectFn_half_eq (n : ℕ) :
    centralMoment 4 (directEffectFn n (1 / 2)) = (binomCentralMoment 4 n fairCoinProb : ℂ) :=
  centralMoment_directEffectFn_half_eq_binomCentralMoment 4 n

/-- Comparison at $d = 1/2$ for $m = 5$. -/
theorem centralMoment_five_directEffectFn_half_eq (n : ℕ) :
    centralMoment 5 (directEffectFn n (1 / 2)) = (binomCentralMoment 5 n fairCoinProb : ℂ) :=
  centralMoment_directEffectFn_half_eq_binomCentralMoment 5 n

/-- Comparison at $d = 1/2$ for $m = 6$. -/
theorem centralMoment_six_directEffectFn_half_eq (n : ℕ) :
    centralMoment 6 (directEffectFn n (1 / 2)) = (binomCentralMoment 6 n fairCoinProb : ℂ) :=
  centralMoment_directEffectFn_half_eq_binomCentralMoment 6 n

/-- Table 2 skewness (`Tab:StandMoments BinomDist`, L733): for $n > 0$ and $d \neq 0$,
$\gamma = \mu_3 / \sigma^3 = 0$. -/
theorem skewness_directEffectFn {n : ℕ} {d : ℝ} (hn : 0 < n) (hd : d ≠ 0) :
    skewness (directEffectFn n d) = 0 := by
  have hσ_ne : (stdDev (directEffectFn n d) : ℂ) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (stdDev_directEffectFn_pos hn hd).ne')
  rw [skewness_def, centralMoment_three_directEffectFn, div_eq_iff hσ_ne, zero_mul]

/-- Table 2 Pearson kurtosis (`Tab:StandMoments BinomDist`, L734): for $n > 0$ and $d \neq 0$,
$\kappa = \mu_4 / \sigma^4 = 3 - 2/n$. -/
theorem kurtosis_directEffectFn {n : ℕ} {d : ℝ} (hn : 0 < n) (hd : d ≠ 0) :
    kurtosis (directEffectFn n d) = 3 - 2 / (n : ℂ) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hσ4 : (stdDev (directEffectFn n d) : ℂ) ^ 4 = ((n : ℂ) * (d : ℂ) ^ 2) ^ 2 := by
    calc (stdDev (directEffectFn n d) : ℂ) ^ 4
        = ((stdDev (directEffectFn n d) ^ 2 : ℝ) : ℂ) ^ 2 := by push_cast; ring
      _ = ((variance (directEffectFn n d) : ℝ) : ℂ) ^ 2 := by rw [stdDev_sq]
      _ = ((n : ℂ) * (d : ℂ) ^ 2) ^ 2 := by
          rw [variance_directEffectFn]; push_cast; rfl
  rw [kurtosis_def, centralMoment_four_directEffectFn, hσ4]
  push_cast
  field_simp [hnC, hdC]

/-- Table 2 hyperskewness (`Tab:StandMoments BinomDist`, L735): for $n > 0$ and $d \neq 0$,
$\gamma_5 = \mu_5 / \sigma^5 = 0$. -/
theorem hyperskewness_directEffectFn {n : ℕ} {d : ℝ} (hn : 0 < n) (hd : d ≠ 0) :
    hyperskewness (directEffectFn n d) = 0 := by
  have hσ_ne : (stdDev (directEffectFn n d) : ℂ) ^ 5 ≠ 0 :=
    pow_ne_zero 5 (Complex.ofReal_ne_zero.mpr (stdDev_directEffectFn_pos hn hd).ne')
  rw [hyperskewness_def, centralMoment_five_directEffectFn, div_eq_iff hσ_ne, zero_mul]

/-- Table 2 hyperkurtosis (`Tab:StandMoments BinomDist`, L736): for $n > 0$ and $d \neq 0$,
$\kappa_6 = \mu_6 / \sigma^6 = 15 - 30/n + 16/n^2$. -/
theorem hyperkurtosis_directEffectFn {n : ℕ} {d : ℝ} (hn : 0 < n) (hd : d ≠ 0) :
    hyperkurtosis (directEffectFn n d) = 15 - 30 / (n : ℂ) + 16 / (n : ℂ) ^ 2 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hσ6 : (stdDev (directEffectFn n d) : ℂ) ^ 6 = ((n : ℂ) * (d : ℂ) ^ 2) ^ 3 := by
    calc (stdDev (directEffectFn n d) : ℂ) ^ 6
        = ((stdDev (directEffectFn n d) ^ 2 : ℝ) : ℂ) ^ 3 := by push_cast; ring
      _ = ((variance (directEffectFn n d) : ℝ) : ℂ) ^ 3 := by rw [stdDev_sq]
      _ = ((n : ℂ) * (d : ℂ) ^ 2) ^ 3 := by
          rw [variance_directEffectFn]; push_cast; rfl
  rw [hyperkurtosis_def, centralMoment_six_directEffectFn, hσ6]
  push_cast
  field_simp [hnC, hdC]

end ComparisonAndTable2

end Papers.arxiv_2605_02248
