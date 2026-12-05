module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Atreya Vedantam and Radha Krishna Ganti, "Characterization of Blind Code Rate Recovery in Linear
Block Codes", arXiv:2603.02031 (v1), https://arxiv.org/abs/2603.02031. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2603_02031.ChannelModel
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Probability.GeneratingFunction

/-!
# Column Error Metric, Truncated Binomial Conditional Expectation, and Message Count

This module formalizes the Binomial CDF identity, the truncated-binomial unreliable-bit law on the
product BPSK-AWGN channel, the conditional expected number of bit errors per suitable codeword,
Theorem 2 part (2) for the expected number of columns with at least one bit error `E[C]`
(`\eqref{ec}` and `\eqref{ecapprox}`), the negative-binomial message count `E[M]`
(`\eqref{expmsgs}`), the decomposition of `E[C]` into ambient and algorithmic error
(`\eqref{contours}`), and the bias-corrected code-rate identity (`\eqref{cresttheory}`) from
Vedantam and Ganti, *Characterization of Blind Code Rate Recovery in Linear Block Codes*
(`arXiv:2603.02031v1`).

## Main declarations

- `Papers.arxiv_2603_02031.binomCdf`, `Papers.arxiv_2603_02031.sum_mul_choose_mul_pow`,
  `Papers.arxiv_2603_02031.sum_sub_mul_choose_mul_pow`: Binomial CDF `F(k; n, p)` and its shifted
  first-moment identities.
- `Papers.arxiv_2603_02031.unreliableBitCount`,
  `Papers.arxiv_2603_02031.measureReal_unreliableBitCount_eq`,
  `Papers.arxiv_2603_02031.measureReal_unreliableBitCount_le_eq`: exact Binomial and truncated
  Binomial distribution of the number of unreliable bits `K` across a product AWGN codeword.
- `Papers.arxiv_2603_02031.condExpectedCodewordErrors`,
  `Papers.arxiv_2603_02031.condExpectedCodewordErrors_eq`,
  `Papers.arxiv_2603_02031.condExpectedCodewordErrors_eq_leading_add_rem`: exact conditional
  expectation `E[E | K ≤ t₂]` and its leading plus repaired-remainder decomposition.
- `Papers.arxiv_2603_02031.expectedErrorColsExact`, `Papers.arxiv_2603_02031.expectedErrorCols`,
  `Papers.arxiv_2603_02031.expectedErrorColsLinear`,
  `Papers.arxiv_2603_02031.expectedErrorCols_sub_linear_bounds`: exact, theoretical, and
  linearized expected number of erroneous columns with non-asymptotic remainder bound.
- `Papers.arxiv_2603_02031.integral_negativeBinomialMeasure_eq`,
  `Papers.arxiv_2603_02031.expectedTotalMsgs_eq_add_integral_negativeBinomial`: negative binomial
  expected codeword count `E[M] = M_s / F(t₂; n, p_u)` via
  `TauCeti.Probability.negativeBinomialMeasure`.
- `Papers.arxiv_2603_02031.ambientError`, `Papers.arxiv_2603_02031.algorithmicErrorFactor`,
  `Papers.arxiv_2603_02031.algorithmicErrorFactor_eq_of_binomCdf_eq`,
  `Papers.arxiv_2603_02031.codeRate_le_corrected_of_rank_excess`: ambient vs. algorithmic error
  factorization, fixed-budget contour reduction, and code-rate bias-correction bound.

## Source correspondence

- `withappendices.tex`: Section IV (Analysis, lines 196–265;
  Theorem 2 part (2) `\eqref{ec}`, `\eqref{ecapprox}`, `\eqref{expmsgs}`, `\eqref{contours}`,
  `\eqref{cresttheory}`) and Appendix B (Proof of Theorem 2, lines 343–412).

## Formalization notes

- Appendix B (line 393) writes the split remainder term as
  `C(n - 1, t₂) p_u^{t₂} (1 - p_u)^{1 - t₂}` with exponent `1 - t₂` instead of `n - 1 - t₂`;
  `condExpectedCodewordErrors_eq_leading_add_rem` proves the exact identity with exponent
  `n - 1 - t₂`.
- Section III Step 3 (line 143) filters suitable vectors by `j_i < t₂`, whereas Theorem 2 and
  Appendix B define the truncated Binomial law via `K ≤ t₂`.
-/

@[expose] public section

namespace Papers.arxiv_2603_02031

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-! ### Binomial cumulative distribution function and moment identities -/

/-- Binomial cumulative distribution function
`F(k; n, p) = ∑ i ∈ Finset.range (k + 1), C(n, i) p^i (1 - p)^(n - i)`. -/
def binomCdf (k n : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i)

/-- Definitional expansion of `Papers.arxiv_2603_02031.binomCdf`. -/
theorem binomCdf_def (k n : ℕ) (p : ℝ) :
    binomCdf k n p =
      ∑ i ∈ Finset.range (k + 1), (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i) :=
  rfl

/-- At `k = 0`, `binomCdf 0 n p = (1 - p) ^ n`. -/
@[simp]
theorem binomCdf_zero (n : ℕ) (p : ℝ) : binomCdf 0 n p = (1 - p) ^ n := by
  simp [binomCdf_def]

/-- Step identity for `binomCdf` when incrementing `k`. -/
theorem binomCdf_succ (k n : ℕ) (p : ℝ) :
    binomCdf (k + 1) n p =
      binomCdf k n p + (Nat.choose n (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)) := by
  rw [binomCdf_def, Finset.sum_range_succ, binomCdf_def]

/-- For `n ≤ k`, the Binomial CDF saturates at `1`. -/
theorem binomCdf_eq_one_of_le {k n : ℕ} (hnk : n ≤ k) (p : ℝ) :
    binomCdf k n p = 1 := by
  rw [binomCdf_def]
  have hsplit : Finset.range (k + 1) =
      Finset.range (n + 1) ∪ (Finset.range (k + 1) \ Finset.range (n + 1)) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
    omega
  have hdisj : Disjoint (Finset.range (n + 1)) (Finset.range (k + 1) \ Finset.range (n + 1)) :=
    Finset.disjoint_sdiff
  rw [hsplit, Finset.sum_union hdisj]
  have hzero :
      ∑ i ∈ Finset.range (k + 1) \ Finset.range (n + 1),
        (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have hbin :
      ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i) = 1 := by
    have h := (add_pow p (1 - p) n).symm
    rw [add_sub_cancel, one_pow] at h
    calc
      ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i)
          = ∑ m ∈ Finset.range (n + 1), p ^ m * (1 - p) ^ (n - m) * (Nat.choose n m : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = 1 := h
  rw [hbin, hzero, add_zero]

/-- For `p ∈ [0, 1]`, `binomCdf k n p` is nonnegative. -/
theorem binomCdf_nonneg {k n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomCdf k n p := by
  rw [binomCdf_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- For `p ∈ [0, 1)`, `binomCdf k n p` is strictly positive because the `i = 0` term is
`(1 - p) ^ n > 0`. -/
theorem binomCdf_pos {k n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    0 < binomCdf k n p := by
  induction k with
  | zero =>
    rw [binomCdf_zero]
    exact pow_pos (sub_pos.mpr hp1) n
  | succ k ih =>
    rw [binomCdf_succ]
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
    have hterm : 0 ≤ (Nat.choose n (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)) := by
      positivity
    linarith

/-- For `p ∈ [0, 1]`, `binomCdf k n p` is monotone nondecreasing in `k`. -/
theorem binomCdf_mono_left {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomCdf k₁ n p ≤ binomCdf k₂ n p := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih =>
    rw [binomCdf_succ]
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    exact le_add_of_le_of_nonneg ih (by positivity)

/-- For `p ∈ [0, 1]`, `binomCdf k n p` is at most `1`. -/
theorem binomCdf_le_one {k n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomCdf k n p ≤ 1 := by
  rcases le_or_gt k n with hkn | hnk
  · calc
      binomCdf k n p ≤ binomCdf n n p := binomCdf_mono_left hkn hp0 hp1
      _ = 1 := binomCdf_eq_one_of_le le_rfl p
  · rw [binomCdf_eq_one_of_le hnk.le p]

/-- Pascal recursion for the Binomial CDF:
`F(t₂; n, p) = (1 - p) F(t₂; n - 1, p) + p F(t₂ - 1; n - 1, p)` for `n ≥ 1` and `t₂ ≥ 1`. -/
theorem binomCdf_pascal {n t₂ : ℕ} (hn : 0 < n) (ht₂ : 0 < t₂) (p : ℝ) :
    binomCdf t₂ n p =
      (1 - p) * binomCdf t₂ (n - 1) p + p * binomCdf (t₂ - 1) (n - 1) p := by
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have ht₂_eq : (t₂ - 1) + 1 = t₂ := Nat.sub_add_cancel ht₂
  have h1 :
      (1 - p) * binomCdf t₂ (n - 1) p =
        (1 - p) ^ n +
          ∑ j ∈ Finset.range t₂,
            (Nat.choose (n - 1) (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - (j + 1)) := by
    rw [binomCdf_def, Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, tsub_zero, one_mul]
    rw [← pow_succ' (1 - p) (n - 1), hn_eq, add_comm]
    congr 1
    rw [← ht₂_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases le_or_gt (j + 1) (n - 1) with hjn | hjn
    · have hexp₁ : n - (j + 1) = ((n - 1) - (j + 1)) + 1 := by omega
      rw [hexp₁, pow_succ (1 - p) ((n - 1) - (j + 1))]
      ring
    · rw [Nat.choose_eq_zero_of_lt hjn]
      simp
  have h2 :
      p * binomCdf (t₂ - 1) (n - 1) p =
        ∑ j ∈ Finset.range t₂,
          (Nat.choose (n - 1) j : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - (j + 1)) := by
    rw [binomCdf_def, Finset.mul_sum, ← ht₂_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : n - (j + 1) = (n - 1) - j := by omega
    rw [hexp, pow_succ p j]
    ring
  symm
  calc
    (1 - p) * binomCdf t₂ (n - 1) p + p * binomCdf (t₂ - 1) (n - 1) p
        = (1 - p) ^ n +
            (∑ j ∈ Finset.range t₂,
              (Nat.choose (n - 1) (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - (j + 1)) +
            ∑ j ∈ Finset.range t₂,
              (Nat.choose (n - 1) j : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - (j + 1))) := by
          rw [h1, h2, add_assoc]
    _ = (1 - p) ^ n +
          ∑ j ∈ Finset.range t₂,
            ((Nat.choose (n - 1) j : ℝ) + (Nat.choose (n - 1) (j + 1) : ℝ)) *
              p ^ (j + 1) * (1 - p) ^ (n - (j + 1)) := by
          rw [← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = (1 - p) ^ n +
          ∑ j ∈ Finset.range t₂,
            (Nat.choose n (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - (j + 1)) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hchoose_nat : Nat.choose (n - 1) j + Nat.choose (n - 1) (j + 1) =
              Nat.choose n (j + 1) := by
            conv_rhs => rw [← hn_eq]
            exact Nat.choose_succ_succ (n - 1) j
          have hchoose : (Nat.choose (n - 1) j : ℝ) + (Nat.choose (n - 1) (j + 1) : ℝ) =
              (Nat.choose n (j + 1) : ℝ) := by
            exact_mod_cast hchoose_nat
          rw [hchoose]
    _ = binomCdf t₂ n p := by
          rw [binomCdf_def, Finset.sum_range_succ']
          simp [add_comm]

/-- Shifted Binomial CDF comparison `F(t₂ - 1; n - 1, p) ≤ F(t₂; n, p)` for `n ≥ 1`, `t₂ ≥ 1`,
and `p ∈ [0, 1]`. -/
theorem binomCdf_pred_sub_le {n t₂ : ℕ} (hn : 0 < n) (ht₂ : 0 < t₂)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomCdf (t₂ - 1) (n - 1) p ≤ binomCdf t₂ n p := by
  rw [binomCdf_pascal hn ht₂ p]
  have hmono : binomCdf (t₂ - 1) (n - 1) p ≤ binomCdf t₂ (n - 1) p :=
    binomCdf_mono_left (Nat.sub_le t₂ 1) hp0 hp1
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  calc
    binomCdf (t₂ - 1) (n - 1) p
        = (1 - p) * binomCdf (t₂ - 1) (n - 1) p + p * binomCdf (t₂ - 1) (n - 1) p := by ring
    _ ≤ (1 - p) * binomCdf t₂ (n - 1) p + p * binomCdf (t₂ - 1) (n - 1) p :=
        add_le_add_left (mul_le_mul_of_nonneg_left hmono h1p) _

/-- Exact Binomial first-moment prefix sum:
`∑_{k=0}^{t₂} k C(n, k) p^k (1 - p)^{n - k} = n p F(t₂ - 1; n - 1, p)` for `n ≥ 1` and
`t₂ ≥ 1`. -/
theorem sum_mul_choose_mul_pow {n t₂ : ℕ} (hn : 0 < n) (ht₂ : 0 < t₂) (p : ℝ) :
    ∑ k ∈ Finset.range (t₂ + 1),
        (k : ℝ) * (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) =
      (n : ℝ) * p * binomCdf (t₂ - 1) (n - 1) p := by
  have ht₂_eq : (t₂ - 1) + 1 = t₂ := Nat.sub_add_cancel ht₂
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  rw [Finset.sum_range_succ']
  simp only [CharP.cast_eq_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
  rw [← ht₂_eq, binomCdf_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnat : (k + 1) * Nat.choose n (k + 1) = n * Nat.choose (n - 1) k := by
    have h := Nat.add_one_mul_choose_eq (n - 1) k
    rw [hn_eq] at h
    linarith
  have hcast : ((k : ℝ) + 1) * (Nat.choose n (k + 1) : ℝ) =
      (n : ℝ) * (Nat.choose (n - 1) k : ℝ) := by
    exact_mod_cast hnat
  rcases le_or_gt (k + 1) n with hkn | hnk
  · have hexp : n - (k + 1) = (n - 1) - k := by omega
    rw [hexp, pow_succ p k]
    calc
      ((k : ℝ) + 1) * (Nat.choose n (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ ((n - 1) - k)
          = (((k : ℝ) + 1) * (Nat.choose n (k + 1) : ℝ)) * p ^ k * p * (1 - p) ^ ((n - 1) - k) := by
            ring
      _ = ((n : ℝ) * (Nat.choose (n - 1) k : ℝ)) * p ^ k * p * (1 - p) ^ ((n - 1) - k) := by
            rw [hcast]
      _ = (n : ℝ) * p * ((Nat.choose (n - 1) k : ℝ) * p ^ k * (1 - p) ^ ((n - 1) - k)) := by
            ring
  · have h1 : Nat.choose n (k + 1) = 0 := Nat.choose_eq_zero_of_lt hnk
    have h2 : Nat.choose (n - 1) k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

/-- Complementary Binomial first-moment prefix sum:
`∑_{k=0}^{t₂} (n - k) C(n, k) p^k (1 - p)^{n - k} = n (1 - p) F(t₂; n - 1, p)` for `n ≥ 1`. -/
theorem sum_sub_mul_choose_mul_pow {n t₂ : ℕ} (hn : 0 < n) (p : ℝ) :
    ∑ k ∈ Finset.range (t₂ + 1),
        ((n : ℝ) - (k : ℝ)) * (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) =
      (n : ℝ) * (1 - p) * binomCdf t₂ (n - 1) p := by
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  rw [binomCdf_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases lt_or_ge k n with hkn | hnk
  · have hkn_le : k ≤ n := hkn.le
    have hk_sub : (n - k - 1) + 1 = n - k := by omega
    have hsymm₁ : Nat.choose n k = Nat.choose n (n - k) := (Nat.choose_symm hkn_le).symm
    have hsymm₂ : Nat.choose (n - 1) k = Nat.choose (n - 1) (n - k - 1) := by
      have hk1 : k ≤ n - 1 := by omega
      rw [← Nat.choose_symm hk1, show (n - 1) - k = n - k - 1 by omega]
    have hnat : (n - k) * Nat.choose n k = n * Nat.choose (n - 1) k := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (n - k - 1)
      rw [hn_eq, hk_sub] at h
      rw [hsymm₁, hsymm₂, mul_comm (n - k)]
      exact h.symm
    have hcast : ((n : ℝ) - (k : ℝ)) * (Nat.choose n k : ℝ) =
        (n : ℝ) * (Nat.choose (n - 1) k : ℝ) := by
      have hcast' : ((n - k : ℕ) : ℝ) * (Nat.choose n k : ℝ) =
          (n : ℝ) * (Nat.choose (n - 1) k : ℝ) := by
        exact_mod_cast hnat
      rwa [Nat.cast_sub hkn_le] at hcast'
    have hexp : n - k = ((n - 1) - k) + 1 := by omega
    rw [hexp, pow_succ (1 - p) ((n - 1) - k)]
    calc
      ((n : ℝ) - (k : ℝ)) * (Nat.choose n k : ℝ) * p ^ k * ((1 - p) ^ ((n - 1) - k) * (1 - p))
          = (((n : ℝ) - (k : ℝ)) * (Nat.choose n k : ℝ)) * p ^ k *
              ((1 - p) ^ ((n - 1) - k) * (1 - p)) := by
            ring
      _ = ((n : ℝ) * (Nat.choose (n - 1) k : ℝ)) * p ^ k *
            ((1 - p) ^ ((n - 1) - k) * (1 - p)) := by
            rw [hcast]
      _ = (n : ℝ) * (1 - p) * ((Nat.choose (n - 1) k : ℝ) * p ^ k * (1 - p) ^ ((n - 1) - k)) := by
            ring
  · have h2 : Nat.choose (n - 1) k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rcases eq_or_lt_of_le hnk with rfl | hgt
    · simp [h2]
    · have h1 : Nat.choose n k = 0 := Nat.choose_eq_zero_of_lt hgt
      simp [h1, h2]

/-! ### Product AWGN unreliable-bit count and truncated Binomial distribution -/

/-- Number of unreliable bits `|r_i| < t₁` in a received vector `r : Fin n → ℝ`. -/
def unreliableBitCount {n : ℕ} (t₁ : ℝ) (r : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ |r i| < t₁).card

/-- Definitional expansion of `Papers.arxiv_2603_02031.unreliableBitCount`. -/
theorem unreliableBitCount_def {n : ℕ} (t₁ : ℝ) (r : Fin n → ℝ) :
    unreliableBitCount t₁ r = (Finset.univ.filter fun i : Fin n ↦ |r i| < t₁).card :=
  rfl

/-- Unreliable bit count is at most the block length `n`. -/
theorem unreliableBitCount_le {n : ℕ} (t₁ : ℝ) (r : Fin n → ℝ) :
    unreliableBitCount t₁ r ≤ n := by
  rw [unreliableBitCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- Across an `n`-symbol product BPSK-AWGN codeword law, the number of unreliable bits `K` follows
the Binomial distribution `Binomial(n, p_u)` independent of the transmitted codeword `c`. -/
theorem measureReal_unreliableBitCount_eq {n : ℕ} (c : Fin n → ZMod 2)
    {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) (k : ℕ) :
    (awgnCodewordLaw c ⟨σ ^ 2, sq_nonneg σ⟩).real {r | unreliableBitCount t₁ r = k} =
      (Nat.choose n k : ℝ) * unreliableProb t₁ σ ^ k * (1 - unreliableProb t₁ σ) ^ (n - k) := by
  classical
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  set U : Set ℝ := {x : ℝ | isUnreliableBit t₁ x}
  have hU_meas : MeasurableSet U := measurableSet_isUnreliableBit t₁
  have hU_prob : ∀ i : Fin n, (awgnBitLaw (c i) v).real U = unreliableProb t₁ σ := fun i ↦
    measureReal_isUnreliableBit (c i) ht₁ hσ
  have hU_compl_prob : ∀ i : Fin n, (awgnBitLaw (c i) v).real Uᶜ = 1 - unreliableProb t₁ σ := by
    intro i
    rw [measureReal_compl hU_meas, probReal_univ, hU_prob i]
  let piece : Finset (Fin n) → Set (Fin n → ℝ) := fun s ↦
    Set.univ.pi fun i ↦ if i ∈ s then U else Uᶜ
  have hpiece_meas : ∀ s : Finset (Fin n), MeasurableSet (piece s) := fun s ↦ by
    refine MeasurableSet.univ_pi fun i ↦ ?_
    split_ifs <;> [exact hU_meas; exact hU_meas.compl]
  have hpiece_eq : ∀ s : Finset (Fin n),
      {r : Fin n → ℝ | Finset.univ.filter (fun i : Fin n ↦ isUnreliableBit t₁ (r i)) = s} =
        piece s := by
    intro s
    ext r
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      piece, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases his : i ∈ s
      · simp only [his, ↓reduceIte]
        exact (h i).mpr his
      · simp only [his, ↓reduceIte]
        exact fun hi ↦ his ((h i).mp hi)
    · intro h i
      by_cases his : i ∈ s
      · have hi := h i
        simp only [his, ↓reduceIte] at hi
        exact ⟨fun _ ↦ his, fun _ ↦ hi⟩
      · have hi := h i
        simp only [his, ↓reduceIte] at hi
        exact ⟨fun hri ↦ absurd hri hi, fun hmem ↦ absurd hmem his⟩
  have hdecomp : {r : Fin n → ℝ | unreliableBitCount t₁ r = k} =
      ⋃ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), piece s := by
    ext r
    simp only [Set.mem_ofPred_eq, unreliableBitCount_def, Set.mem_iUnion,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, ← hpiece_eq]
    exact ⟨fun hk ↦ ⟨_, hk, rfl⟩, fun ⟨s, hcard, heq⟩ ↦ heq ▸ hcard⟩
  have hdisj : Set.PairwiseDisjoint
      (Finset.powersetCard k (Finset.univ : Finset (Fin n)) : Set (Finset (Fin n))) piece := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro r hr₁ hr₂
    rw [← hpiece_eq] at hr₁ hr₂
    exact hne (hr₁.symm.trans hr₂)
  rw [awgnCodewordLaw_def, hdecomp, measureReal_biUnion_finset hdisj fun s _ ↦ hpiece_meas s]
  have hterm : ∀ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      (Measure.pi fun i ↦ awgnBitLaw (c i) v).real (piece s) =
        unreliableProb t₁ σ ^ k * (1 - unreliableProb t₁ σ) ^ (n - k) := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    have hsplit_prod :
        (∏ i : Fin n, (awgnBitLaw (c i) v).real (if i ∈ s then U else Uᶜ)) =
          (∏ i ∈ s, (awgnBitLaw (c i) v).real U) *
            (∏ i ∈ Finset.univ \ s, (awgnBitLaw (c i) v).real Uᶜ) := by
      have huniv : Finset.univ = s ∪ (Finset.univ \ s) := (Finset.union_sdiff_of_subset hs.1).symm
      have hdisj_s : Disjoint s (Finset.univ \ s) := Finset.disjoint_sdiff
      calc
        (∏ i : Fin n, (awgnBitLaw (c i) v).real (if i ∈ s then U else Uᶜ))
            = (∏ i ∈ s, (awgnBitLaw (c i) v).real (if i ∈ s then U else Uᶜ)) *
                (∏ i ∈ Finset.univ \ s, (awgnBitLaw (c i) v).real (if i ∈ s then U else Uᶜ)) := by
              conv_lhs => rw [huniv, Finset.prod_union hdisj_s]
        _ = (∏ i ∈ s, (awgnBitLaw (c i) v).real U) *
              (∏ i ∈ Finset.univ \ s, (awgnBitLaw (c i) v).real Uᶜ) := by
              congr 1
              · refine Finset.prod_congr rfl fun i hi ↦ by simp [hi]
              · refine Finset.prod_congr rfl fun i hi ↦ by
                  have hnot : i ∉ s := (Finset.mem_sdiff.mp hi).2
                  simp [hnot]
    simp only [← measureReal_def]
    rw [hsplit_prod]
    have hp1 : (∏ i ∈ s, (awgnBitLaw (c i) v).real U) = unreliableProb t₁ σ ^ k := by
      simp [hU_prob, hs.2]
    have hp2 : (∏ i ∈ Finset.univ \ s, (awgnBitLaw (c i) v).real Uᶜ) =
        (1 - unreliableProb t₁ σ) ^ (n - k) := by
      have hcard_sdiff : (Finset.univ \ s).card = n - k := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hs.2]
      simp [hU_compl_prob, hcard_sdiff]
    rw [hp1, hp2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Across an `n`-symbol product BPSK-AWGN codeword law, the probability that a received vector is
suitable under `unreliableBitCount t₁ r ≤ t₂` equals the Binomial CDF `F(t₂; n, p_u)`. -/
theorem measureReal_unreliableBitCount_le_eq {n : ℕ} (c : Fin n → ZMod 2)
    {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) (t₂ : ℕ) :
    (awgnCodewordLaw c ⟨σ ^ 2, sq_nonneg σ⟩).real {r | unreliableBitCount t₁ r ≤ t₂} =
      binomCdf t₂ n (unreliableProb t₁ σ) := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hprob : IsProbabilityMeasure (awgnCodewordLaw c v) := by
    rw [awgnCodewordLaw_def]
    infer_instance
  let U : Set ℝ := {x : ℝ | |x| < t₁}
  have hU_meas : MeasurableSet U :=
    measurableSet_lt continuous_abs.measurable measurable_const
  let piece : Finset (Fin n) → Set (Fin n → ℝ) :=
    fun s ↦ Set.univ.pi fun i ↦ if i ∈ s then U else Uᶜ
  have hpiece_meas : ∀ s : Finset (Fin n), MeasurableSet (piece s) := fun s ↦
    MeasurableSet.univ_pi fun i ↦ by by_cases his : i ∈ s <;> simp [his, hU_meas, hU_meas.compl]
  have hpiece_eq : ∀ (s : Finset (Fin n)) (r : Fin n → ℝ),
      (Finset.univ.filter fun i : Fin n ↦ |r i| < t₁) = s ↔ r ∈ piece s := by
    intro s r
    simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, piece,
      Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases his : i ∈ s
      · simp only [his, ↓reduceIte]
        exact (h i).mpr his
      · simp only [his, ↓reduceIte]
        exact fun hi ↦ his ((h i).mp hi)
    · intro h i
      by_cases his : i ∈ s
      · have hi := h i
        simp only [his, ↓reduceIte] at hi
        exact ⟨fun _ ↦ his, fun _ ↦ hi⟩
      · have hi := h i
        simp only [his, ↓reduceIte] at hi
        exact ⟨fun hri ↦ absurd hri hi, fun hmem ↦ absurd hmem his⟩
  have hmeas : ∀ k : ℕ, MeasurableSet {r : Fin n → ℝ | unreliableBitCount t₁ r = k} := fun k ↦ by
    have heq : {r : Fin n → ℝ | unreliableBitCount t₁ r = k} =
        ⋃ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), piece s := by
      ext r
      simp only [Set.mem_ofPred_eq, unreliableBitCount_def, Set.mem_iUnion,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, ← hpiece_eq]
      exact ⟨fun hk ↦ ⟨_, hk, rfl⟩, fun ⟨s, hcard, heq⟩ ↦ heq ▸ hcard⟩
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun s _ ↦ hpiece_meas s
  have hdecomp : {r : Fin n → ℝ | unreliableBitCount t₁ r ≤ t₂} =
      ⋃ k ∈ Finset.range (t₂ + 1), {r : Fin n → ℝ | unreliableBitCount t₁ r = k} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun hk ↦ ⟨_, hk, rfl⟩, fun ⟨k, hk, heq⟩ ↦ heq ▸ hk⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (t₂ + 1) : Set ℕ)
      fun k ↦ {r : Fin n → ℝ | unreliableBitCount t₁ r = k} := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro r hr₁ hr₂
    exact hne (hr₁.symm.trans hr₂)
  rw [measureReal_def, hdecomp, measure_biUnion_finset hdisj (fun k _ ↦ hmeas k),
    ENNReal.toReal_sum (fun k _ ↦ (measure_lt_top _ _).ne), binomCdf_def]
  exact Finset.sum_congr rfl fun k _ ↦ measureReal_unreliableBitCount_eq c ht₁ hσ k

/-! ### Conditional expected codeword errors and Theorem 2 part (2) -/

/-- Exact conditional expected number of bit errors `E[E | K ≤ t₂]` in a suitable codeword of
length `n` under soft-reliability thresholding `(t₁, t₂)` (Appendix B, eq. `\eqref{ec}`). -/
def condExpectedCodewordErrors (t₁ : ℝ) (t₂ n : ℕ) (σ : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (t₂ + 1),
      ((k : ℝ) * condErrorProbGivenUnreliable t₁ σ +
        ((n : ℝ) - (k : ℝ)) * condErrorProbGivenReliable t₁ σ) *
      (Nat.choose n k : ℝ) * unreliableProb t₁ σ ^ k * (1 - unreliableProb t₁ σ) ^ (n - k)) /
    binomCdf t₂ n (unreliableProb t₁ σ)

/-- Definitional expansion of `Papers.arxiv_2603_02031.condExpectedCodewordErrors`. -/
theorem condExpectedCodewordErrors_def (t₁ : ℝ) (t₂ n : ℕ) (σ : ℝ) :
    condExpectedCodewordErrors t₁ t₂ n σ =
      (∑ k ∈ Finset.range (t₂ + 1),
          ((k : ℝ) * condErrorProbGivenUnreliable t₁ σ +
            ((n : ℝ) - (k : ℝ)) * condErrorProbGivenReliable t₁ σ) *
          (Nat.choose n k : ℝ) * unreliableProb t₁ σ ^ k * (1 - unreliableProb t₁ σ) ^ (n - k)) /
        binomCdf t₂ n (unreliableProb t₁ σ) :=
  rfl

/-- Exact closed-form expression for `E[E | K ≤ t₂]` in terms of shifted Binomial CDFs
(Appendix B, line 391): `E[E | K ≤ t₂]` equals
`(n p_{e|u} p_u F(t₂ - 1; n - 1, p_u) + n p_{e|r} p_r F(t₂; n - 1, p_u)) / F(t₂; n, p_u)`. -/
theorem condExpectedCodewordErrors_eq {t₁ σ : ℝ} {n t₂ : ℕ} (hn : 0 < n) (ht₂ : 0 < t₂) :
    condExpectedCodewordErrors t₁ t₂ n σ =
      ((n : ℝ) * condErrorProbGivenUnreliable t₁ σ * unreliableProb t₁ σ *
          binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) +
        (n : ℝ) * condErrorProbGivenReliable t₁ σ * reliableProb t₁ σ *
          binomCdf t₂ (n - 1) (unreliableProb t₁ σ)) /
        binomCdf t₂ n (unreliableProb t₁ σ) := by
  rw [condExpectedCodewordErrors_def]
  congr 1
  set pu := unreliableProb t₁ σ
  set pr := reliableProb t₁ σ
  set peu := condErrorProbGivenUnreliable t₁ σ
  set per := condErrorProbGivenReliable t₁ σ
  have hpr : pr = 1 - pu := rfl
  have hsplit :
      (∑ k ∈ Finset.range (t₂ + 1),
          ((k : ℝ) * peu + ((n : ℝ) - (k : ℝ)) * per) *
          (Nat.choose n k : ℝ) * pu ^ k * (1 - pu) ^ (n - k)) =
        peu * (∑ k ∈ Finset.range (t₂ + 1),
            (k : ℝ) * (Nat.choose n k : ℝ) * pu ^ k * (1 - pu) ^ (n - k)) +
          per * (∑ k ∈ Finset.range (t₂ + 1),
            ((n : ℝ) - (k : ℝ)) * (Nat.choose n k : ℝ) * pu ^ k * (1 - pu) ^ (n - k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsplit, sum_mul_choose_mul_pow hn ht₂ pu, sum_sub_mul_choose_mul_pow hn pu, hpr]
  ring

/-- Exact leading-term plus remainder identity for `E[E | K ≤ t₂]` (Appendix B, lines 393–395):
separating `p_e F(t₂ - 1; n - 1, p_u)` leaves the positive remainder with exponent `n - 1 - t₂`. -/
theorem condExpectedCodewordErrors_eq_leading_add_rem {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ)
    {n t₂ : ℕ} (hn : 0 < n) (ht₂_pos : 0 < t₂) :
    condExpectedCodewordErrors t₁ t₂ n σ =
      ((n : ℝ) * bitErrorProb σ * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) +
        (n : ℝ) * condErrorProbGivenReliable t₁ σ * reliableProb t₁ σ *
          (Nat.choose (n - 1) t₂ : ℝ) * unreliableProb t₁ σ ^ t₂ *
          (1 - unreliableProb t₁ σ) ^ (n - 1 - t₂)) /
        binomCdf t₂ n (unreliableProb t₁ σ) := by
  rw [condExpectedCodewordErrors_eq hn ht₂_pos]
  congr 1
  have ht₂_eq : (t₂ - 1) + 1 = t₂ := Nat.sub_add_cancel ht₂_pos
  have hcdf_step :
      binomCdf t₂ (n - 1) (unreliableProb t₁ σ) =
        binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) +
          (Nat.choose (n - 1) t₂ : ℝ) * unreliableProb t₁ σ ^ t₂ *
            (1 - unreliableProb t₁ σ) ^ (n - 1 - t₂) := by
    have h := binomCdf_succ (t₂ - 1) (n - 1) (unreliableProb t₁ σ)
    rwa [ht₂_eq] at h
  have htot : condErrorProbGivenUnreliable t₁ σ * unreliableProb t₁ σ +
      condErrorProbGivenReliable t₁ σ * reliableProb t₁ σ = bitErrorProb σ :=
    condErrorProb_total_probability ht₁ hσ
  rw [hcdf_step]
  linear_combination (n : ℝ) * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) * htot

/-- For `t₁ > 0` and `σ > 0`, `condExpectedCodewordErrors t₁ t₂ n σ` is nonnegative. -/
theorem condExpectedCodewordErrors_nonneg {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ)
    (t₂ n : ℕ) :
    0 ≤ condExpectedCodewordErrors t₁ t₂ n σ := by
  rw [condExpectedCodewordErrors_def]
  have hpu0 : 0 ≤ unreliableProb t₁ σ := unreliableProb_nonneg ht₁.le hσ
  have hpu1 : unreliableProb t₁ σ < 1 := unreliableProb_lt_one
  have hden : 0 < binomCdf t₂ n (unreliableProb t₁ σ) := binomCdf_pos hpu0 hpu1
  have hpeu : 0 ≤ condErrorProbGivenUnreliable t₁ σ := condErrorProbGivenUnreliable_nonneg ht₁ hσ
  have hper : 0 ≤ condErrorProbGivenReliable t₁ σ :=
    (condErrorProbGivenReliable_pos (t₁ := t₁) (σ := σ)).le
  refine div_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) hden.le
  rcases le_or_gt k n with hkn | hnk
  · have hnk_real : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hkn)
    have h1p : 0 ≤ 1 - unreliableProb t₁ σ := sub_nonneg.mpr hpu1.le
    positivity
  · rw [Nat.choose_eq_zero_of_lt hnk]
    simp

/-- Conditional expected codeword errors cannot exceed the codeword length `n`. -/
theorem condExpectedCodewordErrors_le_n {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ)
    (t₂ n : ℕ) :
    condExpectedCodewordErrors t₁ t₂ n σ ≤ (n : ℝ) := by
  rw [condExpectedCodewordErrors_def]
  have hpu0 : 0 ≤ unreliableProb t₁ σ := unreliableProb_nonneg ht₁.le hσ
  have hpu1 : unreliableProb t₁ σ < 1 := unreliableProb_lt_one
  have hden : 0 < binomCdf t₂ n (unreliableProb t₁ σ) := binomCdf_pos hpu0 hpu1
  rw [div_le_iff₀ hden, binomCdf_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rcases le_or_gt k n with hkn | hnk
  · have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hnk0 : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hkn)
    have hpeu1 : condErrorProbGivenUnreliable t₁ σ ≤ 1 := condErrorProbGivenUnreliable_le_one ht₁ hσ
    have hper1 : condErrorProbGivenReliable t₁ σ ≤ 1 := condErrorProbGivenReliable_le_one
    have h1p : 0 ≤ 1 - unreliableProb t₁ σ := sub_nonneg.mpr hpu1.le
    have hwt : 0 ≤ (Nat.choose n k : ℝ) * unreliableProb t₁ σ ^ k *
        (1 - unreliableProb t₁ σ) ^ (n - k) := by
      positivity
    have hcomb : (k : ℝ) * condErrorProbGivenUnreliable t₁ σ +
        ((n : ℝ) - (k : ℝ)) * condErrorProbGivenReliable t₁ σ ≤ (n : ℝ) := by
      calc
        (k : ℝ) * condErrorProbGivenUnreliable t₁ σ +
            ((n : ℝ) - (k : ℝ)) * condErrorProbGivenReliable t₁ σ
            ≤ (k : ℝ) * 1 + ((n : ℝ) - (k : ℝ)) * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hpeu1 hk0)
                (mul_le_mul_of_nonneg_left hper1 hnk0)
        _ = (n : ℝ) := by ring
    calc
      ((k : ℝ) * condErrorProbGivenUnreliable t₁ σ +
            ((n : ℝ) - (k : ℝ)) * condErrorProbGivenReliable t₁ σ) *
          (Nat.choose n k : ℝ) * unreliableProb t₁ σ ^ k * (1 - unreliableProb t₁ σ) ^ (n - k)
          = ((k : ℝ) * condErrorProbGivenUnreliable t₁ σ +
              ((n : ℝ) - (k : ℝ)) * condErrorProbGivenReliable t₁ σ) *
            ((Nat.choose n k : ℝ) * unreliableProb t₁ σ ^ k *
              (1 - unreliableProb t₁ σ) ^ (n - k)) := by
              ring
      _ ≤ (n : ℝ) *
            ((Nat.choose n k : ℝ) * unreliableProb t₁ σ ^ k *
              (1 - unreliableProb t₁ σ) ^ (n - k)) :=
          mul_le_mul_of_nonneg_right hcomb hwt
  · rw [Nat.choose_eq_zero_of_lt hnk]
    simp

/-- For `n > 0`, `t₁ > 0`, and `σ > 0`, conditional expected codeword errors are strictly less
than the block length `n`. -/
theorem condExpectedCodewordErrors_lt_n {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ)
    {n : ℕ} (hn : 0 < n) (t₂ : ℕ) :
    condExpectedCodewordErrors t₁ t₂ n σ < (n : ℝ) := by
  rw [condExpectedCodewordErrors_def]
  have hpu0 : 0 ≤ unreliableProb t₁ σ := unreliableProb_nonneg ht₁.le hσ
  have hpu1 : unreliableProb t₁ σ < 1 := unreliableProb_lt_one
  have hden : 0 < binomCdf t₂ n (unreliableProb t₁ σ) := binomCdf_pos hpu0 hpu1
  rw [div_lt_iff₀ hden, binomCdf_def, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos t₂), ?_⟩
  · rcases le_or_gt k n with hkn | hnk
    · have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hnk0 : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hkn)
      have hpeu1 : condErrorProbGivenUnreliable t₁ σ ≤ 1 :=
        condErrorProbGivenUnreliable_le_one ht₁ hσ
      have hper1 : condErrorProbGivenReliable t₁ σ ≤ 1 := condErrorProbGivenReliable_le_one
      have h1p : 0 ≤ 1 - unreliableProb t₁ σ := sub_nonneg.mpr hpu1.le
      have hwt : 0 ≤ (Nat.choose n k : ℝ) * unreliableProb t₁ σ ^ k *
          (1 - unreliableProb t₁ σ) ^ (n - k) := by
        positivity
      have hcomb : (k : ℝ) * condErrorProbGivenUnreliable t₁ σ +
          ((n : ℝ) - (k : ℝ)) * condErrorProbGivenReliable t₁ σ ≤ (n : ℝ) := by
        calc
          (k : ℝ) * condErrorProbGivenUnreliable t₁ σ +
              ((n : ℝ) - (k : ℝ)) * condErrorProbGivenReliable t₁ σ
              ≤ (k : ℝ) * 1 + ((n : ℝ) - (k : ℝ)) * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left hpeu1 hk0)
                  (mul_le_mul_of_nonneg_left hper1 hnk0)
          _ = (n : ℝ) := by ring
      calc
        ((k : ℝ) * condErrorProbGivenUnreliable t₁ σ +
              ((n : ℝ) - (k : ℝ)) * condErrorProbGivenReliable t₁ σ) *
            (Nat.choose n k : ℝ) * unreliableProb t₁ σ ^ k * (1 - unreliableProb t₁ σ) ^ (n - k)
            = ((k : ℝ) * condErrorProbGivenUnreliable t₁ σ +
                ((n : ℝ) - (k : ℝ)) * condErrorProbGivenReliable t₁ σ) *
              ((Nat.choose n k : ℝ) * unreliableProb t₁ σ ^ k *
                (1 - unreliableProb t₁ σ) ^ (n - k)) := by
                ring
        _ ≤ (n : ℝ) *
              ((Nat.choose n k : ℝ) * unreliableProb t₁ σ ^ k *
                (1 - unreliableProb t₁ σ) ^ (n - k)) :=
            mul_le_mul_of_nonneg_right hcomb hwt
    · rw [Nat.choose_eq_zero_of_lt hnk]
      simp
  · have hper_lt : condErrorProbGivenReliable t₁ σ < 1 := by
      have h1 := (condErrorProbGivenReliable_lt_bitErrorProb ht₁ hσ).1
      have h2 := bitErrorProb_lt_half hσ
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow_pos : 0 < (1 - unreliableProb t₁ σ) ^ n := pow_pos (sub_pos.mpr hpu1) n
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add, Nat.choose_zero_right, Nat.cast_one,
      mul_one, pow_zero, Nat.sub_zero]
    nlinarith [mul_pos hn_pos hpow_pos]

/-- Exact conditional-expectation column error count across `M_s` suitable rows
(Appendix B, eq. `\eqref{ecog}`–`\eqref{pc1is0}`):
`E[C]_exact = n - n * (1 - E[E | K ≤ t₂] / n) ^ M_s`. -/
def expectedErrorColsExact (n M_s : ℕ) (t₁ : ℝ) (t₂ : ℕ) (σ : ℝ) : ℝ :=
  (n : ℝ) - (n : ℝ) * (1 - condExpectedCodewordErrors t₁ t₂ n σ / (n : ℝ)) ^ M_s

/-- Definitional expansion of `Papers.arxiv_2603_02031.expectedErrorColsExact`. -/
theorem expectedErrorColsExact_def (n M_s : ℕ) (t₁ : ℝ) (t₂ : ℕ) (σ : ℝ) :
    expectedErrorColsExact n M_s t₁ t₂ σ =
      (n : ℝ) - (n : ℝ) * (1 - condExpectedCodewordErrors t₁ t₂ n σ / (n : ℝ)) ^ M_s :=
  rfl

/-- Theorem 2 part (2) closed-form expected number of columns with at least one bit error
(eq. `\eqref{ec}`):
`E[C] = n - n * (1 - p_e F(t₂ - 1; n - 1, p_u) / F(t₂; n, p_u)) ^ M_s`. -/
def expectedErrorCols (n M_s : ℕ) (t₁ : ℝ) (t₂ : ℕ) (σ : ℝ) : ℝ :=
  (n : ℝ) - (n : ℝ) *
    (1 - bitErrorProb σ * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) /
      binomCdf t₂ n (unreliableProb t₁ σ)) ^ M_s

/-- Definitional expansion of `Papers.arxiv_2603_02031.expectedErrorCols`. -/
theorem expectedErrorCols_def (n M_s : ℕ) (t₁ : ℝ) (t₂ : ℕ) (σ : ℝ) :
    expectedErrorCols n M_s t₁ t₂ σ =
      (n : ℝ) - (n : ℝ) *
        (1 - bitErrorProb σ * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) /
          binomCdf t₂ n (unreliableProb t₁ σ)) ^ M_s :=
  rfl

/-- Expected number of noisy codewords needed to obtain `M_s` suitable codewords
(eq. `\eqref{expmsgs}`): `E[M] = M_s / F(t₂; n, p_u)`. -/
def expectedTotalMsgs (M_s : ℕ) (t₁ : ℝ) (t₂ n : ℕ) (σ : ℝ) : ℝ :=
  (M_s : ℝ) / binomCdf t₂ n (unreliableProb t₁ σ)

/-- Definitional expansion of `Papers.arxiv_2603_02031.expectedTotalMsgs`. -/
theorem expectedTotalMsgs_def (M_s : ℕ) (t₁ : ℝ) (t₂ n : ℕ) (σ : ℝ) :
    expectedTotalMsgs M_s t₁ t₂ n σ = (M_s : ℝ) / binomCdf t₂ n (unreliableProb t₁ σ) :=
  rfl

/-- Small-`p_e` linear approximation to `E[C]` (eq. `\eqref{ecapprox}` and `\eqref{ratiobinom}`):
`E[C]_lin = n M_s p_e F(t₂ - 1; n - 1, p_u) / F(t₂; n, p_u)`. -/
def expectedErrorColsLinear (n M_s : ℕ) (t₁ : ℝ) (t₂ : ℕ) (σ : ℝ) : ℝ :=
  (n : ℝ) * (M_s : ℝ) * bitErrorProb σ * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) /
    binomCdf t₂ n (unreliableProb t₁ σ)

/-- Definitional expansion of `Papers.arxiv_2603_02031.expectedErrorColsLinear`. -/
theorem expectedErrorColsLinear_def (n M_s : ℕ) (t₁ : ℝ) (t₂ : ℕ) (σ : ℝ) :
    expectedErrorColsLinear n M_s t₁ t₂ σ =
      (n : ℝ) * (M_s : ℝ) * bitErrorProb σ * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) /
        binomCdf t₂ n (unreliableProb t₁ σ) :=
  rfl

/-- Exact factorization of `\eqref{ecapprox}` via `\eqref{expmsgs}`:
`E[C]_lin = n * E[M] * p_e * F(t₂ - 1; n - 1, p_u)`. -/
theorem expectedErrorColsLinear_eq_expectedMsgs_mul (n M_s : ℕ) (t₁ : ℝ) (t₂ : ℕ) (σ : ℝ) :
    expectedErrorColsLinear n M_s t₁ t₂ σ =
      (n : ℝ) * expectedTotalMsgs M_s t₁ t₂ n σ * bitErrorProb σ *
        binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) := by
  rw [expectedErrorColsLinear_def, expectedTotalMsgs_def]
  ring

private lemma one_sub_pow_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m ∧
      (1 - x) ^ m ≤ 1 - (m : ℝ) * x + ((m : ℝ) * ((m : ℝ) - 1) / 2) * x ^ 2 := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    constructor
    · calc
        1 - ((m + 1 : ℕ) : ℝ) * x
            = (1 - (m : ℝ) * x) * (1 - x) - (m : ℝ) * x ^ 2 := by
              push_cast
              ring
        _ ≤ (1 - (m : ℝ) * x) * (1 - x) := by
              have hmx : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
              linarith
        _ ≤ (1 - x) ^ m * (1 - x) := mul_le_mul_of_nonneg_right ih.1 h1x
        _ = (1 - x) ^ (m + 1) := (pow_succ (1 - x) m).symm
    · calc
        (1 - x) ^ (m + 1)
            = (1 - x) ^ m - x * (1 - x) ^ m := by ring
        _ ≤ (1 - (m : ℝ) * x + ((m : ℝ) * ((m : ℝ) - 1) / 2) * x ^ 2) -
              x * (1 - (m : ℝ) * x) :=
              sub_le_sub ih.2 (mul_le_mul_of_nonneg_left ih.1 hx0)
        _ = 1 - ((m + 1 : ℕ) : ℝ) * x +
              (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) * x ^ 2 := by
              push_cast
              ring

/-- Single-row error probability proxy `q = p_e F(t₂ - 1; n - 1, p_u) / F(t₂; n, p_u)` lies in
`(0, 1]` for `n ≥ 1`, `t₁ ≥ 0`, `t₂ ≥ 1`, and `σ > 0`. -/
theorem rowErrorProbApprox_pos_le_one {n t₂ : ℕ} (hn : 0 < n) (ht₂ : 0 < t₂)
    {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) :
    0 < bitErrorProb σ * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) /
        binomCdf t₂ n (unreliableProb t₁ σ) ∧
      bitErrorProb σ * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) /
          binomCdf t₂ n (unreliableProb t₁ σ) ≤ 1 := by
  have hpu0 : 0 ≤ unreliableProb t₁ σ := unreliableProb_nonneg ht₁ hσ
  have hpu1 : unreliableProb t₁ σ < 1 := unreliableProb_lt_one
  have hnum_pos : 0 < binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) := binomCdf_pos hpu0 hpu1
  have hden_pos : 0 < binomCdf t₂ n (unreliableProb t₁ σ) := binomCdf_pos hpu0 hpu1
  have hpe_pos : 0 < bitErrorProb σ := bitErrorProb_pos σ
  have hpe_lt : bitErrorProb σ < 1 / 2 := bitErrorProb_lt_half hσ
  have hcdf_le : binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) ≤
      binomCdf t₂ n (unreliableProb t₁ σ) :=
    binomCdf_pred_sub_le hn ht₂ hpu0 hpu1.le
  refine ⟨div_pos (mul_pos hpe_pos hnum_pos) hden_pos, ?_⟩
  rw [div_le_one hden_pos]
  calc
    bitErrorProb σ * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ)
        ≤ (1 / 2) * binomCdf t₂ n (unreliableProb t₁ σ) :=
          mul_le_mul hpe_lt.le hcdf_le hnum_pos.le (by norm_num)
    _ ≤ 1 * binomCdf t₂ n (unreliableProb t₁ σ) :=
        mul_le_mul_of_nonneg_right (by norm_num) hden_pos.le
    _ = binomCdf t₂ n (unreliableProb t₁ σ) := one_mul _

/-- Non-asymptotic two-sided comparison between the nonlinear formula `E[C]` (`\eqref{ec}`) and
its small-`p_e` linear approximation `E[C]_lin` (`\eqref{ecapprox}`): `E[C] ≤ E[C]_lin` everywhere,
with quadratic remainder bounded by `n C(M_s, 2) q²`. -/
theorem expectedErrorCols_sub_linear_bounds {n M_s t₂ : ℕ} (hn : 0 < n) (ht₂ : 0 < t₂)
    {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) :
    0 ≤ expectedErrorColsLinear n M_s t₁ t₂ σ - expectedErrorCols n M_s t₁ t₂ σ ∧
      expectedErrorColsLinear n M_s t₁ t₂ σ - expectedErrorCols n M_s t₁ t₂ σ ≤
        (n : ℝ) * (((M_s : ℝ) * ((M_s : ℝ) - 1)) / 2) *
          (bitErrorProb σ * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) /
            binomCdf t₂ n (unreliableProb t₁ σ)) ^ 2 := by
  set q := bitErrorProb σ * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) /
    binomCdf t₂ n (unreliableProb t₁ σ)
  obtain ⟨hq_pos, hq_le⟩ := rowErrorProbApprox_pos_le_one hn ht₂ ht₁ hσ
  obtain ⟨hlow, hhigh⟩ := one_sub_pow_bounds hq_pos.le hq_le M_s
  have hdiff : expectedErrorColsLinear n M_s t₁ t₂ σ - expectedErrorCols n M_s t₁ t₂ σ =
      (n : ℝ) * ((1 - q) ^ M_s - (1 - (M_s : ℝ) * q)) := by
    rw [expectedErrorColsLinear_def, expectedErrorCols_def]
    dsimp [q]
    ring
  rw [hdiff]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  refine ⟨mul_nonneg hn0 (sub_nonneg.mpr hlow), ?_⟩
  calc
    (n : ℝ) * ((1 - q) ^ M_s - (1 - (M_s : ℝ) * q))
        ≤ (n : ℝ) * (((M_s : ℝ) * ((M_s : ℝ) - 1) / 2) * q ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hn0
    _ = (n : ℝ) * (((M_s : ℝ) * ((M_s : ℝ) - 1)) / 2) * q ^ 2 := by ring

/-! ### Negative binomial message count `E[M]` -/

/-- Exact first moment of `TauCeti.Probability.negativeBinomialMeasure r q`: for positive shape
`0 < r` and success probability `0 < q ≤ 1`, the expected number of failed frames before collecting
`r` suitable frames equals `r (1 - q) / q`. -/
theorem integral_negativeBinomialMeasure_eq {r q : ℝ} (hr : 0 < r) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∫ k : ℕ, (k : ℝ) ∂(TauCeti.Probability.negativeBinomialMeasure r q) = r * (1 - q) / q := by
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt
  · rw [sub_self, mul_zero, zero_div]
    have hpow_int : Integrable (fun k : ℕ ↦ (Real.exp 1) ^ k)
        (TauCeti.Probability.negativeBinomialMeasure r 1) :=
      (TauCeti.Probability.integrable_pow_negativeBinomialMeasure_iff hr zero_lt_one le_rfl
        (Real.exp 1)).mpr (by simp)
    have hexp_int : Integrable (fun k : ℕ ↦ Real.exp (1 * (k : ℝ)))
        (TauCeti.Probability.negativeBinomialMeasure r 1) := by
      refine hpow_int.congr (ae_of_all _ fun k ↦ ?_)
      dsimp only
      rw [← Real.exp_nat_mul, mul_comm]
    have hiter := TauCeti.Probability.iteratedDeriv_pgf_one zero_lt_one hexp_int 1
    rw [iteratedDeriv_one] at hiter
    have hint_eq : (∫ k : ℕ, ((k.descFactorial 1 : ℕ) : ℝ)
        ∂(TauCeti.Probability.negativeBinomialMeasure r 1)) =
        ∫ k : ℕ, (k : ℝ) ∂(TauCeti.Probability.negativeBinomialMeasure r 1) := by
      refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
      simp
    rw [hint_eq] at hiter
    rw [← hiter]
    have hev : TauCeti.Probability.pgf id (TauCeti.Probability.negativeBinomialMeasure r 1) =
        fun _ : ℝ ↦ (1 : ℝ) := by
      ext z
      have hz : |(1 - (1 : ℝ)) * z| < 1 := by simp
      rw [TauCeti.Probability.pgf_negativeBinomialMeasure hr zero_lt_one le_rfl hz]
      simp
    rw [hev]
    exact deriv_const 1 (1 : ℝ)
  · set a : ℝ := 1 - q
    have ha0 : 0 < a := sub_pos.mpr hq_lt
    have ha1 : a < 1 := sub_lt_self 1 hq0
    set s : ℝ := (1 + a⁻¹) / 2
    have hs1 : 1 < s := by
      have ha_inv : 1 < a⁻¹ := (one_lt_inv₀ ha0).mpr ha1
      dsimp [s]
      linarith
    have hs0 : 0 < s := by linarith
    set t : ℝ := Real.log s
    have ht : 0 < t := Real.log_pos hs1
    have hexp_t : Real.exp t = s := Real.exp_log hs0
    have hdom_t : |(1 - q) * Real.exp t| < 1 := by
      change |a * Real.exp t| < 1
      rw [hexp_t, abs_of_pos (mul_pos ha0 hs0)]
      have has : a * s = (a + 1) / 2 := by
        dsimp [s]
        field_simp [ha0.ne']
      rw [has]
      linarith
    have hpow_int : Integrable (fun k : ℕ ↦ (Real.exp t) ^ k)
        (TauCeti.Probability.negativeBinomialMeasure r q) :=
      (TauCeti.Probability.integrable_pow_negativeBinomialMeasure_iff hr hq0 hq_lt.le
        (Real.exp t)).mpr hdom_t
    have hexp_int : Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ)))
        (TauCeti.Probability.negativeBinomialMeasure r q) := by
      refine hpow_int.congr (ae_of_all _ fun k ↦ ?_)
      dsimp only
      rw [← Real.exp_nat_mul, mul_comm]
    have hiter := TauCeti.Probability.iteratedDeriv_pgf_one ht hexp_int 1
    rw [iteratedDeriv_one] at hiter
    have hint_eq : (∫ k : ℕ, ((k.descFactorial 1 : ℕ) : ℝ)
        ∂(TauCeti.Probability.negativeBinomialMeasure r q)) =
        ∫ k : ℕ, (k : ℝ) ∂(TauCeti.Probability.negativeBinomialMeasure r q) := by
      refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
      simp
    rw [hint_eq] at hiter
    rw [← hiter]
    let g : ℝ → ℝ := fun z ↦ Real.rpow (q / (1 - (1 - q) * z)) r
    have hopen : IsOpen {z : ℝ | |(1 - q) * z| < 1} :=
      isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_id)) continuous_const
    have hmem1 : (1 : ℝ) ∈ {z : ℝ | |(1 - q) * z| < 1} := by
      rw [Set.mem_ofPred_eq, mul_one, abs_of_pos ha0]
      exact ha1
    have hev : TauCeti.Probability.pgf id (TauCeti.Probability.negativeBinomialMeasure r q) =ᶠ[𝓝 1]
        g := by
      filter_upwards [hopen.mem_nhds hmem1] with z hz
      exact TauCeti.Probability.pgf_negativeBinomialMeasure hr hq0 hq_lt.le hz
    have hdenom : HasDerivAt (fun z : ℝ ↦ 1 - (1 - q) * z) (-(1 - q)) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (1 - q)).const_sub 1
    have hden1 : (1 - (1 - q) * (1 : ℝ)) = q := by ring
    have hfrac : HasDerivAt (fun z : ℝ ↦ q / (1 - (1 - q) * z)) ((1 - q) / q) 1 := by
      have hinv := (hdenom.inv (by rw [hden1]; exact hq0.ne')).const_mul q
      refine hinv.congr_deriv ?_
      rw [hden1]
      field_simp [hq0.ne']
    have hrpow : HasDerivAt g (r * (1 - q) / q) 1 := by
      have hval1 : q / (1 - (1 - q) * (1 : ℝ)) = 1 := by
        rw [hden1, div_self hq0.ne']
      have hbase :=
        HasDerivAt.rpow_const hfrac (p := r) (Or.inl (by rw [hval1]; exact one_ne_zero))
      refine hbase.congr_deriv ?_
      rw [hval1, Real.one_rpow]
      ring
    exact (hrpow.congr_of_eventuallyEq hev).deriv

/-- Total expected number of transmitted codewords `E[M] = M_s + E[failures]` distributed as
`M_s` plus `negativeBinomialMeasure M_s (F(t₂; n, p_u))` equals `M_s / F(t₂; n, p_u)`
(eq. `\eqref{expmsgs}` and `\eqref{expmsgsproof}`). -/
theorem expectedTotalMsgs_eq_add_integral_negativeBinomial {M_s : ℕ} (hMs : 0 < M_s)
    {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) (t₂ n : ℕ) :
    (M_s : ℝ) +
        (∫ k : ℕ, (k : ℝ)
          ∂(TauCeti.Probability.negativeBinomialMeasure (M_s : ℝ)
            (binomCdf t₂ n (unreliableProb t₁ σ)))) =
      expectedTotalMsgs M_s t₁ t₂ n σ := by
  set q := binomCdf t₂ n (unreliableProb t₁ σ)
  have hpu0 : 0 ≤ unreliableProb t₁ σ := unreliableProb_nonneg ht₁ hσ
  have hpu1 : unreliableProb t₁ σ < 1 := unreliableProb_lt_one
  have hq0 : 0 < q := binomCdf_pos hpu0 hpu1
  have hq1 : q ≤ 1 := binomCdf_le_one hpu0 hpu1.le
  have hMs_pos : (0 : ℝ) < (M_s : ℝ) := Nat.cast_pos.mpr hMs
  rw [integral_negativeBinomialMeasure_eq hMs_pos hq0 hq1, expectedTotalMsgs_def]
  change (M_s : ℝ) + (M_s : ℝ) * (1 - q) / q = (M_s : ℝ) / q
  field_simp [hq0.ne']
  ring

/-! ### Ambient error, algorithmic error factor, and bias-corrected code rate -/

/-- Ambient environmental error `n M_s p_e` (Section IV, eq. `\eqref{ecapprox}`). -/
def ambientError (n M_s : ℕ) (σ : ℝ) : ℝ :=
  (n : ℝ) * (M_s : ℝ) * bitErrorProb σ

/-- Definitional expansion of `Papers.arxiv_2603_02031.ambientError`. -/
theorem ambientError_def (n M_s : ℕ) (σ : ℝ) :
    ambientError n M_s σ = (n : ℝ) * (M_s : ℝ) * bitErrorProb σ :=
  rfl

/-- Algorithmic error reduction factor `F(t₂ - 1; n - 1, p_u) / F(t₂; n, p_u)`
(Section IV, eq. `\eqref{contours}`). -/
def algorithmicErrorFactor (t₁ : ℝ) (t₂ n : ℕ) (σ : ℝ) : ℝ :=
  binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) / binomCdf t₂ n (unreliableProb t₁ σ)

/-- Definitional expansion of `Papers.arxiv_2603_02031.algorithmicErrorFactor`. -/
theorem algorithmicErrorFactor_def (t₁ : ℝ) (t₂ n : ℕ) (σ : ℝ) :
    algorithmicErrorFactor t₁ t₂ n σ =
      binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) / binomCdf t₂ n (unreliableProb t₁ σ) :=
  rfl

/-- Linearized expected column errors factorize as ambient error times algorithmic error factor:
`E[C]_lin = (n M_s p_e) * (F(t₂ - 1; n - 1, p_u) / F(t₂; n, p_u))`. -/
theorem expectedErrorColsLinear_eq_ambient_mul_algorithmic (n M_s t₂ : ℕ) (t₁ σ : ℝ) :
    expectedErrorColsLinear n M_s t₁ t₂ σ =
      ambientError n M_s σ * algorithmicErrorFactor t₁ t₂ n σ := by
  rw [expectedErrorColsLinear_def, ambientError_def, algorithmicErrorFactor_def]
  ring

/-- Algorithmic error factor lies in `(0, 1]` for `n ≥ 1`, `t₁ ≥ 0`, `t₂ ≥ 1`, and `σ > 0`. -/
theorem algorithmicErrorFactor_pos_le_one {n t₂ : ℕ} (hn : 0 < n) (ht₂ : 0 < t₂)
    {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) :
    0 < algorithmicErrorFactor t₁ t₂ n σ ∧ algorithmicErrorFactor t₁ t₂ n σ ≤ 1 := by
  rw [algorithmicErrorFactor_def]
  have hpu0 : 0 ≤ unreliableProb t₁ σ := unreliableProb_nonneg ht₁ hσ
  have hpu1 : unreliableProb t₁ σ < 1 := unreliableProb_lt_one
  have hnum : 0 < binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) := binomCdf_pos hpu0 hpu1
  have hden : 0 < binomCdf t₂ n (unreliableProb t₁ σ) := binomCdf_pos hpu0 hpu1
  refine ⟨div_pos hnum hden, (div_le_one hden).mpr (binomCdf_pred_sub_le hn ht₂ hpu0 hpu1.le)⟩

/-- When `M_s = n` (`n > 0`) and `t₁ ≥ 0`, `σ > 0`, the fixed-message-budget condition `E[M] = M`
(`M > 0`) holds if and only if `F(t₂; n, p_u) = n / M` (Section IV, eq. `\eqref{contours}`). -/
theorem expectedTotalMsgs_self_eq_iff {n M t₂ : ℕ} (hn : 0 < n) (hM : 0 < M)
    {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) :
    expectedTotalMsgs n t₁ t₂ n σ = (M : ℝ) ↔
      binomCdf t₂ n (unreliableProb t₁ σ) = (n : ℝ) / (M : ℝ) := by
  have hpu0 : 0 ≤ unreliableProb t₁ σ := unreliableProb_nonneg ht₁ hσ
  have hpu1 : unreliableProb t₁ σ < 1 := unreliableProb_lt_one
  have hcdf_pos : 0 < binomCdf t₂ n (unreliableProb t₁ σ) := binomCdf_pos hpu0 hpu1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [expectedTotalMsgs_def, div_eq_iff hcdf_pos.ne']
  constructor
  · intro h
    rw [eq_div_iff hM_pos.ne', mul_comm]
    exact h.symm
  · intro h
    rw [h, mul_div_cancel₀ _ hM_pos.ne']

/-- Along the fixed-message contour `F(t₂; n, p_u) = n / M` (`n > 0`, `M > 0`), the algorithmic
error factor simplifies to `(M / n) F(t₂ - 1; n - 1, p_u)`, reducing constrained minimization of
`E[C]_lin` to minimizing `F(t₂ - 1; n - 1, p_u)` (Section IV, eq. `\eqref{contours}`). -/
theorem algorithmicErrorFactor_eq_of_binomCdf_eq {n M t₂ : ℕ} (hn : 0 < n) (hM : 0 < M)
    {t₁ σ : ℝ} (hcontour : binomCdf t₂ n (unreliableProb t₁ σ) = (n : ℝ) / (M : ℝ)) :
    algorithmicErrorFactor t₁ t₂ n σ =
      ((M : ℝ) / (n : ℝ)) * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  rw [algorithmicErrorFactor_def, hcontour]
  field_simp [hn_ne, hM_ne]

/-- Bias-corrected code-rate lower bound (Section IV, eq. `\eqref{cresttheory}`):
if `k' - k ≥ (1 - k / n) E_C` and `E_C < n`, then `k / n ≤ (k' - E_C) / (n - E_C)`, with equality
when `k' - k = (1 - k / n) E_C`. -/
theorem codeRate_le_corrected_of_rank_excess {k k' n : ℕ} {ec : ℝ} (hn : 0 < n)
    (hec : ec < (n : ℝ)) (hexcess : (1 - codeRate k n) * ec ≤ (k' : ℝ) - (k : ℝ)) :
    codeRate k n ≤ ((k' : ℝ) - ec) / ((n : ℝ) - ec) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : 0 < (n : ℝ) - ec := sub_pos.mpr hec
  rw [codeRate_def] at hexcess ⊢
  rw [le_div_iff₀ hden, div_mul_eq_mul_div, div_le_iff₀ hn_pos]
  have hscaled : ((n : ℝ) - (k : ℝ)) * ec ≤ (n : ℝ) * ((k' : ℝ) - (k : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hexcess hn_pos.le
    calc
      ((n : ℝ) - (k : ℝ)) * ec
          = (n : ℝ) * ((1 - (k : ℝ) / (n : ℝ)) * ec) := by
            field_simp [hn_pos.ne']
      _ ≤ (n : ℝ) * ((k' : ℝ) - (k : ℝ)) := hmul
  linarith

/-- Exact equality in `\eqref{cresttheory}` when the parity-check rank excess satisfies
`k' - k = (1 - k / n) E_C` and `E_C ≠ n`. -/
theorem codeRate_eq_corrected_of_rank_excess_eq {k k' n : ℕ} {ec : ℝ} (hn : 0 < n)
    (hec : ec ≠ (n : ℝ)) (hexcess : (k' : ℝ) - (k : ℝ) = (1 - codeRate k n) * ec) :
    codeRate k n = ((k' : ℝ) - ec) / ((n : ℝ) - ec) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : (n : ℝ) - ec ≠ 0 := sub_ne_zero.mpr hec.symm
  rw [codeRate_def] at hexcess ⊢
  rw [eq_div_iff hden, div_mul_eq_mul_div, div_eq_iff hn_pos.ne']
  have hscaled : ((n : ℝ) - (k : ℝ)) * ec = (n : ℝ) * ((k' : ℝ) - (k : ℝ)) := by
    calc
      ((n : ℝ) - (k : ℝ)) * ec
          = (n : ℝ) * ((1 - (k : ℝ) / (n : ℝ)) * ec) := by
            field_simp [hn_pos.ne']
      _ = (n : ℝ) * ((k' : ℝ) - (k : ℝ)) := by rw [hexcess]
  linarith

/-- For `n > 0`, `t₂ > 0`, `t₁ ≥ 0`, and `σ > 0`, the closed-form expected erroneous column count
`expectedErrorCols n M_s t₁ t₂ σ` is strictly increasing in the number of suitable codewords `M_s`.
-/
theorem expectedErrorCols_strictMono_M_s {n t₂ M₁ M₂ : ℕ} (hn : 0 < n) (ht₂ : 0 < t₂)
    {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) (hM : M₁ < M₂) :
    expectedErrorCols n M₁ t₁ t₂ σ < expectedErrorCols n M₂ t₁ t₂ σ := by
  rw [expectedErrorCols_def, expectedErrorCols_def]
  set q := bitErrorProb σ * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) /
    binomCdf t₂ n (unreliableProb t₁ σ)
  have hq_pos : 0 < q := (rowErrorProbApprox_pos_le_one hn ht₂ ht₁ hσ).1
  have hpu0 : 0 ≤ unreliableProb t₁ σ := unreliableProb_nonneg ht₁ hσ
  have hpu1 : unreliableProb t₁ σ < 1 := unreliableProb_lt_one
  have hnum_pos : 0 < binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) := binomCdf_pos hpu0 hpu1
  have hden_pos : 0 < binomCdf t₂ n (unreliableProb t₁ σ) := binomCdf_pos hpu0 hpu1
  have hpe_lt : bitErrorProb σ < 1 / 2 := bitErrorProb_lt_half hσ
  have hcdf_le : binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) ≤
      binomCdf t₂ n (unreliableProb t₁ σ) :=
    binomCdf_pred_sub_le hn ht₂ hpu0 hpu1.le
  have hq_lt : q < 1 := by
    rw [div_lt_one hden_pos]
    calc
      bitErrorProb σ * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ)
          ≤ (1 / 2) * binomCdf t₂ n (unreliableProb t₁ σ) :=
            mul_le_mul hpe_lt.le hcdf_le hnum_pos.le (by norm_num)
      _ < 1 * binomCdf t₂ n (unreliableProb t₁ σ) :=
          mul_lt_mul_of_pos_right (by norm_num) hden_pos
      _ = binomCdf t₂ n (unreliableProb t₁ σ) := one_mul _
  have hpow : (1 - q) ^ M₂ < (1 - q) ^ M₁ :=
    pow_lt_pow_right_of_lt_one₀ (sub_pos.mpr hq_lt) (sub_lt_self 1 hq_pos) hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  nlinarith

/-- For `n > 0`, `t₂ > 0`, `t₁ ≥ 0`, and `σ > 0`, the linearized expected erroneous column count
`expectedErrorColsLinear n M_s t₁ t₂ σ` is strictly increasing in `M_s`. -/
theorem expectedErrorColsLinear_strictMono_M_s {n t₂ M₁ M₂ : ℕ} (hn : 0 < n) (ht₂ : 0 < t₂)
    {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) (hM : M₁ < M₂) :
    expectedErrorColsLinear n M₁ t₁ t₂ σ < expectedErrorColsLinear n M₂ t₁ t₂ σ := by
  rw [expectedErrorColsLinear_def, expectedErrorColsLinear_def]
  set q := bitErrorProb σ * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) /
    binomCdf t₂ n (unreliableProb t₁ σ)
  have hq_pos : 0 < q := (rowErrorProbApprox_pos_le_one hn ht₂ ht₁ hσ).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_lt : (M₁ : ℝ) < (M₂ : ℝ) := Nat.cast_lt.mpr hM
  have h1 : (n : ℝ) * (M₁ : ℝ) * bitErrorProb σ *
      binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) /
      binomCdf t₂ n (unreliableProb t₁ σ) = (M₁ : ℝ) * ((n : ℝ) * q) := by
    dsimp only [q]
    ring
  have h2 : (n : ℝ) * (M₂ : ℝ) * bitErrorProb σ *
      binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) /
      binomCdf t₂ n (unreliableProb t₁ σ) = (M₂ : ℝ) * ((n : ℝ) * q) := by
    dsimp only [q]
    ring
  rw [h1, h2]
  exact mul_lt_mul_of_pos_right hM_lt (mul_pos hn_pos hq_pos)

/-- Constrained fixed-message-budget contour minimization equivalence: on the contour
`F(t₂; n, p_u) = n / M` (`n > 0`, `M > 0`), a threshold pair `(t₁*, t₂*)` minimizes
`algorithmicErrorFactor` if and only if it minimizes the shifted Binomial CDF
`F(t₂ - 1; n - 1, p_u)`. -/
theorem isMinOn_algorithmicErrorFactor_iff {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (σ : ℝ) (p_opt : ℝ × ℕ)
    (hp : p_opt ∈ {p : ℝ × ℕ | binomCdf p.2 n (unreliableProb p.1 σ) = (n : ℝ) / (M : ℝ)}) :
    IsMinOn (fun p : ℝ × ℕ ↦ algorithmicErrorFactor p.1 p.2 n σ)
        {p : ℝ × ℕ | binomCdf p.2 n (unreliableProb p.1 σ) = (n : ℝ) / (M : ℝ)} p_opt ↔
      IsMinOn (fun p : ℝ × ℕ ↦ binomCdf (p.2 - 1) (n - 1) (unreliableProb p.1 σ))
        {p : ℝ × ℕ | binomCdf p.2 n (unreliableProb p.1 σ) = (n : ℝ) / (M : ℝ)} p_opt := by
  have hscale_pos : 0 < (M : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hn)
  rw [isMinOn_iff, isMinOn_iff]
  refine forall₂_congr fun p hpmem ↦ ?_
  rw [algorithmicErrorFactor_eq_of_binomCdf_eq hn hM hp,
    algorithmicErrorFactor_eq_of_binomCdf_eq hn hM hpmem,
    mul_le_mul_iff_right₀ hscale_pos]

end

end Papers.arxiv_2603_02031

end
