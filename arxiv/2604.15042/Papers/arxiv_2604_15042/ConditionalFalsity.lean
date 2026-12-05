module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.ConsecutiveFactorsConjectures
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli

/-!
# Conditional Falsity of Erdős Problem #679 and Largest Gaps in Random Sequences

This module formalizes the paper-specific open conjectures stated in the introduction and Section 7
of `main__1_.tex` (v3) as canonical `Prop` predicates under standard
Lean axioms (importing `ArithmeticFunction.Erdos413Conjecture`,
`ArithmeticFunction.Erdos826Conjecture`, and `ArithmeticFunction.Erdos679Conjecture*` from
`PaperLib`), together with the conditional disproof of Erdős Problem #679, the conditional proof
of the sharpness conjecture for `n - k`, the conditional optimality of exponent `1` in the divisor
bound, and the Borel–Cantelli largest-gap lemma for independent Bernoulli random variables.

## Main declarations

- `Papers.arxiv_2604_15042.MainThmSharpnessConjecture`,
  `Papers.arxiv_2604_15042.MainThmMinusSharpnessConjecture` (with `_def` lemmas):
  sharpness conjectures for the `ω` bounds in `n + k` and `n - k`.
- `Papers.arxiv_2604_15042.StrongAverageNumbersConjecture`,
  `Papers.arxiv_2604_15042.WeakAverageNumbersConjecture`,
  `Papers.arxiv_2604_15042.DivisorOptimalityConjecture` (with `_def` lemmas):
  short-interval conjectures for integers with many distinct prime factors.
- `Papers.arxiv_2604_15042.false_erdos679_of_weakAverageNumbers`,
  `Papers.arxiv_2604_15042.not_erdos679ConjecturePart1_of_weakAverageNumbers`,
  `Papers.arxiv_2604_15042.not_erdos679Conjecture_of_weakAverageNumbers`:
  conditional disproof of Erdős Problem #679 from `WeakAverageNumbersConjecture`.
- `Papers.arxiv_2604_15042.mainThmMinusSharpnessConjecture_strong_of_strongAverageNumbers`,
  `Papers.arxiv_2604_15042.mainThmMinusSharpnessConjecture_of_strongAverageNumbers`:
  conditional proof of `MainThmMinusSharpnessConjecture` from `StrongAverageNumbersConjecture`.
- `Papers.arxiv_2604_15042.not_divisor_sublinear_of_conjecture`,
  `Papers.arxiv_2604_15042.not_exists_divisor_sublinear_infinite_of_conjecture`:
  conditional optimality of exponent `1` in `τ(n + k) ≪ k ^ (1 - ε)`.
- `Papers.arxiv_2604_15042.ae_infinite_successes`,
  `Papers.arxiv_2604_15042.probability_largest_gap_eventually`,
  `Papers.arxiv_2604_15042.probability_largest_gap`,
  `Papers.arxiv_2604_15042.probability_largest_gap_of_smooth`:
  almost-sure upper bound on normalized gaps between consecutive successes of independent
  Bernoulli random variables with success probability `1 / f(n)`.

## Source correspondence

Corresponds to `main__1_.tex` (v3):
- `\label{conj:erdos413}`: `ArithmeticFunction.Erdos413Conjecture`.
- `\label{conj:erdos826}`: `ArithmeticFunction.Erdos826Conjecture`.
- `\label{conj:erdos679}`: `ArithmeticFunction.Erdos679ConjecturePart1`,
  `ArithmeticFunction.Erdos679ConjecturePart2`, `ArithmeticFunction.Erdos679Conjecture`.
- `\label{conj:mainthm}`: `MainThmSharpnessConjecture`.
- `\label{conj:newerdos679}`: `MainThmMinusSharpnessConjecture`.
- `\label{lem:probabilitylargestgap}`: `ae_infinite_successes`,
  `probability_largest_gap_eventually`, `probability_largest_gap`,
  `probability_largest_gap_of_smooth`.
- `\label{conj:strongaveragenumbers}`: `StrongAverageNumbersConjecture`.
- `\label{conj:weakaveragenumbers}`: `WeakAverageNumbersConjecture`.
- `\label{thm:falseerdos}`: `false_erdos679_of_weakAverageNumbers`,
  `not_erdos679ConjecturePart1_of_weakAverageNumbers`,
  `not_erdos679Conjecture_of_weakAverageNumbers`,
  `mainThmMinusSharpnessConjecture_strong_of_strongAverageNumbers`,
  `mainThmMinusSharpnessConjecture_of_strongAverageNumbers`.
- Section 7 divisor exponent-1 optimality deduction: `DivisorOptimalityConjecture`,
  `not_divisor_sublinear_of_conjecture`, `not_exists_divisor_sublinear_infinite_of_conjecture`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2604_15042

/-! ### Open Conjectures -/

/-- Sharpness conjecture for consecutive integers `n + k`: for every `ε > 0` and all sufficiently
large `n`, there exists `k ≥ 2` with `ω(n + k) > (1 - ε) * log k`. -/
def MainThmSharpnessConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ∃ k : ℕ, 2 ≤ k ∧
      (1 - ε) * Real.log k < (ArithmeticFunction.cardDistinctFactors (n + k) : ℝ)

/-- Definitional unfolding of `MainThmSharpnessConjecture`. -/
lemma mainThmSharpnessConjecture_def :
    MainThmSharpnessConjecture =
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
        ∃ k : ℕ, 2 ≤ k ∧
          (1 - ε) * Real.log k < (ArithmeticFunction.cardDistinctFactors (n + k) : ℝ)) :=
  rfl

/-- Sharpness conjecture for consecutive integers `n - k`: for every `ε > 0` and all sufficiently
large `n`, there exists `1 < k < n` with `ω(n - k) > (1 - ε) * log k`. -/
def MainThmMinusSharpnessConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ∃ k : ℕ, 1 < k ∧ k < n ∧
      (1 - ε) * Real.log k < (ArithmeticFunction.cardDistinctFactors (n - k) : ℝ)

/-- Definitional unfolding of `MainThmMinusSharpnessConjecture`. -/
lemma mainThmMinusSharpnessConjecture_def :
    MainThmMinusSharpnessConjecture =
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
        ∃ k : ℕ, 1 < k ∧ k < n ∧
          (1 - ε) * Real.log k < (ArithmeticFunction.cardDistinctFactors (n - k) : ℝ)) :=
  rfl

/-- Strong short-interval conjecture for integers with many distinct prime factors: there exists
`C > 0` such that every sufficiently large interval `(x - C * log x * √(log (log x)), x]` contains
an integer `n ≥ 16` with `ω(n) ≥ log (log n)`. -/
def StrongAverageNumbersConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
    ∃ n : ℕ, 16 ≤ n ∧
      x - C * Real.log x * Real.sqrt (Real.log (Real.log x)) < (n : ℝ) ∧
      (n : ℝ) ≤ x ∧
      Real.log (Real.log n) ≤ (ArithmeticFunction.cardDistinctFactors n : ℝ)

/-- Definitional unfolding of `StrongAverageNumbersConjecture`. -/
lemma strongAverageNumbersConjecture_def :
    StrongAverageNumbersConjecture =
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
        ∃ n : ℕ, 16 ≤ n ∧
          x - C * Real.log x * Real.sqrt (Real.log (Real.log x)) < (n : ℝ) ∧
          (n : ℝ) ≤ x ∧
          Real.log (Real.log n) ≤ (ArithmeticFunction.cardDistinctFactors n : ℝ)) :=
  rfl

/-- Weak short-interval conjecture for integers with many distinct prime factors: there exist
`1 ≤ d < C₀` such that every sufficiently large interval `(x - (log (x / 2))^d, x]` contains an
integer `n ≥ 16` with `ω(n) ≥ C₀ * log (log n) / log (log (log n))`. -/
def WeakAverageNumbersConjecture : Prop :=
  ∃ C₀ d : ℝ, 1 ≤ d ∧ d < C₀ ∧ ∀ᶠ x : ℝ in Filter.atTop,
    ∃ n : ℕ, 16 ≤ n ∧
      x - (Real.log (x / 2)) ^ d < (n : ℝ) ∧
      (n : ℝ) ≤ x ∧
      C₀ * Real.log (Real.log n) / Real.log (Real.log (Real.log n)) ≤
        (ArithmeticFunction.cardDistinctFactors n : ℝ)

/-- Definitional unfolding of `WeakAverageNumbersConjecture`. -/
lemma weakAverageNumbersConjecture_def :
    WeakAverageNumbersConjecture =
      (∃ C₀ d : ℝ, 1 ≤ d ∧ d < C₀ ∧ ∀ᶠ x : ℝ in Filter.atTop,
        ∃ n : ℕ, 16 ≤ n ∧
          x - (Real.log (x / 2)) ^ d < (n : ℝ) ∧
          (n : ℝ) ≤ x ∧
          C₀ * Real.log (Real.log n) / Real.log (Real.log (Real.log n)) ≤
            (ArithmeticFunction.cardDistinctFactors n : ℝ)) :=
  rfl

/-- Short-interval conjecture predicting the optimality of exponent `1` in the divisor bound: for
every `δ > 0` and all sufficiently large `x`, the interval `(x - (log x)^(2 * log 2 + δ), x]`
contains an integer `m ≥ 16` with `ω(m) ≥ 2 * log (log m)`. -/
def DivisorOptimalityConjecture : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in Filter.atTop,
    ∃ m : ℕ, 16 ≤ m ∧
      x - (Real.log x) ^ (2 * Real.log 2 + δ) < (m : ℝ) ∧
      (m : ℝ) ≤ x ∧
      2 * Real.log (Real.log m) ≤ (ArithmeticFunction.cardDistinctFactors m : ℝ)

/-- Definitional unfolding of `DivisorOptimalityConjecture`. -/
lemma divisorOptimalityConjecture_def :
    DivisorOptimalityConjecture =
      (∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in Filter.atTop,
        ∃ m : ℕ, 16 ≤ m ∧
          x - (Real.log x) ^ (2 * Real.log 2 + δ) < (m : ℝ) ∧
          (m : ℝ) ≤ x ∧
          2 * Real.log (Real.log m) ≤ (ArithmeticFunction.cardDistinctFactors m : ℝ)) :=
  rfl

/-! ### Conditional Disproof of Erdős Problem #679 and Sharpness Consequences -/

private lemma monotoneOn_div_log :
    MonotoneOn (fun u : ℝ ↦ u / Real.log u) (Set.Ici (Real.exp 1)) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u / Real.log u) (Set.Ici (Real.exp 1)) := by
    refine continuousOn_id.div (Real.continuousOn_log.mono ?_) ?_
    · intro u hu
      exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) hu)
    · intro u hu
      have hlu : 1 ≤ Real.log u := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hu
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one hlu)
  have hdiff : DifferentiableOn ℝ (fun u : ℝ ↦ u / Real.log u)
      (interior (Set.Ici (Real.exp 1))) := by
    rw [interior_Ici]
    intro u hu
    have hu_pos : 0 < u := lt_trans (Real.exp_pos 1) hu
    have hlu_pos : 0 < Real.log u := by
      have : 1 < Real.log u := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hu
      linarith
    exact ((hasDerivAt_id u).div (Real.hasDerivAt_log hu_pos.ne')
      hlu_pos.ne').differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 1)) hcont hdiff ?_
  rw [interior_Ici]
  intro u hu
  have hu_pos : 0 < u := lt_trans (Real.exp_pos 1) hu
  have hlu_gt : 1 < Real.log u := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hu
  have hderiv : HasDerivAt (fun x : ℝ ↦ x / Real.log x)
      ((1 * Real.log u - u * u⁻¹) / (Real.log u) ^ 2) u :=
    (hasDerivAt_id u).div (Real.hasDerivAt_log hu_pos.ne') (by linarith)
  rw [hderiv.deriv, one_mul, mul_inv_cancel₀ hu_pos.ne']
  exact div_nonneg (by linarith) (sq_nonneg _)

private lemma exp_exp_one_le_thirty : Real.exp (Real.exp 1) ≤ (30 : ℝ) := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr h1
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h4 : (Real.exp 1) ^ 3 < 3 ^ 3 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  linarith

private lemma eventually_log_rpow_le_quarter {d : ℝ} (hd : 0 < d) :
    ∀ᶠ y : ℝ in Filter.atTop, (Real.log y) ^ d ≤ y / 4 := by
  have h_littleO := isLittleO_log_rpow_atTop (r := 1 / (2 * d)) (by positivity)
  have h_bound := h_littleO.bound zero_lt_one
  filter_upwards [h_bound, eventually_ge_atTop (16 : ℝ)] with y hy hy16
  have hy_pos : 0 < y := by linarith
  have hlog_nonneg : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hlog_le : Real.log y ≤ y ^ (1 / (2 * d)) := by
    rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg (by positivity), one_mul] at hy
    exact hy
  calc
    (Real.log y) ^ d ≤ (y ^ (1 / (2 * d))) ^ d :=
      Real.rpow_le_rpow hlog_nonneg hlog_le hd.le
    _ = y ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_mul hy_pos.le]
      congr 1
      field_simp
    _ = Real.sqrt y := (Real.sqrt_eq_rpow y).symm
    _ ≤ y / 4 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith

private lemma tendsto_natCast_sub_const_div_two (M : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) - (M : ℝ)) / 2) atTop atTop :=
  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const zero_lt_two

private lemma log_div_log_log_lt_of_bounds {C₀ d δ L : ℝ} {k m : ℕ}
    (hd : 1 ≤ d) (hδ_pos : 0 < δ) (hC₀ : 1 ≤ C₀)
    (hcoef_eq : C₀ - (1 + δ) * d = (C₀ - d) / 2)
    (hlogL_ge_e : Real.exp 1 ≤ Real.log L) (hL_gt_one : 1 < L)
    (h5 : (1 + δ) * Real.log 2 < ((C₀ - d) / 2) * Real.log L)
    (hk_ge_30 : (30 : ℝ) ≤ (k : ℝ)) (hk_le_K : (k : ℝ) ≤ 2 * L ^ d)
    (hlogm_ge_L : L ≤ Real.log (m : ℝ)) :
    (1 + δ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) <
      C₀ * Real.log (Real.log (m : ℝ)) / Real.log (Real.log (Real.log (m : ℝ))) := by
  set K : ℝ := 2 * L ^ d
  have hlogL_gt_one : 1 < Real.log L :=
    lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hlogL_ge_e
  have hloglogL_pos : 0 < Real.log (Real.log L) := Real.log_pos hlogL_gt_one
  have hlogk_ge_e : Real.exp 1 ≤ Real.log (k : ℝ) := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_le_log (Real.exp_pos _) (le_trans exp_exp_one_le_thirty hk_ge_30)
  have hlogK_ge_e : Real.exp 1 ≤ Real.log K :=
    le_trans hlogk_ge_e (Real.log_le_log (by linarith) hk_le_K)
  have h_mono_k :
      Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) ≤
        Real.log K / Real.log (Real.log K) :=
    monotoneOn_div_log hlogk_ge_e hlogK_ge_e (Real.log_le_log (by linarith) hk_le_K)
  have hlogK_eq : Real.log K = Real.log 2 + d * Real.log L := by
    dsimp only [K]
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos (by linarith) d)),
      Real.log_rpow (by linarith)]
  have hlogK_ge_logL : Real.log L ≤ Real.log K := by
    rw [hlogK_eq]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have hloglogK_ge : Real.log (Real.log L) ≤ Real.log (Real.log K) :=
    Real.log_le_log (by linarith) hlogK_ge_logL
  have hlogK_pos : 0 < Real.log K := lt_of_lt_of_le (by linarith) hlogK_ge_logL
  have h_step2 :
      Real.log K / Real.log (Real.log K) ≤
        (Real.log 2 + d * Real.log L) / Real.log (Real.log L) := by
    rw [← hlogK_eq]
    exact div_le_div_of_nonneg_left hlogK_pos.le hloglogL_pos hloglogK_ge
  have h_step3 :
      (1 + δ) * ((Real.log 2 + d * Real.log L) / Real.log (Real.log L)) <
        C₀ * Real.log L / Real.log (Real.log L) := by
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hloglogL_pos]
    nlinarith
  have hloglogm_ge : Real.log L ≤ Real.log (Real.log (m : ℝ)) :=
    Real.log_le_log (by linarith) hlogm_ge_L
  have h_mono_m :
      Real.log L / Real.log (Real.log L) ≤
        Real.log (Real.log (m : ℝ)) / Real.log (Real.log (Real.log (m : ℝ))) :=
    monotoneOn_div_log hlogL_ge_e (le_trans hlogL_ge_e hloglogm_ge) hloglogm_ge
  calc
    (1 + δ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))
        = (1 + δ) * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) := by ring
    _ ≤ (1 + δ) * (Real.log K / Real.log (Real.log K)) :=
      mul_le_mul_of_nonneg_left h_mono_k (by linarith)
    _ ≤ (1 + δ) * ((Real.log 2 + d * Real.log L) / Real.log (Real.log L)) :=
      mul_le_mul_of_nonneg_left h_step2 (by linarith)
    _ < C₀ * Real.log L / Real.log (Real.log L) := h_step3
    _ = C₀ * (Real.log L / Real.log (Real.log L)) := by ring
    _ ≤ C₀ * (Real.log (Real.log (m : ℝ)) / Real.log (Real.log (Real.log (m : ℝ)))) :=
      mul_le_mul_of_nonneg_left h_mono_m (by linarith)
    _ = C₀ * Real.log (Real.log (m : ℝ)) / Real.log (Real.log (Real.log (m : ℝ))) := by ring

/-- Assuming `WeakAverageNumbersConjecture`, there exists `δ > 0` such that for every `k₀` and
every sufficiently large `n`, there exists `k₀ ≤ k < n` with
`ω(n - k) > (1 + δ) * log k / log (log k)`. -/
theorem false_erdos679_of_weakAverageNumbers (h : WeakAverageNumbersConjecture) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k₀ : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      ∃ k : ℕ, k₀ ≤ k ∧ k < n ∧
        (1 + δ) * Real.log k / Real.log (Real.log k) <
          (ArithmeticFunction.cardDistinctFactors (n - k) : ℝ) := by
  rw [weakAverageNumbersConjecture_def] at h
  rcases h with ⟨C₀, d, hd, hdC₀, h_ev⟩
  have hC₀ : 1 ≤ C₀ := by linarith
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  refine ⟨(C₀ / d - 1) / 2, ?_, ?_⟩
  · have h1 : 1 < C₀ / d := (one_lt_div hd_pos).mpr hdC₀
    linarith
  · intro k₀
    set M : ℕ := max k₀ 30
    set δ : ℝ := (C₀ / d - 1) / 2
    have hδ_pos : 0 < δ := by
      have : 1 < C₀ / d := (one_lt_div hd_pos).mpr hdC₀
      dsimp only [δ]
      linarith
    have h_sub_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) - (M : ℝ)) atTop atTop := by
      simpa [sub_eq_add_neg] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := -(M : ℝ)))
    have h_div_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) / 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const zero_lt_two
    have h_log_tendsto : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp h_div_tendsto
    have h_loglog_tendsto :
        Tendsto (fun n : ℕ ↦ Real.log (Real.log ((n : ℝ) / 2))) atTop atTop :=
      Real.tendsto_log_atTop.comp h_log_tendsto
    have h_rpow_tendsto :
        Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) / 2)) ^ d) atTop atTop :=
      (tendsto_rpow_atTop hd_pos).comp h_log_tendsto
    have h1 := h_sub_tendsto.eventually h_ev
    have h2 : ∀ᶠ n : ℕ in atTop,
        (Real.log (((n : ℝ) - (M : ℝ)) / 2)) ^ d ≤ (((n : ℝ) - (M : ℝ)) / 2) / 4 :=
      (tendsto_natCast_sub_const_div_two M).eventually (eventually_log_rpow_le_quarter hd_pos)
    have h3 : ∀ᶠ n : ℕ in atTop, (M : ℝ) ≤ (Real.log ((n : ℝ) / 2)) ^ d :=
      h_rpow_tendsto.eventually (eventually_ge_atTop (M : ℝ))
    have h4 : ∀ᶠ n : ℕ in atTop, Real.exp 1 ≤ Real.log (Real.log ((n : ℝ) / 2)) :=
      h_loglog_tendsto.eventually (eventually_ge_atTop (Real.exp 1))
    have h5 : ∀ᶠ n : ℕ in atTop,
        (1 + δ) * Real.log 2 < ((C₀ - d) / 2) * Real.log (Real.log ((n : ℝ) / 2)) := by
      have ht : Tendsto (fun n : ℕ ↦ ((C₀ - d) / 2) * Real.log (Real.log ((n : ℝ) / 2)))
          atTop atTop :=
        Tendsto.const_mul_atTop (by linarith) h_loglog_tendsto
      exact ht.eventually (eventually_gt_atTop ((1 + δ) * Real.log 2))
    have h6 : ∀ᶠ n : ℕ in atTop, 4 * (M : ℝ) + 4 ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4 * (M : ℝ) + 4))
    filter_upwards [h1, h2, h3, h4, h5, h6] with n h1n h2n h3n h4n h5n h6n
    rcases h1n with ⟨m, _hm16, hm_gt, hm_le, hm_omega⟩
    have hm_ge_half : (n : ℝ) / 2 < (m : ℝ) := by linarith
    have hm_pos : 0 < m := by
      have : (0 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    have hm_le_n : m ≤ n := by
      have : (m : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have hM_add_le : m + M ≤ n := by
      have : (m : ℝ) + (M : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨n - m, ?_, Nat.sub_lt (by omega) hm_pos, ?_⟩
    · have hk₀M : k₀ ≤ M := le_max_left _ _
      omega
    · rw [Nat.sub_sub_self hm_le_n]
      set k : ℕ := n - m
      set L : ℝ := Real.log ((n : ℝ) / 2)
      have hk_ge_30 : (30 : ℝ) ≤ (k : ℝ) := by
        have h30M : 30 ≤ M := le_max_right _ _
        have : 30 ≤ k := by omega
        exact_mod_cast this
      have hL_gt_one : 1 < L := by
        by_contra hle
        push Not at hle
        have hlogL_gt_one : 1 < Real.log L :=
          lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) h4n
        have : Real.log L ≤ 0 := Real.log_nonpos (Real.log_nonneg (by linarith)) hle
        linarith
      have hk_cast : (k : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm_le_n
      have hk_le_K : (k : ℝ) ≤ 2 * L ^ d := by
        have hlog_xm_le : Real.log (((n : ℝ) - (M : ℝ)) / 2) ≤ L :=
          Real.log_le_log (by linarith) (by linarith)
        have hrpow_le : (Real.log (((n : ℝ) - (M : ℝ)) / 2)) ^ d ≤ L ^ d :=
          Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog_xm_le hd_pos.le
        linarith
      have hcoef_eq : C₀ - (1 + δ) * d = (C₀ - d) / 2 := by
        dsimp only [δ]
        field_simp
        ring
      have hlt := log_div_log_log_lt_of_bounds hd hδ_pos hC₀ hcoef_eq h4n hL_gt_one h5n
        hk_ge_30 hk_le_K (Real.log_le_log (by linarith) hm_ge_half.le)
      exact lt_of_lt_of_le hlt hm_omega

/-- `WeakAverageNumbersConjecture` disproves the first part of Erdős Problem #679. -/
theorem not_erdos679ConjecturePart1_of_weakAverageNumbers (h : WeakAverageNumbersConjecture) :
    ¬ ArithmeticFunction.Erdos679ConjecturePart1 := by
  intro h679
  rcases false_erdos679_of_weakAverageNumbers h with ⟨δ, hδ, hfalse⟩
  rw [ArithmeticFunction.erdos679ConjecturePart1_def] at h679
  rcases h679 δ hδ with ⟨k₀, hinf⟩
  rcases eventually_atTop.mp (hfalse k₀) with ⟨N, hN⟩
  rcases hinf.exists_gt N with ⟨n, hn_mem, hn_gt⟩
  rcases hN n (le_of_lt hn_gt) with ⟨k, hk₀, hkn, hlt⟩
  exact not_lt_of_ge (hn_mem k hk₀ hkn) hlt

/-- `WeakAverageNumbersConjecture` disproves Erdős Problem #679. -/
theorem not_erdos679Conjecture_of_weakAverageNumbers (h : WeakAverageNumbersConjecture) :
    ¬ ArithmeticFunction.Erdos679Conjecture := fun h679 ↦
  not_erdos679ConjecturePart1_of_weakAverageNumbers h
    (ArithmeticFunction.erdos679ConjecturePart1_of_erdos679Conjecture h679)

private lemma eventually_mul_log_sqrt_log_log_le_quarter {C : ℝ} (hC : 0 < C) :
    ∀ᶠ x : ℝ in Filter.atTop,
      C * Real.log x * Real.sqrt (Real.log (Real.log x)) ≤ x / 4 := by
  have h_littleO := isLittleO_log_rpow_atTop (r := (1 : ℝ) / 4) (by norm_num)
  have h_bound := h_littleO.bound zero_lt_one
  filter_upwards [h_bound, eventually_ge_atTop (max 16 ((4 * C) ^ 2))] with x hx hx_large
  have hx16 : (16 : ℝ) ≤ x := le_trans (le_max_left _ _) hx_large
  have hxC : (4 * C) ^ 2 ≤ x := le_trans (le_max_right _ _) hx_large
  have hx_pos : 0 < x := by linarith
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog_le : Real.log x ≤ x ^ ((1 : ℝ) / 4) := by
    rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg (by positivity), one_mul] at hx
    exact hx
  have hsqrt_le : Real.sqrt (Real.log (Real.log x)) ≤ Real.log x := by
    by_cases hll : Real.log (Real.log x) ≤ 0
    · rw [Real.sqrt_eq_zero_of_nonpos hll]
      exact hlog_nonneg
    · push Not at hll
      have hlog_gt_one : 1 < Real.log x := by
        by_contra hle
        push Not at hle
        have := Real.log_nonpos hlog_nonneg hle
        linarith
      have h1 : Real.log (Real.log x) ≤ Real.log x :=
        le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
      by_cases hle1 : Real.log (Real.log x) ≤ 1
      · exact le_trans (Real.sqrt_le_one.mpr hle1) hlog_gt_one.le
      · push Not at hle1
        have h2 : Real.sqrt (Real.log (Real.log x)) ≤ Real.log (Real.log x) := by
          rw [Real.sqrt_le_left hll.le]
          nlinarith
        exact le_trans h2 h1
  have hprod : Real.log x * Real.sqrt (Real.log (Real.log x)) ≤ Real.sqrt x := by
    calc
      Real.log x * Real.sqrt (Real.log (Real.log x))
          ≤ Real.log x * Real.log x := mul_le_mul_of_nonneg_left hsqrt_le hlog_nonneg
      _ ≤ x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) :=
        mul_le_mul hlog_le hlog_le hlog_nonneg (by positivity)
      _ = x ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hx_pos]
        norm_num
      _ = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  have h4C : 4 * C ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by linarith) hx_pos.le]
    linarith
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
  calc
    C * Real.log x * Real.sqrt (Real.log (Real.log x))
        = C * (Real.log x * Real.sqrt (Real.log (Real.log x))) := by ring
    _ ≤ C * Real.sqrt x := mul_le_mul_of_nonneg_left hprod hC.le
    _ ≤ (Real.sqrt x / 4) * Real.sqrt x := by nlinarith [Real.sqrt_nonneg x]
    _ = x / 4 := by linarith

private lemma eventually_short_interval_lt_log_rpow {C p : ℝ} (hC : 0 < C) (hp : 1 < p)
    (M : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (M : ℝ) + C * Real.log (n : ℝ) * Real.sqrt (Real.log (Real.log (n : ℝ))) <
        (Real.log ((n : ℝ) / 2)) ^ p := by
  set r : ℝ := (p - 1) / 2
  have hr_pos : 0 < r := by
    dsimp only [r]
    linarith
  have h_div_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const zero_lt_two
  have h_u_tendsto : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp h_div_tendsto
  have h_2u_tendsto : Tendsto (fun n : ℕ ↦ 2 * Real.log ((n : ℝ) / 2)) atTop atTop :=
    Tendsto.const_mul_atTop zero_lt_two h_u_tendsto
  have h_littleO := (isLittleO_log_rpow_atTop hr_pos).bound zero_lt_one
  have h1 : ∀ᶠ n : ℕ in atTop,
      ‖Real.log (2 * Real.log ((n : ℝ) / 2))‖ ≤
        1 * ‖(2 * Real.log ((n : ℝ) / 2)) ^ r‖ :=
    h_2u_tendsto.eventually h_littleO
  have h2 : ∀ᶠ n : ℕ in atTop,
      2 * C * (2 : ℝ) ^ r ≤ (1 / 2) * (Real.log ((n : ℝ) / 2)) ^ r := by
    have ht : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.log ((n : ℝ) / 2)) ^ r) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) ((tendsto_rpow_atTop hr_pos).comp h_u_tendsto)
    exact ht.eventually (eventually_ge_atTop (2 * C * (2 : ℝ) ^ r))
  have h3 : ∀ᶠ n : ℕ in atTop,
      (M : ℝ) < (1 / 2) * (Real.log ((n : ℝ) / 2)) ^ p := by
    have ht : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.log ((n : ℝ) / 2)) ^ p) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_rpow_atTop (by linarith : 0 < p)).comp h_u_tendsto)
    exact ht.eventually (eventually_gt_atTop (M : ℝ))
  have h4 : ∀ᶠ n : ℕ in atTop, Real.exp 1 ≤ Real.log ((n : ℝ) / 2) :=
    h_u_tendsto.eventually (eventually_ge_atTop (Real.exp 1))
  filter_upwards [h1, h2, h3, h4] with n h1n h2n h3n h4n
  set u : ℝ := Real.log ((n : ℝ) / 2)
  have hu_ge_e : Real.exp 1 ≤ u := h4n
  have hu_gt_one : 1 < u := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hu_ge_e
  have hu_pos : 0 < u := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hn0 : (n : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg n)
    have : u = 0 := by simp [u, hn0]
    linarith
  have hlogn_eq : Real.log (n : ℝ) = u + Real.log 2 := by
    dsimp only [u]
    rw [Real.log_div hn_pos.ne' two_ne_zero]
    ring
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (by linarith [Real.add_one_lt_exp one_ne_zero])
    calc
      Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log zero_lt_two h2e
      _ = 1 := Real.log_exp 1
  have hlogn_le_2u : Real.log (n : ℝ) ≤ 2 * u := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hlog2u_ge_one : 1 ≤ Real.log (2 * u) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hsqrt_le : Real.sqrt (Real.log (Real.log (n : ℝ))) ≤ Real.log (2 * u) := by
    have hll : Real.log (Real.log (n : ℝ)) ≤ Real.log (2 * u) :=
      Real.log_le_log hlogn_pos hlogn_le_2u
    calc
      Real.sqrt (Real.log (Real.log (n : ℝ)))
          ≤ Real.sqrt (Real.log (2 * u)) := Real.sqrt_le_sqrt hll
      _ ≤ Real.log (2 * u) := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
  have hlog2u_le_rpow : Real.log (2 * u) ≤ (2 * u) ^ r := by
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity), one_mul] at h1n
    exact h1n
  have hterm :
      C * Real.log (n : ℝ) * Real.sqrt (Real.log (Real.log (n : ℝ))) ≤ (1 / 2) * u ^ p := by
    calc
      C * Real.log (n : ℝ) * Real.sqrt (Real.log (Real.log (n : ℝ)))
          ≤ C * (2 * u) * (2 * u) ^ r := by
            have h1' : C * Real.log (n : ℝ) ≤ C * (2 * u) :=
              mul_le_mul_of_nonneg_left hlogn_le_2u hC.le
            have h2' : Real.sqrt (Real.log (Real.log (n : ℝ))) ≤ (2 * u) ^ r :=
              le_trans hsqrt_le hlog2u_le_rpow
            exact mul_le_mul h1' h2' (Real.sqrt_nonneg _) (by positivity)
      _ = (2 * C * (2 : ℝ) ^ r) * (u * u ^ r) := by
            rw [Real.mul_rpow zero_le_two hu_pos.le]
            ring
      _ ≤ ((1 / 2) * u ^ r) * (u * u ^ r) := by
            exact mul_le_mul_of_nonneg_right h2n (by positivity)
      _ = (1 / 2) * u ^ p := by
            have hpow : u ^ r * (u * u ^ r) = u ^ p := by
              calc
                u ^ r * (u * u ^ r) = u ^ (1 : ℝ) * u ^ r * u ^ r := by
                  rw [Real.rpow_one]
                  ring
                _ = u ^ ((1 : ℝ) + r + r) := by
                  rw [Real.rpow_add hu_pos, Real.rpow_add hu_pos]
                _ = u ^ p := by
                  congr 1
                  dsimp only [r]
                  ring
            linarith
  linarith

private lemma eventually_exists_shift_of_short_interval
    (g : ℕ → ℕ) {α C ε : ℝ} (hα : 0 < α) (hC : 0 < C) (hε : 0 < ε) (k₀ : ℕ)
    (h_ev : ∀ᶠ x : ℝ in Filter.atTop,
      ∃ m : ℕ, x - C * Real.log x * Real.sqrt (Real.log (Real.log x)) < (m : ℝ) ∧
        (m : ℝ) ≤ x ∧ α * Real.log (Real.log m) ≤ (g m : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ k : ℕ, max 2 k₀ ≤ k ∧ k < n ∧
        (1 - ε) * α * Real.log k < (g (n - k) : ℝ) := by
  set M : ℕ := max 2 k₀
  have h_sub_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) - (M : ℝ)) atTop atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := -(M : ℝ)))
  have h1 : ∀ᶠ n : ℕ in atTop,
      ∃ m : ℕ, ((n : ℝ) - (M : ℝ)) -
          C * Real.log ((n : ℝ) - (M : ℝ)) *
            Real.sqrt (Real.log (Real.log ((n : ℝ) - (M : ℝ)))) < (m : ℝ) ∧
        (m : ℝ) ≤ (n : ℝ) - (M : ℝ) ∧ α * Real.log (Real.log m) ≤ (g m : ℝ) :=
    h_sub_tendsto.eventually h_ev
  have h2 : ∀ᶠ n : ℕ in atTop,
      C * Real.log ((n : ℝ) - (M : ℝ)) *
        Real.sqrt (Real.log (Real.log ((n : ℝ) - (M : ℝ)))) ≤
        ((n : ℝ) - (M : ℝ)) / 4 :=
    h_sub_tendsto.eventually (eventually_mul_log_sqrt_log_log_le_quarter hC)
  have h3 : ∀ᶠ n : ℕ in atTop, max (4 * (M : ℝ) + 16) (2 * Real.exp (Real.exp 1)) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max (4 * (M : ℝ) + 16) (2 * Real.exp (Real.exp 1))))
  by_cases hε1 : 1 - ε ≤ 0
  · filter_upwards [h1, h2, h3] with n h1n h2n h3n
    rcases h1n with ⟨m, hm_gt, hm_le, hgm⟩
    have hn_M : 4 * (M : ℝ) + 16 ≤ (n : ℝ) := le_trans (le_max_left _ _) h3n
    have hn_exp : 2 * Real.exp (Real.exp 1) ≤ (n : ℝ) := le_trans (le_max_right _ _) h3n
    have hm_half : (n : ℝ) / 2 < (m : ℝ) := by linarith
    have hm_pos : 0 < m := by
      have : (0 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    have hm_le_n : m ≤ n := by
      have : (m : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have hM_le_sub : M ≤ n - m := by
      have : m + M ≤ n := by
        have : (m : ℝ) + (M : ℝ) ≤ (n : ℝ) := by linarith
        exact_mod_cast this
      omega
    refine ⟨n - m, hM_le_sub, Nat.sub_lt (by omega) hm_pos, ?_⟩
    rw [Nat.sub_sub_self hm_le_n]
    have hk_ge_2 : (2 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
      have : 2 ≤ n - m := le_trans (le_max_left _ _) hM_le_sub
      exact_mod_cast this
    have hlogk_pos : 0 < Real.log ((n - m : ℕ) : ℝ) := Real.log_pos (by linarith)
    have h_lhs_nonpos : (1 - ε) * α * Real.log ((n - m : ℕ) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hε1 hα.le) hlogk_pos.le
    have hlogm_gt_one : 1 < Real.log (m : ℝ) := by
      have hm_gt_e : Real.exp 1 < (m : ℝ) := by
        have h1e : Real.exp 1 < Real.exp (Real.exp 1) :=
          Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
        linarith
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hm_gt_e
    have h_rhs_pos : 0 < α * Real.log (Real.log (m : ℝ)) :=
      mul_pos hα (Real.log_pos hlogm_gt_one)
    linarith
  · push Not at hε1
    set p : ℝ := 1 / (1 - ε)
    have hp : 1 < p := by
      dsimp only [p]
      rw [one_lt_div hε1]
      linarith
    have h4 := eventually_short_interval_lt_log_rpow hC hp M
    filter_upwards [h1, h2, h3, h4] with n h1n h2n h3n h4n
    rcases h1n with ⟨m, hm_gt, hm_le, hgm⟩
    have hn_M : 4 * (M : ℝ) + 16 ≤ (n : ℝ) := le_trans (le_max_left _ _) h3n
    have hn_exp : 2 * Real.exp (Real.exp 1) ≤ (n : ℝ) := le_trans (le_max_right _ _) h3n
    have hm_half : (n : ℝ) / 2 < (m : ℝ) := by linarith
    have hm_pos : 0 < m := by
      have : (0 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    have hm_le_n : m ≤ n := by
      have : (m : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have hM_le_sub : M ≤ n - m := by
      have : m + M ≤ n := by
        have : (m : ℝ) + (M : ℝ) ≤ (n : ℝ) := by linarith
        exact_mod_cast this
      omega
    refine ⟨n - m, hM_le_sub, Nat.sub_lt (by omega) hm_pos, ?_⟩
    rw [Nat.sub_sub_self hm_le_n]
    set k : ℕ := n - m
    have hk_cast : (k : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm_le_n
    have hsub_pos : 0 < (n : ℝ) - (M : ℝ) := by linarith
    have hlog_sub_le : Real.log ((n : ℝ) - (M : ℝ)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hsub_pos (by linarith)
    have hlog_sub_pos : 0 < Real.log ((n : ℝ) - (M : ℝ)) :=
      Real.log_pos (by linarith)
    have hsqrt_sub_le :
        Real.sqrt (Real.log (Real.log ((n : ℝ) - (M : ℝ)))) ≤
          Real.sqrt (Real.log (Real.log (n : ℝ))) :=
      Real.sqrt_le_sqrt (Real.log_le_log hlog_sub_pos hlog_sub_le)
    have hk_lt_rpow : (k : ℝ) < (Real.log ((n : ℝ) / 2)) ^ p := by
      have hprod_le :
          C * Real.log ((n : ℝ) - (M : ℝ)) *
              Real.sqrt (Real.log (Real.log ((n : ℝ) - (M : ℝ)))) ≤
            C * Real.log (n : ℝ) * Real.sqrt (Real.log (Real.log (n : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog_sub_le hC.le) hsqrt_sub_le
          (Real.sqrt_nonneg _) (by positivity)
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 2 ≤ k := le_trans (le_max_left _ _) hM_le_sub
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hlog_half_pos : 0 < Real.log ((n : ℝ) / 2) := Real.log_pos (by linarith)
    have hlogk_lt : Real.log (k : ℝ) < p * Real.log (Real.log ((n : ℝ) / 2)) := by
      calc
        Real.log (k : ℝ) < Real.log ((Real.log ((n : ℝ) / 2)) ^ p) :=
          Real.log_lt_log hk_pos hk_lt_rpow
        _ = p * Real.log (Real.log ((n : ℝ) / 2)) :=
          Real.log_rpow hlog_half_pos p
    have h1ε_logk : (1 - ε) * Real.log (k : ℝ) < Real.log (Real.log ((n : ℝ) / 2)) := by
      have hmul := mul_lt_mul_of_pos_left hlogk_lt hε1
      have hcancel : (1 - ε) * (p * Real.log (Real.log ((n : ℝ) / 2))) =
          Real.log (Real.log ((n : ℝ) / 2)) := by
        dsimp only [p]
        field_simp
      linarith
    have hlogm_ge : Real.log ((n : ℝ) / 2) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by linarith) hm_half.le
    have hloglogm_ge : Real.log (Real.log ((n : ℝ) / 2)) ≤ Real.log (Real.log (m : ℝ)) :=
      Real.log_le_log hlog_half_pos hlogm_ge
    have h_strict : (1 - ε) * α * Real.log (k : ℝ) < α * Real.log (Real.log (m : ℝ)) := by
      have := mul_lt_mul_of_pos_left (lt_of_lt_of_le h1ε_logk hloglogm_ge) hα
      linarith
    exact lt_of_lt_of_le h_strict hgm

/-- Assuming `StrongAverageNumbersConjecture`, for every `ε > 0`, every threshold `k₀`, and all
sufficiently large `n`, there exists `max 2 k₀ ≤ k < n` with `ω(n - k) > (1 - ε) * log k`. -/
theorem mainThmMinusSharpnessConjecture_strong_of_strongAverageNumbers
    (h : StrongAverageNumbersConjecture) :
    ∀ ε : ℝ, 0 < ε → ∀ k₀ : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      ∃ k : ℕ, max 2 k₀ ≤ k ∧ k < n ∧
        (1 - ε) * Real.log k < (ArithmeticFunction.cardDistinctFactors (n - k) : ℝ) := by
  rw [strongAverageNumbersConjecture_def] at h
  intro ε hε k₀
  rcases h with ⟨C, hC, h_ev⟩
  have h_part := eventually_exists_shift_of_short_interval
    (fun m ↦ ArithmeticFunction.cardDistinctFactors m) zero_lt_one hC hε k₀
    (h_ev.mono fun x ⟨m, _hm16, hgt, hle, hω⟩ ↦ ⟨m, hgt, hle, by simpa [one_mul] using hω⟩)
  filter_upwards [h_part] with n ⟨k, hk_ge, hk_lt, hlt⟩
  exact ⟨k, hk_ge, hk_lt, by simpa [mul_one] using hlt⟩

/-- `StrongAverageNumbersConjecture` implies `MainThmMinusSharpnessConjecture`. -/
theorem mainThmMinusSharpnessConjecture_of_strongAverageNumbers
    (h : StrongAverageNumbersConjecture) : MainThmMinusSharpnessConjecture := by
  rw [mainThmMinusSharpnessConjecture_def]
  intro ε hε
  filter_upwards [mainThmMinusSharpnessConjecture_strong_of_strongAverageNumbers h ε hε 2]
    with n ⟨k, hk_ge, hk_lt, hlt⟩
  exact ⟨k, by omega, hk_lt, hlt⟩

/-! ### Conditional Optimality of Exponent 1 in the Divisor Bound -/

private lemma two_pow_cardDistinctFactors_le_card_divisors {m : ℕ} (hm : m ≠ 0) :
    2 ^ ArithmeticFunction.cardDistinctFactors m ≤ m.divisors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, Nat.card_divisors hm,
    ← Finset.prod_const]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hmem : p ∈ m.factorization.support := Nat.support_factorization m ▸ hp
  have hpos : 1 ≤ m.factorization p :=
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem))
  omega

/-- Assuming `DivisorOptimalityConjecture`, for every `0 < ε < 1` and every `C > 0`, for all
sufficiently large `n` there exists `k ≥ 2` such that `τ(n + k) > C * k ^ (1 - ε)`. -/
theorem not_divisor_sublinear_of_conjecture (h : DivisorOptimalityConjecture) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in Filter.atTop,
      ∃ k : ℕ, 2 ≤ k ∧ C * (k : ℝ) ^ (1 - ε) < ((n + k).divisors.card : ℝ) := by
  rw [divisorOptimalityConjecture_def] at h
  intro ε hε hε1 C hC
  set α : ℝ := 2 * Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have h1ε : 0 < 1 - ε := by linarith
  set δ : ℝ := ε * α / (4 * (1 - ε))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  set η : ℝ := α - (1 - ε) * (α + 2 * δ)
  have hη_eq : η = (ε / 2) * α := by
    dsimp only [η, δ]
    field_simp
    ring
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  let x : ℕ → ℝ := fun n ↦ (n : ℝ) + (Real.log (n : ℝ)) ^ (α + 2 * δ)
  have hx_tendsto : Tendsto x atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hrpow_nn : 0 ≤ (Real.log (n : ℝ)) ^ (α + 2 * δ) := by positivity
    dsimp only [x]
    linarith
  have h_log_tendsto : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := hx_tendsto.eventually (h δ hδ_pos)
  have h2 : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ (α + 2 * δ) ≤ (n : ℝ) / 4 :=
    tendsto_natCast_atTop_atTop.eventually (eventually_log_rpow_le_quarter (by positivity))
  have h3 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
    h_log_tendsto.eventually (eventually_ge_atTop 1)
  have h4 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (Real.log (n : ℝ)) ^ (α + δ) :=
    ((tendsto_rpow_atTop (by positivity)).comp h_log_tendsto).eventually (eventually_ge_atTop 2)
  have h5 : ∀ᶠ n : ℕ in atTop, 1 + (2 : ℝ) ^ (α + δ) ≤ (Real.log (n : ℝ)) ^ δ :=
    ((tendsto_rpow_atTop hδ_pos).comp h_log_tendsto).eventually
      (eventually_ge_atTop (1 + (2 : ℝ) ^ (α + δ)))
  have h6 : ∀ᶠ n : ℕ in atTop, C < (Real.log (n : ℝ)) ^ η :=
    ((tendsto_rpow_atTop hη_pos).comp h_log_tendsto).eventually (eventually_gt_atTop C)
  have h7 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop 2)
  filter_upwards [h1, h2, h3, h4, h5, h6, h7] with n h1n h2n h3n h4n h5n h6n h7n
  rcases h1n with ⟨m, hm16, hm_gt, hm_le, hm_omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hx_pos : 0 < x n := by dsimp only [x]; positivity
  have hx_le_2n : x n ≤ 2 * (n : ℝ) := by dsimp only [x]; linarith
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (by linarith [Real.add_one_lt_exp one_ne_zero])
    calc
      Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log zero_lt_two h2e
      _ = 1 := Real.log_exp 1
  have hlogx_le : Real.log (x n) ≤ 2 * Real.log (n : ℝ) := by
    calc
      Real.log (x n) ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log hx_pos hx_le_2n
      _ = Real.log 2 + Real.log (n : ℝ) := Real.log_mul two_ne_zero hn_pos.ne'
      _ ≤ 2 * Real.log (n : ℝ) := by linarith
  have hlogx_nn : 0 ≤ Real.log (x n) := by
    apply Real.log_nonneg
    dsimp only [x]
    have : 0 ≤ (Real.log (n : ℝ)) ^ (α + 2 * δ) := by positivity
    linarith
  have hshift_le : 2 + (Real.log (x n)) ^ (α + δ) ≤ (Real.log (n : ℝ)) ^ (α + 2 * δ) := by
    have hpow_le : (Real.log (x n)) ^ (α + δ) ≤
        (2 : ℝ) ^ (α + δ) * (Real.log (n : ℝ)) ^ (α + δ) := by
      calc
        (Real.log (x n)) ^ (α + δ)
            ≤ (2 * Real.log (n : ℝ)) ^ (α + δ) :=
              Real.rpow_le_rpow hlogx_nn hlogx_le (by positivity)
        _ = (2 : ℝ) ^ (α + δ) * (Real.log (n : ℝ)) ^ (α + δ) :=
              Real.mul_rpow zero_le_two hlogn_pos.le
    calc
      2 + (Real.log (x n)) ^ (α + δ)
          ≤ (Real.log (n : ℝ)) ^ (α + δ) + (2 : ℝ) ^ (α + δ) * (Real.log (n : ℝ)) ^ (α + δ) :=
            by linarith
      _ = (1 + (2 : ℝ) ^ (α + δ)) * (Real.log (n : ℝ)) ^ (α + δ) := by ring
      _ ≤ (Real.log (n : ℝ)) ^ δ * (Real.log (n : ℝ)) ^ (α + δ) :=
            mul_le_mul_of_nonneg_right h5n (by positivity)
      _ = (Real.log (n : ℝ)) ^ (α + 2 * δ) := by
            rw [← Real.rpow_add hlogn_pos]
            congr 1
            ring
  have hnm_real : (n : ℝ) + 2 < (m : ℝ) := by
    dsimp only [x] at hm_gt
    linarith
  have hnm : n + 2 ≤ m := by
    have : ((n + 2 : ℕ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨m - n, by omega, ?_⟩
  rw [Nat.add_sub_of_le (by omega : n ≤ m)]
  set k : ℕ := m - n
  have hk_le : (k : ℝ) ≤ (Real.log (n : ℝ)) ^ (α + 2 * δ) := by
    have hk_cast : (k : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub (by omega)
    dsimp only [x] at hm_le
    linarith
  have hk_rpow_le : (k : ℝ) ^ (1 - ε) ≤ (Real.log (n : ℝ)) ^ ((α + 2 * δ) * (1 - ε)) := by
    calc
      (k : ℝ) ^ (1 - ε)
          ≤ ((Real.log (n : ℝ)) ^ (α + 2 * δ)) ^ (1 - ε) :=
            Real.rpow_le_rpow (Nat.cast_nonneg k) hk_le h1ε.le
      _ = (Real.log (n : ℝ)) ^ ((α + 2 * δ) * (1 - ε)) :=
            (Real.rpow_mul hlogn_pos.le _ _).symm
  have hm_ne : m ≠ 0 := by omega
  have hlogm_pos : 0 < Real.log (m : ℝ) := by
    have hm16_real : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
    exact Real.log_pos (by linarith)
  have htau_ge : (Real.log (n : ℝ)) ^ α ≤ (m.divisors.card : ℝ) := by
    have h1' : (Real.log (n : ℝ)) ^ α ≤ (Real.log (m : ℝ)) ^ α :=
      Real.rpow_le_rpow hlogn_pos.le
        (Real.log_le_log hn_pos (by exact_mod_cast (show n ≤ m by omega))) hα_pos.le
    have h2' : (Real.log (m : ℝ)) ^ α = (2 : ℝ) ^ (2 * Real.log (Real.log (m : ℝ))) := by
      rw [Real.rpow_def_of_pos hlogm_pos, Real.rpow_def_of_pos zero_lt_two]
      dsimp only [α]
      congr 1
      ring
    have h3' : (2 : ℝ) ^ (2 * Real.log (Real.log (m : ℝ))) ≤
        (2 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_omega
    have h4' : (2 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors m : ℝ) ≤
      (m.divisors.card : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast two_pow_cardDistinctFactors_le_card_divisors hm_ne
    linarith
  have hstrict :
      C * (Real.log (n : ℝ)) ^ ((α + 2 * δ) * (1 - ε)) < (Real.log (n : ℝ)) ^ α := by
    calc
      C * (Real.log (n : ℝ)) ^ ((α + 2 * δ) * (1 - ε))
          < (Real.log (n : ℝ)) ^ η * (Real.log (n : ℝ)) ^ ((α + 2 * δ) * (1 - ε)) :=
            mul_lt_mul_of_pos_right h6n (Real.rpow_pos_of_pos hlogn_pos _)
      _ = (Real.log (n : ℝ)) ^ α := by
            rw [← Real.rpow_add hlogn_pos]
            congr 1
            dsimp only [η]
            ring
  have hmul_le :
      C * (k : ℝ) ^ (1 - ε) ≤ C * (Real.log (n : ℝ)) ^ ((α + 2 * δ) * (1 - ε)) :=
    mul_le_mul_of_nonneg_left hk_rpow_le hC.le
  linarith

/-- `DivisorOptimalityConjecture` rules out any bound `τ(n + k) ≪ k ^ (1 - ε)` holding for all
`k ≥ 2` along infinitely many `n`, for any fixed `0 < ε < 1`. -/
theorem not_exists_divisor_sublinear_infinite_of_conjecture (h : DivisorOptimalityConjecture)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ¬ ∃ C : ℝ, 0 < C ∧
      {n : ℕ | ∀ k : ℕ, 2 ≤ k →
        ((n + k).divisors.card : ℝ) ≤ C * (k : ℝ) ^ (1 - ε)}.Infinite := by
  rintro ⟨C, hC, hinf⟩
  rcases eventually_atTop.mp (not_divisor_sublinear_of_conjecture h ε hε hε1 C hC) with ⟨N, hN⟩
  rcases hinf.exists_gt N with ⟨n, hn_mem, hn_gt⟩
  rcases hN n (le_of_lt hn_gt) with ⟨k, hk2, hlt⟩
  exact not_lt_of_ge (hn_mem k hk2) hlt

/-! ### Largest Gaps in Independent Bernoulli Sequences -/

private lemma eventually_le_add_mul_log {f : ℝ → ℝ}
    (hf_diff : ∀ᶠ x in Filter.atTop, DifferentiableAt ℝ f x)
    (hf_deriv : ∃ C > 0, ∀ᶠ x in Filter.atTop, |deriv f x| ≤ C / x) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∃ C > 0, ∀ x : ℝ, x₀ ≤ x →
      f x ≤ (f x₀ - C * Real.log x₀) + C * Real.log x := by
  rcases hf_deriv with ⟨C, hC, h_der⟩
  rcases eventually_atTop.mp (hf_diff.and h_der) with ⟨x₁, hx₁⟩
  set x₀ : ℝ := max x₁ 1
  have hx₀_ge : 1 ≤ x₀ := le_max_right _ _
  refine ⟨x₀, hx₀_ge, C, hC, ?_⟩
  have hanti : AntitoneOn (fun t : ℝ ↦ f t - C * Real.log t) (Set.Ici x₀) := by
    have hdiff_all : ∀ t ∈ Set.Ici x₀,
        HasDerivAt (fun u : ℝ ↦ f u - C * Real.log u) (deriv f t - C / t) t := by
      intro t ht
      have ht₁ : x₁ ≤ t := le_trans (le_max_left _ _) ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans hx₀_ge ht)
      have hft := (hx₁ t ht₁).1.hasDerivAt
      have hlogt : HasDerivAt (fun u : ℝ ↦ C * Real.log u) (C / t) t := by
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log ht_pos.ne').const_mul C
      exact hft.sub hlogt
    refine antitoneOn_of_deriv_nonpos (convex_Ici x₀) ?_ ?_ ?_
    · intro t ht
      exact (hdiff_all t ht).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro t ht
      exact (hdiff_all t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      have ht₁ : x₁ ≤ t := le_trans (le_max_left _ _) (le_of_lt ht)
      rw [(hdiff_all t (le_of_lt ht)).deriv]
      have hle : deriv f t ≤ C / t := le_trans (le_abs_self _) (hx₁ t ht₁).2
      linarith
  intro x hx
  have hle := hanti (le_rfl : x₀ ∈ Set.Ici x₀) hx hx
  linarith

private lemma increment_bound_of_deriv_le {f : ℝ → ℝ} {C x₀ a b : ℝ}
    (hC : 0 < C) (hx₀ : 1 ≤ x₀) (ha : x₀ ≤ a) (hab : a ≤ b)
    (hdiff : ∀ t : ℝ, x₀ ≤ t → DifferentiableAt ℝ f t)
    (hder : ∀ t : ℝ, x₀ ≤ t → |deriv f t| ≤ C / t) :
    f b ≤ f a + (C / a) * (b - a) := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_trans hx₀ ha)
  have hanti : AntitoneOn (fun t : ℝ ↦ f t - (C / a) * t) (Set.Ici a) := by
    have hdiff_all : ∀ t ∈ Set.Ici a,
        HasDerivAt (fun u : ℝ ↦ f u - (C / a) * u) (deriv f t - C / a) t := by
      intro t ht
      have ht₀ : x₀ ≤ t := le_trans ha ht
      have hft := (hdiff t ht₀).hasDerivAt
      have hlin : HasDerivAt (fun u : ℝ ↦ (C / a) * u) (C / a) t := by
        simpa using (hasDerivAt_id t).const_mul (C / a)
      exact hft.sub hlin
    refine antitoneOn_of_deriv_nonpos (convex_Ici a) ?_ ?_ ?_
    · intro t ht
      exact (hdiff_all t ht).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro t ht
      exact (hdiff_all t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      have ht₀ : x₀ ≤ t := le_trans ha (le_of_lt ht)
      rw [(hdiff_all t (le_of_lt ht)).deriv]
      have h1 : deriv f t ≤ C / t := le_trans (le_abs_self _) (hder t ht₀)
      have h2 : C / t ≤ C / a := div_le_div_of_nonneg_left hC.le ha_pos (le_of_lt ht)
      linarith
  have hle := hanti (le_rfl : a ∈ Set.Ici a) hab hab
  linarith

/-- Under the hypotheses of the largest-gap lemma, almost surely infinitely many `n` satisfy
`X n ω = 1`. -/
theorem ae_infinite_successes
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {X : ℕ → Ω → ℕ}
    (hf_tendsto : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_diff : ∀ᶠ x in Filter.atTop, DifferentiableAt ℝ f x)
    (hf_deriv : ∃ C > 0, ∀ᶠ x in Filter.atTop, |deriv f x| ≤ C / x)
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ n, Measurable (X n))
    (hX_prob : ∀ᶠ n : ℕ in Filter.atTop, μ {ω | X n ω = 1} = ENNReal.ofReal (1 / f n)) :
    ∀ᵐ ω ∂μ, {n : ℕ | X n ω = 1}.Infinite := by
  let s : ℕ → Set Ω := fun n ↦ {ω | X n ω = 1}
  have hsm : ∀ n, MeasurableSet (s n) := fun n ↦ hX_meas n (measurableSet_singleton 1)
  have hs_indep : iIndepSet s μ := by
    rw [iIndepSet_iff_meas_biInter hsm]
    intro t
    exact hX_indep.measure_inter_preimage_eq_mul t (sets := fun _ ↦ {1})
      (fun _ _ ↦ measurableSet_singleton 1)
  have hs_sum : (∑' n, μ (s n)) = ∞ := by
    rcases eventually_le_add_mul_log hf_diff hf_deriv with ⟨x₀, hx₀, C, hC, hf_ub⟩
    rcases eventually_atTop.mp hX_prob with ⟨N₁, hN₁⟩
    rcases eventually_atTop.mp (hf_tendsto.eventually (eventually_ge_atTop (1 : ℝ))) with ⟨x₂, hx₂⟩
    set B : ℝ := max 1 (|f x₀ - C * Real.log x₀| + C)
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set N : ℕ := max N₁ (max (Nat.ceil x₀) (max (Nat.ceil x₂) 1))
    let g : ℕ → ℝ := fun n ↦ if N ≤ n then (1 / B) * (1 / (n : ℝ)) else 0
    have hg_nonneg : ∀ n, 0 ≤ g n := by
      intro n
      dsimp only [g]
      split_ifs <;> positivity
    have hg_le : ∀ n, ENNReal.ofReal (g n) ≤ μ (s n) := by
      intro n
      dsimp only [g]
      split_ifs with hn
      · have hn_N₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
        have hn_x₀ : x₀ ≤ (n : ℝ) := by
          have : Nat.ceil x₀ ≤ n :=
            le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
          exact le_trans (Nat.le_ceil x₀) (by exact_mod_cast this)
        have hn_x₂ : x₂ ≤ (n : ℝ) := by
          have : Nat.ceil x₂ ≤ n :=
            le_trans (le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _))) hn
          exact le_trans (Nat.le_ceil x₂) (by exact_mod_cast this)
        have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans hx₀ hn_x₀)
        have hfn_pos : 0 < f (n : ℝ) := lt_of_lt_of_le zero_lt_one (hx₂ (n : ℝ) hn_x₂)
        have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
          le_trans (Real.log_le_sub_one_of_pos hn_pos) (by linarith)
        have hfn_le_Bn : f (n : ℝ) ≤ B * (n : ℝ) := by
          have h1 := hf_ub (n : ℝ) hn_x₀
          have h2 : f x₀ - C * Real.log x₀ ≤ |f x₀ - C * Real.log x₀| := le_abs_self _
          have h3 : |f x₀ - C * Real.log x₀| + C ≤ B := le_max_right _ _
          have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := le_trans hx₀ hn_x₀
          nlinarith [abs_nonneg (f x₀ - C * Real.log x₀)]
        rw [hN₁ n hn_N₁]
        apply ENNReal.ofReal_le_ofReal
        have hinv : 1 / (B * (n : ℝ)) ≤ 1 / f (n : ℝ) :=
          one_div_le_one_div_of_le hfn_pos hfn_le_Bn
        rwa [one_div_mul_one_div]
      · simp
    have hnot_sum : ¬ Summable g := by
      intro hsum
      have h_harm : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
        rw [← summable_nat_add_iff N]
        have hscaled : Summable (fun k : ℕ ↦ B * g (k + N)) :=
          (hsum.mul_left B).comp_injective (add_left_injective N)
        refine hscaled.congr fun k ↦ ?_
        have hkN : N ≤ k + N := Nat.le_add_left N k
        dsimp only [g]
        simp only [hkN, ↓reduceIte]
        field_simp
      exact Real.not_summable_one_div_natCast h_harm
    have htsum_g : (∑' n, ENNReal.ofReal (g n)) = ∞ := by
      by_contra hne
      have hsum_toReal : Summable (fun n ↦ (ENNReal.ofReal (g n)).toReal) :=
        ENNReal.summable_toReal hne
      apply hnot_sum
      refine hsum_toReal.congr fun n ↦ ENNReal.toReal_ofReal (hg_nonneg n)
    exact top_unique (htsum_g ▸ tsum_le_tsum hg_le)
  have hmeas_one : μ (limsup s atTop) = 1 := measure_limsup_eq_one hsm hs_indep hs_sum
  have hmeas_set : MeasurableSet (limsup s atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ hsm n
  have h_ae_limsup : ∀ᵐ ω ∂μ, ω ∈ limsup s atTop := by
    rw [ae_iff]
    change μ (limsup s atTop)ᶜ = 0
    rw [prob_compl_eq_one_sub hmeas_set, hmeas_one, tsub_self]
  filter_upwards [h_ae_limsup] with ω hω
  rw [limsup_eq_iInf_iSup_of_nat] at hω
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  have hmem := Set.mem_iInter.mp hω (N + 1)
  rcases Set.mem_iUnion.mp hmem with ⟨n, hn⟩
  rcases Set.mem_iUnion.mp hn with ⟨hn_ge, hns⟩
  exact ⟨n, hns, by omega⟩

private lemma prod_one_sub_inv_le_rpow_inv {f : ℝ → ℝ} {C x₁ x₂ lam lam' : ℝ} {n : ℕ}
    (hC : 0 < C) (hlam'_pos : 0 < lam') (hlam'_lt : lam' < lam)
    (hx₁_le : x₁ ≤ (n : ℝ)) (hx₂_le : x₂ ≤ (n : ℝ)) (hn_ge2 : (2 : ℝ) ≤ (n : ℝ))
    (hx₁ : ∀ t : ℝ, x₁ ≤ t → DifferentiableAt ℝ f t ∧ |deriv f t| ≤ C / t)
    (hx₂ : ∀ t : ℝ, x₂ ≤ t → 1 ≤ f t)
    (hdelta : C * lam * Real.log (n : ℝ) / (n : ℝ) ≤ (lam - lam') / (2 * lam'))
    (hflog : 2 / (lam - lam') ≤ f (n : ℝ) * Real.log (n : ℝ)) :
    ∏ k ∈ Finset.Ioc n (n + Nat.floor (lam * f (n : ℝ) * Real.log (n : ℝ))),
        (1 - 1 / f (k : ℝ)) ≤
      ((n : ℝ) ^ lam')⁻¹ := by
  set mn : ℕ := Nat.floor (lam * f (n : ℝ) * Real.log (n : ℝ))
  set δn : ℝ := C * lam * Real.log (n : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hfn_pos : 0 < f (n : ℝ) := lt_of_lt_of_le zero_lt_one (hx₂ (n : ℝ) hx₂_le)
  have hδn_nonneg : 0 ≤ δn := by positivity
  have h_each_le : ∀ k ∈ Finset.Ioc n (n + mn),
      1 - 1 / f (k : ℝ) ≤ Real.exp (-(1 / (f (n : ℝ) * (1 + δn)))) := by
    intro k hk
    have hnk : n < k := (Finset.mem_Ioc.mp hk).1
    have hkn_le : k ≤ n + mn := (Finset.mem_Ioc.mp hk).2
    have hk_x₂ : x₂ ≤ (k : ℝ) := le_trans hx₂_le (by exact_mod_cast le_of_lt hnk)
    have hfk_pos : 0 < f (k : ℝ) := lt_of_lt_of_le zero_lt_one (hx₂ (k : ℝ) hk_x₂)
    have hkn_diff : (k : ℝ) - (n : ℝ) ≤ lam * f (n : ℝ) * Real.log (n : ℝ) := by
      have h1 : (k : ℝ) ≤ (n : ℝ) + (mn : ℝ) := by exact_mod_cast hkn_le
      have h2 : (mn : ℝ) ≤ lam * f (n : ℝ) * Real.log (n : ℝ) := Nat.floor_le (by positivity)
      linarith
    have hfk_le : f (k : ℝ) ≤ f (n : ℝ) * (1 + δn) := by
      have hnk_real : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_of_lt hnk)
      have hinc := increment_bound_of_deriv_le (x₀ := max x₁ 1) hC (le_max_right _ _)
        (max_le hx₁_le (by linarith)) hnk_real
        (fun t ht ↦ (hx₁ t (le_trans (le_max_left _ _) ht)).1)
        (fun t ht ↦ (hx₁ t (le_trans (le_max_left _ _) ht)).2)
      have hmul : (C / (n : ℝ)) * ((k : ℝ) - (n : ℝ)) ≤ f (n : ℝ) * δn := by
        calc
          (C / (n : ℝ)) * ((k : ℝ) - (n : ℝ))
              ≤ (C / (n : ℝ)) * (lam * f (n : ℝ) * Real.log (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hkn_diff (by positivity)
          _ = f (n : ℝ) * δn := by
                dsimp only [δn]
                ring
      linarith
    have hinv : 1 / (f (n : ℝ) * (1 + δn)) ≤ 1 / f (k : ℝ) :=
      one_div_le_one_div_of_le hfk_pos hfk_le
    calc
      1 - 1 / f (k : ℝ) ≤ Real.exp (-(1 / f (k : ℝ))) := by
        linarith [Real.add_one_le_exp (-(1 / f (k : ℝ)))]
      _ ≤ Real.exp (-(1 / (f (n : ℝ) * (1 + δn)))) :=
        Real.exp_le_exp.mpr (by linarith)
  have h_each_nonneg : ∀ k ∈ Finset.Ioc n (n + mn), 0 ≤ 1 - 1 / f (k : ℝ) := by
    intro k hk
    have hnk : n < k := (Finset.mem_Ioc.mp hk).1
    have hk_x₂ : x₂ ≤ (k : ℝ) := le_trans hx₂_le (by exact_mod_cast le_of_lt hnk)
    have hfk_ge1 : 1 ≤ f (k : ℝ) := hx₂ (k : ℝ) hk_x₂
    have : 1 / f (k : ℝ) ≤ 1 := div_le_one_of_le₀ hfk_ge1 (by linarith)
    linarith
  have hprod_le :
      ∏ k ∈ Finset.Ioc n (n + mn), (1 - 1 / f (k : ℝ)) ≤
        Real.exp (-((mn : ℝ) / (f (n : ℝ) * (1 + δn)))) := by
    calc
      ∏ k ∈ Finset.Ioc n (n + mn), (1 - 1 / f (k : ℝ))
          ≤ ∏ _k ∈ Finset.Ioc n (n + mn), Real.exp (-(1 / (f (n : ℝ) * (1 + δn)))) :=
            Finset.prod_le_prod₀ h_each_nonneg h_each_le
      _ = (Real.exp (-(1 / (f (n : ℝ) * (1 + δn))))) ^ (Finset.Ioc n (n + mn)).card :=
            Finset.prod_const _
      _ = Real.exp (-((mn : ℝ) / (f (n : ℝ) * (1 + δn)))) := by
            rw [Nat.card_Ioc, Nat.add_sub_cancel_left, ← Real.exp_nat_mul]
            congr 1
            ring
  have h_exp_ge : lam' * Real.log (n : ℝ) ≤ (mn : ℝ) / (f (n : ℝ) * (1 + δn)) := by
    rw [le_div_iff₀ (by positivity)]
    have hfloor : lam * f (n : ℝ) * Real.log (n : ℝ) - 1 < (mn : ℝ) := Nat.sub_one_lt_floor _
    have h1 : lam' * (1 + δn) ≤ (lam + lam') / 2 := by
      have : lam' * δn ≤ (lam - lam') / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hdelta hlam'_pos.le
        have hsimp : lam' * ((lam - lam') / (2 * lam')) = (lam - lam') / 2 := by field_simp
        linarith
      linarith
    have h2 : 1 ≤ ((lam - lam') / 2) * (f (n : ℝ) * Real.log (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hflog (by linarith : 0 ≤ (lam - lam') / 2)
      have hsimp : (lam - lam') / 2 * (2 / (lam - lam')) = 1 := by field_simp
      linarith
    have h3 : lam' * Real.log (n : ℝ) * (f (n : ℝ) * (1 + δn)) ≤
        ((lam + lam') / 2) * (f (n : ℝ) * Real.log (n : ℝ)) := by
      have : lam' * Real.log (n : ℝ) * (f (n : ℝ) * (1 + δn)) =
          (lam' * (1 + δn)) * (f (n : ℝ) * Real.log (n : ℝ)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith
  calc
    ∏ k ∈ Finset.Ioc n (n + mn), (1 - 1 / f (k : ℝ))
        ≤ Real.exp (-((mn : ℝ) / (f (n : ℝ) * (1 + δn)))) := hprod_le
    _ ≤ Real.exp (-(lam' * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = ((n : ℝ) ^ lam')⁻¹ := by
          rw [Real.exp_neg, Real.rpow_def_of_pos hn_pos, mul_comm]

private lemma ae_eventually_exists_success_in_gap
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {X : ℕ → Ω → ℕ}
    (hf_tendsto : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_diff : ∀ᶠ x in Filter.atTop, DifferentiableAt ℝ f x)
    (hf_deriv : ∃ C > 0, ∀ᶠ x in Filter.atTop, |deriv f x| ≤ C / x)
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ n, Measurable (X n))
    (hX_val : ∀ n ω, X n ω = 0 ∨ X n ω = 1)
    (hX_prob : ∀ᶠ n : ℕ in Filter.atTop, μ {ω | X n ω = 1} = ENNReal.ofReal (1 / f n))
    {lam : ℝ} (hlam : 1 < lam) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in Filter.atTop,
      ∃ j : ℕ, n < j ∧ j ≤ n + Nat.floor (lam * f n * Real.log n) ∧ X j ω = 1 := by
  let m : ℕ → ℕ := fun n ↦ Nat.floor (lam * f n * Real.log n)
  let E : ℕ → Set Ω := fun n ↦ ⋂ k ∈ Finset.Ioc n (n + m n), {ω | X k ω = 0}
  have h_summable : (∑' n, μ (E n)) ≠ ∞ := by
    rcases hf_deriv with ⟨C, hC, h_der⟩
    rcases eventually_atTop.mp (hf_diff.and h_der) with ⟨x₁, hx₁⟩
    rcases eventually_atTop.mp (hf_tendsto.eventually (eventually_ge_atTop (1 : ℝ))) with ⟨x₂, hx₂⟩
    rcases eventually_atTop.mp hX_prob with ⟨N₀, hN₀⟩
    set lam' : ℝ := (1 + lam) / 2
    have hlam'_gt_one : 1 < lam' := by dsimp only [lam']; linarith
    have hlam'_lt : lam' < lam := by dsimp only [lam']; linarith
    have hlam'_pos : 0 < lam' := by linarith
    have h_delta_tendsto :
        Tendsto (fun n : ℕ ↦ C * lam * Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
        simpa [Real.rpow_one] using
          (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
      have hmul := (hlog_div.comp tendsto_natCast_atTop_atTop).const_mul (C * lam)
      simpa [mul_div_assoc, mul_zero] using hmul
    have h_flog_tendsto : Tendsto (fun n : ℕ ↦ f (n : ℝ) * Real.log (n : ℝ)) atTop atTop :=
      (hf_tendsto.comp tendsto_natCast_atTop_atTop).atTop_mul_atTop₀
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h_ev_delta : ∀ᶠ n : ℕ in atTop,
        C * lam * Real.log (n : ℝ) / (n : ℝ) ≤ (lam - lam') / (2 * lam') :=
      h_delta_tendsto.eventually (ge_mem_nhds (by positivity))
    have h_ev_flog : ∀ᶠ n : ℕ in atTop,
        2 / (lam - lam') ≤ f (n : ℝ) * Real.log (n : ℝ) :=
      h_flog_tendsto.eventually (eventually_ge_atTop (2 / (lam - lam')))
    have h_ev_large : ∀ᶠ n : ℕ in atTop,
        N₀ ≤ n ∧ max (max x₁ x₂) 2 ≤ (n : ℝ) := by
      filter_upwards [eventually_ge_atTop N₀,
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max (max x₁ x₂) 2))]
        with n hn1 hn2 using ⟨hn1, hn2⟩
    rcases eventually_atTop.mp (h_ev_delta.and (h_ev_flog.and h_ev_large)) with ⟨N, hN⟩
    have h_tail_le : ∀ n ≥ N, μ (E n) ≤ ENNReal.ofReal (((n : ℝ) ^ lam')⁻¹) := by
      intro n hn
      rcases hN n hn with ⟨hdelta, hflog, hn_N₀, hn_large⟩
      have hx₁_le : x₁ ≤ (n : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_large
      have hx₂_le : x₂ ≤ (n : ℝ) :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_large
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := le_trans (le_max_right _ _) hn_large
      have hE_eq : μ (E n) = ∏ k ∈ Finset.Ioc n (n + m n), μ {ω | X k ω = 0} :=
        hX_indep.measure_inter_preimage_eq_mul (Finset.Ioc n (n + m n)) (sets := fun _ ↦ {0})
          (fun _ _ ↦ measurableSet_singleton 0)
      have h_factor_eq : ∀ k ∈ Finset.Ioc n (n + m n),
          μ {ω | X k ω = 0} = ENNReal.ofReal (1 - 1 / f (k : ℝ)) := by
        intro k hk
        have hnk : n < k := (Finset.mem_Ioc.mp hk).1
        have hk_N₀ : N₀ ≤ k := le_trans hn_N₀ (le_of_lt hnk)
        have hk_x₂ : x₂ ≤ (k : ℝ) := le_trans hx₂_le (by exact_mod_cast le_of_lt hnk)
        have hfk_ge1 : 1 ≤ f (k : ℝ) := hx₂ (k : ℝ) hk_x₂
        have hcompl : {ω | X k ω = 0} = ({ω | X k ω = 1})ᶜ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
          rcases hX_val k ω with h0 | h1
          · simp [h0]
          · simp [h1]
        have hmeas1 : MeasurableSet {ω | X k ω = 1} := hX_meas k (measurableSet_singleton 1)
        rw [hcompl, prob_compl_eq_one_sub hmeas1, hN₀ k hk_N₀,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
      rw [hE_eq, Finset.prod_congr rfl h_factor_eq, ← ENNReal.ofReal_prod_of_nonneg]
      · exact ENNReal.ofReal_le_ofReal
          (prod_one_sub_inv_le_rpow_inv hC hlam'_pos hlam'_lt hx₁_le hx₂_le hn_ge2 hx₁ hx₂
            hdelta hflog)
      · intro k hk
        have hnk : n < k := (Finset.mem_Ioc.mp hk).1
        have hk_x₂ : x₂ ≤ (k : ℝ) := le_trans hx₂_le (by exact_mod_cast le_of_lt hnk)
        have hfk_ge1 : 1 ≤ f (k : ℝ) := hx₂ (k : ℝ) hk_x₂
        have : 1 / f (k : ℝ) ≤ 1 := div_le_one_of_le₀ hfk_ge1 (by linarith)
        linarith
    have h_pseries : Summable (fun n : ℕ ↦ ((n : ℝ) ^ lam')⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hlam'_gt_one
    have h_tail_sum : (∑' n : ℕ, ENNReal.ofReal (((n : ℝ) ^ lam')⁻¹)) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h_pseries]
      exact ENNReal.ofReal_ne_top
    have h_split :
        (∑' n : ℕ, μ (E n)) ≤
          (∑ n ∈ Finset.range N, μ (E n)) + ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) ^ lam')⁻¹) := by
      have h_le_fn : ∀ n : ℕ,
          μ (E n) ≤ (if n < N then μ (E n) else 0) + ENNReal.ofReal (((n : ℝ) ^ lam')⁻¹) := by
        intro n
        by_cases hn : n < N
        · simp only [hn, ↓reduceIte]
          exact le_self_add
        · simp only [hn, ↓reduceIte, zero_add]
          exact h_tail_le n (Nat.le_of_not_lt hn)
      calc
        ∑' n : ℕ, μ (E n)
            ≤ ∑' n : ℕ, ((if n < N then μ (E n) else 0) +
                ENNReal.ofReal (((n : ℝ) ^ lam')⁻¹)) := tsum_le_tsum h_le_fn
        _ = (∑' n : ℕ, if n < N then μ (E n) else 0) +
              ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) ^ lam')⁻¹) := tsum_add
        _ = (∑ n ∈ Finset.range N, μ (E n)) +
              ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) ^ lam')⁻¹) := by
              congr 1
              rw [tsum_eq_sum (s := Finset.range N)]
              · refine Finset.sum_congr rfl fun n hn ↦ ?_
                have hlt : n < N := Finset.mem_range.mp hn
                simp only [hlt, ↓reduceIte]
              · intro n hn
                have hnot : ¬ n < N := by simpa [Finset.mem_range] using hn
                simp only [hnot, ↓reduceIte]
    have h_fin_ne_top : (∑ n ∈ Finset.range N, μ (E n)) ≠ ∞ :=
      ne_of_lt (ENNReal.sum_lt_top.mpr fun n _ ↦ measure_lt_top μ (E n))
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h_fin_ne_top, h_tail_sum⟩) h_split
  filter_upwards [ae_eventually_notMem h_summable] with ω hω
  filter_upwards [hω] with n hn
  dsimp only [E] at hn
  simp only [Set.mem_iInter, Finset.mem_Ioc, Set.mem_ofPred_eq, not_forall] at hn
  rcases hn with ⟨j, ⟨hnj, hjm⟩, hj0⟩
  refine ⟨j, hnj, hjm, ?_⟩
  rcases hX_val j ω with h0 | h1
  · exact absurd h0 hj0
  · exact h1

/-- Almost surely, for every `ε > 0`, the normalized gap between consecutive successes of `X`
is eventually at most `1 + ε`. -/
theorem probability_largest_gap_eventually
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {X : ℕ → Ω → ℕ}
    (hf_tendsto : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_diff : ∀ᶠ x in Filter.atTop, DifferentiableAt ℝ f x)
    (hf_deriv : ∃ C > 0, ∀ᶠ x in Filter.atTop, |deriv f x| ≤ C / x)
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ n, Measurable (X n))
    (hX_val : ∀ n ω, X n ω = 0 ∨ X n ω = 1)
    (hX_prob : ∀ᶠ n : ℕ in Filter.atTop, μ {ω | X n ω = 1} = ENNReal.ofReal (1 / f n)) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
      ((Nat.nth (fun n ↦ X n ω = 1) (k + 1) - Nat.nth (fun n ↦ X n ω = 1) k : ℕ) : ℝ) /
        (f (Nat.nth (fun n ↦ X n ω = 1) k) * Real.log (Nat.nth (fun n ↦ X n ω = 1) k)) ≤
        1 + ε := by
  have h_inf := ae_infinite_successes hf_tendsto hf_diff hf_deriv hX_indep hX_meas hX_prob
  have h_all : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      ∃ j : ℕ, n < j ∧
        j ≤ n + Nat.floor ((1 + 1 / ((m : ℝ) + 1)) * f n * Real.log n) ∧ X j ω = 1 := by
    rw [ae_all_iff]
    intro m
    have hlam_gt : 1 < 1 + 1 / ((m : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    exact ae_eventually_exists_success_in_gap hf_tendsto hf_diff hf_deriv hX_indep hX_meas
      hX_val hX_prob hlam_gt
  filter_upwards [h_inf, h_all] with ω hω_inf hω_gap
  intro ε hε
  rcases exists_nat_one_div_lt hε with ⟨m, hm⟩
  set lam : ℝ := 1 + 1 / ((m : ℝ) + 1)
  have hlam_le : lam ≤ 1 + ε := by dsimp only [lam]; linarith
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  set S : ℕ → ℕ := Nat.nth (fun n ↦ X n ω = 1)
  have hS_mono : StrictMono S := Nat.nth_strictMono hω_inf
  have hS_tendsto : Tendsto S atTop atTop := hS_mono.tendsto_atTop
  have h1 := hS_tendsto.eventually (hω_gap m)
  have h2 := hS_tendsto.eventually (eventually_ge_atTop 2)
  have h3 := (hf_tendsto.comp (tendsto_natCast_atTop_atTop.comp hS_tendsto)).eventually
    (eventually_gt_atTop (0 : ℝ))
  filter_upwards [h1, h2, h3] with k hk_gap hk_ge2 hfk_pos
  dsimp only [Function.comp_apply] at hfk_pos
  rcases hk_gap with ⟨j, hSk_lt_j, hj_le, hj_eq⟩
  have hS_succ_le : S (k + 1) ≤ j := by
    have hj_count : S (Nat.count (fun n ↦ X n ω = 1) j) = j := Nat.nth_count hj_eq
    have hk_lt_count : k < Nat.count (fun n ↦ X n ω = 1) j := by
      by_contra hle
      push Not at hle
      have : j ≤ S k := hj_count ▸ hS_mono.monotone hle
      omega
    exact hj_count ▸ hS_mono.monotone (Nat.succ_le_of_lt hk_lt_count)
  have hgap_nat : S (k + 1) - S k ≤ Nat.floor (lam * f (S k) * Real.log (S k)) := by
    dsimp only [lam]
    omega
  have hlog_pos : 0 < Real.log (S k : ℝ) := Real.log_pos (by exact_mod_cast hk_ge2)
  have hgap_real :
      ((S (k + 1) - S k : ℕ) : ℝ) ≤ lam * f (S k) * Real.log (S k) := by
    calc
      ((S (k + 1) - S k : ℕ) : ℝ)
          ≤ (Nat.floor (lam * f (S k) * Real.log (S k)) : ℝ) := by exact_mod_cast hgap_nat
      _ ≤ lam * f (S k) * Real.log (S k) := Nat.floor_le (by positivity)
  have hden_pos : 0 < f (S k) * Real.log (S k) := mul_pos hfk_pos hlog_pos
  calc
    ((S (k + 1) - S k : ℕ) : ℝ) / (f (S k) * Real.log (S k))
        ≤ (lam * f (S k) * Real.log (S k)) / (f (S k) * Real.log (S k)) :=
          div_le_div_of_nonneg_right hgap_real hden_pos.le
    _ = lam := by field_simp
    _ ≤ 1 + ε := hlam_le

/-- Largest-gap lemma: under independent Bernoulli trials with success probabilities `1 / f(n)`
where `f(x) → ∞` and `|f'(x)| ≪ 1 / x`, almost surely there are infinitely many successes, the
normalized gap sequence `(S_{k+1} - S_k) / (f(S_k) * log S_k)` is eventually bounded above, and its
limit superior is at most `1`. -/
theorem probability_largest_gap
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {X : ℕ → Ω → ℕ}
    (hf_tendsto : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_diff : ∀ᶠ x in Filter.atTop, DifferentiableAt ℝ f x)
    (hf_deriv : ∃ C > 0, ∀ᶠ x in Filter.atTop, |deriv f x| ≤ C / x)
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ n, Measurable (X n))
    (hX_val : ∀ n ω, X n ω = 0 ∨ X n ω = 1)
    (hX_prob : ∀ᶠ n : ℕ in Filter.atTop, μ {ω | X n ω = 1} = ENNReal.ofReal (1 / f n)) :
    ∀ᵐ ω ∂μ, {n : ℕ | X n ω = 1}.Infinite ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k : ℕ ↦
        ((Nat.nth (fun n ↦ X n ω = 1) (k + 1) - Nat.nth (fun n ↦ X n ω = 1) k : ℕ) : ℝ) /
          (f (Nat.nth (fun n ↦ X n ω = 1) k) *
            Real.log (Nat.nth (fun n ↦ X n ω = 1) k))) ∧
      Filter.limsup (fun k : ℕ ↦
        ((Nat.nth (fun n ↦ X n ω = 1) (k + 1) - Nat.nth (fun n ↦ X n ω = 1) k : ℕ) : ℝ) /
          (f (Nat.nth (fun n ↦ X n ω = 1) k) *
            Real.log (Nat.nth (fun n ↦ X n ω = 1) k))) Filter.atTop ≤ 1 := by
  have h_inf := ae_infinite_successes hf_tendsto hf_diff hf_deriv hX_indep hX_meas hX_prob
  have h_ev := probability_largest_gap_eventually hf_tendsto hf_diff hf_deriv hX_indep hX_meas
    hX_val hX_prob
  filter_upwards [h_inf, h_ev] with ω hω_inf hω_ev
  set S : ℕ → ℕ := Nat.nth (fun n ↦ X n ω = 1)
  have hS_tendsto : Tendsto S atTop atTop := (Nat.nth_strictMono hω_inf).tendsto_atTop
  have h_nonneg : ∀ᶠ k : ℕ in atTop,
      (0 : ℝ) ≤ ((S (k + 1) - S k : ℕ) : ℝ) / (f (S k) * Real.log (S k)) := by
    have h1 := hS_tendsto.eventually (eventually_ge_atTop 2)
    have h2 := (hf_tendsto.comp (tendsto_natCast_atTop_atTop.comp hS_tendsto)).eventually
      (eventually_gt_atTop (0 : ℝ))
    filter_upwards [h1, h2] with k hk2 hfk
    dsimp only [Function.comp_apply] at hfk
    have hlog_pos : 0 < Real.log (S k : ℝ) := Real.log_pos (by exact_mod_cast hk2)
    positivity
  have h_cobdd :
      atTop.IsCoboundedUnder (· ≤ ·)
        (fun k : ℕ ↦ ((S (k + 1) - S k : ℕ) : ℝ) / (f (S k) * Real.log (S k))) :=
    isCoboundedUnder_le_of_eventually_le atTop h_nonneg
  have h_bdd :
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun k : ℕ ↦ ((S (k + 1) - S k : ℕ) : ℝ) / (f (S k) * Real.log (S k))) :=
    ⟨2, (hω_ev 1 one_pos).mono fun _ hk ↦ hk.trans (by norm_num)⟩
  refine ⟨hω_inf, h_bdd, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  exact limsup_le_of_le h_cobdd (hω_ev ε hε)

/-- Smooth specialization of the largest-gap lemma matching the smooth derivative hypotheses
`f ∈ C^∞` and `|f^{(j)}(x)| ≪_j x^{-j}` for all `j ≥ 1`. -/
theorem probability_largest_gap_of_smooth
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {X : ℕ → Ω → ℕ}
    (hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioi 0))
    (hf_tendsto : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_deriv : ∀ j : ℕ, 1 ≤ j → ∃ C > 0, ∀ᶠ x in Filter.atTop,
      |iteratedDeriv j f x| ≤ C / x ^ j)
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ n, Measurable (X n))
    (hX_val : ∀ n ω, X n ω = 0 ∨ X n ω = 1)
    (hX_prob : ∀ᶠ n : ℕ in Filter.atTop, μ {ω | X n ω = 1} = ENNReal.ofReal (1 / f n)) :
    ∀ᵐ ω ∂μ, {n : ℕ | X n ω = 1}.Infinite ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k : ℕ ↦
        ((Nat.nth (fun n ↦ X n ω = 1) (k + 1) - Nat.nth (fun n ↦ X n ω = 1) k : ℕ) : ℝ) /
          (f (Nat.nth (fun n ↦ X n ω = 1) k) *
            Real.log (Nat.nth (fun n ↦ X n ω = 1) k))) ∧
      Filter.limsup (fun k : ℕ ↦
        ((Nat.nth (fun n ↦ X n ω = 1) (k + 1) - Nat.nth (fun n ↦ X n ω = 1) k : ℕ) : ℝ) /
          (f (Nat.nth (fun n ↦ X n ω = 1) k) *
            Real.log (Nat.nth (fun n ↦ X n ω = 1) k))) Filter.atTop ≤ 1 := by
  have hf_diff : ∀ᶠ x in Filter.atTop, DifferentiableAt ℝ f x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (hf_smooth.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hx)
  have hf_der1 : ∃ C > 0, ∀ᶠ x in Filter.atTop, |deriv f x| ≤ C / x := by
    rcases hf_deriv 1 le_rfl with ⟨C, hC, h_ev⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [h_ev] with x hx
    simpa [iteratedDeriv_one, pow_one] using hx
  exact probability_largest_gap hf_tendsto hf_diff hf_der1 hX_indep hX_meas hX_val hX_prob

end Papers.arxiv_2604_15042
