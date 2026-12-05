module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Effective estimates for
   exponential sums with multiplicative coefficients", arXiv:2609.11070v1,
   https://arxiv.org/abs/2609.11070v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.NumberTheory.LSeries.Convolution

import PaperLib.NumberTheory.Analytic.LargeSieve.Arithmetic
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Pretentious.MinorArcs
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Multiplicative Functions, Exponential Sums, and Arithmetic Preliminaries

Foundational definitions, unbounded class witnesses, periodic exponential sums, and elementary
analytic-arithmetic inputs under standard Lean axioms for Nicolas Robles, *Effective estimates for
exponential sums with multiplicative coefficients* (`arXiv:2609.11070`):

- Multiplicative arithmetic functions `IsMultiplicativeOnPos` on positive integers (with exact
  equivalence `isMultiplicativeOnPos_iff_toArithmeticFunction` to
  `ArithmeticFunction.IsMultiplicative`) and the Montgomery–Vaughan class
  `IsMontgomeryVaughanClass` ($\mathcal{F}_A$).
- The unbounded divisor-ratio witness $w(n) = \sigma(n)/n$ (`divisorRatioWeight`), belonging to
  $\mathcal{F}_2$ while diverging along factorials
  (`isMontgomeryVaughanClass_two_divisorRatioWeight`,
  `tendsto_norm_divisorRatioWeight_factorial_atTop`).
- The exponential sum $S_f(x, \alpha)$ (`multExpSum`) on $\mathbb{R}$ and its $1$-periodic lift on
  $\mathbb{R}/\mathbb{Z}$ (`multExpSumCircle`).
- Elementary mean, weighted $\ell^2$, Chebyshev, Mertens, and totient bounds, Dirichlet rational
  approximation, and the Brun–Titchmarsh upper bound on arbitrary intervals.

## Main declarations

- `Papers.«arxiv-2609.11070».IsMultiplicativeOnPos`,
  `Papers.«arxiv-2609.11070».isMultiplicativeOnPos_iff_toArithmeticFunction`,
  `Papers.«arxiv-2609.11070».isMultiplicativeOnPos_iff_pos`,
  `Papers.«arxiv-2609.11070».IsMultiplicativeOnPos.mul`,
  `Papers.«arxiv-2609.11070».isMultiplicativeOnPos_const_one`
- `Papers.«arxiv-2609.11070».IsMontgomeryVaughanClass`,
  `Papers.«arxiv-2609.11070».IsMontgomeryVaughanClass.one_le`,
  `Papers.«arxiv-2609.11070».IsMontgomeryVaughanClass.mono`,
  `Papers.«arxiv-2609.11070».isMontgomeryVaughanClass_of_norm_le_one`,
  `Papers.«arxiv-2609.11070».IsMontgomeryVaughanClass.mul_of_norm_le_one`
- `Papers.«arxiv-2609.11070».divisorRatioWeight`,
  `Papers.«arxiv-2609.11070».divisorRatioWeight_eq_sum_inv`,
  `Papers.«arxiv-2609.11070».isMultiplicativeOnPos_divisorRatioWeight`,
  `Papers.«arxiv-2609.11070».sum_norm_sq_divisorRatioWeight_le`,
  `Papers.«arxiv-2609.11070».isMontgomeryVaughanClass_two_divisorRatioWeight`,
  `Papers.«arxiv-2609.11070».divisorRatioWeight_factorial_ge_harmonic`,
  `Papers.«arxiv-2609.11070».tendsto_norm_divisorRatioWeight_factorial_atTop`
- `Papers.«arxiv-2609.11070».multExpSum`, `Papers.«arxiv-2609.11070».continuous_multExpSum`,
  `Papers.«arxiv-2609.11070».multExpSumCircle`, `Papers.«arxiv-2609.11070».multExpSumCircle_coe`,
  `Papers.«arxiv-2609.11070».continuous_multExpSumCircle`
- `Papers.«arxiv-2609.11070».IsMontgomeryVaughanClass.sum_norm_le`,
  `Papers.«arxiv-2609.11070».IsMontgomeryVaughanClass.norm_multExpSum_le`,
  `Papers.«arxiv-2609.11070».IsMontgomeryVaughanClass.summable_norm_sq_div_rpow`,
  `Papers.«arxiv-2609.11070».IsMontgomeryVaughanClass.tsum_norm_sq_div_rpow_le`
- `Papers.«arxiv-2609.11070».sum_prime_log_le_two_mul`,
  `Papers.«arxiv-2609.11070».exists_sum_prime_log_le`,
  `Papers.«arxiv-2609.11070».sum_prime_log_div_le`,
  `Papers.«arxiv-2609.11070».exists_sum_prime_log_div_le`,
  `Papers.«arxiv-2609.11070».log_log_three_mul_pos`,
  `Papers.«arxiv-2609.11070».exists_div_totient_le_log_log`
- `Papers.«arxiv-2609.11070».exists_rat_approx_le`,
  `Papers.«arxiv-2609.11070».exists_brun_titchmarsh_interval_le`

## Source correspondence

`mv_bachman_exp_sum.tex`:
- `\label{sec:intro}`, `\label{eq:class}`: `IsMultiplicativeOnPos`, `isMultiplicativeOnPos_def`,
  `isMultiplicativeOnPos_iff`, `isMultiplicativeOnPos_iff_toArithmeticFunction`,
  `isMultiplicativeOnPos_iff_pos`, `IsMultiplicativeOnPos.map_one`,
  `IsMultiplicativeOnPos.map_mul_of_coprime`, `IsMultiplicativeOnPos.mul`,
  `isMultiplicativeOnPos_const_one`, `IsMontgomeryVaughanClass`, `isMontgomeryVaughanClass_def`,
  `isMontgomeryVaughanClass_iff`, `IsMontgomeryVaughanClass.multiplicative`,
  `IsMontgomeryVaughanClass.norm_prime_le`, `IsMontgomeryVaughanClass.sum_norm_sq_le`,
  `IsMontgomeryVaughanClass.one_le`, `IsMontgomeryVaughanClass.pos`,
  `IsMontgomeryVaughanClass.mono`, `isMontgomeryVaughanClass_of_norm_le_one`,
  `isMontgomeryVaughanClass_const_one`, `IsMontgomeryVaughanClass.mul_of_norm_le_one`,
  `divisorRatioWeight`, `divisorRatioWeight_def`, `divisorRatioWeight_zero`,
  `divisorRatioWeight_one`, `divisorRatioWeight_eq_sum_inv`,
  `isMultiplicativeOnPos_divisorRatioWeight`, `sum_norm_sq_divisorRatioWeight_le`,
  `isMontgomeryVaughanClass_two_divisorRatioWeight`, `divisorRatioWeight_factorial_ge_harmonic`,
  `tendsto_norm_divisorRatioWeight_factorial_atTop`.
- `\label{eq:S-def}`, `\label{sec:exceptional}`, `\label{eq:exceptional-definition}`:
  `multExpSum`, `multExpSum_def`, `multExpSum_of_lt_one`, `multExpSum_add_one`,
  `multExpSum_add_intCast`, `continuous_multExpSum`, `multExpSumCircle`, `multExpSumCircle_def`,
  `multExpSumCircle_coe`, `continuous_multExpSumCircle`.
- `\label{sec:inputs}`, `\label{lem:elementary}`, `\label{eq:l1-l2}`,
  `\label{eq:prime-elementary}`, `\label{eq:totient}`:
  `IsMontgomeryVaughanClass.sum_norm_le`, `IsMontgomeryVaughanClass.norm_multExpSum_le`,
  `IsMontgomeryVaughanClass.summable_norm_sq_div_rpow`,
  `IsMontgomeryVaughanClass.tsum_norm_sq_div_rpow_le`, `sum_prime_log_le_two_mul`,
  `exists_sum_prime_log_le`, `sum_prime_log_div_le`, `exists_sum_prime_log_div_le`,
  `log_log_three_mul_pos`, `exists_div_totient_le_log_log`.
- `\label{lem:dirichlet}`: `exists_rat_approx_le`.
- `\label{prop:BT}`, `\label{eq:BT}`: `exists_brun_titchmarsh_interval_le`.

-/

public section

namespace Papers.arxiv_2609_11070

open scoped Finset

/-! ### Multiplicative functions on positive integers -/

/-- A function $f : \mathbb{N} \to \mathbb{C}$ is multiplicative on positive integers if $f(1) = 1$
and $f(mn) = f(m)f(n)$ for all coprime $m, n \ge 1$ (equivalently, `toArithmeticFunction f`
satisfies `ArithmeticFunction.IsMultiplicative`). -/
def IsMultiplicativeOnPos (f : ℕ → ℂ) : Prop :=
  (toArithmeticFunction f).IsMultiplicative

/-- Definitional equality for `IsMultiplicativeOnPos`. -/
theorem isMultiplicativeOnPos_def (f : ℕ → ℂ) :
    IsMultiplicativeOnPos f = (toArithmeticFunction f).IsMultiplicative := by rfl

/-- Canonical carrier bridge: `IsMultiplicativeOnPos f` is equivalent to
`(toArithmeticFunction f).IsMultiplicative`. -/
@[simp, grind =]
theorem isMultiplicativeOnPos_iff_toArithmeticFunction {f : ℕ → ℂ} :
    IsMultiplicativeOnPos f ↔ (toArithmeticFunction f).IsMultiplicative := by rfl

/-- Characterization of `IsMultiplicativeOnPos` on positive coprime arguments, leaving $f(0)$
unconstrained because sums over $1 \le n \le x$ inspect only positive indices. -/
theorem isMultiplicativeOnPos_iff_pos {f : ℕ → ℂ} :
    IsMultiplicativeOnPos f ↔
      f 1 = 1 ∧ ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → m.Coprime n → f (m * n) = f m * f n := by
  constructor
  · rintro ⟨hf1, hmul⟩
    refine ⟨by simpa [toArithmeticFunction] using hf1, fun m n hm hn hmn ↦ ?_⟩
    have hm0 : m ≠ 0 := by omega
    have hn0 : n ≠ 0 := by omega
    have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm0 hn0
    simpa [toArithmeticFunction, hm0, hn0, hmn0] using hmul hmn
  · rintro ⟨hf1, hpos⟩
    refine ⟨by simp [toArithmeticFunction, hf1], fun {m n} hmn ↦ ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [toArithmeticFunction]
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [toArithmeticFunction]
      · have hm0 : m ≠ 0 := hm.ne'
        have hn0 : n ≠ 0 := hn.ne'
        have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm0 hn0
        simp [toArithmeticFunction, hm0, hn0, hmn0, hpos hm hn hmn]

/-- Sufficient criterion for `IsMultiplicativeOnPos` when multiplicativity holds on all coprime
pairs in $\mathbb{N}$. -/
theorem isMultiplicativeOnPos_of_coprime {f : ℕ → ℂ} (hf1 : f 1 = 1)
    (hmul : ∀ ⦃m n : ℕ⦄, m.Coprime n → f (m * n) = f m * f n) :
    IsMultiplicativeOnPos f :=
  isMultiplicativeOnPos_iff_pos.mpr ⟨hf1, fun _ _ _ _ hmn ↦ hmul hmn⟩

/-- Equivalence characterization of `IsMultiplicativeOnPos` on positive integers. -/
theorem isMultiplicativeOnPos_iff {f : ℕ → ℂ} :
    IsMultiplicativeOnPos f ↔
      f 1 = 1 ∧ ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → m.Coprime n → f (m * n) = f m * f n :=
  isMultiplicativeOnPos_iff_pos

/-- A multiplicative function $f$ satisfies $f(1) = 1$. -/
theorem IsMultiplicativeOnPos.map_one {f : ℕ → ℂ} (hf : IsMultiplicativeOnPos f) : f 1 = 1 :=
  (isMultiplicativeOnPos_iff_pos.mp hf).1

/-- A multiplicative function $f$ satisfies $f(mn) = f(m)f(n)$ whenever $m, n \ge 1$ and
$\gcd(m, n) = 1$. -/
theorem IsMultiplicativeOnPos.map_mul_of_coprime {f : ℕ → ℂ} (hf : IsMultiplicativeOnPos f)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m.Coprime n) : f (m * n) = f m * f n :=
  (isMultiplicativeOnPos_iff_pos.mp hf).2 hm hn hmn

/-- Pointwise products of multiplicative functions are multiplicative. -/
theorem IsMultiplicativeOnPos.mul {f g : ℕ → ℂ} (hf : IsMultiplicativeOnPos f)
    (hg : IsMultiplicativeOnPos g) : IsMultiplicativeOnPos (fun n ↦ f n * g n) := by
  rw [isMultiplicativeOnPos_iff_pos]
  refine ⟨by simp [hf.map_one, hg.map_one], fun m n hm hn hmn ↦ ?_⟩
  rw [hf.map_mul_of_coprime hm hn hmn, hg.map_mul_of_coprime hm hn hmn]
  ring

/-- The constant function $1$ is multiplicative. -/
theorem isMultiplicativeOnPos_const_one : IsMultiplicativeOnPos (fun _ ↦ 1) :=
  isMultiplicativeOnPos_iff_pos.mpr ⟨rfl, fun _ _ _ _ _ ↦ (one_mul 1).symm⟩

/-! ### Montgomery–Vaughan class $\mathcal{F}_A$ -/

/-- The Montgomery–Vaughan class $\mathcal{F}_A$ of multiplicative functions $f : \mathbb{N} \to
\mathbb{C}$ satisfying $|f(p)| \le A$ at every prime $p$ and $\sum_{1 \le n \le x} |f(n)|^2 \le
A^2 x$ for every real $x \ge 1$. -/
def IsMontgomeryVaughanClass (A : ℝ) (f : ℕ → ℂ) : Prop :=
  IsMultiplicativeOnPos f ∧
    (∀ ⦃p : ℕ⦄, p.Prime → ‖f p‖ ≤ A) ∧
    (∀ ⦃x : ℝ⦄, 1 ≤ x → ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n‖ ^ 2 ≤ A ^ 2 * x)

/-- Definitional equality for `IsMontgomeryVaughanClass`. -/
theorem isMontgomeryVaughanClass_def (A : ℝ) (f : ℕ → ℂ) :
    IsMontgomeryVaughanClass A f =
      (IsMultiplicativeOnPos f ∧
        (∀ ⦃p : ℕ⦄, p.Prime → ‖f p‖ ≤ A) ∧
        (∀ ⦃x : ℝ⦄, 1 ≤ x → ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n‖ ^ 2 ≤ A ^ 2 * x)) := by rfl

/-- Equivalence characterization of `IsMontgomeryVaughanClass`. -/
@[simp, grind =]
theorem isMontgomeryVaughanClass_iff {A : ℝ} {f : ℕ → ℂ} :
    IsMontgomeryVaughanClass A f ↔
      IsMultiplicativeOnPos f ∧
        (∀ ⦃p : ℕ⦄, p.Prime → ‖f p‖ ≤ A) ∧
        (∀ ⦃x : ℝ⦄, 1 ≤ x → ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n‖ ^ 2 ≤ A ^ 2 * x) := by rfl

/-- Every member of $\mathcal{F}_A$ is multiplicative on positive integers. -/
theorem IsMontgomeryVaughanClass.multiplicative {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) : IsMultiplicativeOnPos f :=
  hf.1

/-- Prime-value bound $|f(p)| \le A$ for $f \in \mathcal{F}_A$. -/
theorem IsMontgomeryVaughanClass.norm_prime_le {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) {p : ℕ} (hp : p.Prime) : ‖f p‖ ≤ A :=
  hf.2.1 hp

/-- Mean-square bound $\sum_{1 \le n \le x} |f(n)|^2 \le A^2 x$ for $f \in \mathcal{F}_A$ and
$x \ge 1$. -/
theorem IsMontgomeryVaughanClass.sum_norm_sq_le {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n‖ ^ 2 ≤ A ^ 2 * x :=
  hf.2.2 hx

/-- Any parameter $A$ for which $\mathcal{F}_A$ is inhabited satisfies $1 \le A$. -/
theorem IsMontgomeryVaughanClass.one_le {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) : 1 ≤ A := by
  have hA0 : 0 ≤ A := (norm_nonneg (f 2)).trans (hf.norm_prime_le Nat.prime_two)
  have h1 := hf.sum_norm_sq_le (le_rfl : (1 : ℝ) ≤ 1)
  simp only [Nat.floor_one, Finset.Icc_self, Finset.sum_singleton, hf.multiplicative.map_one,
    norm_one, one_pow, mul_one] at h1
  nlinarith

/-- Any parameter $A$ for which $\mathcal{F}_A$ is inhabited satisfies $0 < A$. -/
theorem IsMontgomeryVaughanClass.pos {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) : 0 < A :=
  zero_lt_one.trans_le hf.one_le

/-- Monotonicity $\mathcal{F}_A \subseteq \mathcal{F}_B$ for $A \le B$. -/
theorem IsMontgomeryVaughanClass.mono {A B : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) (hAB : A ≤ B) : IsMontgomeryVaughanClass B f := by
  refine ⟨hf.multiplicative, fun p hp ↦ (hf.norm_prime_le hp).trans hAB, fun x hx ↦ ?_⟩
  exact (hf.sum_norm_sq_le hx).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hf.pos.le hAB 2) (zero_le_one.trans hx))

/-- Every multiplicative function bounded by $1$ in modulus on positive integers lies in
$\mathcal{F}_1$. -/
theorem isMontgomeryVaughanClass_of_norm_le_one {f : ℕ → ℂ} (hmult : IsMultiplicativeOnPos f)
    (hbd : ∀ ⦃n : ℕ⦄, 1 ≤ n → ‖f n‖ ≤ 1) : IsMontgomeryVaughanClass 1 f := by
  refine ⟨hmult, fun p hp ↦ hbd hp.one_le, fun x hx ↦ ?_⟩
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n‖ ^ 2
      ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hfn := hbd (Finset.mem_Icc.mp hn).1
        nlinarith [norm_nonneg (f n)]
    _ = (⌊x⌋₊ : ℝ) := by simp
    _ ≤ 1 ^ 2 * x := by
        rw [one_pow, one_mul]
        exact Nat.floor_le (zero_le_one.trans hx)

/-- The constant function $1$ belongs to $\mathcal{F}_1$. -/
theorem isMontgomeryVaughanClass_const_one : IsMontgomeryVaughanClass 1 (fun _ ↦ 1) :=
  isMontgomeryVaughanClass_of_norm_le_one isMultiplicativeOnPos_const_one (fun _ _ ↦ by simp)

/-- Twisting $f \in \mathcal{F}_A$ by a pointwise $1$-bounded multiplicative function $u$ preserves
membership in $\mathcal{F}_A$ with the same parameter $A$. -/
theorem IsMontgomeryVaughanClass.mul_of_norm_le_one {A : ℝ} {f u : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) (hu_mult : IsMultiplicativeOnPos u)
    (hu_bd : ∀ ⦃n : ℕ⦄, 1 ≤ n → ‖u n‖ ≤ 1) :
    IsMontgomeryVaughanClass A (fun n ↦ f n * u n) := by
  refine ⟨hf.multiplicative.mul hu_mult, fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · calc ‖f p * u p‖ = ‖f p‖ * ‖u p‖ := norm_mul (f p) (u p)
      _ ≤ ‖f p‖ * 1 := mul_le_mul_of_nonneg_left (hu_bd hp.one_le) (norm_nonneg _)
      _ = ‖f p‖ := mul_one _
      _ ≤ A := hf.norm_prime_le hp
  · refine (Finset.sum_le_sum fun n hn ↦ ?_).trans (hf.sum_norm_sq_le hx)
    have hun : ‖u n‖ ^ 2 ≤ 1 := by
      have h1 := hu_bd (Finset.mem_Icc.mp hn).1
      nlinarith [norm_nonneg (u n)]
    calc ‖f n * u n‖ ^ 2 = ‖f n‖ ^ 2 * ‖u n‖ ^ 2 := by rw [norm_mul, mul_pow]
      _ ≤ ‖f n‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hun (sq_nonneg _)
      _ = ‖f n‖ ^ 2 := mul_one _

/-! ### Unbounded witness $w(n) = \sigma(n)/n \in \mathcal{F}_2$ -/

/-- The divisor-ratio weight $w(n) = \sigma(n)/n = (\sum_{d \mid n} d)/n$ for $n \ge 1$ (and $0$ at
$n = 0$), providing an unbounded element of $\mathcal{F}_2$. -/
noncomputable def divisorRatioWeight (n : ℕ) : ℂ :=
  if n = 0 then 0 else (((∑ d ∈ n.divisors, d : ℕ) : ℝ) / (n : ℝ) : ℂ)

/-- Definitional equality for `divisorRatioWeight`. -/
theorem divisorRatioWeight_def (n : ℕ) :
    divisorRatioWeight n =
      if n = 0 then 0 else (((∑ d ∈ n.divisors, d : ℕ) : ℝ) / (n : ℝ) : ℂ) := by rfl

/-- Evaluation of `divisorRatioWeight` at $0$. -/
@[simp, grind =]
theorem divisorRatioWeight_zero : divisorRatioWeight 0 = 0 := by
  simp [divisorRatioWeight]

/-- Evaluation of `divisorRatioWeight` at $1$. -/
@[simp, grind =]
theorem divisorRatioWeight_one : divisorRatioWeight 1 = 1 := by
  simp [divisorRatioWeight]

/-- For every positive integer $n \ge 1$, $w(n) = \sum_{d \mid n} d^{-1}$. -/
theorem divisorRatioWeight_eq_sum_inv {n : ℕ} (hn : 1 ≤ n) :
    divisorRatioWeight n = ∑ d ∈ n.divisors, ((d : ℝ)⁻¹ : ℂ) := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hreal : (((∑ d ∈ n.divisors, d : ℕ) : ℝ) / (n : ℝ)) =
      ∑ d ∈ n.divisors, (d : ℝ)⁻¹ := by
    rw [Nat.cast_sum, ← Nat.sum_div_divisors n (fun d : ℕ ↦ (d : ℝ)), Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hd_dvd
    rw [div_eq_iff hnR]
    field_simp [hd0]
    linarith
  have hdef : divisorRatioWeight n =
      (((∑ d ∈ n.divisors, d : ℕ) : ℝ) / (n : ℝ) : ℂ) := by
    simp [divisorRatioWeight_def, hn0]
  rw [hdef]
  exact_mod_cast hreal

/-- The divisor-ratio weight $w(n) = \sigma(n)/n$ is multiplicative on positive integers. -/
theorem isMultiplicativeOnPos_divisorRatioWeight : IsMultiplicativeOnPos divisorRatioWeight := by
  rw [isMultiplicativeOnPos_iff_pos]
  refine ⟨divisorRatioWeight_one, fun m n hm hn hmn ↦ ?_⟩
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm0 hn0
  simp only [divisorRatioWeight_def, hmn0, hm0, hn0, ↓reduceIte, hmn.sum_divisors_mul]
  push_cast
  ring

private lemma norm_divisorRatioWeight_eq_sum_inv {n : ℕ} (hn : 1 ≤ n) :
    ‖divisorRatioWeight n‖ = ∑ d ∈ n.divisors, (d : ℝ)⁻¹ := by
  have hcast : divisorRatioWeight n = ((∑ d ∈ n.divisors, (d : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [divisorRatioWeight_eq_sum_inv hn]
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]

private lemma sum_Icc_inv_sq_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, ((m : ℝ) ^ 2)⁻¹ ≤ 7 / 4 := by
  rcases le_or_gt N 2 with hN | hN
  · interval_cases N <;> norm_num [Finset.sum_Icc_succ_top]
  · have hsplit : Finset.Icc 1 N = {1, 2} ∪ Finset.Ioc 2 N := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ioc]; omega
    have hdisj : Disjoint ({1, 2} : Finset ℕ) (Finset.Ioc 2 N) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2; simp at hm1 hm2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have h12 : ∑ m ∈ ({1, 2} : Finset ℕ), ((m : ℝ) ^ 2)⁻¹ = 5 / 4 := by norm_num
    have htail : ∑ m ∈ Finset.Ioc 2 N, ((m : ℝ) ^ 2)⁻¹ ≤ (2 : ℝ)⁻¹ - (N : ℝ)⁻¹ :=
      sum_Ioc_inv_sq_le_sub (by decide) hN.le
    have hN_inv : 0 ≤ (N : ℝ)⁻¹ := by positivity
    linarith

private lemma sum_Ioc_two_inv_cube_le :
    ∀ N : ℕ, 2 ≤ N →
      ∑ m ∈ Finset.Ioc 2 N, ((m : ℝ) ^ 3)⁻¹ ≤ 1 / 8 - 1 / (2 * (N : ℝ) ^ 2) := by
  refine Nat.le_induction (by norm_num) fun n hn ih ↦ ?_
  rw [Finset.sum_Ioc_succ_top hn]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hstep : (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤
      1 / (2 * (n : ℝ) ^ 2) - 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    push_cast
    rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

private lemma sum_Icc_inv_cube_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, ((m : ℝ) ^ 3)⁻¹ ≤ 5 / 4 := by
  rcases le_or_gt N 2 with hN | hN
  · interval_cases N <;> norm_num [Finset.sum_Icc_succ_top]
  · have hsplit : Finset.Icc 1 N = {1, 2} ∪ Finset.Ioc 2 N := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ioc]; omega
    have hdisj : Disjoint ({1, 2} : Finset ℕ) (Finset.Ioc 2 N) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2; simp at hm1 hm2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have h12 : ∑ m ∈ ({1, 2} : Finset ℕ), ((m : ℝ) ^ 3)⁻¹ = 9 / 8 := by norm_num
    have htail := sum_Ioc_two_inv_cube_le N hN.le
    have hN_sq : 0 ≤ 1 / (2 * (N : ℝ) ^ 2) := by positivity
    linarith

private lemma card_Icc_dvd_le (N L : ℕ) (hL : 1 ≤ L) :
    ((#{n ∈ Finset.Icc 1 N | L ∣ n} : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) := by
  have hcard : #{n ∈ Finset.Icc 1 N | L ∣ n} ≤ N / L := by
    calc #{n ∈ Finset.Icc 1 N | L ∣ n}
        ≤ #(Finset.Icc 1 (N / L)) := by
          refine Finset.card_le_card_of_injOn (· / L) (fun n hn ↦ ?_) (fun a ha b hb hab ↦ ?_)
          · obtain ⟨hn_Icc, hLn⟩ := Finset.mem_filter.mp hn
            obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn_Icc
            obtain ⟨k, rfl⟩ := hLn
            have hk1 : 1 ≤ k := by
              by_contra! hk0
              interval_cases k
              omega
            dsimp only
            rw [Nat.mul_div_right k hL]
            exact Finset.mem_Icc.mpr ⟨hk1,
              (Nat.le_div_iff_mul_le hL).mpr (by rw [mul_comm]; exact hnN)⟩
          · dsimp only at hab
            have ha_eq := Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2
            have hb_eq := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
            rw [← ha_eq, hab, hb_eq]
      _ = N / L := by simp
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  rw [le_div_iff₀ hL_pos]
  calc ((#{n ∈ Finset.Icc 1 N | L ∣ n} : ℕ) : ℝ) * L
      ≤ ((N / L : ℕ) : ℝ) * L := by gcongr
    _ ≤ N := by exact_mod_cast Nat.div_mul_le_self N L

/-- Explicit mean-square bound $\sum_{1 \le n \le x} |w(n)|^2 \le \frac{245}{64} x$ for the
divisor-ratio weight $w(n) = \sigma(n)/n$ and all real $x \ge 1$. -/
theorem sum_norm_sq_divisorRatioWeight_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖divisorRatioWeight n‖ ^ 2 ≤ (245 / 64 : ℝ) * x := by
  set N : ℕ := ⌊x⌋₊
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0
  let S : Finset ℕ := Finset.Icc 1 N
  have hrewrite : ∑ n ∈ S, ‖divisorRatioWeight n‖ ^ 2 =
      ∑ p ∈ S ×ˢ S, ((p.1 : ℝ) * (p.2 : ℝ))⁻¹ *
        ((#{n ∈ S | Nat.lcm p.1 p.2 ∣ n} : ℕ) : ℝ) := by
    have hn_term : ∀ n ∈ S, ‖divisorRatioWeight n‖ ^ 2 =
        ∑ p ∈ S ×ˢ S, if Nat.lcm p.1 p.2 ∣ n then ((p.1 : ℝ) * (p.2 : ℝ))⁻¹ else 0 := by
      intro n hn
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
      rw [norm_divisorRatioWeight_eq_sum_inv hn1]
      have hdiv_eq : n.divisors = S.filter (· ∣ n) := by
        ext d
        simp only [S, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨hdn, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdn hn1,
          (Nat.le_of_dvd hn1 hdn).trans hnN⟩, hdn⟩, fun ⟨_, hdn⟩ ↦ ⟨hdn, by omega⟩⟩
      rw [hdiv_eq, Finset.sum_filter, sq, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      dsimp only
      simp only [Nat.lcm_dvd_iff, mul_inv]
      by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [hd, he]
    rw [Finset.sum_congr rfl hn_term, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hrewrite]
  have hstep1 : ∑ p ∈ S ×ˢ S, ((p.1 : ℝ) * (p.2 : ℝ))⁻¹ *
        ((#{n ∈ S | Nat.lcm p.1 p.2 ∣ n} : ℕ) : ℝ) ≤
      x * ∑ p ∈ S ×ˢ S, ((p.1 : ℝ) * (p.2 : ℝ) * (Nat.lcm p.1 p.2 : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
    have hp2 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
    have hL1 : 1 ≤ Nat.lcm p.1 p.2 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hcnt : ((#{n ∈ S | Nat.lcm p.1 p.2 ∣ n} : ℕ) : ℝ) ≤ x / (Nat.lcm p.1 p.2 : ℝ) :=
      (card_Icc_dvd_le N _ hL1).trans (div_le_div_of_nonneg_right hNx (by positivity))
    calc ((p.1 : ℝ) * (p.2 : ℝ))⁻¹ * ((#{n ∈ S | Nat.lcm p.1 p.2 ∣ n} : ℕ) : ℝ)
        ≤ ((p.1 : ℝ) * (p.2 : ℝ))⁻¹ * (x / (Nat.lcm p.1 p.2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hcnt (by positivity)
      _ = x * ((p.1 : ℝ) * (p.2 : ℝ) * (Nat.lcm p.1 p.2 : ℝ))⁻¹ := by ring
  let φ : ℕ × ℕ → ℕ × ℕ × ℕ := fun p ↦
    (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
  have hstep2 : ∑ p ∈ S ×ˢ S, ((p.1 : ℝ) * (p.2 : ℝ) * (Nat.lcm p.1 p.2 : ℝ))⁻¹ ≤
      ∑ t ∈ S ×ˢ (S ×ˢ S),
        ((t.1 : ℝ) ^ 3)⁻¹ * (((t.2.1 : ℝ) ^ 2)⁻¹ * ((t.2.2 : ℝ) ^ 2)⁻¹) := by
    have himg : ∑ p ∈ S ×ˢ S, ((p.1 : ℝ) * (p.2 : ℝ) * (Nat.lcm p.1 p.2 : ℝ))⁻¹ =
        ∑ t ∈ (S ×ˢ S).image φ,
          ((t.1 : ℝ) ^ 3)⁻¹ * (((t.2.1 : ℝ) ^ 2)⁻¹ * ((t.2.2 : ℝ) ^ 2)⁻¹) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
        set g := Nat.gcd p.1 p.2
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p.2 hp1
        have hd1 : p.1 = g * (p.1 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)).symm
        have hd2 : p.2 = g * (p.2 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)).symm
        have hlcm : Nat.lcm p.1 p.2 = g * (p.1 / g) * (p.2 / g) := by
          apply Nat.eq_of_mul_eq_mul_left hg_pos
          calc g * Nat.lcm p.1 p.2 = p.1 * p.2 := Nat.gcd_mul_lcm p.1 p.2
            _ = (g * (p.1 / g)) * (g * (p.2 / g)) := by rw [← hd1, ← hd2]
            _ = g * (g * (p.1 / g) * (p.2 / g)) := by ring
        have hprod : p.1 * p.2 * Nat.lcm p.1 p.2 =
            g ^ 3 * ((p.1 / g) ^ 2 * (p.2 / g) ^ 2) := by
          calc p.1 * p.2 * Nat.lcm p.1 p.2
              = (p.1 * p.2) * (g * (p.1 / g) * (p.2 / g)) := by rw [hlcm]
            _ = (g * (p.1 / g) * (g * (p.2 / g))) * (g * (p.1 / g) * (p.2 / g)) :=
                congrArg (· * (g * (p.1 / g) * (p.2 / g))) (congrArg₂ (· * ·) hd1 hd2)
            _ = g ^ 3 * ((p.1 / g) ^ 2 * (p.2 / g) ^ 2) := by ring
        have hprodR : (p.1 : ℝ) * (p.2 : ℝ) * (Nat.lcm p.1 p.2 : ℝ) =
            (g : ℝ) ^ 3 * (((p.1 / g : ℕ) : ℝ) ^ 2 * ((p.2 / g : ℕ) : ℝ) ^ 2) := by
          exact_mod_cast hprod
        dsimp [φ]
        rw [hprodR, mul_inv, mul_inv]
      · intro p hp q hq hpq
        dsimp [φ] at hpq
        injection hpq with hg hrest
        injection hrest with ha hb
        ext
        · rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2), ha, hg,
            Nat.mul_div_cancel' (Nat.gcd_dvd_left q.1 q.2)]
        · rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2), hb, hg,
            Nat.mul_div_cancel' (Nat.gcd_dvd_right q.1 q.2)]
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_) (fun _ _ _ ↦ by positivity)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hp1_Icc, hp2_Icc⟩ := Finset.mem_product.mp hp
    obtain ⟨hp1_lo, hp1_hi⟩ := Finset.mem_Icc.mp hp1_Icc
    obtain ⟨hp2_lo, hp2_hi⟩ := Finset.mem_Icc.mp hp2_Icc
    have hg_pos : 1 ≤ Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 hp1_lo
    have hg_le : Nat.gcd p.1 p.2 ≤ p.1 := Nat.le_of_dvd hp1_lo (Nat.gcd_dvd_left p.1 p.2)
    have hg_le2 : Nat.gcd p.1 p.2 ≤ p.2 := Nat.le_of_dvd hp2_lo (Nat.gcd_dvd_right p.1 p.2)
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le.trans hp1_hi⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos hg_le hg_pos,
        (Nat.div_le_self _ _).trans hp1_hi⟩, Finset.mem_Icc.mpr ⟨Nat.div_pos hg_le2 hg_pos,
        (Nat.div_le_self _ _).trans hp2_hi⟩⟩⟩
  have hfact : ∑ t ∈ S ×ˢ (S ×ˢ S),
        ((t.1 : ℝ) ^ 3)⁻¹ * (((t.2.1 : ℝ) ^ 2)⁻¹ * ((t.2.2 : ℝ) ^ 2)⁻¹) =
      (∑ g ∈ S, ((g : ℝ) ^ 3)⁻¹) * (∑ a ∈ S, ((a : ℝ) ^ 2)⁻¹) * (∑ b ∈ S, ((b : ℝ) ^ 2)⁻¹) := by
    simp_rw [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
  have hc := sum_Icc_inv_cube_le N
  have hs := sum_Icc_inv_sq_le N
  have hc0 : 0 ≤ ∑ g ∈ S, ((g : ℝ) ^ 3)⁻¹ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hs0 : 0 ≤ ∑ a ∈ S, ((a : ℝ) ^ 2)⁻¹ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hprod_le : (∑ g ∈ S, ((g : ℝ) ^ 3)⁻¹) * (∑ a ∈ S, ((a : ℝ) ^ 2)⁻¹) *
      (∑ b ∈ S, ((b : ℝ) ^ 2)⁻¹) ≤ 245 / 64 := by
    calc (∑ g ∈ S, ((g : ℝ) ^ 3)⁻¹) * (∑ a ∈ S, ((a : ℝ) ^ 2)⁻¹) * (∑ b ∈ S, ((b : ℝ) ^ 2)⁻¹)
        ≤ (5 / 4) * (7 / 4) * (7 / 4) := by
          refine mul_le_mul (mul_le_mul hc hs hs0 (by positivity)) hs hs0 (by positivity)
      _ = 245 / 64 := by norm_num
  nlinarith [hstep1, hstep2, hfact, hprod_le]

/-- The divisor-ratio weight $w(n) = \sigma(n)/n$ belongs to the Montgomery–Vaughan class
$\mathcal{F}_2$. -/
theorem isMontgomeryVaughanClass_two_divisorRatioWeight :
    IsMontgomeryVaughanClass 2 divisorRatioWeight := by
  refine ⟨isMultiplicativeOnPos_divisorRatioWeight, fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · rw [norm_divisorRatioWeight_eq_sum_inv hp.one_le, hp.divisors,
      Finset.sum_pair hp.ne_one.symm]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp_inv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ two_pos hp2
    norm_num at hp_inv ⊢
    linarith
  · exact (sum_norm_sq_divisorRatioWeight_le hx).trans (by linarith)

/-- Along factorials, $|w(m!)| \ge \sum_{d = 1}^m d^{-1}$. -/
theorem divisorRatioWeight_factorial_ge_harmonic (m : ℕ) :
    (∑ d ∈ Finset.Icc 1 m, (d : ℝ)⁻¹) ≤ ‖divisorRatioWeight m.factorial‖ := by
  rw [norm_divisorRatioWeight_eq_sum_inv (Nat.factorial_pos m)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) (fun _ _ _ ↦ by positivity)
  obtain ⟨hd1, hdm⟩ := Finset.mem_Icc.mp hd
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hd1 hdm, (Nat.factorial_pos m).ne'⟩

/-- The divisor-ratio weight $w(n) = \sigma(n)/n \in \mathcal{F}_2$ is unbounded, with
$|w(m!)| \to \infty$ as $m \to \infty$. -/
theorem tendsto_norm_divisorRatioWeight_factorial_atTop :
    Filter.Tendsto (fun m : ℕ ↦ ‖divisorRatioWeight m.factorial‖) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono divisorRatioWeight_factorial_ge_harmonic ?_
  refine Real.tendsto_sum_range_one_div_nat_succ_atTop.congr fun m ↦ ?_
  refine Finset.sum_nbij' (· + 1) (· - 1)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by simp at hi; omega⟩)
    (fun d hd ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hd; omega))
    (fun i _ ↦ by omega)
    (fun d hd ↦ by rw [Finset.mem_Icc] at hd; omega)
    (fun i _ ↦ by push_cast; rw [one_div])

/-! ### Exponential sum $S_f(x, \alpha)$ and periodic lift on `AddCircle (1 : ℝ)` -/

/-- The finite exponential sum $S_f(x, \alpha) = \sum_{1 \le n \le x} f(n) e(n\alpha)$ with
coefficients $f : \mathbb{N} \to \mathbb{C}$. -/
noncomputable def multExpSum (f : ℕ → ℂ) (x α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * CircleMethod.stdExp ((n : ℝ) * α)

/-- Definitional equality for `multExpSum`. -/
theorem multExpSum_def (f : ℕ → ℂ) (x α : ℝ) :
    multExpSum f x α =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * CircleMethod.stdExp ((n : ℝ) * α) := by rfl

/-- When $x < 1$, the exponential sum $S_f(x, \alpha)$ is empty and hence $0$. -/
theorem multExpSum_of_lt_one {f : ℕ → ℂ} {x : ℝ} (hx : x < 1) (α : ℝ) :
    multExpSum f x α = 0 := by
  rw [multExpSum_def, Nat.floor_eq_zero.mpr hx]
  simp

/-- Integer-period invariance $S_f(x, \alpha + k) = S_f(x, \alpha)$ for $k \in \mathbb{Z}$. -/
theorem multExpSum_add_intCast (f : ℕ → ℂ) (x α : ℝ) (k : ℤ) :
    multExpSum f x (α + k) = multExpSum f x α := by
  simp only [multExpSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (α + (k : ℝ)) = (n : ℝ) * α + (((n : ℤ) * k : ℤ) : ℝ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]

/-- Unit-period invariance $S_f(x, \alpha + 1) = S_f(x, \alpha)$. -/
@[simp]
theorem multExpSum_add_one (f : ℕ → ℂ) (x α : ℝ) :
    multExpSum f x (α + 1) = multExpSum f x α := by
  simpa using multExpSum_add_intCast f x α 1

/-- Continuity of $\alpha \mapsto S_f(x, \alpha)$ on $\mathbb{R}$. -/
theorem continuous_multExpSum (f : ℕ → ℂ) (x : ℝ) : Continuous (multExpSum f x) := by
  rw [show multExpSum f x =
    fun α ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * CircleMethod.stdExp ((n : ℝ) * α) from
    funext (multExpSum_def f x)]
  fun_prop

/-- The $1$-periodic exponential sum $S_f(x, \alpha)$ descended to the unit circle
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$. -/
noncomputable def multExpSumCircle (f : ℕ → ℂ) (x : ℝ) (α : AddCircle (1 : ℝ)) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * fourier (n : ℤ) α

/-- Definitional equality for `multExpSumCircle`. -/
theorem multExpSumCircle_def (f : ℕ → ℂ) (x : ℝ) (α : AddCircle (1 : ℝ)) :
    multExpSumCircle f x α = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * fourier (n : ℤ) α := by rfl

/-- Evaluating `multExpSumCircle` at the quotient class of $\theta \in \mathbb{R}$ recovers
$S_f(x, \theta)$. -/
@[simp, grind =]
theorem multExpSumCircle_coe (f : ℕ → ℂ) (x θ : ℝ) :
    multExpSumCircle f x (θ : AddCircle (1 : ℝ)) = multExpSum f x θ := by
  rw [multExpSumCircle_def, multExpSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [fourier_coe_apply, CircleMethod.stdExp_def]
  congr 2
  push_cast
  ring

/-- Continuity of $\alpha \mapsto S_f(x, \alpha)$ on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$. -/
theorem continuous_multExpSumCircle (f : ℕ → ℂ) (x : ℝ) :
    Continuous (multExpSumCircle f x) := by
  rw [show multExpSumCircle f x =
    fun α : AddCircle (1 : ℝ) ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * fourier (n : ℤ) α from
    funext (multExpSumCircle_def f x)]
  fun_prop

/-! ### Elementary estimates -/

/-- Cauchy–Schwarz $\ell^1$ bound $\sum_{1 \le n \le x} |f(n)| \le A x$ for $f \in \mathcal{F}_A$
and $x \ge 1$. -/
theorem IsMontgomeryVaughanClass.sum_norm_le {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n‖ ≤ A * x := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hAx0 : 0 ≤ A * x := mul_nonneg hf.pos.le hx0
  have hsq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n‖) ^ 2 ≤ (A * x) ^ 2 := by
    calc (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n‖) ^ 2
        = (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 1 * ‖f n‖) ^ 2 := by simp
      _ ≤ (∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) ^ 2) *
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (⌊x⌋₊ : ℝ) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n‖ ^ 2 := by simp
      _ ≤ x * (A ^ 2 * x) :=
          mul_le_mul (Nat.floor_le hx0) (hf.sum_norm_sq_le hx)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hx0
      _ = (A * x) ^ 2 := by ring
  nlinarith [Finset.sum_nonneg (s := Finset.Icc 1 ⌊x⌋₊) fun n _ ↦ norm_nonneg (f n)]

/-- Trivial bound $|S_f(x, \alpha)| \le A x$ for $f \in \mathcal{F}_A$, $x \ge 1$, and all phases
$\alpha \in \mathbb{R}$. -/
theorem IsMontgomeryVaughanClass.norm_multExpSum_le {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) {x : ℝ} (hx : 1 ≤ x) (α : ℝ) :
    ‖multExpSum f x α‖ ≤ A * x := by
  rw [multExpSum_def]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n * CircleMethod.stdExp ((n : ℝ) * α)‖ =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n‖ := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
  rw [hterm]
  exact hf.sum_norm_le hx

private lemma abel_sum_Icc_one_real (a w : ℕ → ℝ) :
    ∀ K : ℕ, 1 ≤ K →
      ∑ n ∈ Finset.Icc 1 K, a n * w n =
        (∑ j ∈ Finset.Icc 1 K, a j) * w K +
          ∑ n ∈ Finset.Ico 1 K, (∑ j ∈ Finset.Icc 1 n, a j) * (w n - w (n + 1)) := by
  refine Nat.le_induction (by simp) fun K hK ih ↦ ?_
  have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hIco : Finset.Ico 1 (K + 1) = insert K (Finset.Ico 1 K) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hIco,
    Finset.sum_insert (by simp), ih]
  ring

private lemma sum_Icc_inv_rpow_four_thirds_le :
    ∀ K : ℕ, 1 ≤ K →
      ∑ n ∈ Finset.Icc 1 K, ((n : ℝ) ^ ((4 : ℝ) / 3))⁻¹ ≤
        4 - 3 * ((K : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
  refine Nat.le_induction (by norm_num) fun K hK ih ↦ ?_
  have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  set u : ℝ := (K : ℝ) ^ ((1 : ℝ) / 3)
  set v : ℝ := ((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1_pos : (0 : ℝ) < (K + 1 : ℕ) := by positivity
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hK_pos _
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hK1_pos _
  have huv : u ≤ v := Real.rpow_le_rpow hK_pos.le (by exact_mod_cast Nat.le_succ K) (by positivity)
  have hu3 : u ^ 3 = K := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; norm_num
  have hv3 : v ^ 3 = (K + 1 : ℕ) := by
    dsimp [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hK1_pos.le]; norm_num
  have hv4 : v ^ 4 = ((K + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) := by
    dsimp [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hK1_pos.le]; norm_num
  have hdiff_cube : v ^ 3 - u ^ 3 = 1 := by rw [hv3, hu3]; push_cast; ring
  have hpoly : u ≤ 3 * v ^ 3 * (v - u) := by
    have hid : 3 * v ^ 3 * (v - u) - u * (v ^ 3 - u ^ 3) =
        (v - u) * ((v - u) * v ^ 2 + (v - u) * (v + u) * v + (v ^ 3 - u ^ 3)) := by ring
    have hnn : 0 ≤ (v - u) * ((v - u) * v ^ 2 + (v - u) * (v + u) * v + (v ^ 3 - u ^ 3)) :=
      mul_nonneg (sub_nonneg.mpr huv) (add_nonneg (add_nonneg
        (mul_nonneg (sub_nonneg.mpr huv) (sq_nonneg v))
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr huv) (by positivity)) hv_pos.le))
        (by linarith))
    rw [hdiff_cube, mul_one] at hid
    rw [hdiff_cube] at hnn
    linarith
  have hstep : (((K + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3))⁻¹ ≤ 3 * (u⁻¹ - v⁻¹) := by
    rw [← hv4, inv_eq_one_div]
    calc 1 / v ^ 4 = u / (u * v ^ 4) := by field_simp [hu_pos.ne']
      _ ≤ 3 * v ^ 3 * (v - u) / (u * v ^ 4) :=
          div_le_div_of_nonneg_right hpoly (by positivity)
      _ = 3 * (u⁻¹ - v⁻¹) := by field_simp [hu_pos.ne', hv_pos.ne']
  linarith

private lemma sum_norm_sq_div_rpow_finset_le {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) (s : Finset ℕ) :
    (∑ n ∈ s, if 1 ≤ n then ‖f n‖ ^ 2 / (n : ℝ) ^ ((4 : ℝ) / 3) else 0) ≤ 4 * A ^ 2 := by
  let K : ℕ := max 1 (s.sup id)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hsub : (∑ n ∈ s, if 1 ≤ n then ‖f n‖ ^ 2 / (n : ℝ) ^ ((4 : ℝ) / 3) else 0) ≤
      ∑ n ∈ Finset.Icc 1 K, ‖f n‖ ^ 2 * ((n : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by
    calc (∑ n ∈ s, if 1 ≤ n then ‖f n‖ ^ 2 / (n : ℝ) ^ ((4 : ℝ) / 3) else 0)
        ≤ ∑ n ∈ Finset.Icc 0 K,
            if 1 ≤ n then ‖f n‖ ^ 2 / (n : ℝ) ^ ((4 : ℝ) / 3) else 0 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ Finset.mem_Icc.mpr
            ⟨Nat.zero_le n, (Finset.le_sup (f := id) hn).trans (le_max_right _ _)⟩)
            (fun _ _ _ ↦ by split_ifs <;> positivity)
      _ = ∑ n ∈ Finset.Icc 1 K, ‖f n‖ ^ 2 * ((n : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by
          have h0 : Finset.Icc 0 K = insert 0 (Finset.Icc 1 K) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h0, Finset.sum_insert (by simp), ite_eq_right (by omega), zero_add]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [ite_eq_left (Finset.mem_Icc.mp hn).1, div_eq_mul_inv]
  let w : ℕ → ℝ := fun n ↦ ((n : ℝ) ^ ((4 : ℝ) / 3))⁻¹
  have hw_anti : ∀ n : ℕ, 1 ≤ n → 0 ≤ w n - w (n + 1) := fun n hn ↦ by
    dsimp [w]
    rw [sub_nonneg]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ n) (by positivity))
  have hM2 : ∀ n : ℕ, 1 ≤ n → ∑ j ∈ Finset.Icc 1 n, ‖f j‖ ^ 2 ≤ A ^ 2 * (n : ℝ) := fun n hn ↦ by
    simpa using hf.sum_norm_sq_le (x := (n : ℝ)) (by exact_mod_cast hn)
  have hconst : ∀ m : ℕ, ∑ _j ∈ Finset.Icc 1 m, (1 : ℝ) = (m : ℝ) := fun m ↦ by
    simp [Nat.card_Icc]
  calc (∑ n ∈ s, if 1 ≤ n then ‖f n‖ ^ 2 / (n : ℝ) ^ ((4 : ℝ) / 3) else 0)
      ≤ ∑ n ∈ Finset.Icc 1 K, ‖f n‖ ^ 2 * w n := hsub
    _ = (∑ j ∈ Finset.Icc 1 K, ‖f j‖ ^ 2) * w K +
          ∑ n ∈ Finset.Ico 1 K, (∑ j ∈ Finset.Icc 1 n, ‖f j‖ ^ 2) * (w n - w (n + 1)) :=
        abel_sum_Icc_one_real (fun n ↦ ‖f n‖ ^ 2) w K hK1
    _ ≤ (A ^ 2 * (K : ℝ)) * w K +
          ∑ n ∈ Finset.Ico 1 K, (A ^ 2 * (n : ℝ)) * (w n - w (n + 1)) := by
        refine add_le_add (mul_le_mul_of_nonneg_right (hM2 K hK1) (by dsimp [w]; positivity))
          (Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right
            (hM2 n (Finset.mem_Ico.mp hn).1) (hw_anti n (Finset.mem_Ico.mp hn).1))
    _ = A ^ 2 * ((∑ _j ∈ Finset.Icc 1 K, (1 : ℝ)) * w K +
          ∑ n ∈ Finset.Ico 1 K, (∑ _j ∈ Finset.Icc 1 n, (1 : ℝ)) * (w n - w (n + 1))) := by
        simp_rw [hconst]
        rw [mul_add, ← mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        ring
    _ = A ^ 2 * ∑ n ∈ Finset.Icc 1 K, w n := by
        rw [← abel_sum_Icc_one_real (fun _ ↦ (1 : ℝ)) w K hK1]
        simp [one_mul]
    _ ≤ A ^ 2 * 4 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg A)
        have hsum := sum_Icc_inv_rpow_four_thirds_le K hK1
        have hrem : 0 ≤ 3 * ((K : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by positivity
        linarith
    _ = 4 * A ^ 2 := by ring

/-- Summability of $\sum_{n \ge 1} |f(n)|^2 / n^{4/3}$ for $f \in \mathcal{F}_A$. -/
theorem IsMontgomeryVaughanClass.summable_norm_sq_div_rpow {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) :
    Summable (fun n : ℕ ↦ if 1 ≤ n then ‖f n‖ ^ 2 / (n : ℝ) ^ ((4 : ℝ) / 3) else 0) :=
  summable_of_sum_le (fun _ ↦ by split_ifs <;> positivity) (sum_norm_sq_div_rpow_finset_le hf)

/-- Partial-summation bound $\sum_{n \ge 1} |f(n)|^2 / n^{4/3} \le 4 A^2$ for
$f \in \mathcal{F}_A$. -/
theorem IsMontgomeryVaughanClass.tsum_norm_sq_div_rpow_le {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) :
    (∑' n : ℕ, if 1 ≤ n then ‖f n‖ ^ 2 / (n : ℝ) ^ ((4 : ℝ) / 3) else 0) ≤ 4 * A ^ 2 :=
  hf.summable_norm_sq_div_rpow.tsum_le_of_sum_le (sum_norm_sq_div_rpow_finset_le hf)

/-- Explicit Chebyshev upper bound $\vartheta(x) = \sum_{p \le x} \log p \le 2 x$ for all real
$x \ge 0$. -/
theorem sum_prime_log_le_two_mul {x : ℝ} (hx : 0 ≤ x) :
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p ≤ 2 * x := by
  have hIcc : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have heq : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p = Chebyshev.theta x := by
    rw [Chebyshev.theta, hIcc]
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  rw [heq]
  exact (Chebyshev.theta_le_log4_mul_x hx).trans (mul_le_mul_of_nonneg_right hlog4 hx)

/-- Linear Chebyshev upper bound $\sum_{p \le x} \log p \ll x$ for all real $x \ge 2$. -/
theorem exists_sum_prime_log_le :
    ∃ C > 0, ∀ ⦃x : ℝ⦄, 2 ≤ x →
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p ≤ C * x :=
  ⟨2, two_pos, fun _ hx ↦ sum_prime_log_le_two_mul (by linarith)⟩

/-- Explicit Mertens first upper bound $\sum_{p \le x} (\log p) / p \le 12 \log(2x)$ for all real
$x \ge 1$. -/
theorem sum_prime_log_div_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) ≤
      12 * Real.log (2 * x) := by
  rcases lt_or_ge x 2 with hx2 | hx2
  · have hfl : ⌊x⌋₊ < 2 := (Nat.floor_lt (zero_le_one.trans hx)).mpr (by exact_mod_cast hx2)
    have hemp : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hp_prime
      have hp_le := (Finset.mem_Icc.mp hp).2
      have hp_two := hp_prime.two_le
      omega
    rw [hemp, Finset.sum_empty]
    have hlog_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
    positivity
  · have hflt : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime = Nat.primesLE ⌊x⌋₊ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
      exact ⟨fun ⟨⟨_, hpx⟩, hp⟩ ↦ ⟨hpx, hp⟩, fun ⟨hpx, hp⟩ ↦ ⟨⟨hp.one_le, hpx⟩, hp⟩⟩
    rw [hflt]
    have hmert := (abs_sub_le_iff.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hx2)).1
    have hlog2 : 7 ≤ 12 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith

/-- Mertens first upper bound $\sum_{p \le x} (\log p) / p \ll \log(2x)$ for all real $x \ge 2$. -/
theorem exists_sum_prime_log_div_le :
    ∃ C > 0, ∀ ⦃x : ℝ⦄, 2 ≤ x →
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) ≤
        C * Real.log (2 * x) :=
  ⟨(12 : ℝ), by positivity, fun _ hx ↦ sum_prime_log_div_le (by linarith)⟩

/-- Strict positivity $\log\log(3x) > 0$ for every real $x \ge 1$. -/
theorem log_log_three_mul_pos {x : ℝ} (hx : 1 ≤ x) : 0 < Real.log (Real.log (3 * x)) := by
  have hexp : Real.exp 1 < 3 * x := by linarith [Real.exp_one_lt_d9]
  have hlog : 1 < Real.log (3 * x) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  exact Real.log_pos hlog

/-- Uniform upper bound $m / \varphi(m) \ll \log\log(3m)$ for all integers $m \ge 1$. -/
theorem exists_div_totient_le_log_log :
    ∃ C > 0, ∀ ⦃m : ℕ⦄, 1 ≤ m →
      (m : ℝ) / (m.totient : ℝ) ≤ C * Real.log (Real.log (3 * (m : ℝ))) := by
  refine ⟨(2 : ℝ) ^ 22, by positivity, fun m hm ↦ ?_⟩
  rcases le_or_gt 6 m with hm6 | hm6
  · have h := PaperLib.Nat.div_totient_le_log_log (d := m) (by omega)
    have hm6R : (6 : ℝ) ≤ m := by exact_mod_cast hm6
    have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hll : Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log (3 * (m : ℝ))) :=
      Real.log_le_log hlogm (Real.log_le_log (by positivity) (by linarith))
    have hpow : (2 : ℝ) ^ 21 ≤ (2 : ℝ) ^ 22 := by norm_num
    have hll_nn : 0 ≤ Real.log (Real.log (3 * (m : ℝ))) :=
      (log_log_three_mul_pos (by exact_mod_cast hm)).le
    nlinarith
  · have hlog3_gt : (13 / 12 : ℝ) < Real.log 3 := by
      have hu : 0 < Real.exp 1 / 3 := by positivity
      have h1 := Real.log_le_sub_one_of_pos hu
      rw [Real.log_div (Real.exp_pos 1).ne' (by norm_num), Real.log_exp] at h1
      linarith [Real.exp_one_lt_d9]
    have hloglog3_gt : (1 / 13 : ℝ) ≤ Real.log (Real.log 3) := by
      have hv : 0 < (Real.log 3)⁻¹ := inv_pos.mpr (by linarith)
      have h2 := Real.log_le_sub_one_of_pos hv
      rw [Real.log_inv] at h2
      have hinv : (Real.log 3)⁻¹ < 12 / 13 :=
        (inv_lt_comm₀ (by linarith) (by positivity)).mpr (by linarith)
      linarith
    have hlog_mono : Real.log (Real.log 3) ≤ Real.log (Real.log (3 * (m : ℝ))) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      exact Real.log_le_log (by linarith) (Real.log_le_log (by positivity) (by linarith))
    have htot1 : (1 : ℝ) ≤ m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
    have hm5 : (m : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ hm6
    have hquot : (m : ℝ) / (m.totient : ℝ) ≤ 5 :=
      (div_le_self (Nat.cast_nonneg m) htot1).trans hm5
    nlinarith

/-! ### Dirichlet approximation -/

/-- **Dirichlet's rational approximation lemma**: for every real $Q \ge 1$ and $\gamma \in
\mathbb{R}$, there exist coprime $u \in \mathbb{Z}$ and $v \in \mathbb{N}$ with $1 \le v \le Q$ and
$|\gamma - u / v| \le 1 / (v Q)$. -/
theorem exists_rat_approx_le {Q : ℝ} (hQ : 1 ≤ Q) (γ : ℝ) :
    ∃ u : ℤ, ∃ v : ℕ, IsCoprime u (v : ℤ) ∧ 1 ≤ v ∧ (v : ℝ) ≤ Q ∧
      |γ - (u : ℝ) / (v : ℝ)| ≤ 1 / ((v : ℝ) * Q) := by
  have hn_pos : 0 < ⌊Q⌋₊ := Nat.floor_pos.mpr hQ
  obtain ⟨q, hq_abs, hq_den⟩ := Real.exists_rat_abs_sub_le_and_den_le γ hn_pos
  refine ⟨q.num, q.den, ?_, q.pos, ?_, ?_⟩
  · have hcop_abs : IsCoprime (q.num.natAbs : ℤ) (q.den : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr q.reduced
    rcases Int.natAbs_eq q.num with heq | heq
    · rwa [heq]
    · rw [heq]
      exact hcop_abs.neg_left
  · exact (Nat.cast_le.mpr hq_den).trans (Nat.floor_le (zero_le_one.trans hQ))
  · rw [← Rat.cast_def]
    refine hq_abs.trans ?_
    have hv_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
    have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
    have hQ_lt : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
    exact one_div_le_one_div_of_le (mul_pos hv_pos hQ_pos) (by nlinarith)

/-! ### Brun–Titchmarsh on an arbitrary interval -/

private lemma card_progression_short_interval_le_two {x h : ℝ} {r : ℕ} {b : ℤ}
    (hh2r : h < 2 * (r : ℝ)) :
    ((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦
      p.Prime ∧ x - h < (p : ℝ) ∧ (p : ℤ) ≡ b [ZMOD (r : ℤ)])).card ≤ 2 := by
  set S := (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦
    p.Prime ∧ x - h < (p : ℝ) ∧ (p : ℤ) ≡ b [ZMOD (r : ℤ)])
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · let p₀ := S.min' hS
    have hp₀_mem : p₀ ∈ S := Finset.min'_mem S hS
    obtain ⟨_, _, hp₀_gt, hp₀_mod⟩ := Finset.mem_filter.mp hp₀_mem
    have hsub : S ⊆ ({p₀, p₀ + r} : Finset ℕ) := by
      intro p hp
      have hp₀_le : p₀ ≤ p := Finset.min'_le S p hp
      obtain ⟨hp_Icc, _, _, hp_mod⟩ := Finset.mem_filter.mp hp
      have hx0 : 0 ≤ x := by
        by_contra! hx_neg
        have hfl0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (hx_neg.trans zero_lt_one)
        have hp_bounds := Finset.mem_Icc.mp hp_Icc
        omega
      have hpx : (p : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_Icc).2).trans (Nat.floor_le hx0)
      have hdiff_lt_real : ((p - p₀ : ℕ) : ℝ) < 2 * (r : ℝ) := by
        rw [Nat.cast_sub hp₀_le]
        linarith
      have hdiff_lt : p - p₀ < 2 * r := by exact_mod_cast hdiff_lt_real
      have hdvdZ : (r : ℤ) ∣ (p : ℤ) - (p₀ : ℤ) :=
        Int.ModEq.dvd (hp₀_mod.trans hp_mod.symm)
      rw [← Int.ofNat_sub hp₀_le] at hdvdZ
      obtain ⟨k, hk⟩ := Int.ofNat_dvd.mp hdvdZ
      have hk_lt : k < 2 := by
        by_contra! hk2
        have h2r : 2 * r ≤ r * k := by nlinarith
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      interval_cases k <;> omega
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

/-- **Brun–Titchmarsh inequality on an arbitrary interval**: there exists an absolute constant
$C_{\mathrm{BT}} > 0$ such that for all real $x \ge h \ge r \ge 1$ and all coprime $b \in
\mathbb{Z}$, $r \in \mathbb{N}$, the number of primes $p \in (x - h, x]$ satisfying $p \equiv b
\pmod r$ is at most $C_{\mathrm{BT}} \frac{h}{\varphi(r) \log(2h/r)}$. -/
theorem exists_brun_titchmarsh_interval_le :
    ∃ C_BT > 0, ∀ ⦃x h : ℝ⦄ ⦃r : ℕ⦄ ⦃b : ℤ⦄,
      1 ≤ r → (r : ℝ) ≤ h → h ≤ x → IsCoprime b (r : ℤ) →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦
        p.Prime ∧ x - h < (p : ℝ) ∧ (p : ℤ) ≡ b [ZMOD (r : ℤ)])).card : ℝ) ≤
        C_BT * (h / ((r.totient : ℝ) * Real.log (2 * h / (r : ℝ)))) := by
  refine ⟨(32 : ℝ), by positivity, fun x h r b hr1 hrh hhx hcop ↦ ?_⟩
  have : NeZero r := ⟨by omega⟩
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hh_pos : 0 < h := hr_pos.trans_le hrh
  have htot_pos : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
  have h2hr_ge : 2 ≤ 2 * h / (r : ℝ) := (le_div_iff₀ hr_pos).mpr (by linarith)
  have hlog_pos : 0 < Real.log (2 * h / (r : ℝ)) := Real.log_pos (by linarith)
  rcases lt_or_ge h (2 * (r : ℝ)) with hh2r | hh2r
  · have hcard2 : (((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦
        p.Prime ∧ x - h < (p : ℝ) ∧ (p : ℤ) ≡ b [ZMOD (r : ℤ)])).card : ℝ) ≤ 2 := by
      exact_mod_cast card_progression_short_interval_le_two hh2r
    have htot_le : (r.totient : ℝ) ≤ h := (Nat.cast_le.mpr (Nat.totient_le r)).trans hrh
    have h2hr_lt : 2 * h / (r : ℝ) ≤ 4 := (div_le_iff₀ hr_pos).mpr (by linarith)
    have hlog_le : Real.log (2 * h / (r : ℝ)) ≤ 2 := by
      calc Real.log (2 * h / (r : ℝ))
          ≤ Real.log 4 := Real.log_le_log (by positivity) h2hr_lt
        _ = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
          push_cast; rfl
        _ ≤ 2 := by linarith [Real.log_two_lt_d9]
    have hden_le : (r.totient : ℝ) * Real.log (2 * h / (r : ℝ)) ≤ 2 * h := by
      calc (r.totient : ℝ) * Real.log (2 * h / (r : ℝ))
          ≤ h * 2 := mul_le_mul htot_le hlog_le hlog_pos.le hh_pos.le
        _ = 2 * h := by ring
    have hfrac_ge : (1 / 2 : ℝ) ≤ h / ((r.totient : ℝ) * Real.log (2 * h / (r : ℝ))) := by
      rw [div_le_div_iff₀ two_pos (mul_pos htot_pos hlog_pos)]
      linarith
    linarith
  · let a : ZMod r := (b : ZMod r)
    have ha : IsUnit a := by
      obtain ⟨u, v, huv⟩ := hcop
      refine IsUnit.of_mul_eq_one (u : ZMod r) ?_
      have hcast : (((u * b + v * (r : ℤ) : ℤ) : ZMod r)) = (1 : ZMod r) := by rw [huv]; simp
      push_cast at hcast
      simpa [a, mul_comm] using hcast
    let P : ℝ → Finset ℕ := fun u ↦
      (Finset.Icc 1 ⌊u⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod r) = a)
    have hsub_P : P (x - h) ⊆ P x :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith)))
    have hS_eq : (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦
        p.Prime ∧ x - h < (p : ℝ) ∧ (p : ℤ) ≡ b [ZMOD (r : ℤ)]) = P x \ P (x - h) := by
      ext p
      simp only [P, a, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
      have hmod_iff : (p : ℤ) ≡ b [ZMOD (r : ℤ)] ↔ (p : ZMod r) = (b : ZMod r) := by
        rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
      have hlt_iff : x - h < (p : ℝ) ↔ ¬ p ≤ ⌊x - h⌋₊ := by
        rw [Nat.le_floor_iff (sub_nonneg.mpr hhx), not_le]
      refine ⟨fun ⟨⟨hp1, hpx⟩, hp, hgt, hm⟩ ↦ ⟨⟨⟨hp1, hpx⟩, hp, hmod_iff.mp hm⟩,
        fun ⟨⟨_, hplo⟩, _, _⟩ ↦ hlt_iff.mp hgt hplo⟩,
        fun ⟨⟨⟨hp1, hpx⟩, hp, hm⟩, hnlo⟩ ↦ ⟨⟨hp1, hpx⟩, hp,
          hlt_iff.mpr (fun hplo ↦ hnlo ⟨⟨hp1, hplo⟩, hp, hm⟩), hmod_iff.mpr hm⟩⟩
    have hcard_eq : (((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦
        p.Prime ∧ x - h < (p : ℝ) ∧ (p : ℤ) ≡ b [ZMOD (r : ℤ)])).card : ℝ) =
        (LargeSieve.primeCountMod r a ((x - h) + h) : ℝ) -
          (LargeSieve.primeCountMod r a (x - h) : ℝ) := by
      rw [hS_eq, sub_add_cancel, LargeSieve.primeCountMod_def, LargeSieve.primeCountMod_def,
        Finset.card_sdiff_of_subset hsub_P, Nat.cast_sub (Finset.card_le_card hsub_P)]
    have hbt := (LargeSieve.brun_titchmarsh_bound ha (sub_nonneg.mpr hhx) hh2r).le
    rw [← hcard_eq] at hbt
    have hu_ge2 : 2 ≤ h / (r : ℝ) := (le_div_iff₀ hr_pos).mpr hh2r
    have hlog_hr_pos : 0 < Real.log (h / (r : ℝ)) := Real.log_pos (by linarith)
    have hlog_cmp : Real.log (2 * h / (r : ℝ)) ≤ 2 * Real.log (h / (r : ℝ)) := by
      have hsq : 2 * h / (r : ℝ) ≤ (h / (r : ℝ)) ^ (2 : ℕ) := by
        rw [show 2 * h / (r : ℝ) = 2 * (h / (r : ℝ)) by ring]
        nlinarith
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hsq
    calc (((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦
          p.Prime ∧ x - h < (p : ℝ) ∧ (p : ℤ) ≡ b [ZMOD (r : ℤ)])).card : ℝ)
        ≤ (3 * Real.pi + 4) * h / ((r.totient : ℝ) * Real.log (h / (r : ℝ))) := hbt
      _ = 2 * (3 * Real.pi + 4) * (h / ((r.totient : ℝ) * (2 * Real.log (h / (r : ℝ))))) := by
          field_simp [htot_pos.ne', hlog_hr_pos.ne']
      _ ≤ 2 * (3 * Real.pi + 4) *
            (h / ((r.totient : ℝ) * Real.log (2 * h / (r : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_left hh_pos.le (mul_pos htot_pos hlog_pos)
            (mul_le_mul_of_nonneg_left hlog_cmp htot_pos.le)
      _ ≤ 32 * (h / ((r.totient : ℝ) * Real.log (2 * h / (r : ℝ)))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [Real.pi_lt_four]

end Papers.arxiv_2609_11070
