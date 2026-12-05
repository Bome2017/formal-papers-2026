module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco, "Hypergeometric Bernoulli
   Polynomials Defined on Simplicial $d$-Polytopic Numbers", arXiv:2603.28940,
   https://arxiv.org/abs/2603.28940. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Papers.arxiv_2603_28940.GeneratingSeries

/-!
# Simplicial Bernoulli Numbers and Polynomials

This module formalizes under standard Lean axioms Section 5 of Ronald Orozco, *"Hypergeometric
Bernoulli Polynomials Defined on Simplicial $d$-Polytopic Numbers"* (`arXiv:2603.28940v1`),
together with the $d = 1$ bridge to Mathlib's classical Bernoulli numbers and polynomials:

1. **Triangular-Bernoulli ($d = 2$) modified Bessel $I_1$ generating functions**: analytic
   generating-series convergence for the triangular Bernoulli numbers $B_{2, n}$ and polynomials
   $B_{2, n}(x)$ in terms of `Real.besselI 1`, paired with a counterexample to the numerator typo
   in the polynomial generating function.
2. **Jordan explicit formula**: closed positive-tuple expansion for $B_{d, n}$ ($n \ge 1$) via
   the power-series inverse formula, together with the $n = 0$ boundary check.
3. **Recurrence, symbolic formulas, and figurate tables**: general recurrence for $B_{d, n}$,
   closed symbolic expressions for $B_{d, 1}, \dots, B_{d, 4}$, explicit rational tables for
   $d = 2, 3, 4, 5$ (triangular, tetrahedral, pentachoron, hexateron), and counterexamples to
   the three printed rational typos in $B_{\mathrm{T}, 2}$, $B_{\mathrm{P}, 4}$, and
   $B_{\mathrm{H}, 4}$.
4. **Simplicial Bernoulli polynomial formulas and identities**: monomial expansion, symbolic
   expressions for $B_{d, 0}(x), \dots, B_{d, 4}(x)$ with counterexamples to printed coefficient
   typos at $n = 3, 4$, Appell $\mathrm{D}_{\mathrm{S}_d}$-differentiation, umbral translation
   $B_{d, n}(x \oplus_d y)$ (repaired with counterexample), unit difference
   $B_{d, n}(x \oplus_d 1) - B_{d, n}(x) = \langle n \rangle_d x^{n - 1}$, evaluation at $x = 1$
   ($n \ne 1$, with $n = 1$ counterexample), and monomial inversion.
5. **Classical $d = 1$ Bernoulli bridge and joint non-vacuity**: exact identifications
   `simplicialBernoulliNum 1 n = bernoulli n` and
   `simplicialBernoulliPoly 1 n = Polynomial.bernoulli n`, plus a joint non-vacuity check across
   analytic generating functions, classical specialization, and non-degenerate $d = 2$ identities.

## Main declarations

* `Papers.arxiv_2603_28940.hasSum_real_triangularBernoulliNum`,
  `hasSum_real_triangularBernoulliPoly`, `triangularBernoulliPoly_gf_source_typo_counterexample`.
* `Papers.arxiv_2603_28940.simplicialBernoulliNum_eq_sum_tuple`,
  `simplicialBernoulliNum_jordan_zero_counterexample`.
* `Papers.arxiv_2603_28940.simplicialBernoulliNum_eq_neg_sum`, `simplicialBernoulliNum_one`,
  `simplicialBernoulliNum_two`, `simplicialBernoulliNum_three`, `simplicialBernoulliNum_four`,
  `triangularBernoulliNum_values`, `tetrahedralBernoulliNum_values`,
  `pentachoronBernoulliNum_values`, `hexateronBernoulliNum_values`.
* `Papers.arxiv_2603_28940.simplicialBernoulliPolyEval_eq_sum`, `simplicialBernoulliPoly_eq_sum`,
  `simplicialBernoulliPoly_zero`, `simplicialBernoulliPoly_one`, `simplicialBernoulliPoly_two`,
  `simplicialBernoulliPoly_three`, `simplicialBernoulliPoly_four`,
  `simplicialDeriv_simplicialBernoulliPolyEval`, `simplicialBernoulliOplus_eq_sum`,
  `simplicialBernoulliOplus_one_sub`, `simplicialBernoulliPolyEval_one_eq_simplicialBernoulliNum`,
  `pow_eq_sum_simplicialBernoulliPolyEval`.
* `Papers.arxiv_2603_28940.simplicialBernoulliNumSeries_one_left`,
  `simplicialBernoulliNum_one_left`, `simplicialBernoulliPoly_one_left`,
  `simplicialBernoulliPolyEval_one_left`, `simplicialBernoulli_joint_nonvacuity`.

## Source correspondence

Source: `main.tex` (`arXiv:2603.28940v1`):
* Section 5 (`main.tex:872-875`, `main.tex:916-919`): `hasSum_real_triangularBernoulliNum`,
  `hasSum_real_triangularBernoulliPoly`, `triangularBernoulliPoly_gf_source_typo_counterexample`.
* Section 5 (`main.tex:877-881`): `simplicialBernoulliNum_eq_sum_tuple`,
  `simplicialBernoulliNum_jordan_zero_counterexample`.
* Section 5 (`main.tex:883-907`): `simplicialBernoulliNum_one`, `simplicialBernoulliNum_two`,
  `simplicialBernoulliNum_three`, `simplicialBernoulliNum_four`, `triangularBernoulliNum_values`,
  `triangularBernoulliNum_two_source_counterexample`, `tetrahedralBernoulliNum_values`,
  `pentachoronBernoulliNum_values`, `pentachoronBernoulliNum_four_source_counterexample`,
  `hexateronBernoulliNum_values`, `hexateronBernoulliNum_four_source_counterexample`.
* Section 5 (`main.tex:920-947`): `simplicialBernoulliPolyEval_eq_sum`,
  `simplicialBernoulliPoly_eq_sum`, `simplicialBernoulliPoly_zero` through
  `simplicialBernoulliPoly_four`, `simplicialBernoulliPolyEval_one` through
  `simplicialBernoulliPolyEval_four`,
  `simplicialBernoulliPolyEval_three_source_typo_counterexample`,
  `simplicialBernoulliPolyEval_four_source_typo_counterexample`,
  `simplicialDeriv_simplicialBernoulliPolyEval`, `simplicialBernoulliOplus_eq_sum`,
  `simplicialBernoulliOplus_source_typo_counterexample`, `simplicialBernoulliOplus_one_sub`,
  `simplicialBernoulliPolyEval_one_eq_simplicialBernoulliNum`,
  `simplicialBernoulliPolyEval_one_one_source_counterexample`,
  `pow_eq_sum_simplicialBernoulliPolyEval`.

## Formalization Notes

* In `main.tex:879-880`, Jordan's formula omits the restriction $n \ge 1$: at $n = 0$ the outer sum
  over $1 \le i \le 0$ is empty (`0 ≠ 1 = B_{d, 0}`).
* In `main.tex:886`, `\brk[a]{4}` omits subscript `_d`; in `main.tex:893`, $B_{\mathrm{T}, 2}$ is
  printed as $\frac{1}{2}$ instead of $\frac{1}{6}$; in `main.tex:901`, $B_{\mathrm{P}, 4}$ is
  printed as $\frac{2237}{210}$ instead of $\frac{179}{210}$; in `main.tex:905`,
  $B_{\mathrm{H}, 4}$ is printed as $\frac{1755}{1334}$ instead of $\frac{65}{42}$.
* In `main.tex:918`, the numerator prints $I_1(2\sqrt{2t})$ instead of $\sqrt{2t}$
  (`triangularBernoulliPoly_gf_source_typo_counterexample`).
* In `main.tex:927`, the $x$-coefficient of $B_{d, 3}(x)$ is printed as
  $\frac{\langle 3 \rangle_d \langle 2 \rangle_d}{\langle 2 \rangle_d}$ instead of
  $\frac{\langle 3 \rangle_d - \langle 2 \rangle_d}{\langle 2 \rangle_d}$; in `main.tex:929`,
  the $x$-coefficient of $B_{d, 4}(x)$ omits the factor $\langle 4 \rangle_d$ (leaving
  $\langle 4 \rangle_d$ in the denominator) and omits subscript `_d` on `\brk[a]{4}`.
* In `main.tex:938`, the translation formula prints $B_{d, n}(x)$ instead of $B_{d, k}(x)$ inside
  the sum; in `main.tex:944`, $B_{d, n}(1) = B_{d, n}$ omits $n \ne 1$ ($B_{d, 1}(1) =
  B_{d, 1} + 1 \ne B_{d, 1}$); in `main.tex:946`, `\brk[a]{k+1}` omits subscript `_d`.
-/

public section

namespace Papers.arxiv_2603_28940

open Finset Polynomial

/-! ### 1. Triangular-Bernoulli modified Bessel $I_1$ generating functions -/

private lemma simplitorial_two_real (n : ℕ) :
    (simplitorial 2 n : ℝ) = ((n.factorial * (n + 1).factorial : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  have h := congrArg (algebraMap ℚ ℝ) (simplitorial_eq_prod_factorial 2 n)
  rw [Finset.prod_range_succ, Finset.prod_range_one, Finset.prod_range_succ,
    Finset.prod_range_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, add_zero] at h
  simpa [map_div₀, map_mul, map_pow] using h

private lemma one_lt_realSimplicialExp_two {t : ℝ} (ht : 0 < t) :
    1 < realSimplicialExp 2 t := by
  have hsum := hasSum_realSimplicialExp (by omega : 1 ≤ 2) t
  have hle : ∑ n ∈ Finset.range 2, t ^ n / (simplitorial 2 n : ℝ) ≤ realSimplicialExp 2 t := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum (Finset.range 2)
      fun n _ ↦ div_nonneg (pow_nonneg ht.le n) (Nat.cast_nonneg _)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
  simp only [pow_zero, simplitorial_zero, Nat.cast_one, div_one, pow_one,
    simplitorial_one_right] at hle
  linarith

private lemma sqrt_lt_besselI_one_two_sqrt {t : ℝ} (ht : 0 < t) :
    Real.sqrt (2 * t) < Real.besselI 1 (2 * Real.sqrt (2 * t)) := by
  have hsqrt : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by positivity)
  have hexp := one_lt_realSimplicialExp_two ht
  rw [realSimplicialExp_two_of_pos ht] at hexp
  exact (one_lt_div hsqrt).mp hexp

/-- Real analytic generating-function identity for the Triangular-Bernoulli numbers ($d = 2$)
for $0 < t < \frac{1}{2}$:
$\sum_{n=0}^{\infty} B_{2, n} \frac{(2t)^n}{n!(n+1)!} =
\frac{t \sqrt{2t}}{I_1(2\sqrt{2t}) - \sqrt{2t}}$. -/
theorem hasSum_real_triangularBernoulliNum {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2) :
    HasSum
      (fun n : ℕ ↦ (simplicialBernoulliNum 2 n : ℝ) * (2 * t) ^ n /
        (n.factorial * (n + 1).factorial : ℝ))
      (t * Real.sqrt (2 * t) / (Real.besselI 1 (2 * Real.sqrt (2 * t)) - Real.sqrt (2 * t))) := by
  have ht_abs : |t| < 1 / 2 := abs_lt.mpr ⟨by linarith, ht⟩
  have hbase := hasSum_real_simplicialBernoulliNum (by omega : 1 ≤ 2) ht0.ne' ht_abs
  have hsqrt_ne : Real.sqrt (2 * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hden_ne : Real.besselI 1 (2 * Real.sqrt (2 * t)) - Real.sqrt (2 * t) ≠ 0 :=
    (sub_pos.mpr (sqrt_lt_besselI_one_two_sqrt ht0)).ne'
  have hval : t / (realSimplicialExp 2 t - 1) =
      t * Real.sqrt (2 * t) / (Real.besselI 1 (2 * Real.sqrt (2 * t)) - Real.sqrt (2 * t)) := by
    rw [realSimplicialExp_two_of_pos ht0]
    field_simp [hsqrt_ne, hden_ne]
  rw [hval] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  have hfn : (n.factorial * (n + 1).factorial : ℝ) ≠ 0 := by
    positivity [Nat.factorial_pos n, Nat.factorial_pos (n + 1)]
  rw [simplitorial_two_real n, mul_pow]
  norm_cast at hfn ⊢
  field_simp [hfn]

/-- Real analytic generating-function identity for the Triangular-Bernoulli polynomials ($d = 2$)
for $0 < t < \frac{1}{2}$ and $x > 0$:
$\sum_{n=0}^{\infty} B_{2, n}(x) \frac{(2t)^n}{n!(n+1)!} =
\frac{t \sqrt{2t}}{I_1(2\sqrt{2t}) - \sqrt{2t}} \cdot \frac{I_1(2\sqrt{2tx})}{\sqrt{2tx}}$. -/
theorem hasSum_real_triangularBernoulliPoly {t x : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2)
    (hx : 0 < x) :
    HasSum
      (fun n : ℕ ↦ simplicialBernoulliPolyEval 2 n x * (2 * t) ^ n /
        (n.factorial * (n + 1).factorial : ℝ))
      ((t * Real.sqrt (2 * t) /
          (Real.besselI 1 (2 * Real.sqrt (2 * t)) - Real.sqrt (2 * t))) *
        (Real.besselI 1 (2 * Real.sqrt (2 * t * x)) / Real.sqrt (2 * t * x))) := by
  have ht_abs : |t| < 1 / 2 := abs_lt.mpr ⟨by linarith, ht⟩
  have hbase := hasSum_real_simplicialBernoulliPoly (by omega : 1 ≤ 2) x ht0.ne' ht_abs
  have hsqrt_ne : Real.sqrt (2 * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrtx_ne : Real.sqrt (2 * t * x) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hden_ne : Real.besselI 1 (2 * Real.sqrt (2 * t)) - Real.sqrt (2 * t) ≠ 0 :=
    (sub_pos.mpr (sqrt_lt_besselI_one_two_sqrt ht0)).ne'
  have hval : t * realSimplicialExp 2 (x * t) / (realSimplicialExp 2 t - 1) =
      (t * Real.sqrt (2 * t) /
          (Real.besselI 1 (2 * Real.sqrt (2 * t)) - Real.sqrt (2 * t))) *
        (Real.besselI 1 (2 * Real.sqrt (2 * t * x)) / Real.sqrt (2 * t * x)) := by
    rw [realSimplicialExp_two_of_pos ht0, realSimplicialExp_two_of_pos (mul_pos hx ht0),
      show 2 * (x * t) = 2 * t * x by ring]
    field_simp [hsqrt_ne, hsqrtx_ne, hden_ne]
  rw [hval] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  have hfn : (n.factorial * (n + 1).factorial : ℝ) ≠ 0 := by
    positivity [Nat.factorial_pos n, Nat.factorial_pos (n + 1)]
  rw [simplitorial_two_real n, mul_pow]
  norm_cast at hfn ⊢
  field_simp [hfn]

/-- Counterexample at $t = \frac{1}{4}, x = 1$ to replacing $\sqrt{2t}$ by $I_1(2\sqrt{2t})$ in the
numerator of the Triangular-Bernoulli polynomial generating function. -/
theorem triangularBernoulliPoly_gf_source_typo_counterexample :
    ((1 / 4 : ℝ) * Real.besselI 1 (2 * Real.sqrt (2 * (1 / 4 : ℝ))) /
        (Real.besselI 1 (2 * Real.sqrt (2 * (1 / 4 : ℝ))) - Real.sqrt (2 * (1 / 4 : ℝ)))) *
      (Real.besselI 1 (2 * Real.sqrt (2 * (1 / 4 : ℝ) * 1)) /
        Real.sqrt (2 * (1 / 4 : ℝ) * 1)) ≠
      ∑' n : ℕ, simplicialBernoulliPolyEval 2 n (1 : ℝ) * (2 * (1 / 4 : ℝ)) ^ n /
        (n.factorial * (n + 1).factorial : ℝ) := by
  have ht0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hlt := sqrt_lt_besselI_one_two_sqrt ht0
  have hsum := (hasSum_real_triangularBernoulliPoly ht0 (by norm_num) zero_lt_one).tsum_eq
  rw [hsum]
  intro heq
  have hsqrt_pos : 0 < Real.sqrt (2 * (1 / 4 : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hbes_pos : 0 < Real.besselI 1 (2 * Real.sqrt (2 * (1 / 4 : ℝ))) := hsqrt_pos.trans hlt
  have hden_ne :
      Real.besselI 1 (2 * Real.sqrt (2 * (1 / 4 : ℝ))) - Real.sqrt (2 * (1 / 4 : ℝ)) ≠ 0 :=
    (sub_pos.mpr hlt).ne'
  rw [mul_one] at heq
  have hfac_ne :
      (Real.besselI 1 (2 * Real.sqrt (2 * (1 / 4 : ℝ))) / Real.sqrt (2 * (1 / 4 : ℝ))) ≠ 0 :=
    div_ne_zero hbes_pos.ne' hsqrt_pos.ne'
  have hleft := mul_right_cancel₀ hfac_ne heq
  rw [show (2 : ℝ) * (1 / 4 : ℝ) = 2 / 4 by ring] at hlt hden_ne
  field_simp [hden_ne] at hleft
  linarith

/-! ### 2. Jordan explicit formula for $B_{d, n}$ -/

/-- Jordan's explicit positive-tuple summation formula for the $\mathrm{S}_d$-Bernoulli numbers
($n \ge 1$):
$B_{d, n} = \sum_{i=1}^{n} \sum_{k_1 + \cdots + k_i = n,\, k_j \ge 1}
(-1)^i \frac{\langle n \rangle_d!}{\prod_{j=1}^i \langle k_j + 1 \rangle_d!}$. -/
theorem simplicialBernoulliNum_eq_sum_tuple (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    simplicialBernoulliNum d n =
      ∑ i ∈ Finset.Icc 1 n,
        ∑ k ∈ (Fintype.piFinset fun _ : Fin i ↦ Finset.Icc 1 n) with ∑ j : Fin i, k j = n,
          (-1 : ℚ) ^ i *
            ((simplitorial d n : ℚ) / ∏ j : Fin i, (simplitorial d (k j + 1) : ℚ)) := by
  rw [simplicialBernoulliNum_def, simplicialBernoulliNumSeries_def, Algebra.algebraMap_self,
    PowerSeries.map_id, id_eq,
    coeff_inv_eq_sum_tuple_of_pos (constantCoeff_simplicialExpQuotSeries d) hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod : (∏ j : Fin i, PowerSeries.coeff (k j) (simplicialExpQuotSeries d : PowerSeries ℚ)) =
      (∏ j : Fin i, (simplitorial d (k j + 1) : ℚ))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [coeff_simplicialExpQuotSeries]
  rw [hprod, div_eq_mul_inv]
  ring

/-- At $n = 0$, Jordan's positive-tuple sum over $1 \le i \le 0$ is empty and equals $0$,
whereas $B_{d, 0} = 1$. -/
theorem simplicialBernoulliNum_jordan_zero_counterexample (d : ℕ) :
    simplicialBernoulliNum d 0 ≠
      ∑ i ∈ Finset.Icc 1 0,
        ∑ k ∈ (Fintype.piFinset fun _ : Fin i ↦ Finset.Icc 1 0) with ∑ j : Fin i, k j = 0,
          (-1 : ℚ) ^ i *
            ((simplitorial d 0 : ℚ) / ∏ j : Fin i, (simplitorial d (k j + 1) : ℚ)) := by
  simp

/-! ### 3. Recurrence, symbolic formulas $B_{d, 1}, \dots, B_{d, 4}$, and figurate tables -/

/-- General downward recurrence for the $\mathrm{S}_d$-Bernoulli numbers ($n \ge 1$):
$B_{d, n} = -\sum_{k=0}^{n-1} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d
\frac{B_{d, k}}{\langle n - k + 1 \rangle_d}$. -/
theorem simplicialBernoulliNum_eq_neg_sum (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    simplicialBernoulliNum d n =
      -∑ k ∈ Finset.range n,
        hoggattBinom d n k * simplicialBernoulliNum d k /
          (simplicialNumber d (n - k + 1) : ℚ) := by
  have hne : PowerSeries.constantCoeff (simplicialExpQuotSeries d : PowerSeries ℚ) ≠ 0 := by simp
  have hid : (simplicialExpQuotSeries d : PowerSeries ℚ) *
      (simplicialBernoulliNumSeries d : PowerSeries ℚ) = 1 := by
    rw [simplicialBernoulliNumSeries_def, Algebra.algebraMap_self, PowerSeries.map_id, id_eq,
      PowerSeries.mul_inv_cancel _ hne]
  have hcoeff := congrArg (PowerSeries.coeff n) hid
  rw [PowerSeries.coeff_one, ite_eq_right (by omega : n ≠ 0), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (simplicialExpQuotSeries d : PowerSeries ℚ) *
        PowerSeries.coeff b (simplicialBernoulliNumSeries d : PowerSeries ℚ)),
    ← Finset.sum_range_reflect] at hcoeff
  have hmul := congrArg ((simplitorial d n : ℚ) * ·) hcoeff
  rw [mul_zero, Finset.mul_sum] at hmul
  have hrewrite :
      ∑ k ∈ Finset.range (n + 1),
        (simplitorial d n : ℚ) *
          (PowerSeries.coeff (n + 1 - 1 - k) (simplicialExpQuotSeries d : PowerSeries ℚ) *
            PowerSeries.coeff (n - (n + 1 - 1 - k))
              (simplicialBernoulliNumSeries d : PowerSeries ℚ)) =
      (∑ k ∈ Finset.range n,
        hoggattBinom d n k * simplicialBernoulliNum d k /
          (simplicialNumber d (n - k + 1) : ℚ)) + simplicialBernoulliNum d n := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have h1 : n + 1 - 1 - k = n - k := by omega
      have h2 : n - (n - k) = k := Nat.sub_sub_self hkn.le
      rw [h1, h2, coeff_simplicialExpQuotSeries, coeff_simplicialBernoulliNumSeries,
        Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply]
      have hsn : (simplitorial d n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'
      have hsk : (simplitorial d k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d k).ne'
      have hsnk : (simplitorial d (n - k) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (simplitorial_pos d (n - k)).ne'
      have hnum : (simplicialNumber d (n - k + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (simplicialNumber_pos (by omega : 1 ≤ n - k + 1)).ne'
      rw [hoggattBinom_of_le hkn.le, simplitorial_succ d (n - k), Nat.cast_mul]
      field_simp [hsn, hsk, hsnk, hnum]
    · rw [show n + 1 - 1 - n = 0 by omega, Nat.sub_zero, coeff_simplicialExpQuotSeries,
        coeff_simplicialBernoulliNumSeries, Algebra.algebraMap_self, RingHom.id_apply,
        RingHom.id_apply, zero_add, simplitorial_one_right, Nat.cast_one, inv_one, one_mul]
      have hsn : (simplitorial d n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'
      field_simp [hsn]
  rw [hrewrite] at hmul
  linarith

private lemma cast_simplicialNumber_pos_ne_zero (d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (simplicialNumber d m : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (simplicialNumber_pos hm).ne'

/-- Closed formula $B_{d, 1} = -\frac{1}{\langle 2 \rangle_d}$ for all $d \in \mathbb{N}$. -/
theorem simplicialBernoulliNum_one (d : ℕ) :
    simplicialBernoulliNum d 1 = -(1 / (simplicialNumber d 2 : ℚ)) := by
  rw [simplicialBernoulliNum_eq_neg_sum d le_rfl, Finset.sum_range_one]
  simp [hoggattBinom_zero_right, simplicialBernoulliNum_zero]

/-- Closed formula $B_{d, 2} = \frac{\langle 3 \rangle_d - \langle 2 \rangle_d}
{\langle 2 \rangle_d \langle 3 \rangle_d}$ for all $d \in \mathbb{N}$. -/
theorem simplicialBernoulliNum_two (d : ℕ) :
    simplicialBernoulliNum d 2 =
      ((simplicialNumber d 3 : ℚ) - (simplicialNumber d 2 : ℚ)) /
        ((simplicialNumber d 2 : ℚ) * (simplicialNumber d 3 : ℚ)) := by
  have hs2 := cast_simplicialNumber_pos_ne_zero d (by omega : 1 ≤ 2)
  have hs3 := cast_simplicialNumber_pos_ne_zero d (by omega : 1 ≤ 3)
  rw [simplicialBernoulliNum_eq_neg_sum d (by omega : 1 ≤ 2), Finset.sum_range_succ,
    Finset.sum_range_one, hoggattBinom_zero_right, hoggattBinom_one_right (by omega : 1 ≤ 2),
    simplicialBernoulliNum_zero, simplicialBernoulliNum_one]
  field_simp [hs2, hs3]
  ring

/-- Closed formula $B_{d, 3} = -\frac{\langle 3 \rangle_d \langle 4 \rangle_d -
2 \langle 2 \rangle_d \langle 4 \rangle_d + \langle 2 \rangle_d^2}
{\langle 2 \rangle_d^2 \langle 4 \rangle_d}$ for all $d \in \mathbb{N}$. -/
theorem simplicialBernoulliNum_three (d : ℕ) :
    simplicialBernoulliNum d 3 =
      -(((simplicialNumber d 3 : ℚ) * (simplicialNumber d 4 : ℚ) -
          2 * (simplicialNumber d 2 : ℚ) * (simplicialNumber d 4 : ℚ) +
          (simplicialNumber d 2 : ℚ) ^ 2) /
        ((simplicialNumber d 2 : ℚ) ^ 2 * (simplicialNumber d 4 : ℚ))) := by
  have hs2 := cast_simplicialNumber_pos_ne_zero d (by omega : 1 ≤ 2)
  have hs3 := cast_simplicialNumber_pos_ne_zero d (by omega : 1 ≤ 3)
  have hs4 := cast_simplicialNumber_pos_ne_zero d (by omega : 1 ≤ 4)
  rw [simplicialBernoulliNum_eq_neg_sum d (by omega : 1 ≤ 3), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, hoggattBinom_zero_right,
    hoggattBinom_one_right (by omega : 1 ≤ 3), hoggattBinom_sub_one_right (by omega : 1 ≤ 3),
    simplicialBernoulliNum_zero, simplicialBernoulliNum_one, simplicialBernoulliNum_two]
  field_simp [hs2, hs3, hs4]
  ring

private lemma simplitorial_four_cast (d : ℕ) :
    (simplitorial d 4 : ℚ) =
      (simplicialNumber d 2 : ℚ) * (simplicialNumber d 3 : ℚ) * (simplicialNumber d 4 : ℚ) := by
  rw [simplitorial_succ, simplitorial_succ, simplitorial_succ, simplitorial_one_right, one_mul]
  push_cast
  ring

/-- Closed formula $B_{d, 4} = -\frac{1}{\langle 5 \rangle_d} +
\frac{\langle 4 \rangle_d}{\langle 2 \rangle_d \langle 3 \rangle_d} +
\frac{2}{\langle 2 \rangle_d} - \frac{3\langle 4 \rangle_d}{\langle 2 \rangle_d^2} +
\frac{\langle 4 \rangle_d!}{\langle 2 \rangle_d^4}$ for all $d \in \mathbb{N}$. -/
theorem simplicialBernoulliNum_four (d : ℕ) :
    simplicialBernoulliNum d 4 =
      -(1 / (simplicialNumber d 5 : ℚ)) +
        (simplicialNumber d 4 : ℚ) / ((simplicialNumber d 2 : ℚ) * (simplicialNumber d 3 : ℚ)) +
        2 / (simplicialNumber d 2 : ℚ) -
        3 * (simplicialNumber d 4 : ℚ) / (simplicialNumber d 2 : ℚ) ^ 2 +
        (simplitorial d 4 : ℚ) / (simplicialNumber d 2 : ℚ) ^ 4 := by
  have hs2 := cast_simplicialNumber_pos_ne_zero d (by omega : 1 ≤ 2)
  have hs3 := cast_simplicialNumber_pos_ne_zero d (by omega : 1 ≤ 3)
  have hs4 := cast_simplicialNumber_pos_ne_zero d (by omega : 1 ≤ 4)
  have hs5 := cast_simplicialNumber_pos_ne_zero d (by omega : 1 ≤ 5)
  rw [simplicialBernoulliNum_eq_neg_sum d (by omega : 1 ≤ 4), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hoggattBinom_zero_right,
    hoggattBinom_one_right (by omega : 1 ≤ 4), hoggattBinom_four_two d,
    hoggattBinom_sub_one_right (by omega : 1 ≤ 4), simplicialBernoulliNum_zero,
    simplicialBernoulliNum_one, simplicialBernoulliNum_two, simplicialBernoulliNum_three,
    simplitorial_four_cast d]
  field_simp [hs2, hs3, hs4, hs5]
  ring

/-- Initial Triangular-Bernoulli numbers ($d = 2$):
$[B_{2, 0}, \dots, B_{2, 4}] = [1, -\frac{1}{3}, \frac{1}{6}, -\frac{1}{10}, \frac{2}{45}]$.
-/
theorem triangularBernoulliNum_values :
    (List.range 5).map (simplicialBernoulliNum 2) = [1, -1 / 3, 1 / 6, -1 / 10, 2 / 45] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, simplicialBernoulliNum_zero, simplicialBernoulliNum_one,
    simplicialBernoulliNum_two, simplicialBernoulliNum_three, simplicialBernoulliNum_four,
    show simplicialNumber 2 2 = 3 by decide, show simplicialNumber 2 3 = 6 by decide,
    show simplicialNumber 2 4 = 10 by decide, show simplicialNumber 2 5 = 15 by decide,
    show simplitorial 2 4 = 180 by decide]
  norm_num

/-- Counterexample showing $B_{\mathrm{T}, 2} = \frac{1}{6} \ne \frac{1}{2}$. -/
theorem triangularBernoulliNum_two_source_counterexample :
    simplicialBernoulliNum 2 2 ≠ 1 / 2 := by
  rw [simplicialBernoulliNum_two, show simplicialNumber 2 2 = 3 by decide,
    show simplicialNumber 2 3 = 6 by decide]
  norm_num

/-- Initial Tetrahedral-Bernoulli numbers ($d = 3$):
$[B_{3, 0}, \dots, B_{3, 4}] = [1, -\frac{1}{4}, \frac{3}{20}, -\frac{7}{40}, \frac{97}{280}]$.
-/
theorem tetrahedralBernoulliNum_values :
    (List.range 5).map (simplicialBernoulliNum 3) = [1, -1 / 4, 3 / 20, -7 / 40, 97 / 280] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, simplicialBernoulliNum_zero, simplicialBernoulliNum_one,
    simplicialBernoulliNum_two, simplicialBernoulliNum_three, simplicialBernoulliNum_four,
    show simplicialNumber 3 2 = 4 by decide, show simplicialNumber 3 3 = 10 by decide,
    show simplicialNumber 3 4 = 20 by decide, show simplicialNumber 3 5 = 35 by decide,
    show simplitorial 3 4 = 800 by decide]
  norm_num

/-- Initial Pentachoron-Bernoulli numbers ($d = 4$):
$[B_{4, 0}, \dots, B_{4, 4}] = [1, -\frac{1}{5}, \frac{2}{15}, -\frac{8}{35}, \frac{179}{210}]$.
-/
theorem pentachoronBernoulliNum_values :
    (List.range 5).map (simplicialBernoulliNum 4) = [1, -1 / 5, 2 / 15, -8 / 35, 179 / 210] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, simplicialBernoulliNum_zero, simplicialBernoulliNum_one,
    simplicialBernoulliNum_two, simplicialBernoulliNum_three, simplicialBernoulliNum_four,
    show simplicialNumber 4 2 = 5 by decide, show simplicialNumber 4 3 = 15 by decide,
    show simplicialNumber 4 4 = 35 by decide, show simplicialNumber 4 5 = 70 by decide,
    show simplitorial 4 4 = 2625 by decide]
  norm_num

/-- Counterexample showing $B_{\mathrm{P}, 4} = \frac{179}{210} \ne \frac{2237}{210}$. -/
theorem pentachoronBernoulliNum_four_source_counterexample :
    simplicialBernoulliNum 4 4 ≠ 2237 / 210 := by
  rw [simplicialBernoulliNum_four, show simplicialNumber 4 2 = 5 by decide,
    show simplicialNumber 4 3 = 15 by decide, show simplicialNumber 4 4 = 35 by decide,
    show simplicialNumber 4 5 = 70 by decide, show simplitorial 4 4 = 2625 by decide]
  norm_num

/-- Initial Hexateron-Bernoulli numbers ($d = 5$):
$[B_{5, 0}, \dots, B_{5, 4}] = [1, -\frac{1}{6}, \frac{5}{42}, -\frac{15}{56}, \frac{65}{42}]$. -/
theorem hexateronBernoulliNum_values :
    (List.range 5).map (simplicialBernoulliNum 5) = [1, -1 / 6, 5 / 42, -15 / 56, 65 / 42] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, simplicialBernoulliNum_zero, simplicialBernoulliNum_one,
    simplicialBernoulliNum_two, simplicialBernoulliNum_three, simplicialBernoulliNum_four,
    show simplicialNumber 5 2 = 6 by decide, show simplicialNumber 5 3 = 21 by decide,
    show simplicialNumber 5 4 = 56 by decide, show simplicialNumber 5 5 = 126 by decide,
    show simplitorial 5 4 = 7056 by decide]
  norm_num

/-- Counterexample showing $B_{\mathrm{H}, 4} = \frac{65}{42} \ne \frac{1755}{1334}$. -/
theorem hexateronBernoulliNum_four_source_counterexample :
    simplicialBernoulliNum 5 4 ≠ 1755 / 1334 := by
  rw [simplicialBernoulliNum_four, show simplicialNumber 5 2 = 6 by decide,
    show simplicialNumber 5 3 = 21 by decide, show simplicialNumber 5 4 = 56 by decide,
    show simplicialNumber 5 5 = 126 by decide, show simplitorial 5 4 = 7056 by decide]
  norm_num

/-! ### 4. $\mathrm{S}_d$-Bernoulli polynomials and identities -/

/-- Monomial expansion of `simplicialBernoulliPolyEval`:
$B_{d, n}(x) = \sum_{k=0}^{n} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d B_{d, k} x^{n - k}$. -/
theorem simplicialBernoulliPolyEval_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (d n : ℕ) (x : R) :
    simplicialBernoulliPolyEval d n x =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (hoggattBinom d n k * simplicialBernoulliNum d k) * x ^ (n - k) := by
  rw [simplicialBernoulliPolyEval_eq_hypergeomBernoulliPolyEval_one,
    hypergeomBernoulliPolyEval_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [simplicialBernoulliNum_eq_hypergeomBernoulliNum_one]

/-- Monomial expansion of `simplicialBernoulliPoly`:
$B_{d, n}(X) = \sum_{k=0}^{n} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d B_{d, k} X^{n - k}$. -/
theorem simplicialBernoulliPoly_eq_sum (d n : ℕ) :
    simplicialBernoulliPoly d n =
      ∑ k ∈ Finset.range (n + 1),
        C (hoggattBinom d n k * simplicialBernoulliNum d k) * X ^ (n - k) := by
  rw [simplicialBernoulliPoly_eq_hypergeomBernoulliPoly_one, hypergeomBernoulliPoly_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [simplicialBernoulliNum_eq_hypergeomBernoulliNum_one]

/-- Degree-$0$ $\mathrm{S}_d$-Bernoulli polynomial $B_{d, 0}(X) = 1$. -/
@[simp, grind =]
theorem simplicialBernoulliPoly_zero (d : ℕ) : simplicialBernoulliPoly d 0 = 1 := by
  simp [simplicialBernoulliPoly_eq_sum]

/-- Degree-$1$ $\mathrm{S}_d$-Bernoulli polynomial
$B_{d, 1}(X) = X - \frac{1}{\langle 2 \rangle_d}$. -/
theorem simplicialBernoulliPoly_one (d : ℕ) :
    simplicialBernoulliPoly d 1 = X - C (1 / (simplicialNumber d 2 : ℚ)) := by
  rw [simplicialBernoulliPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  simp [hoggattBinom_zero_right, hoggattBinom_self, simplicialBernoulliNum_zero,
    simplicialBernoulliNum_one]
  ring

/-- Degree-$2$ $\mathrm{S}_d$-Bernoulli polynomial
$B_{d, 2}(X) = X^2 - X +
\frac{\langle 3 \rangle_d - \langle 2 \rangle_d}{\langle 2 \rangle_d \langle 3 \rangle_d}$.
-/
theorem simplicialBernoulliPoly_two (d : ℕ) :
    simplicialBernoulliPoly d 2 =
      X ^ 2 - X +
        C (((simplicialNumber d 3 : ℚ) - (simplicialNumber d 2 : ℚ)) /
          ((simplicialNumber d 2 : ℚ) * (simplicialNumber d 3 : ℚ))) := by
  have hs2 := cast_simplicialNumber_pos_ne_zero d (by omega : 1 ≤ 2)
  rw [simplicialBernoulliPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hoggattBinom_zero_right, hoggattBinom_one_right (by omega : 1 ≤ 2),
    hoggattBinom_self, simplicialBernoulliNum_zero, simplicialBernoulliNum_one,
    simplicialBernoulliNum_two]
  simp only [Nat.sub_zero, tsub_self, pow_zero, mul_one, show (2 : ℕ) - 1 = 1 by rfl, pow_one,
    one_mul]
  have h1 : (simplicialNumber d 2 : ℚ) * -(1 / (simplicialNumber d 2 : ℚ)) = -1 := by
    field_simp [hs2]
  rw [h1, map_neg, map_one]
  ring

/-- Degree-$3$ $\mathrm{S}_d$-Bernoulli polynomial
$B_{d, 3}(X) = X^3 - \frac{\langle 3 \rangle_d}{\langle 2 \rangle_d} X^2 +
\frac{\langle 3 \rangle_d - \langle 2 \rangle_d}{\langle 2 \rangle_d} X + B_{d, 3}$. -/
theorem simplicialBernoulliPoly_three (d : ℕ) :
    simplicialBernoulliPoly d 3 =
      X ^ 3 - C ((simplicialNumber d 3 : ℚ) / (simplicialNumber d 2 : ℚ)) * X ^ 2 +
        C (((simplicialNumber d 3 : ℚ) - (simplicialNumber d 2 : ℚ)) /
          (simplicialNumber d 2 : ℚ)) * X -
        C (((simplicialNumber d 3 : ℚ) * (simplicialNumber d 4 : ℚ) -
            2 * (simplicialNumber d 2 : ℚ) * (simplicialNumber d 4 : ℚ) +
            (simplicialNumber d 2 : ℚ) ^ 2) /
          ((simplicialNumber d 2 : ℚ) ^ 2 * (simplicialNumber d 4 : ℚ))) := by
  have hs2 := cast_simplicialNumber_pos_ne_zero d (by omega : 1 ≤ 2)
  have hs3 := cast_simplicialNumber_pos_ne_zero d (by omega : 1 ≤ 3)
  rw [simplicialBernoulliPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, hoggattBinom_zero_right,
    hoggattBinom_one_right (by omega : 1 ≤ 3), hoggattBinom_sub_one_right (by omega : 1 ≤ 3),
    hoggattBinom_self, simplicialBernoulliNum_zero, simplicialBernoulliNum_one,
    simplicialBernoulliNum_two, simplicialBernoulliNum_three]
  simp only [Nat.sub_zero, tsub_self, pow_zero, mul_one, show (3 : ℕ) - 1 = 2 by rfl,
    show (3 : ℕ) - 2 = 1 by rfl, pow_one, one_mul, map_one, map_neg]
  have h1 : (simplicialNumber d 3 : ℚ) * -(1 / (simplicialNumber d 2 : ℚ)) =
      -((simplicialNumber d 3 : ℚ) / (simplicialNumber d 2 : ℚ)) := by
    field_simp [hs2]
  have h2 : (simplicialNumber d 3 : ℚ) *
      (((simplicialNumber d 3 : ℚ) - (simplicialNumber d 2 : ℚ)) /
        ((simplicialNumber d 2 : ℚ) * (simplicialNumber d 3 : ℚ))) =
      ((simplicialNumber d 3 : ℚ) - (simplicialNumber d 2 : ℚ)) / (simplicialNumber d 2 : ℚ) := by
    field_simp [hs2, hs3]
  rw [h1, h2, map_neg]
  ring

/-- Degree-$4$ $\mathrm{S}_d$-Bernoulli polynomial
$B_{d, 4}(X) = X^4 - \frac{\langle 4 \rangle_d}{\langle 2 \rangle_d} X^3 +
\frac{\langle 4 \rangle_d(\langle 3 \rangle_d - \langle 2 \rangle_d)}
{\langle 2 \rangle_d^2} X^2 -
\frac{\langle 3 \rangle_d \langle 4 \rangle_d - 2 \langle 2 \rangle_d \langle 4 \rangle_d +
\langle 2 \rangle_d^2}{\langle 2 \rangle_d^2} X + B_{d, 4}$. -/
theorem simplicialBernoulliPoly_four (d : ℕ) :
    simplicialBernoulliPoly d 4 =
      X ^ 4 - C ((simplicialNumber d 4 : ℚ) / (simplicialNumber d 2 : ℚ)) * X ^ 3 +
        C ((simplicialNumber d 4 : ℚ) *
          ((simplicialNumber d 3 : ℚ) - (simplicialNumber d 2 : ℚ)) /
          (simplicialNumber d 2 : ℚ) ^ 2) * X ^ 2 -
        C (((simplicialNumber d 3 : ℚ) * (simplicialNumber d 4 : ℚ) -
            2 * (simplicialNumber d 2 : ℚ) * (simplicialNumber d 4 : ℚ) +
            (simplicialNumber d 2 : ℚ) ^ 2) / (simplicialNumber d 2 : ℚ) ^ 2) * X +
        C (-(1 / (simplicialNumber d 5 : ℚ)) +
          (simplicialNumber d 4 : ℚ) / ((simplicialNumber d 2 : ℚ) * (simplicialNumber d 3 : ℚ)) +
          2 / (simplicialNumber d 2 : ℚ) -
          3 * (simplicialNumber d 4 : ℚ) / (simplicialNumber d 2 : ℚ) ^ 2 +
          (simplitorial d 4 : ℚ) / (simplicialNumber d 2 : ℚ) ^ 4) := by
  have hs2 := cast_simplicialNumber_pos_ne_zero d (by omega : 1 ≤ 2)
  have hs3 := cast_simplicialNumber_pos_ne_zero d (by omega : 1 ≤ 3)
  have hs4 := cast_simplicialNumber_pos_ne_zero d (by omega : 1 ≤ 4)
  rw [simplicialBernoulliPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hoggattBinom_zero_right,
    hoggattBinom_one_right (by omega : 1 ≤ 4), hoggattBinom_four_two d,
    hoggattBinom_sub_one_right (by omega : 1 ≤ 4), hoggattBinom_self,
    simplicialBernoulliNum_zero, simplicialBernoulliNum_one, simplicialBernoulliNum_two,
    simplicialBernoulliNum_three, simplicialBernoulliNum_four]
  simp only [Nat.sub_zero, tsub_self, pow_zero, mul_one, show (4 : ℕ) - 1 = 3 by rfl,
    show (4 : ℕ) - 2 = 2 by rfl, show (4 : ℕ) - 3 = 1 by rfl, pow_one, one_mul, map_one]
  have h1 : (simplicialNumber d 4 : ℚ) * -(1 / (simplicialNumber d 2 : ℚ)) =
      -((simplicialNumber d 4 : ℚ) / (simplicialNumber d 2 : ℚ)) := by
    field_simp [hs2]
  have h2 : ((simplicialNumber d 3 : ℚ) * (simplicialNumber d 4 : ℚ) /
        (simplicialNumber d 2 : ℚ)) *
      (((simplicialNumber d 3 : ℚ) - (simplicialNumber d 2 : ℚ)) /
        ((simplicialNumber d 2 : ℚ) * (simplicialNumber d 3 : ℚ))) =
      (simplicialNumber d 4 : ℚ) * ((simplicialNumber d 3 : ℚ) - (simplicialNumber d 2 : ℚ)) /
        (simplicialNumber d 2 : ℚ) ^ 2 := by
    field_simp [hs2, hs3]
  have h3 : (simplicialNumber d 4 : ℚ) *
      -(((simplicialNumber d 3 : ℚ) * (simplicialNumber d 4 : ℚ) -
          2 * (simplicialNumber d 2 : ℚ) * (simplicialNumber d 4 : ℚ) +
          (simplicialNumber d 2 : ℚ) ^ 2) /
        ((simplicialNumber d 2 : ℚ) ^ 2 * (simplicialNumber d 4 : ℚ))) =
      -(((simplicialNumber d 3 : ℚ) * (simplicialNumber d 4 : ℚ) -
          2 * (simplicialNumber d 2 : ℚ) * (simplicialNumber d 4 : ℚ) +
          (simplicialNumber d 2 : ℚ) ^ 2) / (simplicialNumber d 2 : ℚ) ^ 2) := by
    field_simp [hs2, hs4]
  rw [h1, h2, h3, map_neg, map_neg]
  ring

/-- Degree-$1$ evaluation formula $B_{d, 1}(x) = x - \frac{1}{\langle 2 \rangle_d}$ in any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem simplicialBernoulliPolyEval_one {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) (x : R) :
    simplicialBernoulliPolyEval d 1 x = x - algebraMap ℚ R (1 / (simplicialNumber d 2 : ℚ)) := by
  rw [← aeval_simplicialBernoulliPoly, simplicialBernoulliPoly_one, map_sub, aeval_X, aeval_C]

/-- Degree-$2$ evaluation formula $B_{d, 2}(x) = x^2 - x +
\frac{\langle 3 \rangle_d - \langle 2 \rangle_d}{\langle 2 \rangle_d \langle 3 \rangle_d}$
in any commutative $\mathbb{Q}$-algebra $R$. -/
theorem simplicialBernoulliPolyEval_two {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) (x : R) :
    simplicialBernoulliPolyEval d 2 x =
      x ^ 2 - x +
        algebraMap ℚ R (((simplicialNumber d 3 : ℚ) - (simplicialNumber d 2 : ℚ)) /
          ((simplicialNumber d 2 : ℚ) * (simplicialNumber d 3 : ℚ))) := by
  rw [← aeval_simplicialBernoulliPoly, simplicialBernoulliPoly_two]
  simp

/-- Degree-$3$ evaluation formula for $B_{d, 3}(x)$ in any commutative $\mathbb{Q}$-algebra $R$. -/
theorem simplicialBernoulliPolyEval_three {R : Type*} [CommRing R] [Algebra ℚ R]
    (d : ℕ) (x : R) :
    simplicialBernoulliPolyEval d 3 x =
      x ^ 3 - algebraMap ℚ R ((simplicialNumber d 3 : ℚ) / (simplicialNumber d 2 : ℚ)) * x ^ 2 +
        algebraMap ℚ R (((simplicialNumber d 3 : ℚ) - (simplicialNumber d 2 : ℚ)) /
          (simplicialNumber d 2 : ℚ)) * x -
        algebraMap ℚ R (((simplicialNumber d 3 : ℚ) * (simplicialNumber d 4 : ℚ) -
            2 * (simplicialNumber d 2 : ℚ) * (simplicialNumber d 4 : ℚ) +
            (simplicialNumber d 2 : ℚ) ^ 2) /
          ((simplicialNumber d 2 : ℚ) ^ 2 * (simplicialNumber d 4 : ℚ))) := by
  rw [← aeval_simplicialBernoulliPoly, simplicialBernoulliPoly_three]
  simp

/-- Degree-$4$ evaluation formula for $B_{d, 4}(x)$ in any commutative $\mathbb{Q}$-algebra $R$. -/
theorem simplicialBernoulliPolyEval_four {R : Type*} [CommRing R] [Algebra ℚ R]
    (d : ℕ) (x : R) :
    simplicialBernoulliPolyEval d 4 x =
      x ^ 4 - algebraMap ℚ R ((simplicialNumber d 4 : ℚ) / (simplicialNumber d 2 : ℚ)) * x ^ 3 +
        algebraMap ℚ R ((simplicialNumber d 4 : ℚ) *
          ((simplicialNumber d 3 : ℚ) - (simplicialNumber d 2 : ℚ)) /
          (simplicialNumber d 2 : ℚ) ^ 2) * x ^ 2 -
        algebraMap ℚ R (((simplicialNumber d 3 : ℚ) * (simplicialNumber d 4 : ℚ) -
            2 * (simplicialNumber d 2 : ℚ) * (simplicialNumber d 4 : ℚ) +
            (simplicialNumber d 2 : ℚ) ^ 2) / (simplicialNumber d 2 : ℚ) ^ 2) * x +
        algebraMap ℚ R (-(1 / (simplicialNumber d 5 : ℚ)) +
          (simplicialNumber d 4 : ℚ) / ((simplicialNumber d 2 : ℚ) * (simplicialNumber d 3 : ℚ)) +
          2 / (simplicialNumber d 2 : ℚ) -
          3 * (simplicialNumber d 4 : ℚ) / (simplicialNumber d 2 : ℚ) ^ 2 +
          (simplitorial d 4 : ℚ) / (simplicialNumber d 2 : ℚ) ^ 4) := by
  rw [← aeval_simplicialBernoulliPoly, simplicialBernoulliPoly_four]
  simp

/-- Counterexample at $d = 2, x = 1$ to printing the $x$-coefficient of $B_{d, 3}(x)$ as
$\frac{\langle 3 \rangle_d \langle 2 \rangle_d}{\langle 2 \rangle_d}$ instead of
$\frac{\langle 3 \rangle_d - \langle 2 \rangle_d}{\langle 2 \rangle_d}$. -/
theorem simplicialBernoulliPolyEval_three_source_typo_counterexample :
    simplicialBernoulliPolyEval 2 3 (1 : ℚ) ≠
      (1 : ℚ) ^ 3 - ((simplicialNumber 2 3 : ℚ) / (simplicialNumber 2 2 : ℚ)) * (1 : ℚ) ^ 2 +
        ((simplicialNumber 2 3 : ℚ) * (simplicialNumber 2 2 : ℚ) /
          (simplicialNumber 2 2 : ℚ)) * (1 : ℚ) -
        (((simplicialNumber 2 3 : ℚ) * (simplicialNumber 2 4 : ℚ) -
            2 * (simplicialNumber 2 2 : ℚ) * (simplicialNumber 2 4 : ℚ) +
            (simplicialNumber 2 2 : ℚ) ^ 2) /
          ((simplicialNumber 2 2 : ℚ) ^ 2 * (simplicialNumber 2 4 : ℚ))) := by
  rw [simplicialBernoulliPolyEval_three, Algebra.algebraMap_self, RingHom.id_apply,
    show simplicialNumber 2 2 = 3 by decide, show simplicialNumber 2 3 = 6 by decide,
    show simplicialNumber 2 4 = 10 by decide]
  norm_num

/-- Counterexample at $d = 2, x = 1$ to omitting the factor $\langle 4 \rangle_d$ in the
$x$-coefficient of $B_{d, 4}(x)$. -/
theorem simplicialBernoulliPolyEval_four_source_typo_counterexample :
    simplicialBernoulliPolyEval 2 4 (1 : ℚ) ≠
      (1 : ℚ) ^ 4 - ((simplicialNumber 2 4 : ℚ) / (simplicialNumber 2 2 : ℚ)) * (1 : ℚ) ^ 3 +
        ((simplicialNumber 2 4 : ℚ) *
          ((simplicialNumber 2 3 : ℚ) - (simplicialNumber 2 2 : ℚ)) /
          (simplicialNumber 2 2 : ℚ) ^ 2) * (1 : ℚ) ^ 2 -
        (((simplicialNumber 2 3 : ℚ) * (simplicialNumber 2 4 : ℚ) -
            2 * (simplicialNumber 2 2 : ℚ) * (simplicialNumber 2 4 : ℚ) +
            (simplicialNumber 2 2 : ℚ) ^ 2) /
          ((simplicialNumber 2 2 : ℚ) ^ 2 * (simplicialNumber 2 4 : ℚ))) * (1 : ℚ) +
        (-(1 / (simplicialNumber 2 5 : ℚ)) +
          (simplicialNumber 2 4 : ℚ) / ((simplicialNumber 2 2 : ℚ) * (simplicialNumber 2 3 : ℚ)) +
          2 / (simplicialNumber 2 2 : ℚ) -
          3 * (simplicialNumber 2 4 : ℚ) / (simplicialNumber 2 2 : ℚ) ^ 2 +
          (simplitorial 2 4 : ℚ) / (simplicialNumber 2 2 : ℚ) ^ 4) := by
  rw [simplicialBernoulliPolyEval_four, Algebra.algebraMap_self, RingHom.id_apply,
    show simplicialNumber 2 2 = 3 by decide, show simplicialNumber 2 3 = 6 by decide,
    show simplicialNumber 2 4 = 10 by decide, show simplicialNumber 2 5 = 15 by decide,
    show simplitorial 2 4 = 180 by decide]
  norm_num

/-- Appell-type simplicial differentiation identity ($d \ge 1$):
$\mathrm{D}_{\mathrm{S}_d} B_{d, n}(x) = \langle n \rangle_d B_{d, n - 1}(x)$ for all
$n \in \mathbb{N}$ and $x \in \mathbb{K}$. -/
theorem simplicialDeriv_simplicialBernoulliPolyEval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (x : 𝕜) :
    simplicialDeriv d (fun y : 𝕜 ↦ simplicialBernoulliPolyEval d n y) x =
      (simplicialNumber d n : 𝕜) * simplicialBernoulliPolyEval d (n - 1) x := by
  have hfun : (fun y : 𝕜 ↦ simplicialBernoulliPolyEval d n y) =
      fun y : 𝕜 ↦ ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ 𝕜 (hoggattBinom d n k * simplicialBernoulliNum d k) * y ^ (n - k) := by
    ext y
    exact simplicialBernoulliPolyEval_eq_sum d n y
  have hcd : ∀ k ∈ Finset.range (n + 1),
      ContDiff 𝕜 d (fun y : 𝕜 ↦
        algebraMap ℚ 𝕜 (hoggattBinom d n k * simplicialBernoulliNum d k) * y ^ (n - k)) :=
    fun _ _ ↦ by fun_prop
  rw [hfun, simplicialDeriv_sum _ hcd x]
  cases n with
  | zero =>
    simp [simplicialNumber_zero_right hd]
  | succ m =>
    rw [Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self, simplicialDeriv_const_mul,
      simplicialDeriv_pow hd 0 x, simplicialNumber_zero_right hd, Nat.cast_zero, zero_mul,
      mul_zero, add_zero, simplicialBernoulliPolyEval_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m + 1 := Finset.mem_range.mp hk
    rw [simplicialDeriv_const_mul, simplicialDeriv_pow hd, show m + 1 - k - 1 = m - k by omega]
    have habs :
        algebraMap ℚ 𝕜 (hoggattBinom d (m + 1) k) * (simplicialNumber d (m + 1 - k) : 𝕜) =
          (simplicialNumber d (m + 1) : 𝕜) * algebraMap ℚ 𝕜 (hoggattBinom d m k) := by
      have hq := congrArg (algebraMap ℚ 𝕜) (hoggattBinom_mul_simplicialNumber (d := d) hkm)
      simpa only [map_mul, map_natCast, Nat.add_sub_cancel] using hq
    simp_rw [map_mul]
    linear_combination algebraMap ℚ 𝕜 (simplicialBernoulliNum d k) * x ^ (m - k) * habs

/-- Umbral translation formula (repaired):
$B_{d, n}(x \oplus_d y) =
\sum_{k=0}^{n} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d B_{d, k}(x) y^{n - k}$. -/
theorem simplicialBernoulliOplus_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R] (d n : ℕ)
    (x y : R) :
    simplicialBernoulliOplus d n x y =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (hoggattBinom d n k) * simplicialBernoulliPolyEval d k x * y ^ (n - k) := by
  rw [simplicialBernoulliOplus_def, ← mul_assoc, ← simplicialBernoulliPolySeries_def,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k (simplicialBernoulliPolySeries d x) *
        PowerSeries.coeff l (PowerSeries.rescale y (simplicialExpSeries d))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsn : (simplitorial d n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'
  have hsk : (simplitorial d k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d k).ne'
  have hsnk : (simplitorial d (n - k) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (simplitorial_pos d (n - k)).ne'
  have hrat :
      (simplitorial d n : ℚ) * ((simplitorial d k : ℚ)⁻¹ * (simplitorial d (n - k) : ℚ)⁻¹) =
        hoggattBinom d n k := by
    rw [hoggattBinom_of_le hkn]
    field_simp [hsn, hsk, hsnk]
  rw [simplicialBernoulliPolySeries_eq_hypergeomBernoulliPolySeries_one,
    coeff_hypergeomBernoulliPolySeries,
    ← simplicialBernoulliPolyEval_eq_hypergeomBernoulliPolyEval_one,
    PowerSeries.coeff_rescale, coeff_simplicialExpSeries,
    show (simplitorial d n : R) = algebraMap ℚ R (simplitorial d n : ℚ) by simp]
  calc algebraMap ℚ R (simplitorial d n : ℚ) *
        (simplicialBernoulliPolyEval d k x * algebraMap ℚ R ((simplitorial d k : ℚ)⁻¹) *
          (y ^ (n - k) * algebraMap ℚ R ((simplitorial d (n - k) : ℚ)⁻¹)))
      = algebraMap ℚ R ((simplitorial d n : ℚ) *
          ((simplitorial d k : ℚ)⁻¹ * (simplitorial d (n - k) : ℚ)⁻¹)) *
          simplicialBernoulliPolyEval d k x * y ^ (n - k) := by
          rw [map_mul, map_mul]
          ring
    _ = algebraMap ℚ R (hoggattBinom d n k) * simplicialBernoulliPolyEval d k x * y ^ (n - k) := by
          rw [hrat]

/-- Counterexample at $d = 2, n = 1, x = 0, y = 1$ to printing $B_{d, n}(x)$ instead of
$B_{d, k}(x)$ inside the translation sum. -/
theorem simplicialBernoulliOplus_source_typo_counterexample :
    simplicialBernoulliOplus 2 1 (0 : ℚ) 1 ≠
      ∑ k ∈ Finset.range (1 + 1),
        algebraMap ℚ ℚ (hoggattBinom 2 1 k) *
          simplicialBernoulliPolyEval 2 1 (0 : ℚ) * (1 : ℚ) ^ (1 - k) := by
  rw [simplicialBernoulliOplus_zero_left, simplicialBernoulliPolyEval_one,
    simplicialBernoulliPolyEval_zero_right, simplicialBernoulliNum_one, Algebra.algebraMap_self,
    RingHom.id_apply, Finset.sum_range_succ, Finset.sum_range_one, hoggattBinom_zero_right,
    hoggattBinom_self, show simplicialNumber 2 2 = 3 by decide]
  norm_num

private lemma rescale_one_eq_self {R : Type*} [CommRing R] (f : PowerSeries R) :
    PowerSeries.rescale (1 : R) f = f := by
  ext k
  simp

/-- Difference identity ($n \ge 1$):
$B_{d, n}(x \oplus_d 1) - B_{d, n}(x) = \langle n \rangle_d x^{n - 1}$. -/
theorem simplicialBernoulliOplus_one_sub {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (x : R) :
    simplicialBernoulliOplus d n x 1 - simplicialBernoulliPolyEval d n x =
      (simplicialNumber d n : R) * x ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hps := simplicialExpSeries_sub_one_mul_simplicialBernoulliPolySeries (R := R) d x
  rw [mul_comm, mul_sub, mul_one, ← pow_one PowerSeries.X] at hps
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hps
  rw [map_sub, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_rescale,
    coeff_simplicialExpSeries] at hcoeff
  have hsn : (simplitorial d (m + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (simplitorial_pos d (m + 1)).ne'
  have hsm : (simplitorial d m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d m).ne'
  have hunit_l :
      (simplitorial d (m + 1) : R) * algebraMap ℚ R ((simplitorial d (m + 1) : ℚ)⁻¹) = 1 := by
    rw [show (simplitorial d (m + 1) : R) = algebraMap ℚ R (simplitorial d (m + 1) : ℚ) by simp,
      ← map_mul, mul_inv_cancel₀ hsn, map_one]
  have hoplus : PowerSeries.coeff (m + 1)
      (simplicialBernoulliPolySeries d x * (simplicialExpSeries d : PowerSeries R)) =
      simplicialBernoulliOplus d (m + 1) x 1 *
        algebraMap ℚ R ((simplitorial d (m + 1) : ℚ)⁻¹) := by
    rw [simplicialBernoulliOplus_def, ← mul_assoc, ← simplicialBernoulliPolySeries_def,
      rescale_one_eq_self, mul_right_comm, hunit_l, one_mul]
  have heval : PowerSeries.coeff (m + 1) (simplicialBernoulliPolySeries d x) =
      simplicialBernoulliPolyEval d (m + 1) x *
        algebraMap ℚ R ((simplitorial d (m + 1) : ℚ)⁻¹) := by
    rw [simplicialBernoulliPolySeries_eq_hypergeomBernoulliPolySeries_one,
      coeff_hypergeomBernoulliPolySeries,
      simplicialBernoulliPolyEval_eq_hypergeomBernoulliPolyEval_one]
  rw [hoplus, heval, ← sub_mul] at hcoeff
  have hmul := congrArg ((simplitorial d (m + 1) : R) * ·) hcoeff
  have hunit_r : (simplitorial d (m + 1) : R) * algebraMap ℚ R ((simplitorial d m : ℚ)⁻¹) =
      (simplicialNumber d (m + 1) : R) := by
    rw [show (simplitorial d (m + 1) : R) = algebraMap ℚ R (simplitorial d (m + 1) : ℚ) by simp,
      ← map_mul, simplitorial_succ, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ hsm, one_mul,
      map_natCast]
  rw [mul_left_comm, hunit_l, mul_one, mul_left_comm, hunit_r] at hmul
  rw [Nat.add_sub_cancel]
  linear_combination hmul

/-- Boundary identity $B_{d, n}(1) = B_{d, n}$ for all $n \ne 1$. -/
theorem simplicialBernoulliPolyEval_one_eq_simplicialBernoulliNum {R : Type*} [CommRing R]
    [Algebra ℚ R] (d : ℕ) {n : ℕ} (hn : n ≠ 1) :
    simplicialBernoulliPolyEval d n (1 : R) = algebraMap ℚ R (simplicialBernoulliNum d n) := by
  cases n with
  | zero => simp
  | succ m =>
    have hm0 : m ≠ 0 := by omega
    have hdiff := simplicialBernoulliOplus_one_sub (R := R) d (by omega : 1 ≤ m + 1) (0 : R)
    rw [simplicialBernoulliOplus_zero_left, simplicialBernoulliPolyEval_zero_right,
      Nat.add_sub_cancel, zero_pow hm0, mul_zero, sub_eq_zero] at hdiff
    exact hdiff

/-- Exact evaluation $B_{d, 1}(1) = B_{d, 1} + 1$ in any commutative $\mathbb{Q}$-algebra $R$. -/
theorem simplicialBernoulliPolyEval_one_one_eq {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    simplicialBernoulliPolyEval d 1 (1 : R) = algebraMap ℚ R (simplicialBernoulliNum d 1) + 1 := by
  have hdiff := simplicialBernoulliOplus_one_sub (R := R) d le_rfl (0 : R)
  rw [simplicialBernoulliOplus_zero_left, simplicialBernoulliPolyEval_zero_right, Nat.sub_self,
    pow_zero, mul_one, simplicialNumber_one_right, Nat.cast_one] at hdiff
  linear_combination hdiff

/-- Counterexample showing $B_{d, 1}(1) \ne B_{d, 1}$ for every $d \in \mathbb{N}$ (hence $n \ne 1$
cannot be omitted from $B_{d, n}(1) = B_{d, n}$). -/
theorem simplicialBernoulliPolyEval_one_one_source_counterexample (d : ℕ) :
    simplicialBernoulliPolyEval d 1 (1 : ℚ) ≠ simplicialBernoulliNum d 1 := by
  rw [simplicialBernoulliPolyEval_one_one_eq, Algebra.algebraMap_self, RingHom.id_apply]
  linarith

/-- Inversion formula expressing monomials in terms of the $\mathrm{S}_d$-Bernoulli polynomials:
$x^n = \sum_{k=0}^{n} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d
\frac{B_{d, n - k}(x)}{\langle k + 1 \rangle_d}$. -/
theorem pow_eq_sum_simplicialBernoulliPolyEval {R : Type*} [CommRing R] [Algebra ℚ R] (d n : ℕ)
    (x : R) :
    x ^ n =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (hoggattBinom d n k / (simplicialNumber d (k + 1) : ℚ)) *
          simplicialBernoulliPolyEval d (n - k) x := by
  have hps := simplicialExpSeries_sub_one_mul_simplicialBernoulliPolySeries (R := R) d x
  rw [simplicialExpSeries_sub_one_eq_X_mul, mul_assoc, ← pow_one PowerSeries.X] at hps
  have hcoeff := congrArg (PowerSeries.coeff (n + 1)) hps
  rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k (simplicialExpQuotSeries d : PowerSeries R) *
        PowerSeries.coeff l (simplicialBernoulliPolySeries d x)),
    PowerSeries.coeff_rescale, coeff_simplicialExpSeries] at hcoeff
  have hmul := congrArg ((simplitorial d n : R) * ·) hcoeff
  have hsn : (simplitorial d n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'
  have hrhs : (simplitorial d n : R) *
      (x ^ n * algebraMap ℚ R ((simplitorial d n : ℚ)⁻¹)) = x ^ n := by
    rw [show (simplitorial d n : R) = algebraMap ℚ R (simplitorial d n : ℚ) by simp,
      mul_left_comm, ← map_mul, mul_inv_cancel₀ hsn, map_one, mul_one]
  rw [hrhs, Finset.mul_sum] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsk : (simplitorial d k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d k).ne'
  have hsnk : (simplitorial d (n - k) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (simplitorial_pos d (n - k)).ne'
  have hsk1 : (simplicialNumber d (k + 1) : ℚ) ≠ 0 :=
    cast_simplicialNumber_pos_ne_zero d (by omega : 1 ≤ k + 1)
  have hrat : (simplitorial d n : ℚ) *
      ((simplitorial d (k + 1) : ℚ)⁻¹ * (simplitorial d (n - k) : ℚ)⁻¹) =
      hoggattBinom d n k / (simplicialNumber d (k + 1) : ℚ) := by
    rw [hoggattBinom_of_le hkn, simplitorial_succ d k, Nat.cast_mul]
    field_simp [hsn, hsk, hsnk, hsk1]
  rw [coeff_simplicialExpQuotSeries,
    simplicialBernoulliPolySeries_eq_hypergeomBernoulliPolySeries_one,
    coeff_hypergeomBernoulliPolySeries,
    ← simplicialBernoulliPolyEval_eq_hypergeomBernoulliPolyEval_one,
    show (simplitorial d n : R) = algebraMap ℚ R (simplitorial d n : ℚ) by simp]
  calc algebraMap ℚ R (simplitorial d n : ℚ) *
        (algebraMap ℚ R ((simplitorial d (k + 1) : ℚ)⁻¹) *
          (simplicialBernoulliPolyEval d (n - k) x *
            algebraMap ℚ R ((simplitorial d (n - k) : ℚ)⁻¹)))
      = algebraMap ℚ R ((simplitorial d n : ℚ) *
          ((simplitorial d (k + 1) : ℚ)⁻¹ * (simplitorial d (n - k) : ℚ)⁻¹)) *
          simplicialBernoulliPolyEval d (n - k) x := by
          rw [map_mul, map_mul]
          ring
    _ = algebraMap ℚ R (hoggattBinom d n k / (simplicialNumber d (k + 1) : ℚ)) *
          simplicialBernoulliPolyEval d (n - k) x := by rw [hrat]

/-! ### 5. Classical $d = 1$ Bernoulli bridge and joint non-vacuity check -/

/-- At dimension $d = 1$, `simplicialBernoulliNumSeries 1` coincides with Mathlib's
`bernoulliPowerSeries`. -/
theorem simplicialBernoulliNumSeries_one_left {R : Type*} [CommRing R] [Algebra ℚ R] :
    (simplicialBernoulliNumSeries 1 : PowerSeries R) = bernoulliPowerSeries R := by
  have hq : (simplicialBernoulliNumSeries 1 : PowerSeries ℚ) = bernoulliPowerSeries ℚ := by
    have hmul : bernoulliPowerSeries ℚ * (simplicialExpQuotSeries 1 : PowerSeries ℚ) = 1 := by
      have hb := bernoulliPowerSeries_mul_exp_sub_one ℚ
      rw [← simplicialExpSeries_one_left (R := ℚ), simplicialExpSeries_sub_one_eq_X_mul,
        mul_comm PowerSeries.X, ← mul_assoc, ← pow_one PowerSeries.X] at hb
      exact PowerSeries.mul_X_pow_cancel (k := 1) (by simpa only [one_mul] using hb)
    have hne : PowerSeries.constantCoeff (simplicialExpQuotSeries 1 : PowerSeries ℚ) ≠ 0 := by
      simp
    have hinv := congrArg (· * (simplicialExpQuotSeries 1 : PowerSeries ℚ)⁻¹) hmul
    rw [mul_assoc, PowerSeries.mul_inv_cancel _ hne, mul_one, one_mul] at hinv
    rw [simplicialBernoulliNumSeries_def, Algebra.algebraMap_self, PowerSeries.map_id, id_eq,
      hinv]
  have hmap_l : (simplicialBernoulliNumSeries 1 : PowerSeries R) =
      PowerSeries.map (algebraMap ℚ R) (simplicialBernoulliNumSeries 1 : PowerSeries ℚ) := by
    ext n
    simp [coeff_simplicialBernoulliNumSeries]
  have hmap_r : bernoulliPowerSeries R =
      PowerSeries.map (algebraMap ℚ R) (bernoulliPowerSeries ℚ) := by
    ext n
    simp [bernoulliPowerSeries]
  rw [hmap_l, hmap_r, hq]

/-- At dimension $d = 1$, the $\mathrm{S}_1$-Bernoulli numbers coincide with Mathlib's `bernoulli`:
$B_{1, n} = B_n$. -/
@[simp, grind =]
theorem simplicialBernoulliNum_one_left (n : ℕ) :
    simplicialBernoulliNum 1 n = _root_.bernoulli n := by
  have hc := congrArg (PowerSeries.coeff n) (simplicialBernoulliNumSeries_one_left (R := ℚ))
  simp only [coeff_simplicialBernoulliNumSeries, bernoulliPowerSeries, PowerSeries.coeff_mk,
    simplitorial_one_left, Algebra.algebraMap_self, RingHom.id_apply] at hc
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hnf] at hc
  exact hc

/-- At dimension $d = 1$, the $\mathrm{S}_1$-Bernoulli polynomials coincide with Mathlib's
`Polynomial.bernoulli`: $B_{1, n}(X) = B_n(X)$. -/
@[simp, grind =]
theorem simplicialBernoulliPoly_one_left (n : ℕ) :
    simplicialBernoulliPoly 1 n = Polynomial.bernoulli n := by
  rw [simplicialBernoulliPoly_eq_sum, Polynomial.bernoulli]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hoggattBinom_one_left, simplicialBernoulliNum_one_left,
    Polynomial.C_mul_X_pow_eq_monomial, mul_comm]

/-- At dimension $d = 1$, `simplicialBernoulliPolyEval 1 n x` evaluates `Polynomial.bernoulli n`
at `x`. -/
@[simp, grind =]
theorem simplicialBernoulliPolyEval_one_left {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ)
    (x : R) :
    simplicialBernoulliPolyEval 1 n x = Polynomial.aeval x (Polynomial.bernoulli n) := by
  rw [← aeval_simplicialBernoulliPoly, simplicialBernoulliPoly_one_left]

/-- Joint non-vacuity check witnessing simultaneously: (1) the $d = 1$ classical Bernoulli bridge
with real analytic generating-series convergence at $t = \frac{1}{4}$, (2) the $d = 2$ triangular
modified Bessel $I_1$ generating functions at $t = \frac{1}{4}, x = 2$, and (3) non-vanishing
$d = 2, n = 3, x = 2$ Appell differentiation and deformed difference identities. -/
theorem simplicialBernoulli_joint_nonvacuity :
    (simplicialBernoulliNum 1 2 = _root_.bernoulli 2 ∧
        simplicialBernoulliPoly 1 2 = Polynomial.bernoulli 2 ∧
        HasSum (fun n : ℕ ↦ (simplicialBernoulliNum 1 n : ℝ) * (1 / 4 : ℝ) ^ n /
            (simplitorial 1 n : ℝ))
          ((1 / 4 : ℝ) / (realSimplicialExp 1 (1 / 4 : ℝ) - 1))) ∧
      (HasSum (fun n : ℕ ↦ (simplicialBernoulliNum 2 n : ℝ) * (2 * (1 / 4 : ℝ)) ^ n /
            (n.factorial * (n + 1).factorial : ℝ))
          ((1 / 4 : ℝ) * Real.sqrt (2 * (1 / 4 : ℝ)) /
            (Real.besselI 1 (2 * Real.sqrt (2 * (1 / 4 : ℝ))) - Real.sqrt (2 * (1 / 4 : ℝ)))) ∧
        HasSum (fun n : ℕ ↦ simplicialBernoulliPolyEval 2 n (2 : ℝ) * (2 * (1 / 4 : ℝ)) ^ n /
            (n.factorial * (n + 1).factorial : ℝ))
          (((1 / 4 : ℝ) * Real.sqrt (2 * (1 / 4 : ℝ)) /
              (Real.besselI 1 (2 * Real.sqrt (2 * (1 / 4 : ℝ))) - Real.sqrt (2 * (1 / 4 : ℝ)))) *
            (Real.besselI 1 (2 * Real.sqrt (2 * (1 / 4 : ℝ) * 2)) /
              Real.sqrt (2 * (1 / 4 : ℝ) * 2)))) ∧
      (simplicialDeriv 2 (fun y : ℝ ↦ simplicialBernoulliPolyEval 2 3 y) 2 =
          (simplicialNumber 2 3 : ℝ) * simplicialBernoulliPolyEval 2 2 2 ∧
        (simplicialNumber 2 3 : ℝ) * simplicialBernoulliPolyEval 2 2 2 ≠ 0) ∧
      (simplicialBernoulliOplus 2 3 (2 : ℝ) 1 - simplicialBernoulliPolyEval 2 3 (2 : ℝ) =
          (simplicialNumber 2 3 : ℝ) * (2 : ℝ) ^ (3 - 1) ∧
        (simplicialNumber 2 3 : ℝ) * (2 : ℝ) ^ (3 - 1) ≠ 0) := by
  have hne1 : (simplicialNumber 2 3 : ℝ) * simplicialBernoulliPolyEval 2 2 (2 : ℝ) ≠ 0 := by
    rw [simplicialBernoulliPolyEval_two, show simplicialNumber 2 2 = 3 by decide,
      show simplicialNumber 2 3 = 6 by decide]
    norm_num
  have hne2 : (simplicialNumber 2 3 : ℝ) * (2 : ℝ) ^ (3 - 1) ≠ 0 := by
    rw [show simplicialNumber 2 3 = 6 by decide]
    norm_num
  exact ⟨⟨simplicialBernoulliNum_one_left 2, simplicialBernoulliPoly_one_left 2,
      hasSum_real_simplicialBernoulliNum le_rfl (by norm_num) (by norm_num)⟩,
    ⟨hasSum_real_triangularBernoulliNum (by norm_num) (by norm_num),
      hasSum_real_triangularBernoulliPoly (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨simplicialDeriv_simplicialBernoulliPolyEval (by omega : 1 ≤ 2) 3 2, hne1⟩,
    ⟨simplicialBernoulliOplus_one_sub 2 (by omega : 1 ≤ 3) 2, hne2⟩⟩

end Papers.arxiv_2603_28940
