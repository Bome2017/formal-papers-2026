module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Chakraborty, Kalyan Barman, Soumon
   Roy, Ritam Sinha, "An Integral Representation of the Generalized Fibonacci Numbers",
   arXiv:2609.25106, https://arxiv.org/abs/2609.25106, DOI:
   https://doi.org/10.1080/00150517.2025.2540644. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25106.ContourRepresentation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Classical Fibonacci Contour Representation and Summation Identities

This module develops the classical $k = 2$ Fibonacci contour integral representation
$$F_n = \frac{1}{2\pi i} \oint_{|z| = \phi^+} \frac{z^n}{z^2 - z - 1}\,dz$$
for every real radius $\phi^+ > \frac{1 + \sqrt{5}}{2}$, together with its small-circle Cauchy
integral motivation and introductory real-integral formulas, and derives classical Fibonacci
summation identities directly from contour integration and Cauchy's residue theorem, alongside
their natural-number and binomial-series counterparts.

## Main declarations

- `Papers.arxiv_2609_25106.dominantRoot_two_eq_goldenRatio`: identification of `dominantRoot 2`
  with `Real.goldenRatio`.
- `Papers.arxiv_2609_25106.fib_even_eq_dilcher_integral`,
  `Papers.arxiv_2609_25106.fib_eq_stewart_integral`,
  `Papers.arxiv_2609_25106.dilcher_integral_two_ne_fib_two`,
  `Papers.arxiv_2609_25106.fib_mul_factorial_eq_iteratedDeriv`: introductory Dilcher and
  Stewart real integral representations and small-circle Cauchy integral formula for derivatives.
- `Papers.arxiv_2609_25106.fibIntegral`, `Papers.arxiv_2609_25106.fibIntegral_eq_fib`,
  `Papers.arxiv_2609_25106.fibIntegral_zero`, `Papers.arxiv_2609_25106.fibIntegral_one`,
  `Papers.arxiv_2609_25106.fibIntegral_rec`: the classical Fibonacci contour integral over
  $|z| = R > \frac{1 + \sqrt{5}}{2}$ and its base cases and two-step recurrence.
- `Papers.arxiv_2609_25106.sum_fibIntegral_Icc_eq_sub_one`,
  `Papers.arxiv_2609_25106.sum_fib_Icc_eq_sub_one`: the prefix sum identity
  $\sum_{j=1}^n F_j = F_{n+2} - 1$.
- `Papers.arxiv_2609_25106.sum_fibIntegral_odd_eq`,
  `Papers.arxiv_2609_25106.sum_fib_odd_eq`: the odd-index sum identity
  $\sum_{j=0}^{n-1} F_{2j+1} = F_{2n}$.
- `Papers.arxiv_2609_25106.sum_fibIntegral_even_eq_sub_one`,
  `Papers.arxiv_2609_25106.sum_fib_even_eq_sub_one`: the even-index sum identity
  $\sum_{i=1}^n F_{2i} = F_{2n+1} - 1$.
- `Papers.arxiv_2609_25106.fib_add_two_eq_sum_choose`,
  `Papers.arxiv_2609_25106.hasSum_choose_fib_add_two`,
  `Papers.arxiv_2609_25106.tsum_choose_eq_fib_add_two`: the diagonal binomial sum identity
  $F_{n+2} = \sum_{k=0}^\infty \binom{n + 1 - k}{k}$.

## Source correspondence

- `Chakraborty.tex` (`arXiv:2609.25106v1`):
  - Section 1, Dilcher and Stewart real-integral representations (lines 47–51):
    `Papers.arxiv_2609_25106.fib_even_eq_dilcher_integral`,
    `Papers.arxiv_2609_25106.fib_eq_stewart_integral`,
    `Papers.arxiv_2609_25106.dilcher_integral_two_ne_fib_two`.
  - Section 1, Cauchy derivative integral motivation (lines 56–64):
    `Papers.arxiv_2609_25106.fib_mul_factorial_eq_iteratedDeriv`.
  - Section 1, Equation (1.1) and steps (i)–(iii) (lines 65–76) & Section 3 setup (lines 245–247):
    `Papers.arxiv_2609_25106.dominantRoot_two_eq_goldenRatio`,
    `Papers.arxiv_2609_25106.fibIntegral`, `Papers.arxiv_2609_25106.fibIntegral_eq_fib`,
    `Papers.arxiv_2609_25106.fibIntegral_zero`, `Papers.arxiv_2609_25106.fibIntegral_one`,
    `Papers.arxiv_2609_25106.fibIntegral_rec`.
  - Section 3, Theorem 3.1 (lines 248–262):
    `Papers.arxiv_2609_25106.sum_fibIntegral_Icc_eq_sub_one`,
    `Papers.arxiv_2609_25106.sum_fib_Icc_eq_sub_one`.
  - Section 3, Theorem 3.2 (lines 263–277):
    `Papers.arxiv_2609_25106.sum_fibIntegral_odd_eq`,
    `Papers.arxiv_2609_25106.sum_fib_odd_eq`.
  - Section 3, Theorem 3.3 (lines 279–281):
    `Papers.arxiv_2609_25106.sum_fibIntegral_even_eq_sub_one`,
    `Papers.arxiv_2609_25106.sum_fib_even_eq_sub_one`.
  - Section 3, Note 3.1 (lines 282–284):
    `Papers.arxiv_2609_25106.fib_add_two_eq_sum_choose`,
    `Papers.arxiv_2609_25106.hasSum_choose_fib_add_two`,
    `Papers.arxiv_2609_25106.tsum_choose_eq_fib_add_two`.

## Formalization Notes

- In the introductory survey of Section 1 (`Chakraborty.tex`, line 50, `arXiv:2609.25106v1`), the
  displayed formula attributed to Stewart [15] repeats the integrand $(3 + x\sqrt{5})^{n-1}$ from
  Dilcher's even-index formula on line 48 in place of Stewart's integrand $(1 + x\sqrt{5})^{n-1}$.
  For $n = 2$, the printed integral evaluates to $F_4 = 3 \ne 1 = F_2$
  (`Papers.arxiv_2609_25106.dilcher_integral_two_ne_fib_two`), while Stewart's formula holds
  with $(1 + x\sqrt{5})^{n-1}$ (`Papers.arxiv_2609_25106.fib_eq_stewart_integral`). All main
  definitions, theorems, and proofs in Sections 1–3 are unaffected.
-/

@[expose] public section

open Complex Metric Polynomial
open scoped BigOperators Real

namespace Papers.arxiv_2609_25106

/-- Identification of the `k = 2` dominant root with the classical golden ratio
$\phi = \frac{1 + \sqrt{5}}{2}$. -/
theorem dominantRoot_two_eq_goldenRatio : dominantRoot 2 = Real.goldenRatio := by
  rw [dominantRoot_def, Real.inv_geomSumRoot_two]

private lemma intervalIntegral_add_mul_sqrt5_pow {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    ∫ x in (-1 : ℝ)..1, (a + x * √5) ^ (n - 1) =
      ((a + √5) ^ n - (a - √5) ^ n) / ((n : ℝ) * √5) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsqrt5_ne : √5 ≠ 0 := by positivity
  have hden_ne : (n : ℝ) * √5 ≠ 0 := mul_ne_zero hn_ne hsqrt5_ne
  let F : ℝ → ℝ := fun x ↦ (a + x * √5) ^ n / ((n : ℝ) * √5)
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F ((a + x * √5) ^ (n - 1)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ a + t * √5) √5 x := by
      simpa using ((hasDerivAt_id x).mul_const √5).const_add a
    have h2 : HasDerivAt (fun t : ℝ ↦ (a + t * √5) ^ n)
        ((n : ℝ) * (a + x * √5) ^ (n - 1) * √5) x :=
      (hasDerivAt_pow n (a + x * √5)).comp x h1
    have h3 : HasDerivAt F (((n : ℝ) * (a + x * √5) ^ (n - 1) * √5) / ((n : ℝ) * √5)) x :=
      h2.div_const ((n : ℝ) * √5)
    have hval :
        ((n : ℝ) * (a + x * √5) ^ (n - 1) * √5) / ((n : ℝ) * √5) =
          (a + x * √5) ^ (n - 1) := by
      field_simp
    rwa [hval] at h3
  have hint :
      IntervalIntegrable (fun x : ℝ ↦ (a + x * √5) ^ (n - 1)) MeasureTheory.volume (-1) 1 := by
    have hcont : Continuous (fun x : ℝ ↦ (a + x * √5) ^ (n - 1)) := by fun_prop
    exact hcont.intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hp1 : a + 1 * √5 = a + √5 := by ring
  have hm1 : a + -1 * √5 = a - √5 := by ring
  rw [hp1, hm1, sub_div]

/-- Dilcher's real integral representation for even Fibonacci numbers: for every $n \ge 1$,
$$F_{2n} = \frac{n}{2^n} \int_{-1}^1 (3 + x\sqrt{5})^{n-1}\,dx.$$ -/
theorem fib_even_eq_dilcher_integral {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib (2 * n) : ℝ) =
      ((n : ℝ) / (2 : ℝ) ^ n) * ∫ x in (-1 : ℝ)..1, (3 + x * √5) ^ (n - 1) := by
  rw [intervalIntegral_add_mul_sqrt5_pow hn 3, Real.coe_fib_eq]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsqrt5_ne : √5 ≠ 0 := by positivity
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_sq : (3 + √5) / 2 = Real.goldenRatio ^ 2 := by
    rw [Real.goldenRatio]
    nlinarith
  have hpsi_sq : (3 - √5) / 2 = Real.goldenConj ^ 2 := by
    rw [Real.goldenConj]
    nlinarith
  have hpow1 : (3 + √5) ^ n / (2 : ℝ) ^ n = Real.goldenRatio ^ (2 * n) := by
    rw [← div_pow, hphi_sq, ← pow_mul]
  have hpow2 : (3 - √5) ^ n / (2 : ℝ) ^ n = Real.goldenConj ^ (2 * n) := by
    rw [← div_pow, hpsi_sq, ← pow_mul]
  calc
    (Real.goldenRatio ^ (2 * n) - Real.goldenConj ^ (2 * n)) / √5
        = ((3 + √5) ^ n / (2 : ℝ) ^ n - (3 - √5) ^ n / (2 : ℝ) ^ n) / √5 := by
          rw [hpow1, hpow2]
    _ = ((n : ℝ) / (2 : ℝ) ^ n) * (((3 + √5) ^ n - (3 - √5) ^ n) / ((n : ℝ) * √5)) := by
          field_simp

/-- Stewart's real integral representation for Fibonacci numbers: for every $n \ge 1$,
$$F_n = \frac{n}{2^n} \int_{-1}^1 (1 + x\sqrt{5})^{n-1}\,dx.$$ -/
theorem fib_eq_stewart_integral {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℝ) =
      ((n : ℝ) / (2 : ℝ) ^ n) * ∫ x in (-1 : ℝ)..1, (1 + x * √5) ^ (n - 1) := by
  rw [intervalIntegral_add_mul_sqrt5_pow hn 1, Real.coe_fib_eq]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsqrt5_ne : √5 ≠ 0 := by positivity
  have hpow1 : (1 + √5) ^ n / (2 : ℝ) ^ n = Real.goldenRatio ^ n := by
    rw [← div_pow]
  have hpow2 : (1 - √5) ^ n / (2 : ℝ) ^ n = Real.goldenConj ^ n := by
    rw [← div_pow]
  calc
    (Real.goldenRatio ^ n - Real.goldenConj ^ n) / √5
        = ((1 + √5) ^ n / (2 : ℝ) ^ n - (1 - √5) ^ n / (2 : ℝ) ^ n) / √5 := by
          rw [hpow1, hpow2]
    _ = ((n : ℝ) / (2 : ℝ) ^ n) * (((1 + √5) ^ n - (1 - √5) ^ n) / ((n : ℝ) * √5)) := by
          field_simp

/-- Counterexample at $n = 2$ to repeating Dilcher's integrand $(3 + x\sqrt{5})^{n-1}$ in
Stewart's formula for $F_n$: the integral evaluates to $F_4 = 3 \ne 1 = F_2$. -/
theorem dilcher_integral_two_ne_fib_two :
    ((2 : ℝ) / (2 : ℝ) ^ 2) * ∫ x in (-1 : ℝ)..1, (3 + x * √5) ^ (2 - 1) ≠
      (Nat.fib 2 : ℝ) := by
  have hd : (Nat.fib 4 : ℝ) =
      ((2 : ℝ) / (2 : ℝ) ^ 2) * ∫ x in (-1 : ℝ)..1, (3 + x * √5) ^ (2 - 1) := by
    simpa using fib_even_eq_dilcher_integral (by omega : 1 ≤ 2)
  rw [← hd]
  norm_num

private lemma iteratedDeriv_one_sub_mul_inv (n : ℕ) (c : ℂ) :
    ∀ z : ℂ, 1 - c * z ≠ 0 →
      iteratedDeriv n (fun w : ℂ ↦ (1 - c * w)⁻¹) z =
        (n.factorial : ℂ) * c ^ n * (1 - c * z)⁻¹ ^ (n + 1) := by
  induction n with
  | zero =>
    intro z _
    simp
  | succ n ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : (fun w : ℂ ↦ iteratedDeriv n (fun t : ℂ ↦ (1 - c * t)⁻¹) w) =ᶠ[nhds z]
        fun w : ℂ ↦ (n.factorial : ℂ) * c ^ n * (1 - c * w)⁻¹ ^ (n + 1) := by
      have hopen : IsOpen {w : ℂ | 1 - c * w ≠ 0} :=
        isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
      exact Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) fun w hw ↦ ih w hw
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) z := by
      simpa using ((hasDerivAt_id z).const_mul c).const_sub (1 : ℂ)
    have hd2 : HasDerivAt (fun w : ℂ ↦ (1 - c * w)⁻¹) (-(-c) / (1 - c * z) ^ 2) z :=
      hd1.inv hz
    have hd3 : HasDerivAt (fun w : ℂ ↦ (1 - c * w)⁻¹ ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (1 - c * z)⁻¹ ^ n * (-(-c) / (1 - c * z) ^ 2)) z :=
      hd2.pow (n + 1)
    have hd4 : HasDerivAt (fun w : ℂ ↦ (n.factorial : ℂ) * c ^ n * (1 - c * w)⁻¹ ^ (n + 1))
        ((n.factorial : ℂ) * c ^ n *
          (((n + 1 : ℕ) : ℂ) * (1 - c * z)⁻¹ ^ n * (-(-c) / (1 - c * z) ^ 2))) z :=
      hd3.const_mul _
    rw [hd4.deriv, Nat.factorial_succ]
    push_cast
    have hinv_sq : (1 - c * z)⁻¹ ^ 2 = ((1 - c * z) ^ 2)⁻¹ := inv_pow (1 - c * z) 2
    calc
      ((n.factorial : ℂ) * c ^ n) *
          (((n + 1 : ℂ) * (1 - c * z)⁻¹ ^ n) * (-(-c) / (1 - c * z) ^ 2))
          = ((n + 1 : ℂ) * (n.factorial : ℂ)) * (c ^ n * c) *
              ((1 - c * z)⁻¹ ^ n * ((1 - c * z) ^ 2)⁻¹) := by
            rw [div_eq_mul_inv]
            ring
      _ = ((n + 1 : ℂ) * (n.factorial : ℂ)) * (c ^ n * c) *
            ((1 - c * z)⁻¹ ^ n * (1 - c * z)⁻¹ ^ 2) := by
            rw [hinv_sq]
      _ = ((n + 1 : ℂ) * (n.factorial : ℂ)) * (c ^ n * c) * (1 - c * z)⁻¹ ^ (n + 1 + 1) := by
            rw [← pow_add]

private lemma iteratedDeriv_linear_comb_inv (n : ℕ) (k α β : ℂ) :
    ∀ z : ℂ, 1 - α * z ≠ 0 → 1 - β * z ≠ 0 →
      iteratedDeriv n (fun w : ℂ ↦ k * ((1 - α * w)⁻¹ - (1 - β * w)⁻¹)) z =
        k * (iteratedDeriv n (fun w : ℂ ↦ (1 - α * w)⁻¹) z -
          iteratedDeriv n (fun w : ℂ ↦ (1 - β * w)⁻¹) z) := by
  induction n with
  | zero =>
    intro z _ _
    simp
  | succ n ih =>
    intro z hα hβ
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    have hopen : IsOpen {w : ℂ | 1 - α * w ≠ 0 ∧ 1 - β * w ≠ 0} :=
      (isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))).inter
        (isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id)))
    have hev :
        (fun w : ℂ ↦ iteratedDeriv n (fun t : ℂ ↦ k * ((1 - α * t)⁻¹ - (1 - β * t)⁻¹)) w) =ᶠ[nhds z]
          fun w : ℂ ↦ k * (iteratedDeriv n (fun t : ℂ ↦ (1 - α * t)⁻¹) w -
            iteratedDeriv n (fun t : ℂ ↦ (1 - β * t)⁻¹) w) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨hα, hβ⟩) fun w hw ↦ ih w hw.1 hw.2
    rw [hev.deriv_eq]
    have hopenα : IsOpen {w : ℂ | 1 - α * w ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
    have hopenβ : IsOpen {w : ℂ | 1 - β * w ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
    have hevα :
        (fun w : ℂ ↦ iteratedDeriv n (fun t : ℂ ↦ (1 - α * t)⁻¹) w) =ᶠ[nhds z]
          fun w : ℂ ↦ (n.factorial : ℂ) * α ^ n * (1 - α * w)⁻¹ ^ (n + 1) :=
      Filter.eventuallyEq_of_mem (hopenα.mem_nhds hα) fun w hw ↦
        iteratedDeriv_one_sub_mul_inv n α w hw
    have hevβ :
        (fun w : ℂ ↦ iteratedDeriv n (fun t : ℂ ↦ (1 - β * t)⁻¹) w) =ᶠ[nhds z]
          fun w : ℂ ↦ (n.factorial : ℂ) * β ^ n * (1 - β * w)⁻¹ ^ (n + 1) :=
      Filter.eventuallyEq_of_mem (hopenβ.mem_nhds hβ) fun w hw ↦
        iteratedDeriv_one_sub_mul_inv n β w hw
    have hdα :
        DifferentiableAt ℂ (fun w : ℂ ↦ iteratedDeriv n (fun t : ℂ ↦ (1 - α * t)⁻¹) w) z := by
      refine hevα.differentiableAt_iff.mpr ?_
      have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - α * w)⁻¹) z :=
        ((differentiableAt_id.const_mul α).const_sub (1 : ℂ)).inv hα
      exact (hd1.pow (n + 1)).const_mul _
    have hdβ :
        DifferentiableAt ℂ (fun w : ℂ ↦ iteratedDeriv n (fun t : ℂ ↦ (1 - β * t)⁻¹) w) z := by
      refine hevβ.differentiableAt_iff.mpr ?_
      have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - β * w)⁻¹) z :=
        ((differentiableAt_id.const_mul β).const_sub (1 : ℂ)).inv hβ
      exact (hd1.pow (n + 1)).const_mul _
    have h1 :
        HasDerivAt
          (fun w : ℂ ↦ iteratedDeriv n (fun t : ℂ ↦ (1 - α * t)⁻¹) w -
            iteratedDeriv n (fun t : ℂ ↦ (1 - β * t)⁻¹) w)
          (deriv (fun w : ℂ ↦ iteratedDeriv n (fun t : ℂ ↦ (1 - α * t)⁻¹) w) z -
            deriv (fun w : ℂ ↦ iteratedDeriv n (fun t : ℂ ↦ (1 - β * t)⁻¹) w) z) z :=
      hdα.hasDerivAt.sub hdβ.hasDerivAt
    exact (h1.const_mul k).deriv

/-- Generating-function derivative and small-circle Cauchy integral formula for Fibonacci numbers:
for every $n \in \mathbb{N}$ and every radius $0 < r < \frac{\sqrt{5} - 1}{2}$,
$$n! \cdot F_n = \left[\frac{d^n}{dz^n}\left(\frac{z}{1 - z - z^2}\right)\right]_{z=0}
  = \frac{n!}{2\pi i} \oint_{|z| = r} \frac{z^{-n}}{1 - z - z^2}\,dz.$$ -/
theorem fib_mul_factorial_eq_iteratedDeriv (n : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hr : r < (√5 - 1) / 2) :
    (n.factorial : ℂ) * (Nat.fib n : ℂ) =
      iteratedDeriv n (fun z : ℂ ↦ z / (1 - z - z ^ 2)) 0 ∧
      iteratedDeriv n (fun z : ℂ ↦ z / (1 - z - z ^ 2)) 0 =
        (n.factorial : ℂ) * ((2 * Real.pi * I)⁻¹ * ∮ z in C(0, r), z⁻¹ ^ n / (1 - z - z ^ 2)) := by
  let α : ℂ := (Real.goldenRatio : ℂ)
  let β : ℂ := (Real.goldenConj : ℂ)
  have hsqrt5_pos : (0 : ℝ) < √5 := by positivity
  have hsqrt5_ne : (√5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt5_pos.ne'
  have hsum : α + β = 1 := by
    dsimp [α, β]
    exact_mod_cast Real.goldenRatio_add_goldenConj
  have hmul : α * β = -1 := by
    dsimp [α, β]
    exact_mod_cast Real.goldenRatio_mul_goldenConj
  have hsub : α - β = (√5 : ℂ) := by
    dsimp [α, β]
    exact_mod_cast Real.goldenRatio_sub_goldenConj
  have hdenom_fac : ∀ z : ℂ, 1 - z - z ^ 2 = (1 - α * z) * (1 - β * z) := by
    intro z
    linear_combination z * hsum - z ^ 2 * hmul
  have hα_norm : ‖α‖ = Real.goldenRatio := by
    rw [Complex.norm_real, Real.norm_of_nonneg Real.goldenRatio_pos.le]
  have hβ_norm : ‖β‖ = (√5 - 1) / 2 := by
    have hneg : Real.goldenConj ≤ 0 := by
      rw [Real.goldenConj]
      have h2 : (2 : ℝ) < √5 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      linarith
    rw [Complex.norm_real, Real.norm_of_nonpos hneg, Real.goldenConj]
    ring
  have hφ_inv : Real.goldenRatio * ((√5 - 1) / 2) = 1 := by
    rw [Real.goldenRatio]
    have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hhalf_lt1 : (√5 - 1) / 2 < 1 := by
    nlinarith [Real.one_lt_goldenRatio]
  have hball_ne : ∀ z ∈ closedBall (0 : ℂ) r,
      1 - α * z ≠ 0 ∧ 1 - β * z ≠ 0 ∧ 1 - z - z ^ 2 ≠ 0 := by
    intro z hz
    have hzn : ‖z‖ ≤ r := by simpa [mem_closedBall_zero_iff] using hz
    have hαz : ‖α * z‖ < 1 := by
      rw [norm_mul, hα_norm]
      have hle : Real.goldenRatio * ‖z‖ ≤ Real.goldenRatio * r :=
        mul_le_mul_of_nonneg_left hzn Real.goldenRatio_pos.le
      have hlt : Real.goldenRatio * r < Real.goldenRatio * ((√5 - 1) / 2) :=
        mul_lt_mul_of_pos_left hr Real.goldenRatio_pos
      linarith
    have hβz : ‖β * z‖ < 1 := by
      rw [norm_mul, hβ_norm]
      have hnonneg : 0 ≤ (√5 - 1) / 2 := by linarith
      have hle : (√5 - 1) / 2 * ‖z‖ ≤ (√5 - 1) / 2 * r :=
        mul_le_mul_of_nonneg_left hzn hnonneg
      have hlt : (√5 - 1) / 2 * r ≤ 1 * r :=
        mul_le_mul_of_nonneg_right hhalf_lt1.le hr0.le
      linarith
    have h1 : 1 - α * z ≠ 0 := by
      intro h0
      have : α * z = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at hαz
      exact lt_irrefl 1 hαz
    have h2 : 1 - β * z ≠ 0 := by
      intro h0
      have : β * z = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at hβz
      exact lt_irrefl 1 hβz
    refine ⟨h1, h2, ?_⟩
    rw [hdenom_fac]
    exact mul_ne_zero h1 h2
  have hpart : ∀ z ∈ closedBall (0 : ℂ) r,
      z / (1 - z - z ^ 2) = (√5 : ℂ)⁻¹ * ((1 - α * z)⁻¹ - (1 - β * z)⁻¹) := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hball_ne z hz
    rw [hdenom_fac] at h3
    rw [hdenom_fac, div_eq_iff h3]
    have hdiff_z : (1 - β * z) - (1 - α * z) = (√5 : ℂ) * z := by
      linear_combination z * hsub
    have hprod_inv :
        ((1 - α * z) * (1 - β * z)) * ((1 - α * z)⁻¹ - (1 - β * z)⁻¹) =
          (1 - β * z) - (1 - α * z) := by
      rw [mul_sub]
      have h1' : (1 - α * z) * (1 - β * z) * (1 - α * z)⁻¹ = 1 - β * z := by
        calc
          (1 - α * z) * (1 - β * z) * (1 - α * z)⁻¹
              = ((1 - α * z) * (1 - α * z)⁻¹) * (1 - β * z) := by ring
          _ = 1 * (1 - β * z) := by rw [mul_inv_cancel₀ h1]
          _ = 1 - β * z := one_mul _
      have h2' : (1 - α * z) * (1 - β * z) * (1 - β * z)⁻¹ = 1 - α * z := by
        calc
          (1 - α * z) * (1 - β * z) * (1 - β * z)⁻¹
              = (1 - α * z) * ((1 - β * z) * (1 - β * z)⁻¹) := by ring
          _ = (1 - α * z) * 1 := by rw [mul_inv_cancel₀ h2]
          _ = 1 - α * z := mul_one _
      rw [h1', h2']
    calc
      z = (√5 : ℂ)⁻¹ * ((√5 : ℂ) * z) := by
            rw [← mul_assoc, inv_mul_cancel₀ hsqrt5_ne, one_mul]
      _ = (√5 : ℂ)⁻¹ * ((1 - β * z) - (1 - α * z)) := by rw [hdiff_z]
      _ = (√5 : ℂ)⁻¹ * (((1 - α * z) * (1 - β * z)) * ((1 - α * z)⁻¹ - (1 - β * z)⁻¹)) := by
            rw [hprod_inv]
      _ = (√5 : ℂ)⁻¹ * ((1 - α * z)⁻¹ - (1 - β * z)⁻¹) * ((1 - α * z) * (1 - β * z)) := by ring
  have hderiv_eq :
      iteratedDeriv n (fun z : ℂ ↦ z / (1 - z - z ^ 2)) 0 =
        (n.factorial : ℂ) * (Nat.fib n : ℂ) := by
    have hev : (fun z : ℂ ↦ z / (1 - z - z ^ 2)) =ᶠ[nhds 0]
        fun z : ℂ ↦ (√5 : ℂ)⁻¹ * ((1 - α * z)⁻¹ - (1 - β * z)⁻¹) :=
      Filter.eventuallyEq_of_mem (closedBall_mem_nhds 0 hr0) fun z hz ↦ hpart z hz
    rw [hev.iteratedDeriv_eq,
      iteratedDeriv_linear_comb_inv n (√5 : ℂ)⁻¹ α β 0 (by simp) (by simp),
      iteratedDeriv_one_sub_mul_inv n α 0 (by simp),
      iteratedDeriv_one_sub_mul_inv n β 0 (by simp)]
    simp only [mul_zero, sub_zero, inv_one, one_pow, mul_one]
    have hfib : (Nat.fib n : ℂ) = (α ^ n - β ^ n) / (√5 : ℂ) := by
      dsimp [α, β]
      exact_mod_cast Real.coe_fib_eq n
    rw [hfib, div_eq_inv_mul]
    ring
  refine ⟨hderiv_eq.symm, ?_⟩
  have hdiff_ball : DifferentiableOn ℂ (fun z : ℂ ↦ z / (1 - z - z ^ 2)) (closedBall 0 r) := by
    intro z hz
    obtain ⟨_, _, h3⟩ := hball_ne z hz
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ w / (1 - w - w ^ 2)) z := by
      fun_prop (disch := exact h3)
    exact hd.differentiableWithinAt
  have hcauchy := hdiff_ball.circleIntegral_one_div_sub_center_pow_smul hr0 n
  have hcongr :
      (∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • (z / (1 - z - z ^ 2))) =
        ∮ z in C(0, r), z⁻¹ ^ n / (1 - z - z ^ 2) := by
    refine circleIntegral.integral_congr hr0.le fun z hz ↦ ?_
    have hzn : ‖z‖ = r := by simpa [mem_sphere_iff_norm] using hz
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hzn
      linarith
    simp only [sub_zero, smul_eq_mul, one_div]
    rw [pow_succ', mul_inv, inv_pow]
    field_simp
  rw [hcongr] at hcauchy
  simp only [smul_eq_mul] at hcauchy
  have h2pi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    iteratedDeriv n (fun z : ℂ ↦ z / (1 - z - z ^ 2)) 0
        = (n.factorial : ℂ) * ((2 * Real.pi * I)⁻¹ *
            ((2 * Real.pi * I / n.factorial) *
              iteratedDeriv n (fun z : ℂ ↦ z / (1 - z - z ^ 2)) 0)) := by
          field_simp
    _ = (n.factorial : ℂ) *
          ((2 * Real.pi * I)⁻¹ * ∮ z in C(0, r), z⁻¹ ^ n / (1 - z - z ^ 2)) := by
          rw [← hcauchy]

/-- Classical Fibonacci contour integral over $|z| = R$:
$$\frac{1}{2\pi i} \oint_{|z| = R} \frac{z^n}{z^2 - z - 1}\,dz.$$ -/
noncomputable def fibIntegral (n : ℕ) (R : ℝ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∮ z in C(0, R), z ^ n / (z ^ 2 - z - 1)

/-- Definitional unfolding of `fibIntegral`. -/
theorem fibIntegral_def (n : ℕ) (R : ℝ) :
    fibIntegral n R = (2 * Real.pi * I)⁻¹ * ∮ z in C(0, R), z ^ n / (z ^ 2 - z - 1) :=
  rfl

/-- Agreement between `fibIntegral n R` and `generalizedFibIntegral 2 n R` for every `n : ℕ` and
`R : ℝ`. -/
theorem fibIntegral_eq_generalizedFibIntegral (n : ℕ) (R : ℝ) :
    fibIntegral n R = generalizedFibIntegral 2 n R := by
  rw [fibIntegral_def, generalizedFibIntegral_def]
  have heval : ∀ z : ℂ, (charPoly 2).eval z = z ^ 2 - z - 1 := by
    intro z
    rw [charPoly_two]
    simp
  simp_rw [heval]

/-- For every real radius `R > (1 + √5) / 2`, the classical contour integral `fibIntegral n R`
equals `(Nat.fib n : ℂ)`. -/
theorem fibIntegral_eq_fib (n : ℕ) {R : ℝ} (hR : (1 + √5) / 2 < R) :
    fibIntegral n R = (Nat.fib n : ℂ) := by
  have hdom : dominantRoot 2 < R := by
    rw [dominantRoot_two_eq_goldenRatio, Real.goldenRatio]
    exact hR
  rw [fibIntegral_eq_generalizedFibIntegral,
    generalizedFibIntegral_eq_generalizedFib (by omega) n hdom, generalizedFib_two_eq_fib]

/-- Base value $F_0 = \frac{1}{2\pi i} \oint_{|z| = R} \frac{dz}{z^2 - z - 1} = 0$ for
$R > \frac{1 + \sqrt{5}}{2}$. -/
theorem fibIntegral_zero {R : ℝ} (hR : (1 + √5) / 2 < R) :
    fibIntegral 0 R = 0 := by
  rw [fibIntegral_eq_fib 0 hR, Nat.fib_zero, Nat.cast_zero]

/-- Base value $F_1 = \frac{1}{2\pi i} \oint_{|z| = R} \frac{z}{z^2 - z - 1}\,dz = 1$ for
$R > \frac{1 + \sqrt{5}}{2}$. -/
theorem fibIntegral_one {R : ℝ} (hR : (1 + √5) / 2 < R) :
    fibIntegral 1 R = 1 := by
  rw [fibIntegral_eq_fib 1 hR, Nat.fib_one, Nat.cast_one]

/-- Two-step Fibonacci contour recurrence: for $n \ge 2$ and $R > \frac{1 + \sqrt{5}}{2}$,
`fibIntegral n R = fibIntegral (n - 1) R + fibIntegral (n - 2) R`. -/
theorem fibIntegral_rec {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : (1 + √5) / 2 < R) :
    fibIntegral n R = fibIntegral (n - 1) R + fibIntegral (n - 2) R := by
  have hdom : dominantRoot 2 < R := by
    rw [dominantRoot_two_eq_goldenRatio, Real.goldenRatio]
    exact hR
  simp only [fibIntegral_eq_generalizedFibIntegral]
  rw [generalizedFibIntegral_rec (by omega : 2 ≤ 2) hn hdom]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]

/-- Simple-pole residue evaluation on $|z| = R$ for `P(z) / ∏_{i} (z - r_i)` when `r : Fin m → ℂ`
is injective and every node `r i` lies strictly inside `ball 0 R`. -/
private lemma circleIntegral_div_prod_fin_eq_sum {m : ℕ} {R : ℝ} (hR : 0 < R) (P : ℂ[X])
    (r : Fin m → ℂ) (hinj : Function.Injective r) (hr_ball : ∀ i : Fin m, ‖r i‖ < R) :
    (2 * Real.pi * I)⁻¹ *
        (∮ z in C(0, R), P.eval z / (∏ i : Fin m, (z - r i))) =
      ∑ i : Fin m, P.eval (r i) / ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
  classical
  let s : Finset ℂ := Finset.univ.image r
  let Q : ℂ[X] := ∏ i : Fin m, (X - C (r i))
  have hQ_eval : ∀ z : ℂ, Q.eval z = ∏ i : Fin m, (z - r i) := by
    intro z
    simp [Q, eval_prod]
  simp_rw [← hQ_eval]
  set f : ℂ → ℂ := fun z ↦ P.eval z / Q.eval z
  have hf_mero : MeromorphicOn f (closedBall 0 R) := by
    have hnum : MeromorphicOn (fun z ↦ P.eval z) (closedBall 0 R) :=
      fun z _ ↦ ((AnalyticOnNhd.eval_polynomial P) z (Set.mem_univ _)).meromorphicAt
    have hden : MeromorphicOn (fun z ↦ Q.eval z) (closedBall 0 R) :=
      fun z _ ↦ ((AnalyticOnNhd.eval_polynomial Q) z (Set.mem_univ _)).meromorphicAt
    exact hnum.div hden
  have hs_sub : (s : Set ℂ) ⊆ ball 0 R := by
    intro a ha
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨i, _, rfl⟩
    rw [mem_ball_zero_iff]
    exact hr_ball i
  have hsupp : ∀ z ∈ closedBall 0 R, meromorphicOrderAt f z < 0 → z ∈ s := by
    intro z _ hneg
    by_contra hzs
    have hQz : Q.eval z ≠ 0 := by
      rw [hQ_eval]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr fun hzi ↦ ?_
      exact hzs (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hzi.symm⟩)
    have hAn : AnalyticAt ℂ f z :=
      ((AnalyticOnNhd.eval_polynomial P) z (Set.mem_univ _)).div
        ((AnalyticOnNhd.eval_polynomial Q) z (Set.mem_univ _)) hQz
    exact not_le_of_gt hneg hAn.meromorphicOrderAt_nonneg
  have hres :=
    TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR s hf_mero hs_sub
      hsupp
  rw [hres]
  have h2pi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul,
    Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hg_an : AnalyticAt ℂ (fun z ↦ P.eval z) (r i) :=
    (AnalyticOnNhd.eval_polynomial P) (r i) (Set.mem_univ _)
  have hh_an : AnalyticAt ℂ (fun z ↦ Q.eval z) (r i) :=
    (AnalyticOnNhd.eval_polynomial Q) (r i) (Set.mem_univ _)
  have hh0 : Q.eval (r i) = 0 := by
    rw [hQ_eval]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hQ_deriv : Q.derivative.eval (r i) = ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
    dsimp [Q]
    rw [derivative_prod_finset, eval_finsetSum, Finset.sum_eq_single i]
    · simp [eval_prod]
    · intro b _ hbi
      rw [eval_mul, eval_prod]
      have hzero : ∏ j ∈ Finset.univ.erase b, (r i - r j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hbi.symm, Finset.mem_univ i⟩) (sub_self _)
      simp [hzero]
    · intro hi'
      exact (hi' (Finset.mem_univ i)).elim
  have hderiv_eq : deriv (fun z ↦ Q.eval z) (r i) = Q.derivative.eval (r i) := Polynomial.deriv Q
  have hh' : deriv (fun z ↦ Q.eval z) (r i) ≠ 0 := by
    rw [hderiv_eq, hQ_deriv]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun heq ↦ (Finset.ne_of_mem_erase hj).symm (hinj heq)
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg_an hh_an hh0 hh', hderiv_eq, hQ_deriv]

/-- Algebraic properties of $\alpha = \phi = \frac{1 + \sqrt{5}}{2}$ and
$\beta = \psi = \frac{1 - \sqrt{5}}{2}$ in $\mathbb{C}$. -/
private lemma golden_roots_props :
    let α : ℂ := (Real.goldenRatio : ℂ)
    let β : ℂ := (Real.goldenConj : ℂ)
    α ≠ β ∧ α ≠ 1 ∧ β ≠ 1 ∧ α ≠ -1 ∧ β ≠ -1 ∧
      α ^ 2 - 1 = α ∧ β ^ 2 - 1 = β ∧
      α + β = 1 ∧ α * β = -1 ∧
      ∀ z : ℂ, z ^ 2 - z - 1 = (z - α) * (z - β) := by
  dsimp only
  have hsub_real : Real.goldenRatio - Real.goldenConj = √5 := Real.goldenRatio_sub_goldenConj
  have hsqrt5_gt2 : (2 : ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hφ_gt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hψ_bounds : -1 < Real.goldenConj ∧ Real.goldenConj < 0 := by
    rw [Real.goldenConj]
    have hsqrt5_lt3 : √5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    constructor <;> linarith
  have hne : (Real.goldenRatio : ℂ) ≠ (Real.goldenConj : ℂ) := by
    intro h
    have hr : Real.goldenRatio = Real.goldenConj := Complex.ofReal_injective h
    linarith
  have hα1 : (Real.goldenRatio : ℂ) ≠ 1 := by
    intro h
    have hr : Real.goldenRatio = 1 := by exact_mod_cast h
    linarith
  have hβ1 : (Real.goldenConj : ℂ) ≠ 1 := by
    intro h
    have hr : Real.goldenConj = 1 := by exact_mod_cast h
    linarith
  have hαm1 : (Real.goldenRatio : ℂ) ≠ -1 := by
    intro h
    have hr : Real.goldenRatio = -1 := by exact_mod_cast h
    linarith
  have hβm1 : (Real.goldenConj : ℂ) ≠ -1 := by
    intro h
    have hr : Real.goldenConj = -1 := by exact_mod_cast h
    linarith
  have hα_sq : (Real.goldenRatio : ℂ) ^ 2 - 1 = (Real.goldenRatio : ℂ) := by
    have hr : Real.goldenRatio ^ 2 - 1 = Real.goldenRatio := by linarith [Real.goldenRatio_sq]
    exact_mod_cast hr
  have hβ_sq : (Real.goldenConj : ℂ) ^ 2 - 1 = (Real.goldenConj : ℂ) := by
    have hr : Real.goldenConj ^ 2 - 1 = Real.goldenConj := by
      rw [Real.goldenConj]
      have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    exact_mod_cast hr
  have hsum : (Real.goldenRatio : ℂ) + (Real.goldenConj : ℂ) = 1 := by
    exact_mod_cast Real.goldenRatio_add_goldenConj
  have hmul : (Real.goldenRatio : ℂ) * (Real.goldenConj : ℂ) = -1 := by
    exact_mod_cast Real.goldenRatio_mul_goldenConj
  refine ⟨hne, hα1, hβ1, hαm1, hβm1, hα_sq, hβ_sq, hsum, hmul, fun z ↦ ?_⟩
  linear_combination z * hsum - hmul

/-- Helper: both golden-ratio roots $\alpha, \beta$ and $\pm 1$ lie strictly inside `ball 0 R`
whenever $R > \frac{1 + \sqrt{5}}{2}$. -/
private lemma golden_roots_norm_lt {R : ℝ} (hR : (1 + √5) / 2 < R) :
    ‖(1 : ℂ)‖ < R ∧ ‖(-1 : ℂ)‖ < R ∧
      ‖(Real.goldenRatio : ℂ)‖ < R ∧ ‖(Real.goldenConj : ℂ)‖ < R := by
  have hφ_eq : (1 + √5) / 2 = Real.goldenRatio := rfl
  have hR_φ : Real.goldenRatio < R := by rwa [← hφ_eq]
  have hR_gt1 : 1 < R := Real.one_lt_goldenRatio.trans hR_φ
  refine ⟨by simpa using hR_gt1, by simpa using hR_gt1, ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos]
    exact hR_φ
  · obtain ⟨hne, _, _, _, _, _, _, _, _, hfac⟩ := golden_roots_props
    have hβ_root : (charPoly 2).IsRoot (Real.goldenConj : ℂ) := by
      rw [IsRoot.def, charPoly_two, eval_sub, eval_sub, eval_pow, eval_X, eval_one,
        hfac (Real.goldenConj : ℂ)]
      ring
    have hne_dom : (Real.goldenConj : ℂ) ≠ (dominantRoot 2 : ℂ) := by
      rw [dominantRoot_two_eq_goldenRatio]
      exact hne.symm
    exact (norm_lt_one_of_isRoot_ne (by omega) hβ_root hne_dom).trans hR_gt1

private lemma fibDenom_ne_zero_on_sphere {R : ℝ} (hR : (1 + √5) / 2 < R) :
    ∀ z ∈ sphere (0 : ℂ) R, z ^ 2 - z - 1 ≠ 0 := by
  intro z hz
  have hzn : ‖z‖ = R := by simpa [mem_sphere_iff_norm] using hz
  have hdom : dominantRoot 2 < ‖z‖ := by
    rw [dominantRoot_two_eq_goldenRatio, Real.goldenRatio, hzn]
    exact hR
  have hev := eval_charPoly_ne_zero_of_dominantRoot_lt (by omega : 2 ≤ 2) hdom
  rwa [charPoly_two, eval_sub, eval_sub, eval_pow, eval_X, eval_one] at hev

private lemma circleIntegrable_fibKernel {R : ℝ} (hR : (1 + √5) / 2 < R) (m : ℕ) :
    CircleIntegrable (fun z : ℂ ↦ z ^ m / (z ^ 2 - z - 1)) 0 R := by
  obtain ⟨h1_lt, _, _, _⟩ := golden_roots_norm_lt hR
  have hR_pos : 0 < R := zero_lt_one.trans (by simpa using h1_lt)
  refine ContinuousOn.circleIntegrable hR_pos.le ?_
  exact ContinuousOn.div (continuous_pow m).continuousOn
    (((continuous_pow 2).sub continuous_id).sub continuous_const).continuousOn
    (fibDenom_ne_zero_on_sphere hR)

private lemma sq_sub_one_ne_zero_on_sphere {R : ℝ} (hR_gt1 : 1 < R) :
    ∀ z ∈ sphere (0 : ℂ) R, z ^ 2 - 1 ≠ 0 := by
  intro z hz h0
  have hzn : ‖z‖ = R := by simpa [mem_sphere_iff_norm] using hz
  have hn2 : ‖z ^ 2‖ = 1 := by rw [sub_eq_zero.mp h0, norm_one]
  rw [norm_pow, hzn] at hn2
  nlinarith

/-- Prefix summation identity for the Fibonacci contour integral: for every $n \in \mathbb{N}$ and
$R > \frac{1 + \sqrt{5}}{2}$,
$$\sum_{j=1}^n F_j = F_{n+2} - 1,$$
proved via contour integration and Cauchy's residue theorem. -/
theorem sum_fibIntegral_Icc_eq_sub_one (n : ℕ) {R : ℝ} (hR : (1 + √5) / 2 < R) :
    ∑ j ∈ Finset.Icc 1 n, fibIntegral j R = fibIntegral (n + 2) R - 1 := by
  classical
  obtain ⟨hne, hα1, hβ1, _, _, hα_sq, hβ_sq, _, _, hfac⟩ := golden_roots_props
  obtain ⟨h1_lt, _, hα_lt, hβ_lt⟩ := golden_roots_norm_lt hR
  set α : ℂ := (Real.goldenRatio : ℂ)
  set β : ℂ := (Real.goldenConj : ℂ)
  have hR_gt1 : 1 < R := by simpa using h1_lt
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
  have hz_denom_ne := fibDenom_ne_zero_on_sphere hR
  have hint := circleIntegrable_fibKernel hR
  suffices hdiff : (∑ j ∈ Finset.Icc 1 n, fibIntegral j R) - fibIntegral (n + 2) R = -1 by
    linear_combination hdiff
  simp only [fibIntegral_def, ← Finset.mul_sum]
  rw [← circleIntegral.integral_fun_sum (f := fun j z ↦ z ^ j / (z ^ 2 - z - 1))
    (fun j _ ↦ hint j), ← mul_sub]
  have hint_sum :
      CircleIntegrable (fun z : ℂ ↦ ∑ j ∈ Finset.Icc 1 n, z ^ j / (z ^ 2 - z - 1)) 0 R :=
    CircleIntegrable.fun_sum (Finset.Icc 1 n) (f := fun j z ↦ z ^ j / (z ^ 2 - z - 1))
      fun j _ ↦ hint j
  rw [← circleIntegral.integral_sub hint_sum (hint (n + 2))]
  have hz1_ne : ∀ z ∈ sphere (0 : ℂ) R, z - 1 ≠ 0 := by
    intro z hz h0
    have hzn : ‖z‖ = R := by simpa [mem_sphere_iff_norm] using hz
    rw [sub_eq_zero.mp h0, norm_one] at hzn
    linarith
  have hcongr :
      (∮ z in C(0, R), ((∑ j ∈ Finset.Icc 1 n, z ^ j / (z ^ 2 - z - 1)) -
          z ^ (n + 2) / (z ^ 2 - z - 1))) =
        ∮ z in C(0, R), (-z ^ (n + 1) / (z - 1) - z / ((z - 1) * (z ^ 2 - z - 1))) := by
    refine circleIntegral.integral_congr hR_pos.le fun z hz ↦ ?_
    have hd1 : z - 1 ≠ 0 := hz1_ne z hz
    have hd2 : z ^ 2 - z - 1 ≠ 0 := hz_denom_ne z hz
    rw [← Finset.sum_div, ← sub_div]
    have hgeom_Icc : (z - 1) * ∑ j ∈ Finset.Icc 1 n, z ^ j = z * (z ^ n - 1) := by
      have hsplit : ∑ j ∈ Finset.Icc 1 n, z ^ j = ∑ k ∈ Finset.range n, z ^ (k + 1) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega)
        · intro a ha b hb hab
          have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
        · intro b hb
          exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hb; omega⟩,
            by omega⟩
        · intro j hj
          have := Finset.mem_Icc.mp hj
          congr 1; omega
      rw [hsplit]
      have hpull : ∑ k ∈ Finset.range n, z ^ (k + 1) = z * ∑ k ∈ Finset.range n, z ^ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ pow_succ' z k
      rw [hpull, ← mul_assoc, mul_comm (z - 1) z, mul_assoc]
      have hg : (z - 1) * ∑ k ∈ Finset.range n, z ^ k = z ^ n - 1 := by
        rw [mul_comm, geom_sum_mul]
      rw [hg]
    have hcomb : -z ^ (n + 1) / (z - 1) - z / ((z - 1) * (z ^ 2 - z - 1)) =
        (-z ^ (n + 1) * (z ^ 2 - z - 1) - z) / ((z - 1) * (z ^ 2 - z - 1)) := by
      rw [div_sub_div _ _ hd1 (mul_ne_zero hd1 hd2),
        div_eq_div_iff (mul_ne_zero hd1 (mul_ne_zero hd1 hd2)) (mul_ne_zero hd1 hd2)]
      ring
    rw [hcomb, div_eq_div_iff hd2 (mul_ne_zero hd1 hd2)]
    linear_combination (z ^ 2 - z - 1) * hgeom_Icc
  rw [hcongr]
  have hintA : CircleIntegrable (fun z : ℂ ↦ -z ^ (n + 1) / (z - 1)) 0 R := by
    refine ContinuousOn.circleIntegrable hR_pos.le ?_
    exact ContinuousOn.div (continuous_pow (n + 1)).neg.continuousOn
      (continuous_id.sub continuous_const).continuousOn hz1_ne
  have hintB : CircleIntegrable (fun z : ℂ ↦ z / ((z - 1) * (z ^ 2 - z - 1))) 0 R := by
    refine ContinuousOn.circleIntegrable hR_pos.le ?_
    exact ContinuousOn.div continuous_id.continuousOn
      ((continuous_id.sub continuous_const).mul
        (((continuous_pow 2).sub continuous_id).sub continuous_const)).continuousOn
      fun z hz ↦ mul_ne_zero (hz1_ne z hz) (hz_denom_ne z hz)
  rw [circleIntegral.integral_sub hintA hintB, mul_sub]
  have hIntA :
      (2 * Real.pi * I)⁻¹ * (∮ z in C(0, R), -z ^ (n + 1) / (z - 1)) = -1 := by
    let r1 : Fin 1 → ℂ := fun _ ↦ 1
    have hinj1 : Function.Injective r1 := fun i j _ ↦ Subsingleton.elim i j
    have hball1 : ∀ i : Fin 1, ‖r1 i‖ < R := fun _ ↦ h1_lt
    have h1 := circleIntegral_div_prod_fin_eq_sum hR_pos (-X ^ (n + 1)) r1 hinj1 hball1
    have hcongr1 :
        (∮ z in C(0, R), (-X ^ (n + 1) : ℂ[X]).eval z / ∏ i : Fin 1, (z - r1 i)) =
          ∮ z in C(0, R), -z ^ (n + 1) / (z - 1) := by
      refine circleIntegral.integral_congr hR_pos.le fun z _ ↦ ?_
      simp [r1]
    rw [hcongr1] at h1
    rw [h1, Fin.sum_univ_one]
    have he0 : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
    rw [he0, Finset.prod_empty]
    simp [r1]
  have hIntB :
      (2 * Real.pi * I)⁻¹ * (∮ z in C(0, R), z / ((z - 1) * (z ^ 2 - z - 1))) = 0 := by
    let r3 : Fin 3 → ℂ := fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then α else β
    have hinj3 : Function.Injective r3 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [r3] at hij
      · rfl
      · exact (hα1.symm hij).elim
      · exact (hβ1.symm hij).elim
      · exact (hα1 hij).elim
      · rfl
      · exact (hne hij).elim
      · exact (hβ1 hij).elim
      · exact (hne hij.symm).elim
      · rfl
    have hball3 : ∀ i : Fin 3, ‖r3 i‖ < R := by
      intro i; fin_cases i
      · exact h1_lt
      · exact hα_lt
      · exact hβ_lt
    have h2 := circleIntegral_div_prod_fin_eq_sum hR_pos X r3 hinj3 hball3
    have hcongr3 :
        (∮ z in C(0, R), (X : ℂ[X]).eval z / ∏ i : Fin 3, (z - r3 i)) =
          ∮ z in C(0, R), z / ((z - 1) * (z ^ 2 - z - 1)) := by
      refine circleIntegral.integral_congr hR_pos.le fun z _ ↦ ?_
      rw [Fin.prod_univ_three]
      dsimp [r3]
      rw [eval_X, mul_assoc, ← hfac z]
    rw [hcongr3] at h2
    rw [h2, Fin.sum_univ_three]
    have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [he0, he1, he2, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
      Finset.prod_pair (by decide)]
    simp only [eval_X]
    dsimp [r3]
    have h_one : (1 : ℂ) / ((1 - α) * (1 - β)) = -1 := by
      have hp : (1 - α) * (1 - β) = -1 := by linear_combination -hfac 1
      rw [hp]; norm_num
    have h_α' : α / ((α - 1) * (α - β)) = (α + 1) / (α - β) := by
      have hp : (α - 1) * (α + 1) = α := by linear_combination hα_sq
      have hd1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
      have hd2 : α - β ≠ 0 := sub_ne_zero.mpr hne
      rw [div_eq_div_iff (mul_ne_zero hd1 hd2) hd2]
      linear_combination -(α - β) * hp
    have h_β' : β / ((β - 1) * (β - α)) = -((β + 1) / (α - β)) := by
      have hp : (β - 1) * (β + 1) = β := by linear_combination hβ_sq
      have hd1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
      have hd2 : β - α ≠ 0 := sub_ne_zero.mpr hne.symm
      have hd3 : α - β ≠ 0 := sub_ne_zero.mpr hne
      rw [← neg_div, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
      linear_combination -(α - β) * hp
    rw [h_one, h_α', h_β']
    have hd : α - β ≠ 0 := sub_ne_zero.mpr hne
    have hcancel : (α - β) / (α - β) = 1 := div_self hd
    have hcomb_ab : (α + 1) / (α - β) + -((β + 1) / (α - β)) = (α - β) / (α - β) := by
      ring
    rw [add_assoc, hcomb_ab, hcancel]
    norm_num
  rw [hIntA, hIntB, sub_zero]

/-- Prefix summation identity for Fibonacci numbers: for every $n \in \mathbb{N}$,
$\sum_{j=1}^n F_j = F_{n+2} - 1$. -/
theorem sum_fib_Icc_eq_sub_one (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, Nat.fib j = Nat.fib (n + 2) - 1 := by
  let R : ℝ := (1 + √5) / 2 + 1
  have hR : (1 + √5) / 2 < R := by dsimp [R]; linarith
  have hc := sum_fibIntegral_Icc_eq_sub_one n hR
  simp_rw [fibIntegral_eq_fib _ hR] at hc
  have hge1 : 1 ≤ Nat.fib (n + 2) := by
    have h2 : 1 = Nat.fib 2 := rfl
    rw [h2]
    exact Nat.fib_mono (by omega)
  have hnat : ((∑ j ∈ Finset.Icc 1 n, Nat.fib j : ℕ) : ℂ) = ((Nat.fib (n + 2) - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sum, Nat.cast_sub hge1, Nat.cast_one]
    exact hc
  exact Nat.cast_injective hnat

/-- Explicit 4-node function on `Fin 4` enumerating `1, -1, α, β`. -/
private def fourNodes (α β : ℂ) (i : Fin 4) : ℂ :=
  if i.1 = 0 then 1 else if i.1 = 1 then -1 else if i.1 = 2 then α else β

private lemma fourNodes_injective {α β : ℂ} (hne : α ≠ β) (hα1 : α ≠ 1) (hβ1 : β ≠ 1)
    (hαm1 : α ≠ -1) (hβm1 : β ≠ -1) :
    Function.Injective (fourNodes α β) := by
  have h1m1 : (1 : ℂ) ≠ -1 := by norm_num
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp [fourNodes] at hij
  · rfl
  · exact (h1m1 hij).elim
  · exact (hα1.symm hij).elim
  · exact (hβ1.symm hij).elim
  · exact (h1m1 hij.symm).elim
  · rfl
  · exact (hαm1.symm hij).elim
  · exact (hβm1.symm hij).elim
  · exact (hα1 hij).elim
  · exact (hαm1 hij).elim
  · rfl
  · exact (hne hij).elim
  · exact (hβ1 hij).elim
  · exact (hβm1 hij).elim
  · exact (hne hij.symm).elim
  · rfl

/-- Odd-index summation identity for the Fibonacci contour integral: for every $n \in \mathbb{N}$
and $R > \frac{1 + \sqrt{5}}{2}$,
$$\sum_{j=0}^{n-1} F_{2j+1} = F_{2n},$$
proved via contour integration and Cauchy's residue theorem. -/
theorem sum_fibIntegral_odd_eq (n : ℕ) {R : ℝ} (hR : (1 + √5) / 2 < R) :
    ∑ j ∈ Finset.range n, fibIntegral (2 * j + 1) R = fibIntegral (2 * n) R := by
  classical
  set α : ℂ := (Real.goldenRatio : ℂ)
  set β : ℂ := (Real.goldenConj : ℂ)
  obtain ⟨hne, hα1, hβ1, hαm1, hβm1, hα_sq, hβ_sq, _, _, hfac⟩ := golden_roots_props
  obtain ⟨h1_lt, hm1_lt, hα_lt, hβ_lt⟩ := golden_roots_norm_lt hR
  have hR_pos : 0 < R := zero_lt_one.trans (by simpa using h1_lt)
  have hz_denom_ne := fibDenom_ne_zero_on_sphere hR
  have hint := circleIntegrable_fibKernel hR
  have hz2_ne := sq_sub_one_ne_zero_on_sphere (R := R) (by simpa using h1_lt)
  suffices hdiff : (∑ j ∈ Finset.range n, fibIntegral (2 * j + 1) R) - fibIntegral (2 * n) R = 0 by
    exact sub_eq_zero.mp hdiff
  simp only [fibIntegral_def, ← Finset.mul_sum]
  rw [← circleIntegral.integral_fun_sum (f := fun j z ↦ z ^ (2 * j + 1) / (z ^ 2 - z - 1))
    (fun j _ ↦ hint (2 * j + 1)), ← mul_sub]
  have hint_sum :
      CircleIntegrable
        (fun z : ℂ ↦ ∑ j ∈ Finset.range n, z ^ (2 * j + 1) / (z ^ 2 - z - 1)) 0 R :=
    CircleIntegrable.fun_sum (Finset.range n)
      (f := fun j z ↦ z ^ (2 * j + 1) / (z ^ 2 - z - 1)) fun j _ ↦ hint (2 * j + 1)
  rw [← circleIntegral.integral_sub hint_sum (hint (2 * n))]
  have hcongr :
      (∮ z in C(0, R), ((∑ j ∈ Finset.range n, z ^ (2 * j + 1) / (z ^ 2 - z - 1)) -
          z ^ (2 * n) / (z ^ 2 - z - 1))) =
        ∮ z in C(0, R), (-z ^ (2 * n) / (z ^ 2 - 1) - z / ((z ^ 2 - 1) * (z ^ 2 - z - 1))) := by
    refine circleIntegral.integral_congr hR_pos.le fun z hz ↦ ?_
    have hd1 : z ^ 2 - 1 ≠ 0 := hz2_ne z hz
    have hd2 : z ^ 2 - z - 1 ≠ 0 := hz_denom_ne z hz
    rw [← Finset.sum_div, ← sub_div]
    have hgeom_odd :
        (z ^ 2 - 1) * ∑ j ∈ Finset.range n, z ^ (2 * j + 1) = z * (z ^ (2 * n) - 1) := by
      have hpull :
          ∑ j ∈ Finset.range n, z ^ (2 * j + 1) = z * ∑ j ∈ Finset.range n, (z ^ 2) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← pow_mul, pow_succ']
      rw [hpull, ← mul_assoc, mul_comm (z ^ 2 - 1) z, mul_assoc]
      have hg : (z ^ 2 - 1) * ∑ j ∈ Finset.range n, (z ^ 2) ^ j = (z ^ 2) ^ n - 1 := by
        rw [mul_comm, geom_sum_mul]
      rw [hg, ← pow_mul]
    have hcomb : -z ^ (2 * n) / (z ^ 2 - 1) - z / ((z ^ 2 - 1) * (z ^ 2 - z - 1)) =
        (-z ^ (2 * n) * (z ^ 2 - z - 1) - z) / ((z ^ 2 - 1) * (z ^ 2 - z - 1)) := by
      rw [div_sub_div _ _ hd1 (mul_ne_zero hd1 hd2),
        div_eq_div_iff (mul_ne_zero hd1 (mul_ne_zero hd1 hd2)) (mul_ne_zero hd1 hd2)]
      ring
    rw [hcomb, div_eq_div_iff hd2 (mul_ne_zero hd1 hd2)]
    linear_combination (z ^ 2 - z - 1) * hgeom_odd
  rw [hcongr]
  have hintA : CircleIntegrable (fun z : ℂ ↦ -z ^ (2 * n) / (z ^ 2 - 1)) 0 R := by
    refine ContinuousOn.circleIntegrable hR_pos.le ?_
    exact ContinuousOn.div (continuous_pow (2 * n)).neg.continuousOn
      ((continuous_pow 2).sub continuous_const).continuousOn hz2_ne
  have hintB : CircleIntegrable (fun z : ℂ ↦ z / ((z ^ 2 - 1) * (z ^ 2 - z - 1))) 0 R := by
    refine ContinuousOn.circleIntegrable hR_pos.le ?_
    exact ContinuousOn.div continuous_id.continuousOn
      (((continuous_pow 2).sub continuous_const).mul
        (((continuous_pow 2).sub continuous_id).sub continuous_const)).continuousOn
      fun z hz ↦ mul_ne_zero (hz2_ne z hz) (hz_denom_ne z hz)
  rw [circleIntegral.integral_sub hintA hintB, mul_sub]
  have hIntA :
      (2 * Real.pi * I)⁻¹ * (∮ z in C(0, R), -z ^ (2 * n) / (z ^ 2 - 1)) = 0 := by
    let r2 : Fin 2 → ℂ := fun i ↦ if i.1 = 0 then 1 else -1
    have h1m1 : (1 : ℂ) ≠ -1 := by norm_num
    have hinj2 : Function.Injective r2 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [r2] at hij
      · rfl
      · exact (h1m1 hij).elim
      · exact (h1m1 hij.symm).elim
      · rfl
    have hball2 : ∀ i : Fin 2, ‖r2 i‖ < R := by
      intro i; fin_cases i
      · exact h1_lt
      · exact hm1_lt
    have h1 := circleIntegral_div_prod_fin_eq_sum hR_pos (-X ^ (2 * n)) r2 hinj2 hball2
    have hcongr2 :
        (∮ z in C(0, R), (-X ^ (2 * n) : ℂ[X]).eval z / ∏ i : Fin 2, (z - r2 i)) =
          ∮ z in C(0, R), -z ^ (2 * n) / (z ^ 2 - 1) := by
      refine circleIntegral.integral_congr hR_pos.le fun z _ ↦ ?_
      rw [Fin.prod_univ_two]
      dsimp [r2]
      simp only [eval_neg, eval_pow, eval_X]
      congr 1
      ring
    rw [hcongr2] at h1
    rw [h1, Fin.sum_univ_two]
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton]
    dsimp [r2]
    simp only [eval_neg, eval_pow, eval_X, one_pow, pow_mul, neg_one_sq]
    norm_num
  have hIntB :
      (2 * Real.pi * I)⁻¹ * (∮ z in C(0, R), z / ((z ^ 2 - 1) * (z ^ 2 - z - 1))) = 0 := by
    let r4 : Fin 4 → ℂ := fourNodes α β
    have hinj4 := fourNodes_injective hne hα1 hβ1 hαm1 hβm1
    have hball4 : ∀ i : Fin 4, ‖r4 i‖ < R := by
      intro i; fin_cases i
      · exact h1_lt
      · exact hm1_lt
      · exact hα_lt
      · exact hβ_lt
    have h2 := circleIntegral_div_prod_fin_eq_sum hR_pos X r4 hinj4 hball4
    have hcongr4 :
        (∮ z in C(0, R), (X : ℂ[X]).eval z / ∏ i : Fin 4, (z - r4 i)) =
          ∮ z in C(0, R), z / ((z ^ 2 - 1) * (z ^ 2 - z - 1)) := by
      refine circleIntegral.integral_congr hR_pos.le fun z _ ↦ ?_
      rw [Fin.prod_univ_four]
      dsimp [r4, fourNodes]
      rw [eval_X]
      congr 1
      linear_combination -(z ^ 2 - 1) * hfac z
    rw [hcongr4] at h2
    rw [h2, Fin.sum_univ_four]
    have he0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
    have he1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
    have he2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
    have he3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
    rw [he0, he1, he2, he3,
      Finset.prod_insert (by decide), Finset.prod_pair (by decide),
      Finset.prod_insert (by decide), Finset.prod_pair (by decide),
      Finset.prod_insert (by decide), Finset.prod_pair (by decide),
      Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    simp only [eval_X]
    dsimp [r4, fourNodes]
    have ht1 : (1 : ℂ) / ((1 - -1) * ((1 - α) * (1 - β))) = -1 / 2 := by
      have hp : (1 - α) * (1 - β) = -1 := by linear_combination -hfac 1
      rw [hp]; norm_num
    have ht2 : (-1 : ℂ) / ((-1 - 1) * ((-1 - α) * (-1 - β))) = 1 / 2 := by
      have hp : (-1 - α) * (-1 - β) = 1 := by linear_combination -hfac (-1)
      rw [hp]; norm_num
    have ht3 : α / ((α - 1) * ((α - -1) * (α - β))) = 1 / (α - β) := by
      have hp : (α - 1) * (α - -1) = α := by linear_combination hα_sq
      have hα_ne : α ≠ 0 := by intro h0; rw [h0] at hp; norm_num at hp
      have hd : α - β ≠ 0 := sub_ne_zero.mpr hne
      have hmul_eq : (α - 1) * ((α - -1) * (α - β)) = α * (α - β) := by
        linear_combination (α - β) * hp
      rw [hmul_eq]
      field_simp
    have ht4 : β / ((β - 1) * ((β - -1) * (β - α))) = -1 / (α - β) := by
      have hp : (β - 1) * (β - -1) = β := by linear_combination hβ_sq
      have hβ_ne : β ≠ 0 := by intro h0; rw [h0] at hp; norm_num at hp
      have hd : α - β ≠ 0 := sub_ne_zero.mpr hne
      have hmul_eq : (β - 1) * ((β - -1) * (β - α)) = -(β * (α - β)) := by
        linear_combination -(α - β) * hp
      rw [hmul_eq]
      field_simp
    rw [ht1, ht2, ht3, ht4]
    ring
  rw [hIntA, hIntB, sub_zero]

/-- Odd-index summation identity for Fibonacci numbers: for every $n \in \mathbb{N}$,
$\sum_{j=0}^{n-1} F_{2j+1} = F_{2n}$. -/
theorem sum_fib_odd_eq (n : ℕ) :
    ∑ j ∈ Finset.range n, Nat.fib (2 * j + 1) = Nat.fib (2 * n) := by
  let R : ℝ := (1 + √5) / 2 + 1
  have hR : (1 + √5) / 2 < R := by dsimp [R]; linarith
  have hc := sum_fibIntegral_odd_eq n hR
  simp_rw [fibIntegral_eq_fib _ hR] at hc
  have hnat : ((∑ j ∈ Finset.range n, Nat.fib (2 * j + 1) : ℕ) : ℂ) =
      ((Nat.fib (2 * n) : ℕ) : ℂ) := by
    rw [Nat.cast_sum]
    exact hc
  exact Nat.cast_injective hnat

/-- Even-index summation identity for the Fibonacci contour integral: for every $n \in \mathbb{N}$
and $R > \frac{1 + \sqrt{5}}{2}$,
$$\sum_{i=1}^n F_{2i} = F_{2n+1} - 1,$$
proved via contour integration and Cauchy's residue theorem. -/
theorem sum_fibIntegral_even_eq_sub_one (n : ℕ) {R : ℝ} (hR : (1 + √5) / 2 < R) :
    ∑ i ∈ Finset.Icc 1 n, fibIntegral (2 * i) R = fibIntegral (2 * n + 1) R - 1 := by
  classical
  set α : ℂ := (Real.goldenRatio : ℂ)
  set β : ℂ := (Real.goldenConj : ℂ)
  obtain ⟨hne, hα1, hβ1, hαm1, hβm1, hα_sq, hβ_sq, _, _, hfac⟩ := golden_roots_props
  obtain ⟨h1_lt, hm1_lt, hα_lt, hβ_lt⟩ := golden_roots_norm_lt hR
  have hz_denom_ne := fibDenom_ne_zero_on_sphere hR
  have hint := circleIntegrable_fibKernel hR
  have hz2_ne := sq_sub_one_ne_zero_on_sphere (R := R) (by simpa using h1_lt)
  have hR_pos : 0 < R := zero_lt_one.trans (by simpa using h1_lt)
  suffices hdiff :
      (∑ i ∈ Finset.Icc 1 n, fibIntegral (2 * i) R) - fibIntegral (2 * n + 1) R = -1 by
    linear_combination hdiff
  simp only [fibIntegral_def, ← Finset.mul_sum]
  rw [← circleIntegral.integral_fun_sum (f := fun i z ↦ z ^ (2 * i) / (z ^ 2 - z - 1))
    (fun i _ ↦ hint (2 * i)), ← mul_sub]
  have hint_sum :
      CircleIntegrable
        (fun z : ℂ ↦ ∑ i ∈ Finset.Icc 1 n, z ^ (2 * i) / (z ^ 2 - z - 1)) 0 R :=
    CircleIntegrable.fun_sum (Finset.Icc 1 n)
      (f := fun i z ↦ z ^ (2 * i) / (z ^ 2 - z - 1)) fun i _ ↦ hint (2 * i)
  rw [← circleIntegral.integral_sub hint_sum (hint (2 * n + 1))]
  have hcongr :
      (∮ z in C(0, R), ((∑ i ∈ Finset.Icc 1 n, z ^ (2 * i) / (z ^ 2 - z - 1)) -
          z ^ (2 * n + 1) / (z ^ 2 - z - 1))) =
        ∮ z in C(0, R),
          (-z ^ (2 * n + 1) / (z ^ 2 - 1) - z ^ 2 / ((z ^ 2 - 1) * (z ^ 2 - z - 1))) := by
    refine circleIntegral.integral_congr hR_pos.le fun z hz ↦ ?_
    have hd1 : z ^ 2 - 1 ≠ 0 := hz2_ne z hz
    have hd2 : z ^ 2 - z - 1 ≠ 0 := hz_denom_ne z hz
    rw [← Finset.sum_div, ← sub_div]
    have hgeom_even :
        (z ^ 2 - 1) * ∑ i ∈ Finset.Icc 1 n, z ^ (2 * i) = z ^ 2 * (z ^ (2 * n) - 1) := by
      have hsplit :
          ∑ i ∈ Finset.Icc 1 n, z ^ (2 * i) = ∑ k ∈ Finset.range n, (z ^ 2) ^ (k + 1) := by
        refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega)
        · intro a ha b hb hab
          have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
        · intro b hb
          exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hb; omega⟩,
            by omega⟩
        · intro i hi
          have := Finset.mem_Icc.mp hi
          rw [← pow_mul]
          congr 1; omega
      rw [hsplit]
      have hpull :
          ∑ k ∈ Finset.range n, (z ^ 2) ^ (k + 1) =
            z ^ 2 * ∑ k ∈ Finset.range n, (z ^ 2) ^ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ pow_succ' (z ^ 2) k
      rw [hpull, ← mul_assoc, mul_comm (z ^ 2 - 1) (z ^ 2), mul_assoc]
      have hg : (z ^ 2 - 1) * ∑ k ∈ Finset.range n, (z ^ 2) ^ k = (z ^ 2) ^ n - 1 := by
        rw [mul_comm, geom_sum_mul]
      rw [hg, ← pow_mul]
    have hcomb : -z ^ (2 * n + 1) / (z ^ 2 - 1) - z ^ 2 / ((z ^ 2 - 1) * (z ^ 2 - z - 1)) =
        (-z ^ (2 * n + 1) * (z ^ 2 - z - 1) - z ^ 2) / ((z ^ 2 - 1) * (z ^ 2 - z - 1)) := by
      rw [div_sub_div _ _ hd1 (mul_ne_zero hd1 hd2),
        div_eq_div_iff (mul_ne_zero hd1 (mul_ne_zero hd1 hd2)) (mul_ne_zero hd1 hd2)]
      ring
    rw [hcomb, div_eq_div_iff hd2 (mul_ne_zero hd1 hd2)]
    have hpow21 : z ^ (2 * n + 1) = z ^ (2 * n) * z := pow_succ z (2 * n)
    rw [hpow21]
    linear_combination (z ^ 2 - z - 1) * hgeom_even
  rw [hcongr]
  have hintA : CircleIntegrable (fun z : ℂ ↦ -z ^ (2 * n + 1) / (z ^ 2 - 1)) 0 R := by
    refine ContinuousOn.circleIntegrable hR_pos.le ?_
    exact ContinuousOn.div (continuous_pow (2 * n + 1)).neg.continuousOn
      ((continuous_pow 2).sub continuous_const).continuousOn hz2_ne
  have hintB : CircleIntegrable (fun z : ℂ ↦ z ^ 2 / ((z ^ 2 - 1) * (z ^ 2 - z - 1))) 0 R := by
    refine ContinuousOn.circleIntegrable hR_pos.le ?_
    exact ContinuousOn.div (continuous_pow 2).continuousOn
      (((continuous_pow 2).sub continuous_const).mul
        (((continuous_pow 2).sub continuous_id).sub continuous_const)).continuousOn
      fun z hz ↦ mul_ne_zero (hz2_ne z hz) (hz_denom_ne z hz)
  rw [circleIntegral.integral_sub hintA hintB, mul_sub]
  have hIntA :
      (2 * Real.pi * I)⁻¹ * (∮ z in C(0, R), -z ^ (2 * n + 1) / (z ^ 2 - 1)) = -1 := by
    let r2 : Fin 2 → ℂ := fun i ↦ if i.1 = 0 then 1 else -1
    have h1m1 : (1 : ℂ) ≠ -1 := by norm_num
    have hinj2 : Function.Injective r2 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [r2] at hij
      · rfl
      · exact (h1m1 hij).elim
      · exact (h1m1 hij.symm).elim
      · rfl
    have hball2 : ∀ i : Fin 2, ‖r2 i‖ < R := by
      intro i; fin_cases i
      · exact h1_lt
      · exact hm1_lt
    have h1 := circleIntegral_div_prod_fin_eq_sum hR_pos (-X ^ (2 * n + 1)) r2 hinj2 hball2
    have hcongr2 :
        (∮ z in C(0, R), (-X ^ (2 * n + 1) : ℂ[X]).eval z / ∏ i : Fin 2, (z - r2 i)) =
          ∮ z in C(0, R), -z ^ (2 * n + 1) / (z ^ 2 - 1) := by
      refine circleIntegral.integral_congr hR_pos.le fun z _ ↦ ?_
      rw [Fin.prod_univ_two]
      dsimp [r2]
      simp only [eval_neg, eval_pow, eval_X]
      congr 1
      ring
    rw [hcongr2] at h1
    rw [h1, Fin.sum_univ_two]
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton]
    dsimp [r2]
    have hm1_odd : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    simp only [eval_neg, eval_pow, eval_X, one_pow, hm1_odd]
    norm_num
  have hIntB :
      (2 * Real.pi * I)⁻¹ * (∮ z in C(0, R), z ^ 2 / ((z ^ 2 - 1) * (z ^ 2 - z - 1))) = 0 := by
    let r4 : Fin 4 → ℂ := fourNodes α β
    have hinj4 := fourNodes_injective hne hα1 hβ1 hαm1 hβm1
    have hball4 : ∀ i : Fin 4, ‖r4 i‖ < R := by
      intro i; fin_cases i
      · exact h1_lt
      · exact hm1_lt
      · exact hα_lt
      · exact hβ_lt
    have h2 := circleIntegral_div_prod_fin_eq_sum hR_pos (X ^ 2) r4 hinj4 hball4
    have hcongr4 :
        (∮ z in C(0, R), (X ^ 2 : ℂ[X]).eval z / ∏ i : Fin 4, (z - r4 i)) =
          ∮ z in C(0, R), z ^ 2 / ((z ^ 2 - 1) * (z ^ 2 - z - 1)) := by
      refine circleIntegral.integral_congr hR_pos.le fun z _ ↦ ?_
      rw [Fin.prod_univ_four]
      dsimp [r4, fourNodes]
      simp only [eval_pow, eval_X]
      congr 1
      linear_combination -(z ^ 2 - 1) * hfac z
    rw [hcongr4] at h2
    rw [h2, Fin.sum_univ_four]
    have he0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
    have he1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
    have he2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
    have he3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
    rw [he0, he1, he2, he3,
      Finset.prod_insert (by decide), Finset.prod_pair (by decide),
      Finset.prod_insert (by decide), Finset.prod_pair (by decide),
      Finset.prod_insert (by decide), Finset.prod_pair (by decide),
      Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    simp only [eval_pow, eval_X]
    dsimp [r4, fourNodes]
    have ht1 : (1 : ℂ) ^ 2 / ((1 - -1) * ((1 - α) * (1 - β))) = -1 / 2 := by
      have hp : (1 - α) * (1 - β) = -1 := by linear_combination -hfac 1
      rw [hp]; norm_num
    have ht2 : (-1 : ℂ) ^ 2 / ((-1 - 1) * ((-1 - α) * (-1 - β))) = -1 / 2 := by
      have hp : (-1 - α) * (-1 - β) = 1 := by linear_combination -hfac (-1)
      rw [hp]; norm_num
    have ht3 : α ^ 2 / ((α - 1) * ((α - -1) * (α - β))) = α / (α - β) := by
      have hp : (α - 1) * (α - -1) = α := by linear_combination hα_sq
      have hα_ne : α ≠ 0 := by intro h0; rw [h0] at hp; norm_num at hp
      have hd : α - β ≠ 0 := sub_ne_zero.mpr hne
      have hmul_eq : (α - 1) * ((α - -1) * (α - β)) = α * (α - β) := by
        linear_combination (α - β) * hp
      rw [hmul_eq, sq]
      field_simp
    have ht4 : β ^ 2 / ((β - 1) * ((β - -1) * (β - α))) = -(β / (α - β)) := by
      have hp : (β - 1) * (β - -1) = β := by linear_combination hβ_sq
      have hβ_ne : β ≠ 0 := by intro h0; rw [h0] at hp; norm_num at hp
      have hd : α - β ≠ 0 := sub_ne_zero.mpr hne
      have hmul_eq : (β - 1) * ((β - -1) * (β - α)) = -(β * (α - β)) := by
        linear_combination -(α - β) * hp
      rw [hmul_eq, sq]
      field_simp
    rw [ht1, ht2, ht3, ht4]
    have hd : α - β ≠ 0 := sub_ne_zero.mpr hne
    have hcancel : (α - β) / (α - β) = 1 := div_self hd
    linear_combination hcancel
  rw [hIntA, hIntB, sub_zero]

/-- Even-index summation identity for Fibonacci numbers: for every $n \in \mathbb{N}$,
$\sum_{i=1}^n F_{2i} = F_{2n+1} - 1$. -/
theorem sum_fib_even_eq_sub_one (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, Nat.fib (2 * i) = Nat.fib (2 * n + 1) - 1 := by
  let R : ℝ := (1 + √5) / 2 + 1
  have hR : (1 + √5) / 2 < R := by dsimp [R]; linarith
  have hc := sum_fibIntegral_even_eq_sub_one n hR
  simp_rw [fibIntegral_eq_fib _ hR] at hc
  have hge1 : 1 ≤ Nat.fib (2 * n + 1) := by
    have h1 : 1 = Nat.fib 1 := rfl
    rw [h1]
    exact Nat.fib_mono (by omega)
  have hnat :
      ((∑ i ∈ Finset.Icc 1 n, Nat.fib (2 * i) : ℕ) : ℂ) =
        ((Nat.fib (2 * n + 1) - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sum, Nat.cast_sub hge1, Nat.cast_one]
    exact hc
  exact Nat.cast_injective hnat

/-- Finite diagonal binomial sum for shifted Fibonacci numbers:
$F_{n+2} = \sum_{k=0}^{n+1} \binom{n + 1 - k}{k}$. -/
theorem fib_add_two_eq_sum_choose (n : ℕ) :
    Nat.fib (n + 2) = ∑ k ∈ Finset.range (n + 2), Nat.choose (n + 1 - k) k := by
  rw [Nat.fib_succ_eq_sum_choose (n + 1)]
  refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    have hp' : p.1 + p.2 = n + 1 := Finset.mem_antidiagonal.mp hp
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    have ha' : a.1 + a.2 = n + 1 := Finset.mem_antidiagonal.mp ha
    have hb' : b.1 + b.2 = n + 1 := Finset.mem_antidiagonal.mp hb
    ext <;> omega
  · intro k hk
    have hk' : k < n + 2 := Finset.mem_range.mp hk
    exact ⟨(n + 1 - k, k), Finset.mem_antidiagonal.mpr (by omega), rfl⟩
  · intro p hp
    have hp' : p.1 + p.2 = n + 1 := Finset.mem_antidiagonal.mp hp
    congr 1
    omega

/-- Infinite series formulation of the diagonal binomial sum: the sequence
`k ↦ Nat.choose (n + 1 - k) k` is finitely supported, hence summable in `ℕ`, and
$F_{n+2} = \sum_{k=0}^\infty \binom{n + 1 - k}{k}$. -/
theorem hasSum_choose_fib_add_two (n : ℕ) :
    HasSum (fun k : ℕ ↦ Nat.choose (n + 1 - k) k) (Nat.fib (n + 2)) := by
  rw [fib_add_two_eq_sum_choose n]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hge : n + 2 ≤ k := not_lt.mp (mt Finset.mem_range.mpr hk)
  exact Nat.choose_eq_zero_of_lt (by omega)

/-- Unconditional `tsum` corollary of `hasSum_choose_fib_add_two`:
`∑' k : ℕ, Nat.choose (n + 1 - k) k = Nat.fib (n + 2)`. -/
theorem tsum_choose_eq_fib_add_two (n : ℕ) :
    (∑' k : ℕ, Nat.choose (n + 1 - k) k) = Nat.fib (n + 2) :=
  (hasSum_choose_fib_add_two n).tsum_eq

end Papers.arxiv_2609_25106
