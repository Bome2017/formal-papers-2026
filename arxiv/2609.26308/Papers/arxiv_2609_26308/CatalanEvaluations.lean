module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payman Eskandari, "On two families of
   period integrals related to Catalan's constant", arXiv:2609.26308,
   https://arxiv.org/abs/2609.26308v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26308.DefsGamma

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Base-Case Evaluations of Motivic and Hypergeometric Period Integrals

This module evaluates the special-plane motivic period integrals $I_\varepsilon(m, n)$, the
hypergeometric period integrals $J_\varepsilon(m, n)$, and the renormalized hypergeometric
integrals $\widehat{J}_\varepsilon(m, n) = A_\varepsilon(m, n) J_\varepsilon(m, n)$ on the two
foundational base families required for the inductive comparison between the motivic and
hypergeometric period hierarchies:

* **The polynomial base family $(\varepsilon, m) = (0, 0)$**: for every $n \in \mathbb{N}$,
  $I_0(0, n) = \frac{1}{2n + 1} B(2n + 1, 2n + 2) = \frac{((2n)!)^2}{(4n + 2)!}$ and
  $J_0(0, n) = B\!\left(\frac{1}{2}, n + 1\right) B\!\left(1, n + \frac{1}{2}\right) =
  \frac{\Gamma(1/2)\,\Gamma(n + 1)}{(n + 1/2)\,\Gamma(n + 3/2)}$, whence
  $\widehat{J}_0(0, n) = \frac{((2n)!)^2}{(4n + 2)!}$ and $I_0(0, n) = \widehat{J}_0(0, n)$ for
  all integers $n \ge 0$.
* **The Catalan initial values at $(\varepsilon, m, n) = (1, 0, 0)$**:
  $I_1(0, 0) = \iint_{\Delta} \frac{dx\,dy}{1 - x^2 - y^2} = G$,
  $J_1(0, 0) = \iint_{[0, 1]^2} \frac{x^{-1/2}(1 - y)^{-1/2}}{1 - xy}\,dx\,dy = 8G$, and
  $\widehat{J}_1(0, 0) = G$, whence $I_1(0, 0) = \widehat{J}_1(0, 0)$, where
  $G = \sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)^2}$ is Catalan's constant.

## Main declarations

* `Papers.arxiv_2609_26308.motivicPlaneIntegral_zero_zero_eq_beta`: evaluation of $I_0(0, n)$ in
  terms of Euler's Beta function.
* `Papers.arxiv_2609_26308.motivicPlaneIntegral_zero_zero_eq_factorial`: factorial evaluation
  $I_0(0, n) = \frac{((2n)!)^2}{(4n + 2)!}$.
* `Papers.arxiv_2609_26308.hypergeomPlaneIntegral_zero_zero_eq_beta`: product Beta evaluation of
  $J_0(0, n)$.
* `Papers.arxiv_2609_26308.hypergeomPlaneIntegral_zero_zero_eq_Gamma`: Gamma-quotient evaluation
  of $J_0(0, n)$.
* `Papers.arxiv_2609_26308.renormHypergeomIntegral_zero_zero_eq_factorial`: factorial evaluation
  $\widehat{J}_0(0, n) = \frac{((2n)!)^2}{(4n + 2)!}$.
* `Papers.arxiv_2609_26308.motivicPlaneIntegral_zero_zero_eq`: identity
  $I_0(0, n) = \widehat{J}_0(0, n)$ for all integers $n \ge 0$.
* `Papers.arxiv_2609_26308.motivicPlaneIntegral_one_zero_zero`: evaluation $I_1(0, 0) = G$.
* `Papers.arxiv_2609_26308.hypergeomPlaneIntegral_one_zero_zero`: evaluation $J_1(0, 0) = 8G$.
* `Papers.arxiv_2609_26308.renormHypergeomIntegral_one_zero_zero`: evaluation
  $\widehat{J}_1(0, 0) = G$.
* `Papers.arxiv_2609_26308.motivicPlaneIntegral_one_zero_zero_eq`: initial-value equality
  $I_1(0, 0) = \widehat{J}_1(0, 0)$.

## Source correspondence

* `main-v1.tex`, Subsection 5.1 (lines 772–794, `\label{eq12}` and
  `\label{eq: J_0(0,n) values}`):
  `motivicPlaneIntegral_zero_zero_eq_beta`, `motivicPlaneIntegral_zero_zero_eq_factorial`,
  `hypergeomPlaneIntegral_zero_zero_eq_beta`, `hypergeomPlaneIntegral_zero_zero_eq_Gamma`,
  `renormHypergeomIntegral_zero_zero_eq_factorial`, `motivicPlaneIntegral_zero_zero_eq`.
* `main-v1.tex`, Subsection 5.2
  (`\label{subsec: nontrivial base case}`, initial values in the proof of
  `\label{prop: base case e=1, m=0}`, lines 819–825):
  `motivicPlaneIntegral_one_zero_zero`, `hypergeomPlaneIntegral_one_zero_zero`,
  `renormHypergeomIntegral_one_zero_zero`, `motivicPlaneIntegral_one_zero_zero_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_26308

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Iterated-integral decomposition on the open 2-simplex -/

private lemma setIntegral_motivicSimplexInterior_eq_iterated {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f motivicSimplexInterior) :
    (∫ p in motivicSimplexInterior, f p) =
      ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo 0 (1 - x), f (x, y) := by
  have hind : Integrable (motivicSimplexInterior.indicator f) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff measurableSet_motivicSimplexInterior).2 hf
  rw [← integral_indicator measurableSet_motivicSimplexInterior, Measure.volume_eq_prod,
    integral_prod _ hind]
  have hslice : (fun x : ℝ ↦ ∫ y : ℝ, motivicSimplexInterior.indicator f (x, y)) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun x ↦ ∫ y in Set.Ioo 0 (1 - x), f (x, y)) := by
    ext x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, ← integral_indicator measurableSet_Ioo]
      congr 1; ext y
      by_cases hy : y ∈ Set.Ioo 0 (1 - x)
      · have hmem : (x, y) ∈ motivicSimplexInterior := by
          rw [mem_motivicSimplexInterior_iff]
          exact ⟨hx.1, hy.1, by linarith [hy.2]⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]
      · have hnot : (x, y) ∉ motivicSimplexInterior := by
          rw [mem_motivicSimplexInterior_iff]
          intro h; exact hy ⟨h.2.1, by linarith [h.2.2]⟩
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hy]
    · rw [Set.indicator_of_notMem hx]
      have hzero : (fun y : ℝ ↦ motivicSimplexInterior.indicator f (x, y)) = fun _ ↦ 0 := by
        ext y
        have hnot : (x, y) ∉ motivicSimplexInterior := by
          rw [mem_motivicSimplexInterior_iff]
          intro h; exact hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩
        simp [hnot]
      rw [hzero, integral_zero]
  rw [hslice, integral_indicator measurableSet_Ioo]

private lemma setLIntegral_motivicSimplexInterior_eq_iterated {f : ℝ × ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ p in motivicSimplexInterior, f p) =
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ y in Set.Ioo 0 (1 - x), f (x, y) := by
  have hind : Measurable (motivicSimplexInterior.indicator f) :=
    hf.indicator measurableSet_motivicSimplexInterior
  rw [← lintegral_indicator measurableSet_motivicSimplexInterior, Measure.volume_eq_prod,
    lintegral_prod _ hind.aemeasurable]
  have hslice : (fun x : ℝ ↦ ∫⁻ y : ℝ, motivicSimplexInterior.indicator f (x, y)) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun x ↦ ∫⁻ y in Set.Ioo 0 (1 - x), f (x, y)) := by
    ext x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext y
      by_cases hy : y ∈ Set.Ioo 0 (1 - x)
      · have hmem : (x, y) ∈ motivicSimplexInterior := by
          rw [mem_motivicSimplexInterior_iff]
          exact ⟨hx.1, hy.1, by linarith [hy.2]⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]
      · have hnot : (x, y) ∉ motivicSimplexInterior := by
          rw [mem_motivicSimplexInterior_iff]
          intro h; exact hy ⟨h.2.1, by linarith [h.2.2]⟩
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hy]
    · rw [Set.indicator_of_notMem hx]
      have hzero : (fun y : ℝ ↦ motivicSimplexInterior.indicator f (x, y)) = fun _ ↦ 0 := by
        ext y
        have hnot : (x, y) ∉ motivicSimplexInterior := by
          rw [mem_motivicSimplexInterior_iff]
          intro h; exact hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩
        simp [hnot]
      rw [hzero, lintegral_zero]
  rw [hslice, lintegral_indicator measurableSet_Ioo]

/-! ### Polynomial base case `(ε, m) = (0, 0)` -/

/-- For every natural number $n$, the polynomial motivic period integral
$I_0(0, n) = \iint_{\Delta} x^{2n} y^{2n}\,dx\,dy$ evaluates to
$\frac{1}{2n + 1} B(2n + 1, 2n + 2)$. -/
theorem motivicPlaneIntegral_zero_zero_eq_beta (n : ℕ) :
    motivicPlaneIntegral 0 0 (n : ℤ) =
      1 / (2 * (n : ℝ) + 1) * ProbabilityTheory.beta (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2) := by
  have hint : IntegrableOn (motivicIntegrand 0 0 0 (n : ℤ)) motivicSimplexInterior :=
    ((integrableOn_motivicIntegrand_iff (Or.inl rfl) 0 0 (n : ℤ)).2
      ⟨le_rfl, Nat.cast_nonneg n, by simp⟩).mono_set motivicSimplexInterior_subset_motivicSimplex
  rw [motivicPlaneIntegral_def, motivicIntegral_def,
    setIntegral_congr_set motivicSimplexInterior_ae_eq_motivicSimplex.symm,
    setIntegral_motivicSimplexInterior_eq_iterated hint]
  have hinner : EqOn (fun x : ℝ ↦ ∫ y in Set.Ioo 0 (1 - x), motivicIntegrand 0 0 0 (n : ℤ) (x, y))
      (fun x : ℝ ↦ 1 / (2 * (n : ℝ) + 1) *
        (x ^ ((2 * (n : ℝ) + 1) - 1) * (1 - x) ^ ((2 * (n : ℝ) + 2) - 1)))
      (Set.Ioo 0 1) := fun x hx ↦ by
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 - x := sub_pos.2 hx.2
    have hcongr : EqOn (fun y : ℝ ↦ motivicIntegrand 0 0 0 (n : ℤ) (x, y))
        (fun y : ℝ ↦ x ^ (2 * n) * y ^ (2 * n)) (Set.Ioo 0 (1 - x)) := fun y _ ↦ by
      dsimp only
      rw [motivicIntegrand_def, zpow_zero, zpow_zero, zpow_zero, one_mul, one_mul, div_one,
        zpow_natCast, motivicF_def, mul_pow, ← pow_mul, ← pow_mul]
    change (∫ y in Set.Ioo 0 (1 - x), motivicIntegrand 0 0 0 (n : ℤ) (x, y)) = _
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1x.le, integral_pow,
      zero_pow (by positivity), sub_zero]
    have hxpow : x ^ (2 * n) = x ^ ((2 * (n : ℝ) + 1) - 1) := by
      rw [add_sub_cancel_right, ← Real.rpow_natCast x (2 * n), Nat.cast_mul, Nat.cast_ofNat]
    have h1xpow : (1 - x) ^ (2 * n + 1) = (1 - x) ^ ((2 * (n : ℝ) + 2) - 1) := by
      rw [show (2 * (n : ℝ) + 2) - 1 = ((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [hxpow, h1xpow]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by positivity)]

/-- For every natural number $n$, the polynomial motivic period integral $I_0(0, n)$ evaluates to
the factorial quotient $\frac{((2n)!)^2}{(4n + 2)!}$. -/
theorem motivicPlaneIntegral_zero_zero_eq_factorial (n : ℕ) :
    motivicPlaneIntegral 0 0 (n : ℤ) =
      (((2 * n).factorial : ℝ) ^ 2) / ((4 * n + 2).factorial : ℝ) := by
  rw [motivicPlaneIntegral_zero_zero_eq_beta, ProbabilityTheory.beta]
  have h1 : Real.Gamma (2 * (n : ℝ) + 1) = ((2 * n).factorial : ℝ) := by
    rw [show 2 * (n : ℝ) + 1 = ((2 * n : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have h2 : Real.Gamma (2 * (n : ℝ) + 2) = (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) := by
    rw [show 2 * (n : ℝ) + 2 = ((2 * n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial, Nat.factorial_succ]
    push_cast; ring
  have h3 : Real.Gamma ((2 * (n : ℝ) + 1) + (2 * (n : ℝ) + 2)) =
      ((4 * n + 2).factorial : ℝ) := by
    rw [show (2 * (n : ℝ) + 1) + (2 * (n : ℝ) + 2) = ((4 * n + 2 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  rw [h1, h2, h3]
  field_simp

/-- For every natural number $n$, the hypergeometric period integral
$J_0(0, n) = \iint_{[0, 1]^2} \frac{(1 - x)^n (1 - y)^n}{\sqrt{x (1 - y)}}\,dx\,dy$ factors as the
product of Beta values $B\!\left(\frac{1}{2}, n + 1\right) B\!\left(1, n + \frac{1}{2}\right)$. -/
theorem hypergeomPlaneIntegral_zero_zero_eq_beta (n : ℕ) :
    hypergeomPlaneIntegral 0 0 (n : ℤ) =
      ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1) *
        ProbabilityTheory.beta 1 ((n : ℝ) + 1 / 2) := by
  rw [hypergeomPlaneIntegral_def, hypergeomIntegral_eq_rpow_integral,
    setIntegral_congr_set unitSquareInterior_ae_eq_unitSquare.symm]
  have hcongr : EqOn
      (fun q : ℝ × ℝ ↦ q.1 ^ (((0 : ℤ) : ℝ) - 1 / 2) * q.2 ^ (0 : ℤ) * (1 - q.1) ^ (n : ℤ) *
        (1 - q.2) ^ (((n : ℤ) : ℝ) - 1 / 2) /
          (1 - q.1 * q.2) ^ ((n : ℤ) - ((n : ℤ) - 0 + 1 - 0) + 1))
      (fun q : ℝ × ℝ ↦ (q.1 ^ ((1 / 2 : ℝ) - 1) * (1 - q.1) ^ (((n : ℝ) + 1) - 1)) *
        (q.2 ^ ((1 : ℝ) - 1) * (1 - q.2) ^ (((n : ℝ) + 1 / 2) - 1)))
      unitSquareInterior := fun q _ ↦ by
    dsimp only
    have hexp : (n : ℤ) - ((n : ℤ) - 0 + 1 - 0) + 1 = 0 := by ring
    rw [Int.cast_zero, hexp, zpow_zero, zpow_zero, mul_one, div_one, zpow_natCast,
      show (0 : ℝ) - 1 / 2 = (1 / 2 : ℝ) - 1 by norm_num,
      show ((n : ℝ) + 1) - 1 = (n : ℝ) by ring, Real.rpow_natCast,
      show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, one_mul, Int.cast_natCast,
      show ((n : ℝ) + 1 / 2) - 1 = (n : ℝ) - 1 / 2 by ring]
  rw [setIntegral_congr_fun measurableSet_unitSquareInterior hcongr, unitSquareInterior_def,
    Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ (((n : ℝ) + 1) - 1))
      (fun y : ℝ ↦ y ^ ((1 : ℝ) - 1) * (1 - y) ^ (((n : ℝ) + 1 / 2) - 1)),
    ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) (by positivity),
    TauCeti.integral_rpow_mul_one_sub_rpow zero_lt_one (by positivity)]

/-- For every natural number $n$, the hypergeometric period integral $J_0(0, n)$ evaluates to the
Gamma quotient $\frac{\Gamma(1 / 2)\,\Gamma(n + 1)}{(n + 1 / 2)\,\Gamma(n + 3 / 2)}$. -/
theorem hypergeomPlaneIntegral_zero_zero_eq_Gamma (n : ℕ) :
    hypergeomPlaneIntegral 0 0 (n : ℤ) =
      Real.Gamma (1 / 2) * Real.Gamma ((n : ℝ) + 1) /
        (((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 3 / 2)) := by
  rw [hypergeomPlaneIntegral_zero_zero_eq_beta, ProbabilityTheory.beta_one_left (by positivity),
    ProbabilityTheory.beta, show (1 / 2 : ℝ) + ((n : ℝ) + 1) = (n : ℝ) + 3 / 2 by ring,
    div_mul_div_comm, mul_one, mul_comm (Real.Gamma ((n : ℝ) + 3 / 2))]

/-- For every natural number $n$, the renormalized hypergeometric period integral
$\widehat{J}_0(0, n) = A_0(0, n) J_0(0, n)$ evaluates to $\frac{((2n)!)^2}{(4n + 2)!}$. -/
theorem renormHypergeomIntegral_zero_zero_eq_factorial (n : ℕ) :
    renormHypergeomIntegral 0 0 (n : ℤ) =
      (((2 * n).factorial : ℝ) ^ 2) / ((4 * n + 2).factorial : ℝ) := by
  rw [renormHypergeomIntegral_def, hypergeomPlaneIntegral_zero_zero_eq_Gamma, gammaFactor_def]
  simp only [Int.cast_zero, sub_zero, zero_add, Int.cast_natCast]
  have hdup1 := Real.Gamma_mul_Gamma_add_half ((n : ℝ) + 1 / 2)
  rw [show (n : ℝ) + 1 / 2 + 1 / 2 = (n : ℝ) + 1 by ring,
    show 2 * ((n : ℝ) + 1 / 2) = 2 * (n : ℝ) + 1 by ring,
    show 1 - (2 * (n : ℝ) + 1) = -(2 * (n : ℝ)) by ring] at hdup1
  have hdup2 := Real.Gamma_mul_Gamma_add_half (2 * (n : ℝ) + 1)
  rw [show 2 * (n : ℝ) + 1 + 1 / 2 = 2 * (n : ℝ) + 3 / 2 by ring,
    show 2 * (2 * (n : ℝ) + 1) = 4 * (n : ℝ) + 2 by ring,
    show 1 - (4 * (n : ℝ) + 2) = -(4 * (n : ℝ) + 1) by ring] at hdup2
  have hG2n1 : Real.Gamma (2 * (n : ℝ) + 1) = ((2 * n).factorial : ℝ) := by
    rw [show 2 * (n : ℝ) + 1 = ((2 * n : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hG4n2 : (4 * (n : ℝ) + 2) * Real.Gamma (4 * (n : ℝ) + 2) = ((4 * n + 2).factorial : ℝ) := by
    rw [← Real.Gamma_add_one (by positivity : (4 * (n : ℝ) + 2) ≠ 0),
      show 4 * (n : ℝ) + 2 + 1 = ((4 * n + 2 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have h2zpow : (2 : ℝ) ^ (-2 * (n : ℤ) - 3) * (2 : ℝ) ^ (-(2 * (n : ℝ))) =
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-(4 * (n : ℝ) + 1)) := by
    rw [← Real.rpow_intCast (2 : ℝ) (-2 * (n : ℤ) - 3),
      show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  have hG_half : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG_n32 : Real.Gamma ((n : ℝ) + 3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG_2n32 : Real.Gamma (2 * (n : ℝ) + 3 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG_2n1_ne : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hG_4n2_ne : ((4 * n + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hn_half : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  have hcancel :
      (2 : ℝ) ^ (-2 * (n : ℤ) - 3) *
        (Real.Gamma ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 3 / 2) /
          (Real.Gamma (2 * (n : ℝ) + 3 / 2) * Real.Gamma (1 / 2))) *
        (Real.Gamma (1 / 2) * Real.Gamma ((n : ℝ) + 1) /
          (((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 3 / 2))) =
      ((2 : ℝ) ^ (-2 * (n : ℤ) - 3) * (Real.Gamma ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1)) *
        Real.Gamma (2 * (n : ℝ) + 1)) /
        (((n : ℝ) + 1 / 2) *
          (Real.Gamma (2 * (n : ℝ) + 1) * Real.Gamma (2 * (n : ℝ) + 3 / 2))) := by
    have h2n1_ne : Real.Gamma (2 * (n : ℝ) + 1) ≠ 0 := by rwa [hG2n1]
    field_simp
  rw [hcancel, hdup1, hdup2, hG2n1]
  have hnum : (2 : ℝ) ^ (-2 * (n : ℤ) - 3) *
      (((2 * n).factorial : ℝ) * (2 : ℝ) ^ (-(2 * (n : ℝ))) * √Real.pi) *
        ((2 * n).factorial : ℝ) =
      ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(4 * (n : ℝ) + 1)) * √Real.pi) *
        (((2 * n).factorial : ℝ) ^ 2) := by
    calc (2 : ℝ) ^ (-2 * (n : ℤ) - 3) *
          (((2 * n).factorial : ℝ) * (2 : ℝ) ^ (-(2 * (n : ℝ))) * √Real.pi) *
            ((2 * n).factorial : ℝ)
        = ((2 : ℝ) ^ (-2 * (n : ℤ) - 3) * (2 : ℝ) ^ (-(2 * (n : ℝ)))) * √Real.pi *
            (((2 * n).factorial : ℝ) ^ 2) := by ring
      _ = ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(4 * (n : ℝ) + 1)) * √Real.pi) *
            (((2 * n).factorial : ℝ) ^ 2) := by rw [h2zpow]
  have hden : ((n : ℝ) + 1 / 2) *
      (Real.Gamma (4 * (n : ℝ) + 2) * (2 : ℝ) ^ (-(4 * (n : ℝ) + 1)) * √Real.pi) =
      ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(4 * (n : ℝ) + 1)) * √Real.pi) *
        ((4 * n + 2).factorial : ℝ) := by
    calc ((n : ℝ) + 1 / 2) *
          (Real.Gamma (4 * (n : ℝ) + 2) * (2 : ℝ) ^ (-(4 * (n : ℝ) + 1)) * √Real.pi)
        = ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(4 * (n : ℝ) + 1)) * √Real.pi) *
            ((4 * (n : ℝ) + 2) * Real.Gamma (4 * (n : ℝ) + 2)) := by ring
      _ = ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(4 * (n : ℝ) + 1)) * √Real.pi) *
            ((4 * n + 2).factorial : ℝ) := by rw [hG4n2]
  have hfac_ne : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(4 * (n : ℝ) + 1)) * √Real.pi ≠ 0 := by positivity
  rw [hnum, hden, mul_div_mul_left _ _ hfac_ne]

/-- For every nonnegative integer $n \ge 0$, the polynomial motivic period integral $I_0(0, n)$
equals the renormalized hypergeometric period integral $\widehat{J}_0(0, n)$. -/
theorem motivicPlaneIntegral_zero_zero_eq {n : ℤ} (hn : 0 ≤ n) :
    motivicPlaneIntegral 0 0 n = renormHypergeomIntegral 0 0 n := by
  lift n to ℕ using hn
  rw [motivicPlaneIntegral_zero_zero_eq_factorial, renormHypergeomIntegral_zero_zero_eq_factorial]

/-! ### Initial values at `(ε, m, n) = (1, 0, 0)` -/

private lemma lintegral_Ioo_inv_one_sub_sq_sub_sq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (∫⁻ y in Set.Ioo (0 : ℝ) (1 - x), ENNReal.ofReal (1 / (1 - x ^ 2 - y ^ 2))) =
      ∫⁻ s in Set.Ioo (0 : ℝ) ((1 - x) / x),
        ENNReal.ofReal (x / (1 - (1 + s ^ 2) * x ^ 2)) := by
  have hx0 : 0 < x := hx.1
  let f : ℝ → ℝ := fun s ↦ x * s
  have hf_img : f '' Set.Ioo (0 : ℝ) ((1 - x) / x) = Set.Ioo (0 : ℝ) (1 - x) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioo, f]
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact ⟨mul_pos hx0 hs0, (lt_div_iff₀' hx0).1 hs1⟩
    · rintro ⟨hy0, hy1⟩
      exact ⟨y / x, ⟨div_pos hy0 hx0, div_lt_div_of_pos_right hy1 hx0⟩, mul_div_cancel₀ y hx0.ne'⟩
  have hf_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) ((1 - x) / x),
      HasDerivWithinAt f x (Set.Ioo (0 : ℝ) ((1 - x) / x)) s := fun s _ ↦
    (((hasDerivAt_id' s).const_mul x).congr_deriv (mul_one x)).hasDerivWithinAt
  have hf_inj : Set.InjOn f (Set.Ioo (0 : ℝ) ((1 - x) / x)) :=
    (mul_right_injective₀ hx0.ne').injOn
  rw [← hf_img,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hf_deriv hf_inj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [abs_of_pos hx0, ← ENNReal.ofReal_mul hx0.le]
  congr 1
  dsimp only [f]
  ring

private lemma lintegral_swap_motivic_wedge (K : ℝ × ℝ → ℝ≥0∞) (hK : Measurable K) :
    (∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) ((1 - x) / x), K (x, s)) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ x in Set.Ioo (0 : ℝ) (1 / (1 + s)), K (x, s) := by
  let W : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 * (1 + q.2) < 1}
  have hW : MeasurableSet W := by
    have h1 : MeasurableSet {q : ℝ × ℝ | 0 < q.1} :=
      measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet {q : ℝ × ℝ | 0 < q.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h3 : MeasurableSet {q : ℝ × ℝ | q.1 * (1 + q.2) < 1} :=
      measurableSet_lt (measurable_fst.mul (measurable_const.add measurable_snd)) measurable_const
    simpa only [W, Set.ofPred_and] using h1.inter (h2.inter h3)
  have hWK : Measurable (W.indicator K) := hK.indicator hW
  have hlhs : (∫⁻ x : ℝ, ∫⁻ s : ℝ, W.indicator K (x, s)) =
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) ((1 - x) / x), K (x, s) := by
    have hslice : (fun x : ℝ ↦ ∫⁻ s : ℝ, W.indicator K (x, s)) =
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun x ↦ ∫⁻ s in Set.Ioo (0 : ℝ) ((1 - x) / x), K (x, s)) := by
      ext x
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioo]
        congr 1; ext s
        by_cases hs : s ∈ Set.Ioo (0 : ℝ) ((1 - x) / x)
        · have hmem : (x, s) ∈ W := by
            refine ⟨hx.1, hs.1, ?_⟩
            have hxs : x * s < 1 - x := (lt_div_iff₀' hx.1).1 hs.2
            linarith
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hs]
        · have hnot : (x, s) ∉ W := by
            rintro ⟨_, hs0, hxs⟩
            apply hs
            refine ⟨hs0, (lt_div_iff₀' hx.1).2 (by linarith)⟩
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hs]
      · rw [Set.indicator_of_notMem hx]
        have hzero : (fun s : ℝ ↦ W.indicator K (x, s)) = fun _ ↦ 0 := by
          ext s
          have hnot : (x, s) ∉ W := by
            rintro ⟨hx0, hs0, hxs⟩
            exact hx ⟨hx0, by nlinarith⟩
          simp [hnot]
        rw [hzero, lintegral_zero]
    rw [hslice, lintegral_indicator measurableSet_Ioo]
  have hrhs : (∫⁻ s : ℝ, ∫⁻ x : ℝ, W.indicator K (x, s)) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ x in Set.Ioo (0 : ℝ) (1 / (1 + s)), K (x, s) := by
    have hslice : (fun s : ℝ ↦ ∫⁻ x : ℝ, W.indicator K (x, s)) =
        (Set.Ioi (0 : ℝ)).indicator
          (fun s ↦ ∫⁻ x in Set.Ioo (0 : ℝ) (1 / (1 + s)), K (x, s)) := by
      ext s
      by_cases hs : s ∈ Set.Ioi (0 : ℝ)
      · have hs1 : 0 < 1 + s := by linarith [mem_Ioi.1 hs]
        rw [Set.indicator_of_mem hs, ← lintegral_indicator measurableSet_Ioo]
        congr 1; ext x
        by_cases hx : x ∈ Set.Ioo (0 : ℝ) (1 / (1 + s))
        · have hmem : (x, s) ∈ W := ⟨hx.1, hs, (lt_div_iff₀ hs1).1 hx.2⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx]
        · have hnot : (x, s) ∉ W := fun ⟨hx0, _, hxs⟩ ↦ hx ⟨hx0, (lt_div_iff₀ hs1).2 hxs⟩
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hx]
      · rw [Set.indicator_of_notMem hs]
        have hzero : (fun x : ℝ ↦ W.indicator K (x, s)) = fun _ ↦ 0 := by
          ext x
          have hnot : (x, s) ∉ W := fun h ↦ hs h.2.1
          simp [hnot]
        rw [hzero, lintegral_zero]
    rw [hslice, lintegral_indicator measurableSet_Ioi]
  rw [← hlhs, ← hrhs, ← lintegral_prod _ hWK.aemeasurable, lintegral_prod_symm' _ hWK]

private lemma setLIntegral_Ioo_wedge_slice {s : ℝ} (hs : 0 < s) :
    (∫⁻ x in Set.Ioo (0 : ℝ) (1 / (1 + s)),
      ENNReal.ofReal (x / (1 - (1 + s ^ 2) * x ^ 2))) =
      ENNReal.ofReal (Real.log ((1 + s) ^ 2 / (2 * s)) / (2 * (1 + s ^ 2))) := by
  have hs1 : 0 < 1 + s := by linarith
  let b : ℝ := 1 / (1 + s)
  have hb : 0 < b := div_pos one_pos hs1
  have hden_pos : ∀ x ∈ Set.Icc (0 : ℝ) b, 0 < 1 - (1 + s ^ 2) * x ^ 2 := fun x hx ↦ by
    have hxsq : x ^ 2 ≤ 1 / (1 + s) ^ 2 := by
      have hle := pow_le_pow_left₀ hx.1 hx.2 2
      rwa [one_div_pow] at hle
    have hmul : (1 + s ^ 2) * x ^ 2 ≤ (1 + s ^ 2) / (1 + s) ^ 2 := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hxsq (by positivity)
    have hgap : 0 < 1 - (1 + s ^ 2) / (1 + s) ^ 2 := by
      have : 1 - (1 + s ^ 2) / (1 + s) ^ 2 = 2 * s / (1 + s) ^ 2 := by
        field_simp [hs1.ne']; ring
      rw [this]; positivity
    linarith
  let g : ℝ → ℝ := fun x ↦ x / (1 - (1 + s ^ 2) * x ^ 2)
  have hg_cont : ContinuousOn g (Set.Icc 0 b) :=
    continuousOn_id.div
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_pow 2)))
      fun x hx ↦ (hden_pos x hx).ne'
  have hg_int : IntegrableOn g (Set.Ioo 0 b) :=
    hg_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 b)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact div_nonneg hx.1.le (hden_pos x ⟨hx.1.le, hx.2.le⟩).le
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
  congr 1
  change (∫ x in Set.Ioo 0 b, g x) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le]
  let F : ℝ → ℝ := fun x ↦ -Real.log (1 - (1 + s ^ 2) * x ^ 2) / (2 * (1 + s ^ 2))
  have hderiv : ∀ x ∈ Set.uIcc 0 b, HasDerivAt F (g x) x := fun x hx ↦ by
    rw [Set.uIcc_of_le hb.le] at hx
    have hq_ne : 1 - (1 + s ^ 2) * x ^ 2 ≠ 0 := (hden_pos x hx).ne'
    have hq : HasDerivAt (fun u : ℝ ↦ 1 - (1 + s ^ 2) * u ^ 2)
        (0 - (1 + s ^ 2) * (2 * x ^ (2 - 1))) x :=
      (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul (1 + s ^ 2))
    have hlog := (Real.hasDerivAt_log hq_ne).comp x hq
    refine (hlog.neg.div_const (2 * (1 + s ^ 2))).congr_deriv ?_
    dsimp only [g]
    have h1s2 : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hq_ne, h1s2]; ring
  have hint_iv : IntervalIntegrable g volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).2 hg_int
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
  dsimp only [F, b]
  have hF0 : -Real.log (1 - (1 + s ^ 2) * (0 : ℝ) ^ 2) / (2 * (1 + s ^ 2)) = 0 := by simp
  have hb_arg : 1 - (1 + s ^ 2) * (1 / (1 + s)) ^ 2 = ((1 + s) ^ 2 / (2 * s))⁻¹ := by
    field_simp [hs1.ne', hs.ne']; ring
  rw [hF0, sub_zero, hb_arg, Real.log_inv, neg_neg]

private lemma arctan_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  have h := Real.abs_arctan_le_abs (x := t)
  rwa [abs_of_nonneg (Real.arctan_nonneg.mpr ht), abs_of_nonneg ht] at h

private lemma intervalIntegrable_arctan_div :
    IntervalIntegrable (fun t : ℝ ↦ Real.arctan t / t) MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.arctan t / t) (Set.Ioc 0 1) :=
    Real.continuous_arctan.continuousOn.div continuousOn_id fun _ ht ↦ ht.1.ne'
  refine IntegrableOn.of_bound measure_Ioc_lt_top (hcont.aestronglyMeasurable measurableSet_Ioc)
    1 ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with t ht
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.arctan_nonneg.mpr ht.1.le),
    abs_of_pos ht.1]
  exact (div_le_one ht.1).mpr (arctan_le_self_of_nonneg ht.1.le)

private lemma arg_one_sub_ofReal_mul_I (t : ℝ) :
    Complex.arg (1 - (t : ℂ) * Complex.I) = -Real.arctan t := by
  have hre : 0 ≤ (1 - (t : ℂ) * Complex.I).re := by simp
  have him : (1 - (t : ℂ) * Complex.I).im = -t := by simp
  have hnorm : ‖1 - (t : ℂ) * Complex.I‖ = √(1 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp [sq]
  rw [Complex.arg_of_re_nonneg hre, him, hnorm, neg_div, Real.arcsin_neg, ← Real.arctan_eq_arcsin]

private lemma intervalIntegrable_neg_clog_one_sub_mul_I_div :
    IntervalIntegrable
      (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * Complex.I)) / (t : ℂ)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hslit : ∀ t : ℝ, 1 - (t : ℂ) * Complex.I ∈ Complex.slitPlane := fun t ↦
    Or.inl (by simp)
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * Complex.I)) / (t : ℂ)) (Set.Ioc 0 1) := by
    refine ContinuousOn.div (ContinuousOn.neg fun t _ ↦ ?_)
      Complex.continuous_ofReal.continuousOn (fun _ ht ↦ Complex.ofReal_ne_zero.mpr ht.1.ne')
    exact (ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - (s : ℂ) * Complex.I)
      (continuousAt_clog (hslit t)) (by fun_prop)).continuousWithinAt
  refine IntegrableOn.of_bound measure_Ioc_lt_top (hcont.aestronglyMeasurable measurableSet_Ioc)
    2 ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with t ht
  have hnorm_z : ‖1 - (t : ℂ) * Complex.I‖ = √(1 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp [sq]
  have hlog_re : (Complex.log (1 - (t : ℂ) * Complex.I)).re = Real.log (1 + t ^ 2) / 2 := by
    rw [Complex.log_re, hnorm_z, Real.log_sqrt (by positivity)]
  have hlog_im : (Complex.log (1 - (t : ℂ) * Complex.I)).im = -Real.arctan t := by
    rw [Complex.log_im, arg_one_sub_ofReal_mul_I]
  have hre_le : |((-Complex.log (1 - (t : ℂ) * Complex.I)) / (t : ℂ)).re| ≤ 1 := by
    rw [Complex.div_ofReal_re, Complex.neg_re, hlog_re, neg_div, abs_neg, abs_div,
      abs_of_pos ht.1]
    have hlog_nonneg : 0 ≤ Real.log (1 + t ^ 2) := Real.log_nonneg (by nlinarith)
    have hlog_le : Real.log (1 + t ^ 2) ≤ t ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t ^ 2)]
    rw [abs_of_nonneg (by positivity)]
    have ht1 : t ≤ 1 := ht.2
    have ht0 : 0 < t := ht.1
    rw [div_le_one ht0]
    linarith [mul_le_mul_of_nonneg_left ht1 ht0.le]
  have him_le : |((-Complex.log (1 - (t : ℂ) * Complex.I)) / (t : ℂ)).im| ≤ 1 := by
    rw [Complex.div_ofReal_im, Complex.neg_im, hlog_im, neg_neg, abs_div,
      abs_of_nonneg (Real.arctan_nonneg.mpr ht.1.le), abs_of_pos ht.1]
    exact (div_le_one ht.1).mpr (arctan_le_self_of_nonneg ht.1.le)
  calc ‖(-Complex.log (1 - (t : ℂ) * Complex.I)) / (t : ℂ)‖
      ≤ |((-Complex.log (1 - (t : ℂ) * Complex.I)) / (t : ℂ)).re| +
          |((-Complex.log (1 - (t : ℂ) * Complex.I)) / (t : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 + 1 := add_le_add hre_le him_le
    _ = 2 := by norm_num

private lemma intervalIntegral_arctan_div_eq_tsum :
    (∫ t in (0 : ℝ)..1, Real.arctan t / t) =
      ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2) := by
  rw [← TauCeti.Polylog.polylog_two_I_im, TauCeti.Polylog.polylog_two_eq_integral]
  have hcomm :
      (∫ t : ℝ in (0 : ℝ)..1, (-Complex.log (1 - (t : ℂ) * Complex.I)) / (t : ℂ)).im =
        ∫ t : ℝ in (0 : ℝ)..1,
          ((-Complex.log (1 - (t : ℂ) * Complex.I)) / (t : ℂ)).im := by
    simpa only [Complex.imCLM_apply] using
      (Complex.imCLM.intervalIntegral_comp_comm
        intervalIntegrable_neg_clog_one_sub_mul_I_div).symm
  rw [hcomm]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with t _
  rw [Complex.div_ofReal_im, Complex.neg_im, Complex.log_im, arg_one_sub_ofReal_mul_I, neg_neg]

private lemma setIntegral_Ioo_arctan_div_eq_tsum :
    (∫ t in Set.Ioo (0 : ℝ) 1, Real.arctan t / t) =
      ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral_arctan_div_eq_tsum]

private lemma intervalIntegrable_neg_log_div_one_add_sq :
    IntervalIntegrable (fun t : ℝ ↦ -Real.log t / (1 + t ^ 2)) MeasureTheory.volume 0 1 := by
  have hlog : IntervalIntegrable (fun t : ℝ ↦ -Real.log t) MeasureTheory.volume 0 1 :=
    (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).neg
  have hinv : ContinuousOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Set.uIcc 0 1) :=
    ContinuousOn.inv₀ (continuousOn_const.add (continuousOn_pow 2)) fun _ _ ↦ by positivity
  simpa only [div_eq_mul_inv] using hlog.mul_continuousOn hinv

private lemma integrableOn_neg_log_div_one_add_sq_Ioo :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ -Real.log t / (1 + t ^ 2)) (Set.Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    intervalIntegrable_neg_log_div_one_add_sq

private lemma continuous_arctan_mul_log : Continuous (fun t : ℝ ↦ Real.arctan t * Real.log t) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · rw [ContinuousAt, Real.arctan_zero, zero_mul]
    have hmaj : Tendsto (fun s : ℝ ↦ |s * Real.log s|) (𝓝 0) (𝓝 0) := by
      have hc := (continuous_abs.comp Real.continuous_mul_log).tendsto 0
      simpa only [Function.comp_def, zero_mul, abs_zero] using hc
    refine squeeze_zero_norm (fun s ↦ ?_) hmaj
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right Real.abs_arctan_le_abs (abs_nonneg _)
  · exact Real.continuous_arctan.continuousAt.mul (Real.continuousAt_log ht)

private lemma setIntegral_Ioo_neg_log_div_one_add_sq_eq_tsum :
    (∫ t in Set.Ioo (0 : ℝ) 1, -Real.log t / (1 + t ^ 2)) =
      ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2) := by
  have hftc : ∫ t in (0 : ℝ)..1, (Real.arctan t / t - (-Real.log t / (1 + t ^ 2))) =
      Real.arctan 1 * Real.log 1 - Real.arctan 0 * Real.log 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      continuous_arctan_mul_log.continuousOn (fun t ht ↦ ?_)
      (intervalIntegrable_arctan_div.sub intervalIntegrable_neg_log_div_one_add_sq)
    refine ((Real.hasDerivAt_arctan t).mul (Real.hasDerivAt_log ht.1.ne')).congr_deriv ?_
    ring
  rw [Real.log_one, mul_zero, Real.arctan_zero, zero_mul, sub_self,
    intervalIntegral.integral_sub intervalIntegrable_arctan_div
      intervalIntegrable_neg_log_div_one_add_sq,
    intervalIntegral_arctan_div_eq_tsum] at hftc
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  linarith

private lemma integrableOn_log_one_add_sq_div_two_Ioo :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.log ((1 + t) ^ 2 / 2) / (1 + t ^ 2))
      (Set.Ioo 0 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.log ((1 + t) ^ 2 / 2) / (1 + t ^ 2))
      (Set.Icc 0 1) := by
    refine ContinuousOn.div (ContinuousOn.log ?_ fun t ht ↦ ?_)
      (continuousOn_const.add (continuousOn_pow 2)) (fun _ _ ↦ by positivity)
    · exact (((continuous_const.add continuous_id).pow 2).div_const 2).continuousOn
    · have ht0 : 0 ≤ t := ht.1
      positivity
  exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma setIntegral_Ioo_log_one_add_sq_div_two_eq_zero :
    (∫ t in Set.Ioo (0 : ℝ) 1, Real.log ((1 + t) ^ 2 / 2) / (1 + t ^ 2)) = 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.log ((1 + t) ^ 2 / 2) / (1 + t ^ 2)
  let φ : ℝ → ℝ := fun t ↦ (1 - t) / (1 + t)
  have hφ_maps : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ t ∈ Set.Ioo (0 : ℝ) 1 := fun t ht ↦ by
    refine ⟨div_pos (by linarith [ht.2]) (by linarith [ht.1]), ?_⟩
    rw [div_lt_one (by linarith [ht.1])]
    linarith [ht.1]
  have hφ_inv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ (φ t) = t := fun t ht ↦ by
    dsimp only [φ]
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 + (1 - t) / (1 + t) ≠ 0 := by
      have : 1 + (1 - t) / (1 + t) = 2 / (1 + t) := by field_simp [h1]; ring
      rw [this]; positivity
    field_simp [h1, h2]; ring
  have hφ_img : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_image]
    exact ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ hφ_maps t ht,
      fun hu ↦ ⟨φ u, hφ_maps u hu, hφ_inv u hu⟩⟩
  have hφ_inj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    rw [← hφ_inv x hx, ← hφ_inv y hy, hxy]
  have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (-2 / (1 + t) ^ 2) (Set.Ioo 0 1) t := fun t ht ↦ by
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have hd := ((hasDerivAt_id' t).const_sub (1 : ℝ)).div
      ((hasDerivAt_id' t).const_add (1 : ℝ)) h1
    exact (hd.congr_deriv (by ring)).hasDerivWithinAt
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hφ_deriv hφ_inj g
  rw [hφ_img] at hcov
  have hcongr : EqOn (fun t : ℝ ↦ |-2 / (1 + t) ^ 2| • g (φ t))
      (fun t : ℝ ↦ -g t) (Set.Ioo 0 1) := fun t ht ↦ by
    dsimp only [g, φ]
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have habs : |-2 / (1 + t) ^ 2| = 2 / (1 + t) ^ 2 := by
      rw [show -2 / (1 + t) ^ 2 = -(2 / (1 + t) ^ 2) by ring, abs_neg, abs_of_pos (by positivity)]
    have harg : (1 + (1 - t) / (1 + t)) ^ 2 / 2 = (((1 + t) ^ 2 / 2))⁻¹ := by
      field_simp [h1.ne']; ring
    have hden : 1 + ((1 - t) / (1 + t)) ^ 2 = 2 * (1 + t ^ 2) / (1 + t) ^ 2 := by
      field_simp [h1.ne']; ring
    have h1t2 : 1 + t ^ 2 ≠ 0 := by positivity
    rw [habs, harg, Real.log_inv, hden, smul_eq_mul]
    field_simp [h1.ne', h1t2]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
    MeasureTheory.integral_neg] at hcov
  change ∫ t in Set.Ioo (0 : ℝ) 1, g t = 0
  linarith

private lemma integrableOn_and_integral_Ioi_catalan_kernel :
    IntegrableOn (fun s : ℝ ↦ Real.log ((1 + s) ^ 2 / (2 * s)) / (2 * (1 + s ^ 2)))
      (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0 : ℝ), Real.log ((1 + s) ^ 2 / (2 * s)) / (2 * (1 + s ^ 2))) =
      ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2) := by
  let ψ : ℝ → ℝ := fun s ↦ Real.log ((1 + s) ^ 2 / (2 * s)) / (2 * (1 + s ^ 2))
  have hsplit_Ioo : EqOn ψ
      (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.log ((1 + t) ^ 2 / 2) / (1 + t ^ 2) +
        (-Real.log t / (1 + t ^ 2)))) (Set.Ioo 0 1) := fun t ht ↦ by
    dsimp only [ψ]
    have ht0 : 0 < t := ht.1
    have hnum : (1 + t) ^ 2 / (2 * t) = ((1 + t) ^ 2 / 2) / t := by ring
    have hpos1 : 0 < (1 + t) ^ 2 / 2 := by positivity
    have h1t2 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    rw [hnum, Real.log_div hpos1.ne' ht0.ne']
    field_simp [h1t2]
    ring
  have hint_Ioo_rhs : IntegrableOn
      (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.log ((1 + t) ^ 2 / 2) / (1 + t ^ 2) +
        (-Real.log t / (1 + t ^ 2)))) (Set.Ioo 0 1) :=
    (integrableOn_log_one_add_sq_div_two_Ioo.add
      integrableOn_neg_log_div_one_add_sq_Ioo).const_mul (1 / 2)
  have hint_Ioo : IntegrableOn ψ (Set.Ioo 0 1) :=
    hint_Ioo_rhs.congr_fun (fun t ht ↦ (hsplit_Ioo ht).symm) measurableSet_Ioo
  have hval_Ioo : (∫ t in Set.Ioo (0 : ℝ) 1, ψ t) =
      (1 / 2 : ℝ) * (∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2)) := by
    rw [setIntegral_congr_fun measurableSet_Ioo hsplit_Ioo, integral_const_mul,
      integral_add integrableOn_log_one_add_sq_div_two_Ioo
        integrableOn_neg_log_div_one_add_sq_Ioo,
      setIntegral_Ioo_log_one_add_sq_div_two_eq_zero,
      setIntegral_Ioo_neg_log_div_one_add_sq_eq_tsum, zero_add]
  have hinv_img : (fun t : ℝ ↦ t⁻¹) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (1 : ℝ) := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact one_lt_inv₀ ht0 |>.2 ht1
    · intro hs
      have hs0 : 0 < s := lt_trans zero_lt_one hs
      exact ⟨s⁻¹, ⟨inv_pos.2 hs0, inv_lt_one_of_one_lt₀ hs⟩, inv_inv s⟩
  have hinv_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ ↦ u⁻¹) (-(t ^ 2)⁻¹) (Set.Ioo (0 : ℝ) 1) t :=
    fun t ht ↦ (hasDerivAt_inv ht.1.ne').hasDerivWithinAt
  have hinv_inj : Set.InjOn (fun u : ℝ ↦ u⁻¹) (Set.Ioo (0 : ℝ) 1) := inv_injective.injOn
  have hpull : EqOn (fun t : ℝ ↦ |-(t ^ 2)⁻¹| • ψ t⁻¹) ψ (Set.Ioo 0 1) := fun t ht ↦ by
    dsimp only [ψ]
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1t : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have h1tinv : (1 + (t⁻¹) ^ 2 : ℝ) ≠ 0 := by positivity
    have habs : |-(t ^ 2)⁻¹| = (t ^ 2)⁻¹ := by
      rw [abs_neg, abs_of_pos (by positivity)]
    have harg : (1 + t⁻¹) ^ 2 / (2 * t⁻¹) = (1 + t) ^ 2 / (2 * t) := by
      field_simp [ht0]; ring
    rw [habs, harg, smul_eq_mul]
    field_simp [ht0, h1t, h1tinv]
    ring
  have hint_Ioi1 : IntegrableOn ψ (Set.Ioi 1) := by
    rw [← hinv_img,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hinv_deriv hinv_inj]
    exact hint_Ioo.congr_fun (fun t ht ↦ (hpull ht).symm) measurableSet_Ioo
  have hval_Ioi1 : (∫ s in Set.Ioi (1 : ℝ), ψ s) =
      (1 / 2 : ℝ) * (∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2)) := by
    rw [← hinv_img,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hinv_deriv hinv_inj,
      setIntegral_congr_fun measurableSet_Ioo hpull, hval_Ioo]
  have hint_Ioc : IntegrableOn ψ (Set.Ioc 0 1) :=
    hint_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hint_Ioi0 : IntegrableOn ψ (Set.Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hint_Ioc.union hint_Ioi1
  refine ⟨hint_Ioi0, ?_⟩
  change (∫ s in Set.Ioi (0 : ℝ), ψ s) = ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi1,
    integral_Ioc_eq_integral_Ioo, hval_Ioo, hval_Ioi1]
  ring

/-- The motivic period integral $I_1(0, 0) = \iint_{\Delta} \frac{dx\,dy}{1 - x^2 - y^2}$ equals
Catalan's constant $G$. -/
theorem motivicPlaneIntegral_one_zero_zero :
    motivicPlaneIntegral 1 0 0 = ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2) := by
  rw [motivicPlaneIntegral_def, motivicIntegral_def,
    setIntegral_congr_set motivicSimplexInterior_ae_eq_motivicSimplex.symm]
  have hcongr : EqOn (motivicIntegrand 1 0 0 0) (fun p ↦ (motivicG p)⁻¹)
      motivicSimplexInterior := fun p _ ↦ by
    rw [motivicIntegrand_def, zpow_zero, zpow_zero, zpow_zero, zpow_one, one_mul, one_mul,
      one_div]
  rw [setIntegral_congr_fun measurableSet_motivicSimplexInterior hcongr]
  have hinv_int : IntegrableOn (fun p ↦ (motivicG p)⁻¹) motivicSimplexInterior :=
    integrableOn_inv_motivicG.mono_set motivicSimplexInterior_subset_motivicSimplex
  have hinv_nn : 0 ≤ᵐ[volume.restrict motivicSimplexInterior] (fun p ↦ (motivicG p)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_motivicSimplexInterior] with p hp
    exact inv_nonneg.2 (motivicG_pos hp).le
  rw [integral_eq_lintegral_of_nonneg_ae hinv_nn hinv_int.aestronglyMeasurable]
  have hmeas_G : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((motivicG p)⁻¹)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_const.sub (measurable_fst.pow_const 2)).sub
        (measurable_snd.pow_const 2)).inv)
  rw [setLIntegral_motivicSimplexInterior_eq_iterated hmeas_G]
  have hstep1 :
      (∫⁻ x in Set.Ioo (0 : ℝ) 1,
        ∫⁻ y in Set.Ioo 0 (1 - x), ENNReal.ofReal ((motivicG (x, y))⁻¹)) =
      ∫⁻ x in Set.Ioo (0 : ℝ) 1,
        ∫⁻ s in Set.Ioo (0 : ℝ) ((1 - x) / x),
          ENNReal.ofReal (x / (1 - (1 + s ^ 2) * x ^ 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hg_eq : (fun y : ℝ ↦ ENNReal.ofReal ((motivicG (x, y))⁻¹)) =
        fun y : ℝ ↦ ENNReal.ofReal (1 / (1 - x ^ 2 - y ^ 2)) := by
      ext y; rw [motivicG_def, one_div]
    rw [hg_eq, lintegral_Ioo_inv_one_sub_sq_sub_sq hx]
  have hmeas_K : Measurable
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 / (1 - (1 + q.2 ^ 2) * q.1 ^ 2))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_fst.div (measurable_const.sub
        ((measurable_const.add (measurable_snd.pow_const 2)).mul
          (measurable_fst.pow_const 2))))
  rw [hstep1, lintegral_swap_motivic_wedge _ hmeas_K]
  have hstep2 :
      (∫⁻ s in Set.Ioi (0 : ℝ),
        ∫⁻ x in Set.Ioo (0 : ℝ) (1 / (1 + s)),
          ENNReal.ofReal (x / (1 - (1 + s ^ 2) * x ^ 2))) =
      ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.log ((1 + s) ^ 2 / (2 * s)) / (2 * (1 + s ^ 2))) :=
    setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ setLIntegral_Ioo_wedge_slice hs
  obtain ⟨hint_ψ, hval_ψ⟩ := integrableOn_and_integral_Ioi_catalan_kernel
  have hψ_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun s : ℝ ↦ Real.log ((1 + s) ^ 2 / (2 * s)) / (2 * (1 + s ^ 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    refine div_nonneg (Real.log_nonneg ?_) (by positivity)
    rw [one_le_div (by positivity)]
    nlinarith [sq_nonneg (s - 1)]
  rw [hstep2, ← integral_eq_lintegral_of_nonneg_ae hψ_nn hint_ψ.aestronglyMeasurable, hval_ψ]

private lemma setIntegral_Ioo_hypergeom_inner {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ y in Set.Ioo (0 : ℝ) 1, 1 / (Real.sqrt (1 - y) * (1 - x * y))) =
      2 / Real.sqrt (x * (1 - x)) * Real.arctan (Real.sqrt (x / (1 - x))) := by
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x := sub_pos.2 hx.2
  let g : ℝ → ℝ := fun y ↦ 1 / (Real.sqrt (1 - y) * (1 - x * y))
  have hcov := integral_Icc_deriv_smul_of_deriv_nonpos (f := fun v : ℝ ↦ 1 - v ^ 2)
    (f' := fun v : ℝ ↦ -2 * v) (g := g)
    (continuousOn_const.sub (continuousOn_pow 2))
    (fun v _ ↦ ((hasDerivAt_pow 2 v).const_sub 1).congr_deriv (by ring))
    (fun v hv ↦ by linarith [hv.1]) zero_le_one
  simp only [one_pow, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at hcov
  rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo] at hcov
  have hpull : EqOn (fun v : ℝ ↦ (-2 * v) • g (1 - v ^ 2))
      (fun v : ℝ ↦ -(2 / ((1 - x) + x * v ^ 2))) (Set.Ioo 0 1) := fun v hv ↦ by
    dsimp only [g]
    have hv0 : v ≠ 0 := hv.1.ne'
    have hden : (1 - x) + x * v ^ 2 ≠ 0 := by positivity
    rw [sub_sub_cancel, Real.sqrt_sq hv.1.le, smul_eq_mul,
      show 1 - x * (1 - v ^ 2) = (1 - x) + x * v ^ 2 by ring]
    field_simp [hv0, hden]
  rw [setIntegral_congr_fun measurableSet_Ioo hpull, integral_neg, neg_inj] at hcov
  change (∫ y in Set.Ioo (0 : ℝ) 1, g y) = _
  rw [← hcov, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let a : ℝ := Real.sqrt (x / (1 - x))
  let c : ℝ := 2 / Real.sqrt (x * (1 - x))
  let F : ℝ → ℝ := fun v ↦ c * Real.arctan (a * v)
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (2 / ((1 - x) + x * v ^ 2)) v := fun v _ ↦ by
    have hinner : HasDerivAt (fun u : ℝ ↦ a * u) (a * 1) v := (hasDerivAt_id v).const_mul a
    have hcomp := ((Real.hasDerivAt_arctan (a * v)).comp v hinner).const_mul c
    refine hcomp.congr_deriv ?_
    dsimp only [a, c]
    rw [Real.sqrt_mul hx0.le, Real.sqrt_div hx0.le, mul_one, mul_pow, div_pow,
      Real.sq_sqrt hx0.le, Real.sq_sqrt h1x.le]
    have hsqx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx0).ne'
    have hsq1x : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.2 h1x).ne'
    have hden : (1 - x) + x * v ^ 2 ≠ 0 := by positivity
    field_simp [hsqx, hsq1x, h1x.ne', hden]
    exact (Real.sq_sqrt h1x.le).symm
  have hcont_iv : Continuous (fun v : ℝ ↦ 2 / ((1 - x) + x * v ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_const.mul (continuous_pow 2)))
      fun v ↦ by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_iv.intervalIntegrable 0 1)]
  simp [F, a, c]

private lemma arctan_two_mul_div_one_sub_sq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Real.arctan (2 * t / (1 - t ^ 2)) = 2 * Real.arctan t := by
  let h : ℝ → ℝ := fun s ↦ Real.arctan (2 * s / (1 - s ^ 2)) - 2 * Real.arctan s
  have hderiv : ∀ s ∈ Set.Icc 0 t, HasDerivAt h 0 s := fun s hs ↦ by
    have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2, ht.2]
    have hnum : HasDerivAt (fun u : ℝ ↦ 2 * u) (2 * 1) s := (hasDerivAt_id s).const_mul 2
    have hden : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (0 - 2 * s ^ (2 - 1)) s :=
      (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)
    have hquot := hnum.div hden h1s2.ne'
    have harctan1 := (Real.hasDerivAt_arctan (2 * s / (1 - s ^ 2))).comp s hquot
    have harctan2 := (Real.hasDerivAt_arctan s).const_mul 2
    refine (harctan1.sub harctan2).congr_deriv ?_
    have h1ps2 : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [h1s2.ne', h1ps2]
    ring
  have hcont : ContinuousOn h (Set.Icc 0 t) := fun s hs ↦
    (hderiv s hs).continuousAt.continuousWithinAt
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ ↦ (0 : ℝ)) ht.1 hcont
    fun s hs ↦ hderiv s ⟨hs.1.le, hs.2.le⟩
  have ht0 : t - 0 ≠ 0 := sub_ne_zero.2 ht.1.ne'
  have hdiff : h t - h 0 = 0 := (div_eq_zero_iff.1 hc.symm).resolve_right ht0
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0, sub_zero] at hdiff
  exact sub_eq_zero.1 hdiff

/-- The hypergeometric period integral
$J_1(0, 0) = \iint_{[0, 1]^2} \frac{x^{-1/2}(1 - y)^{-1/2}}{1 - xy}\,dx\,dy$ equals $8G$, where
$G$ is Catalan's constant. -/
theorem hypergeomPlaneIntegral_one_zero_zero :
    hypergeomPlaneIntegral 1 0 0 =
      8 * (∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2)) := by
  have hshift : (0 : ℤ) - 0 + 1 - 1 = 0 := by ring
  rw [hypergeomPlaneIntegral_def, hshift, hypergeomIntegral_def,
    setIntegral_congr_set unitSquareInterior_ae_eq_unitSquare.symm]
  have hint : IntegrableOn (hypergeomIntegrand 0 0 0)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← unitSquareInterior_def]
    exact ((integrableOn_hypergeomIntegrand_iff 0 0 0).2 ⟨le_rfl, le_rfl, le_rfl⟩).mono_set
      unitSquareInterior_subset_unitSquare
  rw [unitSquareInterior_def, Measure.volume_eq_prod, setIntegral_prod _ hint]
  let g : ℝ → ℝ := fun x ↦ 2 / (x * Real.sqrt (1 - x)) * Real.arctan (Real.sqrt (x / (1 - x)))
  have hslice : EqOn (fun x : ℝ ↦ ∫ y in Set.Ioo (0 : ℝ) 1, hypergeomIntegrand 0 0 0 (x, y))
      g (Set.Ioo 0 1) := fun x hx ↦ by
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 - x := sub_pos.2 hx.2
    have hcongr_y : EqOn (fun y : ℝ ↦ hypergeomIntegrand 0 0 0 (x, y))
        (fun y : ℝ ↦ (Real.sqrt x)⁻¹ * (1 / (Real.sqrt (1 - y) * (1 - x * y))))
        (Set.Ioo 0 1) := fun y _ ↦ by
      dsimp only
      rw [hypergeomIntegrand_def, zpow_zero, zpow_zero, zpow_zero, one_mul, one_mul,
        Real.sqrt_mul hx0.le, mul_assoc, one_div, mul_inv, one_div]
    change (∫ y in Set.Ioo (0 : ℝ) 1, hypergeomIntegrand 0 0 0 (x, y)) = g x
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr_y, integral_const_mul,
      setIntegral_Ioo_hypergeom_inner hx]
    dsimp only [g]
    rw [Real.sqrt_mul hx0.le, ← mul_assoc]
    have hsqx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx0).ne'
    have hsq1x : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.2 h1x).ne'
    congr 1
    field_simp [hsqx, hsq1x, hx0.ne']
    linear_combination -(Real.sq_sqrt hx0.le)
  rw [setIntegral_congr_fun measurableSet_Ioo hslice]
  let φ : ℝ → ℝ := fun t ↦ (2 * t / (1 + t ^ 2)) ^ 2
  let φ' : ℝ → ℝ := fun t ↦ 8 * t * (1 - t ^ 2) / (1 + t ^ 2) ^ 3
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    (((by fun_prop : Continuous fun t : ℝ ↦ 2 * t).div
      (by fun_prop : Continuous fun t : ℝ ↦ 1 + t ^ 2) fun t ↦ by positivity).pow 2).continuousOn
  have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t _ ↦ by
    have h1t2 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have hnum : HasDerivAt (fun u : ℝ ↦ 2 * u) (2 * 1) t := (hasDerivAt_id t).const_mul 2
    have hden : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (0 + 2 * t ^ (2 - 1)) t :=
      (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
    have hquot := hnum.div hden h1t2
    have hsq := (hasDerivAt_pow 2 (2 * t / (1 + t ^ 2))).comp t hquot
    refine hsq.congr_deriv ?_
    dsimp only [φ']
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [h1t2]
    ring
  have hφ_nn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ φ' t := fun t ht ↦ by
    dsimp only [φ']
    have ht0 : 0 < t := ht.1
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    positivity
  have hcov := integral_Icc_deriv_smul_of_deriv_nonneg hφ_cont hφ_deriv hφ_nn zero_le_one (g := g)
  have hφ0 : φ 0 = 0 := by norm_num [φ]
  have hφ1 : φ 1 = 1 := by norm_num [φ]
  rw [hφ0, hφ1, integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo] at hcov
  rw [← hcov]
  have hpulled : EqOn (fun t : ℝ ↦ φ' t • g (φ t))
      (fun t : ℝ ↦ 8 * (Real.arctan t / t)) (Set.Ioo 0 1) := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h1pt2 : 0 < 1 + t ^ 2 := by positivity
    have h1mφ : 1 - φ t = ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 := by
      dsimp only [φ]; field_simp [h1pt2.ne']; ring
    have hsqrt_1mφ : Real.sqrt (1 - φ t) = (1 - t ^ 2) / (1 + t ^ 2) := by
      rw [h1mφ, Real.sqrt_sq (by positivity)]
    have hquot_φ : φ t / (1 - φ t) = (2 * t / (1 - t ^ 2)) ^ 2 := by
      rw [h1mφ]; dsimp only [φ]; field_simp [h1pt2.ne', h1mt2.ne']
    have hsqrt_quot : Real.sqrt (φ t / (1 - φ t)) = 2 * t / (1 - t ^ 2) := by
      rw [hquot_φ, Real.sqrt_sq (by positivity)]
    dsimp only [g]
    rw [hsqrt_1mφ, hsqrt_quot, arctan_two_mul_div_one_sub_sq ht, smul_eq_mul]
    dsimp only [φ, φ']
    field_simp [ht0.ne', h1mt2.ne', h1pt2.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hpulled, integral_const_mul,
    setIntegral_Ioo_arctan_div_eq_tsum]

/-- The renormalized hypergeometric period integral $\widehat{J}_1(0, 0) = A_1(0, 0) J_1(0, 0)$
equals Catalan's constant $G$. -/
theorem renormHypergeomIntegral_one_zero_zero :
    renormHypergeomIntegral 1 0 0 = ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2) := by
  rw [renormHypergeomIntegral_def, gammaFactor_one_zero_zero, hypergeomPlaneIntegral_one_zero_zero]
  ring

/-- At the initial parameters $(\varepsilon, m, n) = (1, 0, 0)$, the motivic period integral
$I_1(0, 0)$ equals the renormalized hypergeometric period integral $\widehat{J}_1(0, 0)$. -/
theorem motivicPlaneIntegral_one_zero_zero_eq :
    motivicPlaneIntegral 1 0 0 = renormHypergeomIntegral 1 0 0 := by
  rw [motivicPlaneIntegral_one_zero_zero, renormHypergeomIntegral_one_zero_zero]

end Papers.arxiv_2609_26308
