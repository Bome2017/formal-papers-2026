module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Christophe Vignat, "Multiple
   harmonic star sums involving central binomial coefficients as weights", arXiv:2610.35021
   (v1), https://arxiv.org/abs/2610.35021. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2610_35021.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maclaurin Series of Powers of Arcsin and General Hypergeometric Identity (`arXiv:2610.35021v1`)

Formalizes Section 4, Remark 2 and Theorem 4.1 of Karl Dilcher and Christophe Vignat,
*Multiple harmonic star sums involving central binomial coefficients as weights*
(`arXiv:2610.35021v1`, `harmonic4.tex`), completely under standard
Lean axioms:

1. **Maclaurin series of $(\arcsin x)^m$**: for all $r \ge 0$ and $|x| \le 1$,
   - $(\arcsin x)^{2r+1} = (2r+1)! \sum_{k=0}^\infty
       \frac{\binom{2k}{k} t_k(\{2\}^r)}{4^k} \cdot \frac{x^{2k+1}}{2k+1}$,
   - $(\arcsin x)^{2r+2} = \frac{(2r+2)!}{4^r} \sum_{k=1}^\infty
       \frac{4^k H_{k-1}(\{2\}^r)}{\binom{2k}{k} 2k} \cdot \frac{x^{2k}}{2k}$,
   including the $r = 0$, $x = 1$ specialization
   $\sum_{k=0}^\infty \frac{4^{k+1}}{\binom{2k+2}{k+1} (k+1)^2} = \frac{\pi^2}{2}$.
2. **General finite product-sum identity**: over any field $K$, for $\ell \le n$ and a sequence
   $a$ with $a_\ell = 1$ and $a_j \ne 1$ for $j \ge \ell + 1$,
   $\sum_{k=\ell}^n \prod_{j=\ell}^{k-1} \frac{a_j}{a_{j+1}-1} =
   a_n \prod_{j=\ell}^{n-1} \frac{a_j}{a_{j+1}-1}$,
   together with its specializations over $\mathbb{R}$ and $\mathbb{C}$ and direct recoveries of
   equations `\eqref{2.4}` and `\eqref{2.10}`.

## Main declarations

- `Papers.arxiv_2610_35021.arcsinOddTerm`,
  `Papers.arxiv_2610_35021.arcsinEvenTerm`: series terms for $(\arcsin x)^{2r+1}$ and
  $(\arcsin x)^{2r+2}$.
- `Papers.arxiv_2610_35021.hasSum_arcsin_odd_pow`,
  `Papers.arxiv_2610_35021.hasSum_arcsin_even_pow`,
  `Papers.arxiv_2610_35021.hasSum_arcsin_even_pow_succ`: Maclaurin `HasSum` identities on
  $|x| \le 1$.
- `Papers.arxiv_2610_35021.hasSum_four_pow_div_centralBinom_mul_sq`: evaluation of
  $\sum_{k=0}^\infty \frac{4^{k+1}}{\binom{2k+2}{k+1}(k+1)^2} = \frac{\pi^2}{2}$.
- `Papers.arxiv_2610_35021.theorem_4_1`,
  `Papers.arxiv_2610_35021.theorem_4_1_real`,
  `Papers.arxiv_2610_35021.theorem_4_1_complex`: finite sum-product identity over an arbitrary
  field, $\mathbb{R}$, and $\mathbb{C}$.
- `Papers.arxiv_2610_35021.theorem_4_1_recover_odd`,
  `Papers.arxiv_2610_35021.theorem_4_1_recover_even`,
  `Papers.arxiv_2610_35021.theorem_4_1_recover_even_shifted`: direct recoveries of `\eqref{2.4}`
  and `\eqref{2.10}` (both unshifted and $+1$-shifted) from `theorem_4_1`.

## Source correspondence

- Section 4, Item 2 (`harmonic4.tex:361-373`): `arcsinOddTerm`, `arcsinEvenTerm`,
  `hasSum_arcsin_odd_pow`, `hasSum_arcsin_even_pow`, `hasSum_arcsin_even_pow_succ`,
  `hasSum_four_pow_div_centralBinom_mul_sq`.
- Section 4, Theorem 4.1 (`\eqref{4.4}`, `harmonic4.tex:381-395`): `theorem_4_1`,
  `theorem_4_1_real`, `theorem_4_1_complex`, `theorem_4_1_recover_odd`,
  `theorem_4_1_recover_even`, `theorem_4_1_recover_even_shifted`.

## Formalization notes

- At `harmonic4.tex:392`, the paper writes $a_{j,\ell} = (2j+1)^2/(2\ell+1)^2$ to recover
  `\eqref{2.10}` (`harmonic4.tex:254-255`), which yields the $+1$-shifted identity
  (`theorem_4_1_recover_even_shifted`); the sequence that directly recovers `\eqref{2.10}`
  unshifted for $1 \le \ell \le n$ is $a_{j,\ell} = (2j-1)^2/(2\ell-1)^2$
  (`theorem_4_1_recover_even`).
-/

public section

namespace Papers.arxiv_2610_35021

open Finset

section ArcsinTerms

/-- The $k$-th Maclaurin series term for $(\arcsin x)^{2r+1}$ involving $t_k(\{2\}^r)$. -/
noncomputable def arcsinOddTerm (r : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  ((2 * r + 1).factorial : ℝ) *
    ((Nat.centralBinom k : ℝ) * multipleTHarmonicSum k (List.replicate r 2) / (4 : ℝ) ^ k) *
    (x ^ (2 * k + 1) / (2 * (k : ℝ) + 1))

/-- Defining formula for `arcsinOddTerm`. -/
theorem arcsinOddTerm_def (r : ℕ) (x : ℝ) (k : ℕ) :
    arcsinOddTerm r x k =
      ((2 * r + 1).factorial : ℝ) *
        ((Nat.centralBinom k : ℝ) * multipleTHarmonicSum k (List.replicate r 2) /
          (4 : ℝ) ^ k) *
        (x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) := by
  rfl

/-- The $k$-th Maclaurin series term for $(\arcsin x)^{2r+2}$ involving $H_{k-1}(\{2\}^r)$,
vanishing at $k = 0$. -/
noncomputable def arcsinEvenTerm (r : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else
    ((2 * r + 2).factorial : ℝ) / (4 : ℝ) ^ r *
      ((4 : ℝ) ^ k * multipleHarmonicSum (k - 1) (List.replicate r 2) /
        ((Nat.centralBinom k : ℝ) * (2 * (k : ℝ)))) *
      (x ^ (2 * k) / (2 * (k : ℝ)))

/-- Defining formula for `arcsinEvenTerm`. -/
theorem arcsinEvenTerm_def (r : ℕ) (x : ℝ) (k : ℕ) :
    arcsinEvenTerm r x k =
      if k = 0 then 0
      else
        ((2 * r + 2).factorial : ℝ) / (4 : ℝ) ^ r *
          ((4 : ℝ) ^ k * multipleHarmonicSum (k - 1) (List.replicate r 2) /
            ((Nat.centralBinom k : ℝ) * (2 * (k : ℝ)))) *
          (x ^ (2 * k) / (2 * (k : ℝ))) := by
  rfl

/-- At $k = 0$, `arcsinEvenTerm` vanishes. -/
@[simp, grind =]
theorem arcsinEvenTerm_zero (r : ℕ) (x : ℝ) : arcsinEvenTerm r x 0 = 0 := by
  simp [arcsinEvenTerm_def]

/-- Simplified formula for `arcsinEvenTerm` at a successor index $k + 1$. -/
@[simp]
theorem arcsinEvenTerm_succ (r : ℕ) (x : ℝ) (k : ℕ) :
    arcsinEvenTerm r x (k + 1) =
      ((2 * r + 2).factorial : ℝ) / (4 : ℝ) ^ r *
        ((4 : ℝ) ^ (k + 1) * multipleHarmonicSum k (List.replicate r 2) /
          ((Nat.centralBinom (k + 1) : ℝ) * (2 * ((k : ℝ) + 1)))) *
        (x ^ (2 * (k + 1)) / (2 * ((k : ℝ) + 1))) := by
  simp [arcsinEvenTerm_def]

end ArcsinTerms

section HarmonicUniformBounds

private lemma harmonic_sq_sum_le_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hstep : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
      rw [div_sub_div _ _ hk0.ne' (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast; linarith

private lemma harmonic_sq_sum_le (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
  rcases n with _ | n
  · norm_num
  · have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    linarith [harmonic_sq_sum_le_of_pos (Nat.succ_pos n), one_div_pos.mpr hpos]

private lemma oddHarmonic_sq_sum_le_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (j : ℝ) - 1) ^ 2 ≤ 2 - 1 / (2 * (n : ℝ) - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < 2 * ((k : ℝ) + 1) - 1 := by linarith
    have hstep : (1 : ℝ) / (2 * ((k : ℝ) + 1) - 1) ^ 2 ≤
        1 / (2 * (k : ℝ) - 1) - 1 / (2 * ((k : ℝ) + 1) - 1) := by
      rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast; linarith

private lemma oddHarmonic_sq_sum_le (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (j : ℝ) - 1) ^ 2 ≤ 2 := by
  rcases n with _ | n
  · norm_num
  · have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have hpos : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) - 1 := by linarith
    linarith [oddHarmonic_sq_sum_le_of_pos (Nat.succ_pos n), one_div_pos.mpr hpos]

private lemma multipleHarmonicSum_nonneg (n r e : ℕ) :
    0 ≤ multipleHarmonicSum n (List.replicate r e) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [multipleHarmonicSum_replicate_succ]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (ih (j - 1))

private lemma multipleTHarmonicSum_nonneg (n r e : ℕ) :
    0 ≤ multipleTHarmonicSum n (List.replicate r e) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [multipleTHarmonicSum_replicate_succ]
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    exact mul_nonneg (div_nonneg zero_le_one (pow_nonneg (by linarith) e)) (ih (j - 1))

private lemma multipleHarmonicSum_replicate_two_le (n r : ℕ) :
    multipleHarmonicSum n (List.replicate r 2) ≤ (2 : ℝ) ^ r := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [multipleHarmonicSum_replicate_succ, pow_succ']
    calc
      ∑ j ∈ Finset.Icc 1 n,
          (1 / (j : ℝ) ^ 2) * multipleHarmonicSum (j - 1) (List.replicate r 2)
          ≤ ∑ j ∈ Finset.Icc 1 n, (1 / (j : ℝ) ^ 2) * (2 : ℝ) ^ r :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih (j - 1)) (by positivity)
      _ = (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) * (2 : ℝ) ^ r := (Finset.sum_mul ..).symm
      _ ≤ 2 * (2 : ℝ) ^ r := mul_le_mul_of_nonneg_right (harmonic_sq_sum_le n) (by positivity)

private lemma multipleTHarmonicSum_replicate_two_le (n r : ℕ) :
    multipleTHarmonicSum n (List.replicate r 2) ≤ (2 : ℝ) ^ r := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [multipleTHarmonicSum_replicate_succ, pow_succ']
    calc
      ∑ j ∈ Finset.Icc 1 n,
          (1 / (2 * (j : ℝ) - 1) ^ 2) * multipleTHarmonicSum (j - 1) (List.replicate r 2)
          ≤ ∑ j ∈ Finset.Icc 1 n, (1 / (2 * (j : ℝ) - 1) ^ 2) * (2 : ℝ) ^ r :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih (j - 1)) (by positivity)
      _ = (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (j : ℝ) - 1) ^ 2) * (2 : ℝ) ^ r :=
        (Finset.sum_mul ..).symm
      _ ≤ 2 * (2 : ℝ) ^ r := mul_le_mul_of_nonneg_right (oddHarmonic_sq_sum_le n) (by positivity)

end HarmonicUniformBounds

section ArcsinSeriesCore

private noncomputable def oddCoeff (r k : ℕ) : ℝ :=
  Real.centralBinomHalf k * multipleTHarmonicSum k (List.replicate r 2) / (2 * (k : ℝ) + 1)

private noncomputable def oddCoeff1 (r k : ℕ) : ℝ :=
  Real.centralBinomHalf k * multipleTHarmonicSum k (List.replicate r 2)

private noncomputable def evenCoeff (r k : ℕ) : ℝ :=
  multipleHarmonicSum k (List.replicate r 2) /
    ((4 : ℝ) ^ r * Real.centralBinomHalf (k + 1) * (2 * ((k : ℝ) + 1)) ^ 2)

private noncomputable def evenCoeff1 (r k : ℕ) : ℝ :=
  multipleHarmonicSum k (List.replicate r 2) /
    ((4 : ℝ) ^ r * Real.centralBinomHalf (k + 1) * (2 * ((k : ℝ) + 1)))

private noncomputable def evenCoeff2 (r k : ℕ) : ℝ :=
  (2 * (k : ℝ) + 1) * evenCoeff1 r k

private noncomputable def oddSeries (r : ℕ) (x : ℝ) : ℝ :=
  ∑' k, oddCoeff r k * x ^ (2 * k + 1)

private noncomputable def oddDeriv1 (r : ℕ) (x : ℝ) : ℝ :=
  ∑' k, oddCoeff1 r k * x ^ (2 * k)

private noncomputable def oddDeriv2 (r : ℕ) (x : ℝ) : ℝ :=
  ∑' k, ((2 * k : ℕ) : ℝ) * oddCoeff1 r k * x ^ (2 * k - 1)

private noncomputable def evenSeries (r : ℕ) (x : ℝ) : ℝ :=
  ∑' k, evenCoeff r k * x ^ (2 * k + 2)

private noncomputable def evenDeriv1 (r : ℕ) (x : ℝ) : ℝ :=
  ∑' k, evenCoeff1 r k * x ^ (2 * k + 1)

private noncomputable def evenDeriv2 (r : ℕ) (x : ℝ) : ℝ :=
  ∑' k, evenCoeff2 r k * x ^ (2 * k)

private lemma arcsinOddTerm_eq_mul_oddCoeff (r : ℕ) (x : ℝ) (k : ℕ) :
    arcsinOddTerm r x k = ((2 * r + 1).factorial : ℝ) * (oddCoeff r k * x ^ (2 * k + 1)) := by
  rw [arcsinOddTerm_def, oddCoeff, Real.centralBinomHalf_def]
  ring

private lemma arcsinEvenTerm_succ_eq_mul_evenCoeff (r : ℕ) (x : ℝ) (k : ℕ) :
    arcsinEvenTerm r x (k + 1) =
      ((2 * r + 2).factorial : ℝ) * (evenCoeff r k * x ^ (2 * k + 2)) := by
  rw [arcsinEvenTerm_succ, evenCoeff, Real.centralBinomHalf_def]
  have hc_ne : (Nat.centralBinom (k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (k + 1)).ne'
  have h4_ne : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  have hk_ne : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  have hr_ne : (4 : ℝ) ^ r ≠ 0 := by positivity
  rw [show 2 * (k + 1) = 2 * k + 2 by ring]
  field_simp [hc_ne, h4_ne, hk_ne, hr_ne]

private lemma oddCoeff1_nonneg (r k : ℕ) : 0 ≤ oddCoeff1 r k :=
  mul_nonneg (Real.centralBinomHalf_pos k).le (multipleTHarmonicSum_nonneg k r 2)

private lemma oddCoeff1_le (r k : ℕ) : oddCoeff1 r k ≤ (2 : ℝ) ^ r := by
  simpa [oddCoeff1] using mul_le_mul (Real.centralBinomHalf_le_one k)
    (multipleTHarmonicSum_replicate_two_le k r) (multipleTHarmonicSum_nonneg k r 2) zero_le_one

private lemma oddCoeff_nonneg (r k : ℕ) : 0 ≤ oddCoeff r k :=
  div_nonneg (oddCoeff1_nonneg r k) (by positivity)

private lemma evenCoeff_nonneg (r k : ℕ) : 0 ≤ evenCoeff r k := by
  have := (Real.centralBinomHalf_pos (k + 1)).le
  exact div_nonneg (multipleHarmonicSum_nonneg k r 2) (by positivity)

private lemma evenCoeff1_nonneg (r k : ℕ) : 0 ≤ evenCoeff1 r k := by
  have := (Real.centralBinomHalf_pos (k + 1)).le
  exact div_nonneg (multipleHarmonicSum_nonneg k r 2) (by positivity)

private lemma inv_centralBinomHalf_succ_mul_le (k : ℕ) :
    1 / (Real.centralBinomHalf (k + 1) * (2 * ((k : ℝ) + 1))) ≤
      1 / Real.sqrt ((k : ℝ) + 1) := by
  have hc := Real.centralBinomHalf_pos (k + 1)
  have hcb : 1 / (2 * Real.sqrt ((k : ℝ) + 1)) ≤ Real.centralBinomHalf (k + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      Real.inv_two_mul_sqrt_le_centralBinomHalf (Nat.succ_pos k)
  have hden : Real.sqrt ((k : ℝ) + 1) ≤ Real.centralBinomHalf (k + 1) * (2 * ((k : ℝ) + 1)) := by
    have hsq_eq : Real.sqrt ((k : ℝ) + 1) =
        (1 / (2 * Real.sqrt ((k : ℝ) + 1))) * (2 * ((k : ℝ) + 1)) := by
      field_simp
      rw [Real.sq_sqrt (by positivity)]
    calc
      Real.sqrt ((k : ℝ) + 1)
          = (1 / (2 * Real.sqrt ((k : ℝ) + 1))) * (2 * ((k : ℝ) + 1)) := hsq_eq
      _ ≤ Real.centralBinomHalf (k + 1) * (2 * ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hcb (by positivity)
  exact one_div_le_one_div_of_le (by positivity) hden

private lemma evenCoeff1_le (r k : ℕ) : evenCoeff1 r k ≤ (2 : ℝ) ^ r := by
  have hc := Real.centralBinomHalf_pos (k + 1)
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact Real.one_le_sqrt.mpr (by linarith)
  have hinv_le : 1 / ((4 : ℝ) ^ r * Real.centralBinomHalf (k + 1) * (2 * ((k : ℝ) + 1))) ≤ 1 := by
    calc
      1 / ((4 : ℝ) ^ r * Real.centralBinomHalf (k + 1) * (2 * ((k : ℝ) + 1)))
          = (1 / (4 : ℝ) ^ r) * (1 / (Real.centralBinomHalf (k + 1) * (2 * ((k : ℝ) + 1)))) := by
            field_simp [hc.ne']
      _ ≤ 1 * (1 / Real.sqrt ((k : ℝ) + 1)) :=
        mul_le_mul (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
          (inv_centralBinomHalf_succ_mul_le k) (by positivity) zero_le_one
      _ ≤ 1 := by simpa using div_le_one_of_le₀ hsqrt_ge (by positivity)
  rw [evenCoeff1, div_eq_mul_inv, ← one_div]
  calc
    multipleHarmonicSum k (List.replicate r 2) *
        (1 / ((4 : ℝ) ^ r * Real.centralBinomHalf (k + 1) * (2 * ((k : ℝ) + 1))))
        ≤ (2 : ℝ) ^ r * 1 :=
      mul_le_mul (multipleHarmonicSum_replicate_two_le k r) hinv_le
        (by positivity) (by positivity)
    _ = (2 : ℝ) ^ r := mul_one _

private lemma evenCoeff2_nonneg (r k : ℕ) : 0 ≤ evenCoeff2 r k :=
  mul_nonneg (by positivity) (evenCoeff1_nonneg r k)

private lemma evenCoeff2_le (r k : ℕ) : evenCoeff2 r k ≤ 2 * (2 : ℝ) ^ r * ((k : ℝ) + 1) := by
  rw [evenCoeff2]
  calc
    (2 * (k : ℝ) + 1) * evenCoeff1 r k ≤ (2 * ((k : ℝ) + 1)) * (2 : ℝ) ^ r :=
      mul_le_mul (by linarith) (evenCoeff1_le r k) (evenCoeff1_nonneg r k) (by positivity)
    _ = 2 * (2 : ℝ) ^ r * ((k : ℝ) + 1) := by ring

private lemma rpow_three_halves_eq (k : ℕ) :
    (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) = ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) := by
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  push_cast; ring

private lemma summable_inv_rpow_three_halves :
    Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num))

private lemma oddCoeff_le_inv_rpow (r k : ℕ) :
    oddCoeff r k ≤ (2 : ℝ) ^ r * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  rw [oddCoeff, rpow_three_halves_eq]
  have hcb : Real.centralBinomHalf k ≤ 1 / Real.sqrt (2 * (k : ℝ) + 1) :=
    Real.centralBinomHalf_le_inv_sqrt k
  have hinv_le : Real.centralBinomHalf k / (2 * (k : ℝ) + 1) ≤
      (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ := by
    calc
      Real.centralBinomHalf k / (2 * (k : ℝ) + 1)
          ≤ (1 / Real.sqrt (2 * (k : ℝ) + 1)) / (2 * (k : ℝ) + 1) :=
        div_le_div_of_nonneg_right hcb (by positivity)
      _ = ((2 * (k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1))⁻¹ := by
        rw [div_div, mul_comm (Real.sqrt _), one_div]
      _ ≤ (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith))
          (by positivity) (by positivity)
  calc
    Real.centralBinomHalf k * multipleTHarmonicSum k (List.replicate r 2) / (2 * (k : ℝ) + 1)
        = (Real.centralBinomHalf k / (2 * (k : ℝ) + 1)) *
            multipleTHarmonicSum k (List.replicate r 2) := by ring
    _ ≤ (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ * (2 : ℝ) ^ r :=
      mul_le_mul hinv_le (multipleTHarmonicSum_replicate_two_le k r)
        (multipleTHarmonicSum_nonneg k r 2) (by positivity)
    _ = (2 : ℝ) ^ r * (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ := mul_comm _ _

private lemma evenCoeff_le_inv_rpow (r k : ℕ) :
    evenCoeff r k ≤ (2 : ℝ) ^ r * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hc := Real.centralBinomHalf_pos (k + 1)
  rw [evenCoeff, rpow_three_halves_eq]
  have hinv : 1 / ((4 : ℝ) ^ r * Real.centralBinomHalf (k + 1) * (2 * ((k : ℝ) + 1)) ^ 2) ≤
      (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ := by
    have h1 : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    calc
      1 / ((4 : ℝ) ^ r * Real.centralBinomHalf (k + 1) * (2 * ((k : ℝ) + 1)) ^ 2)
          = (1 / (4 : ℝ) ^ r) * (1 / (Real.centralBinomHalf (k + 1) * (2 * ((k : ℝ) + 1)))) *
              (1 / (2 * ((k : ℝ) + 1))) := by field_simp [hc.ne']
      _ ≤ 1 * (1 / Real.sqrt ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)) :=
        mul_le_mul (mul_le_mul (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
          (inv_centralBinomHalf_succ_mul_le k) (by positivity) zero_le_one)
          h1 (by positivity) (by positivity)
      _ = (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ := by field_simp
  rw [div_eq_mul_inv, ← one_div]
  exact mul_le_mul (multipleHarmonicSum_replicate_two_le k r) hinv
    (by positivity) (by positivity)

private lemma norm_oddCoeff_mul_pow_le (r : ℕ) {x : ℝ} (hx : |x| ≤ 1) (k : ℕ) :
    ‖oddCoeff r k * x ^ (2 * k + 1)‖ ≤ (2 : ℝ) ^ r * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (oddCoeff_nonneg r k), abs_pow]
  calc
    oddCoeff r k * |x| ^ (2 * k + 1) ≤ oddCoeff r k * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg x) hx) (oddCoeff_nonneg r k)
    _ ≤ (2 : ℝ) ^ r * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      simpa using oddCoeff_le_inv_rpow r k

private lemma norm_evenCoeff_mul_pow_le (r : ℕ) {x : ℝ} (hx : |x| ≤ 1) (k : ℕ) :
    ‖evenCoeff r k * x ^ (2 * k + 2)‖ ≤ (2 : ℝ) ^ r * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (evenCoeff_nonneg r k), abs_pow]
  calc
    evenCoeff r k * |x| ^ (2 * k + 2) ≤ evenCoeff r k * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg x) hx) (evenCoeff_nonneg r k)
    _ ≤ (2 : ℝ) ^ r * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      simpa using evenCoeff_le_inv_rpow r k

private lemma summable_oddCoeff_mul_pow (r : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    Summable (fun k ↦ oddCoeff r k * x ^ (2 * k + 1)) :=
  .of_norm_bounded (summable_inv_rpow_three_halves.mul_left ((2 : ℝ) ^ r))
    (norm_oddCoeff_mul_pow_le r hx)

private lemma summable_evenCoeff_mul_pow (r : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    Summable (fun k ↦ evenCoeff r k * x ^ (2 * k + 2)) :=
  .of_norm_bounded (summable_inv_rpow_three_halves.mul_left ((2 : ℝ) ^ r))
    (norm_evenCoeff_mul_pow_le r hx)

private lemma continuousOn_oddSeries (r : ℕ) :
    ContinuousOn (oddSeries r) (Set.Icc (-1 : ℝ) 1) :=
  continuousOn_tsum
    (fun k ↦ (continuous_const.mul (continuous_pow (2 * k + 1))).continuousOn)
    (summable_inv_rpow_three_halves.mul_left ((2 : ℝ) ^ r))
    fun k _ hx ↦ norm_oddCoeff_mul_pow_le r (abs_le.mpr hx) k

private lemma continuousOn_evenSeries (r : ℕ) :
    ContinuousOn (evenSeries r) (Set.Icc (-1 : ℝ) 1) :=
  continuousOn_tsum
    (fun k ↦ (continuous_const.mul (continuous_pow (2 * k + 2))).continuousOn)
    (summable_inv_rpow_three_halves.mul_left ((2 : ℝ) ^ r))
    fun k _ hx ↦ norm_evenCoeff_mul_pow_le r (abs_le.mpr hx) k

private lemma summable_succ_sq_mul_pow_two (C : ℝ) {R : ℝ} (hR1 : R < 1) (hR0 : 0 ≤ R) :
    Summable (fun k : ℕ ↦ C * ((k : ℝ) + 1) ^ 2 * R ^ (2 * k)) := by
  have hnorm : ‖R ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg R)]
    nlinarith
  have h2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * (R ^ 2) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have h1 : Summable (fun k : ℕ ↦ 2 * ((k : ℝ) ^ 1 * (R ^ 2) ^ k)) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).mul_left 2
  have h0 : Summable (fun k : ℕ ↦ (R ^ 2) ^ k) := summable_geometric_of_norm_lt_one hnorm
  refine (((h2.add h1).add h0).mul_left C).congr fun k ↦ ?_
  rw [pow_mul]; ring

private lemma norm_oddCoeff1_mul_pow_le (r : ℕ) {R y : ℝ} (hy : y ∈ Set.Ioo (-R) R) (k : ℕ) :
    ‖oddCoeff1 r k * y ^ (2 * k)‖ ≤ (2 : ℝ) ^ r * ((k : ℝ) + 1) ^ 2 * R ^ (2 * k) := by
  have hR0 : 0 < R := by linarith [hy.1, hy.2]
  have hyR : |y| ≤ R := (abs_lt.mpr hy).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (oddCoeff1_nonneg r k), abs_pow]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  calc
    oddCoeff1 r k * |y| ^ (2 * k) ≤ (2 : ℝ) ^ r * R ^ (2 * k) :=
      mul_le_mul (oddCoeff1_le r k) (pow_le_pow_left₀ (abs_nonneg y) hyR _)
        (by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ r * ((k : ℝ) + 1) ^ 2 * R ^ (2 * k) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1) (by positivity)

private lemma norm_oddDeriv2_term_le (r : ℕ) {R y : ℝ} (hR0 : 0 < R)
    (hy : y ∈ Set.Ioo (-R) R) (k : ℕ) :
    ‖((2 * k : ℕ) : ℝ) * oddCoeff1 r k * y ^ (2 * k - 1)‖ ≤
      2 * (2 : ℝ) ^ r / R * ((k : ℝ) + 1) ^ 2 * R ^ (2 * k) := by
  have hyR : |y| ≤ R := (abs_lt.mpr hy).le
  rcases k with _ | k
  · simp only [mul_zero, Nat.cast_zero, zero_mul, norm_zero]; positivity
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (oddCoeff1_nonneg r (k + 1)), abs_pow,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    have hRpow : R ^ (2 * (k + 1)) = R ^ (2 * k + 1) * R := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
    have hpow : |y| ^ (2 * k + 1) ≤ (1 / R) * R ^ (2 * (k + 1)) := by
      calc
        |y| ^ (2 * k + 1) ≤ R ^ (2 * k + 1) := pow_le_pow_left₀ (abs_nonneg y) hyR _
        _ = (1 / R) * R ^ (2 * (k + 1)) := by rw [hRpow]; field_simp [hR0.ne']
    have hcoeff : ((2 * (k + 1) : ℕ) : ℝ) * oddCoeff1 r (k + 1) ≤
        2 * (2 : ℝ) ^ r * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hle : (k : ℝ) + 1 ≤ ((k : ℝ) + 1 + 1) ^ 2 := by nlinarith
      calc
        2 * ((k : ℝ) + 1) * oddCoeff1 r (k + 1)
            ≤ 2 * ((k : ℝ) + 1) * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left (oddCoeff1_le r (k + 1)) (by positivity)
        _ ≤ 2 * ((k : ℝ) + 1 + 1) ^ 2 * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle zero_le_two) (by positivity)
        _ = 2 * (2 : ℝ) ^ r * ((k : ℝ) + 1 + 1) ^ 2 := by ring
    calc
      ((2 * (k + 1) : ℕ) : ℝ) * oddCoeff1 r (k + 1) * |y| ^ (2 * k + 1)
          ≤ (2 * (2 : ℝ) ^ r * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) *
              ((1 / R) * R ^ (2 * (k + 1))) :=
        mul_le_mul hcoeff hpow (by positivity) (by positivity)
      _ = 2 * (2 : ℝ) ^ r / R * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * R ^ (2 * (k + 1)) := by ring

private lemma norm_evenCoeff1_mul_pow_le (r : ℕ) {R y : ℝ} (hR1 : R < 1)
    (hy : y ∈ Set.Ioo (-R) R) (k : ℕ) :
    ‖evenCoeff1 r k * y ^ (2 * k + 1)‖ ≤ (2 : ℝ) ^ r * ((k : ℝ) + 1) ^ 2 * R ^ (2 * k) := by
  have hR0 : 0 < R := by linarith [hy.1, hy.2]
  have hyR : |y| ≤ R := (abs_lt.mpr hy).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (evenCoeff1_nonneg r k), abs_pow]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  have hpow : |y| ^ (2 * k + 1) ≤ R ^ (2 * k) := by
    calc
      |y| ^ (2 * k + 1) ≤ R ^ (2 * k + 1) := pow_le_pow_left₀ (abs_nonneg y) hyR _
      _ = R ^ (2 * k) * R := pow_succ R (2 * k)
      _ ≤ R ^ (2 * k) * 1 := mul_le_mul_of_nonneg_left hR1.le (by positivity)
      _ = R ^ (2 * k) := mul_one _
  calc
    evenCoeff1 r k * |y| ^ (2 * k + 1) ≤ (2 : ℝ) ^ r * R ^ (2 * k) :=
      mul_le_mul (evenCoeff1_le r k) hpow (by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ r * ((k : ℝ) + 1) ^ 2 * R ^ (2 * k) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1) (by positivity)

private lemma norm_evenCoeff2_mul_pow_le (r : ℕ) {R y : ℝ} (hy : y ∈ Set.Ioo (-R) R) (k : ℕ) :
    ‖evenCoeff2 r k * y ^ (2 * k)‖ ≤ 2 * (2 : ℝ) ^ r * ((k : ℝ) + 1) ^ 2 * R ^ (2 * k) := by
  have hR0 : 0 < R := by linarith [hy.1, hy.2]
  have hyR : |y| ≤ R := (abs_lt.mpr hy).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (evenCoeff2_nonneg r k), abs_pow]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  calc
    evenCoeff2 r k * |y| ^ (2 * k) ≤ (2 * (2 : ℝ) ^ r * ((k : ℝ) + 1)) * R ^ (2 * k) :=
      mul_le_mul (evenCoeff2_le r k) (pow_le_pow_left₀ (abs_nonneg y) hyR _)
        (by positivity) (by positivity)
    _ ≤ 2 * (2 : ℝ) ^ r * ((k : ℝ) + 1) ^ 2 * R ^ (2 * k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)

private lemma summable_oddCoeff1_mul_pow (r : ℕ) {R x : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hx : x ∈ Set.Ioo (-R) R) :
    Summable (fun k ↦ oddCoeff1 r k * x ^ (2 * k)) :=
  .of_norm_bounded (summable_succ_sq_mul_pow_two ((2 : ℝ) ^ r) hR1 hR0.le)
    (norm_oddCoeff1_mul_pow_le r hx)

private lemma summable_oddDeriv2_term (r : ℕ) {R x : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hx : x ∈ Set.Ioo (-R) R) :
    Summable (fun k ↦ ((2 * k : ℕ) : ℝ) * oddCoeff1 r k * x ^ (2 * k - 1)) :=
  .of_norm_bounded (summable_succ_sq_mul_pow_two (2 * (2 : ℝ) ^ r / R) hR1 hR0.le)
    (norm_oddDeriv2_term_le r hR0 hx)

private lemma summable_evenDeriv1_term (r : ℕ) {R x : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hx : x ∈ Set.Ioo (-R) R) :
    Summable (fun k ↦ evenCoeff1 r k * x ^ (2 * k + 1)) :=
  .of_norm_bounded (summable_succ_sq_mul_pow_two ((2 : ℝ) ^ r) hR1 hR0.le)
    (norm_evenCoeff1_mul_pow_le r hR1 hx)

private lemma summable_evenDeriv2_term (r : ℕ) {R x : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hx : x ∈ Set.Ioo (-R) R) :
    Summable (fun k ↦ evenCoeff2 r k * x ^ (2 * k)) :=
  .of_norm_bounded (summable_succ_sq_mul_pow_two (2 * (2 : ℝ) ^ r) hR1 hR0.le)
    (norm_evenCoeff2_mul_pow_le r hx)

private lemma hasDerivAt_oddSeries (r : ℕ) {R x : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hx : x ∈ Set.Ioo (-R) R) :
    HasDerivAt (oddSeries r) (oddDeriv1 r x) x := by
  refine hasDerivAt_tsum_of_isPreconnected
    (summable_succ_sq_mul_pow_two ((2 : ℝ) ^ r) hR1 hR0.le) isOpen_Ioo isPreconnected_Ioo
    (fun k y _ ↦ ?_) (fun k y hy ↦ norm_oddCoeff1_mul_pow_le r hy k)
    (y₀ := 0) ⟨neg_lt_zero.mpr hR0, hR0⟩ (by simp) hx
  refine ((hasDerivAt_pow (2 * k + 1) y).const_mul (oddCoeff r k)).congr_deriv ?_
  rw [oddCoeff, oddCoeff1]
  have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp [hne]

private lemma hasDerivAt_oddDeriv1 (r : ℕ) {R x : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hx : x ∈ Set.Ioo (-R) R) :
    HasDerivAt (oddDeriv1 r) (oddDeriv2 r x) x := by
  refine hasDerivAt_tsum_of_isPreconnected
    (summable_succ_sq_mul_pow_two (2 * (2 : ℝ) ^ r / R) hR1 hR0.le) isOpen_Ioo
    isPreconnected_Ioo (fun k y _ ↦ ?_) (fun k y hy ↦ norm_oddDeriv2_term_le r hR0 hy k)
    (y₀ := 0) ⟨neg_lt_zero.mpr hR0, hR0⟩ ?_ hx
  · refine ((hasDerivAt_pow (2 * k) y).const_mul (oddCoeff1 r k)).congr_deriv ?_
    rcases k with _ | k
    · simp
    · push_cast; ring
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [zero_pow (show 2 * k ≠ 0 by omega)]

private lemma hasDerivAt_evenSeries (r : ℕ) {R x : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hx : x ∈ Set.Ioo (-R) R) :
    HasDerivAt (evenSeries r) (evenDeriv1 r x) x := by
  refine hasDerivAt_tsum_of_isPreconnected
    (summable_succ_sq_mul_pow_two ((2 : ℝ) ^ r) hR1 hR0.le) isOpen_Ioo isPreconnected_Ioo
    (fun k y _ ↦ ?_) (fun k y hy ↦ norm_evenCoeff1_mul_pow_le r hR1 hy k)
    (y₀ := 0) ⟨neg_lt_zero.mpr hR0, hR0⟩ (by simp) hx
  refine ((hasDerivAt_pow (2 * k + 2) y).const_mul (evenCoeff r k)).congr_deriv ?_
  rw [evenCoeff, evenCoeff1]
  have hk_ne : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  have hcb_ne : Real.centralBinomHalf (k + 1) ≠ 0 := (Real.centralBinomHalf_pos (k + 1)).ne'
  have h4_ne : (4 : ℝ) ^ r ≠ 0 := by positivity
  push_cast; field_simp [hk_ne, hcb_ne, h4_ne]

private lemma hasDerivAt_evenDeriv1 (r : ℕ) {R x : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hx : x ∈ Set.Ioo (-R) R) :
    HasDerivAt (evenDeriv1 r) (evenDeriv2 r x) x := by
  refine hasDerivAt_tsum_of_isPreconnected
    (summable_succ_sq_mul_pow_two (2 * (2 : ℝ) ^ r) hR1 hR0.le) isOpen_Ioo isPreconnected_Ioo
    (fun k y _ ↦ ?_) (fun k y hy ↦ norm_evenCoeff2_mul_pow_le r hy k)
    (y₀ := 0) ⟨neg_lt_zero.mpr hR0, hR0⟩ (by simp) hx
  refine ((hasDerivAt_pow (2 * k + 1) y).const_mul (evenCoeff1 r k)).congr_deriv ?_
  rw [evenCoeff2]; push_cast; ring

private lemma oddSeries_zero (r : ℕ) : oddSeries r 0 = 0 := by simp [oddSeries]

private lemma evenSeries_zero (r : ℕ) : evenSeries r 0 = 0 := by simp [evenSeries]

private lemma oddDeriv1_succ_zero (r : ℕ) : oddDeriv1 (r + 1) 0 = 0 := by
  rw [oddDeriv1, tsum_eq_single 0]
  · simp [oddCoeff1, multipleTHarmonicSum_zero_of_ne_nil]
  · intro k hk; simp [zero_pow (show 2 * k ≠ 0 by omega)]

private lemma evenDeriv1_zero (r : ℕ) : evenDeriv1 r 0 = 0 := by simp [evenDeriv1]

private lemma oddDeriv1_zero_eq_inv_sqrt {x : ℝ} (hx : |x| < 1) :
    oddDeriv1 0 x = 1 / Real.sqrt (1 - x ^ 2) := by
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  have hsum := Real.hasSum_centralBinomHalf_mul_pow hx2
  have heq : (fun m : ℕ ↦ Real.centralBinomHalf m * (x ^ 2) ^ m) =
      fun m : ℕ ↦ oddCoeff1 0 m * x ^ (2 * m) := by
    ext m; rw [oddCoeff1, List.replicate_zero, multipleTHarmonicSum_nil, mul_one, ← pow_mul]
  rw [heq] at hsum
  have hxsq : x ^ 2 < 1 := by
    have : |x| ^ 2 < 1 := by nlinarith [abs_nonneg x]
    rwa [sq_abs] at this
  have hpos : 0 < 1 - x ^ 2 := by linarith
  rw [oddDeriv1, hsum.tsum_eq, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, inv_eq_one_div]

private lemma oddDeriv_ode (r : ℕ) {R x : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hx : x ∈ Set.Ioo (-R) R) :
    (1 - x ^ 2) * oddDeriv2 (r + 1) x - x * oddDeriv1 (r + 1) x = oddSeries r x := by
  have hs2 := summable_oddDeriv2_term (r + 1) hR0 hR1 hx
  have hs2_shift : Summable (fun k : ℕ ↦
      2 * ((k : ℝ) + 1) * oddCoeff1 (r + 1) (k + 1) * x ^ (2 * k + 1)) := by
    refine ((summable_nat_add_iff 1).mpr hs2).congr fun k ↦ ?_
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; push_cast; ring
  have hs2_x2 : Summable (fun k : ℕ ↦ 2 * (k : ℝ) * oddCoeff1 (r + 1) k * x ^ (2 * k + 1)) := by
    refine (hs2.mul_left (x ^ 2)).congr fun k ↦ ?_
    rcases k with _ | k
    · simp
    · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
        show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; push_cast; ring
  have hs1 := summable_oddCoeff1_mul_pow (r + 1) hR0 hR1 hx
  have hs1_x : Summable (fun k : ℕ ↦ oddCoeff1 (r + 1) k * x ^ (2 * k + 1)) :=
    (hs1.mul_left x).congr fun k ↦ by rw [pow_succ']; ring
  have h_d2 : oddDeriv2 (r + 1) x =
      ∑' k : ℕ, 2 * ((k : ℝ) + 1) * oddCoeff1 (r + 1) (k + 1) * x ^ (2 * k + 1) := by
    rw [oddDeriv2, hs2.tsum_eq_zero_add]
    simp only [mul_zero, Nat.cast_zero, zero_mul, zero_add]
    refine tsum_congr fun k ↦ ?_
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; push_cast; ring
  have h_x2d2 : x ^ 2 * oddDeriv2 (r + 1) x =
      ∑' k : ℕ, 2 * (k : ℝ) * oddCoeff1 (r + 1) k * x ^ (2 * k + 1) := by
    rw [oddDeriv2, ← hs2.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rcases k with _ | k
    · simp
    · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
        show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; push_cast; ring
  have h_xd1 : x * oddDeriv1 (r + 1) x =
      ∑' k : ℕ, oddCoeff1 (r + 1) k * x ^ (2 * k + 1) := by
    rw [oddDeriv1, ← hs1.tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [pow_succ']; ring
  calc
    (1 - x ^ 2) * oddDeriv2 (r + 1) x - x * oddDeriv1 (r + 1) x
        = oddDeriv2 (r + 1) x - x ^ 2 * oddDeriv2 (r + 1) x - x * oddDeriv1 (r + 1) x := by ring
    _ = ∑' k : ℕ, (2 * ((k : ℝ) + 1) * oddCoeff1 (r + 1) (k + 1) -
          (2 * (k : ℝ) + 1) * oddCoeff1 (r + 1) k) * x ^ (2 * k + 1) := by
        rw [h_x2d2, h_d2, h_xd1, ← hs2_shift.tsum_sub hs2_x2,
          ← (hs2_shift.sub hs2_x2).tsum_sub hs1_x]
        exact tsum_congr fun k ↦ by ring
    _ = oddSeries r x := by
        rw [oddSeries]
        refine tsum_congr fun k ↦ ?_; congr 1
        rw [oddCoeff1, oddCoeff1, oddCoeff]
        have hcb := Real.two_mul_succ_mul_centralBinomHalf_succ k
        have ht := multipleTHarmonicSum_succ_upper k r 2
        have hden : (2 * ((k + 1 : ℕ) : ℝ) - 1) = 2 * (k : ℝ) + 1 := by push_cast; ring
        have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        rw [hden] at ht
        calc
          2 * ((k : ℝ) + 1) *
              (Real.centralBinomHalf (k + 1) *
                multipleTHarmonicSum (k + 1) (List.replicate (r + 1) 2)) -
              (2 * (k : ℝ) + 1) *
                (Real.centralBinomHalf k * multipleTHarmonicSum k (List.replicate (r + 1) 2))
              = (2 * ((k : ℝ) + 1) * Real.centralBinomHalf (k + 1)) *
                  multipleTHarmonicSum (k + 1) (List.replicate (r + 1) 2) -
                  (2 * (k : ℝ) + 1) * Real.centralBinomHalf k *
                    multipleTHarmonicSum k (List.replicate (r + 1) 2) := by ring
          _ = (2 * (k : ℝ) + 1) * Real.centralBinomHalf k *
                (multipleTHarmonicSum (k + 1) (List.replicate (r + 1) 2) -
                  multipleTHarmonicSum k (List.replicate (r + 1) 2)) := by rw [hcb]; ring
          _ = Real.centralBinomHalf k * multipleTHarmonicSum k (List.replicate r 2) /
                (2 * (k : ℝ) + 1) := by rw [ht]; field_simp [hne]; ring

private lemma evenDeriv_ode_expand (r : ℕ) {R x : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hx : x ∈ Set.Ioo (-R) R) :
    (1 - x ^ 2) * evenDeriv2 r x - x * evenDeriv1 r x =
      evenCoeff2 r 0 + ∑' k : ℕ, (evenCoeff2 r (k + 1) - evenCoeff2 r k - evenCoeff1 r k) *
        x ^ (2 * k + 2) := by
  have hs2 := summable_evenDeriv2_term r hR0 hR1 hx
  have hs2_shift : Summable (fun k : ℕ ↦ evenCoeff2 r (k + 1) * x ^ (2 * k + 2)) :=
    ((summable_nat_add_iff 1).mpr hs2).congr fun k ↦ by rw [show 2 * (k + 1) = 2 * k + 2 by ring]
  have hs2_x2 : Summable (fun k : ℕ ↦ evenCoeff2 r k * x ^ (2 * k + 2)) :=
    (hs2.mul_left (x ^ 2)).congr fun k ↦ by rw [pow_add]; ring
  have hs1 := summable_evenDeriv1_term r hR0 hR1 hx
  have hs1_x : Summable (fun k : ℕ ↦ evenCoeff1 r k * x ^ (2 * k + 2)) :=
    (hs1.mul_left x).congr fun k ↦ by rw [pow_succ']; ring
  have h_d2 : evenDeriv2 r x =
      evenCoeff2 r 0 + ∑' k : ℕ, evenCoeff2 r (k + 1) * x ^ (2 * k + 2) := by
    rw [evenDeriv2, hs2.tsum_eq_zero_add]
    simp only [mul_zero, pow_zero, mul_one]
    simp_rw [show ∀ k : ℕ, 2 * (k + 1) = 2 * k + 2 from fun k ↦ by ring]
  have h_x2d2 : x ^ 2 * evenDeriv2 r x = ∑' k : ℕ, evenCoeff2 r k * x ^ (2 * k + 2) := by
    rw [evenDeriv2, ← hs2.tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [pow_add]; ring
  have h_xd1 : x * evenDeriv1 r x = ∑' k : ℕ, evenCoeff1 r k * x ^ (2 * k + 2) := by
    rw [evenDeriv1, ← hs1.tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [pow_succ']; ring
  calc
    (1 - x ^ 2) * evenDeriv2 r x - x * evenDeriv1 r x
        = evenDeriv2 r x - x ^ 2 * evenDeriv2 r x - x * evenDeriv1 r x := by ring
    _ = evenCoeff2 r 0 + ((∑' k : ℕ, evenCoeff2 r (k + 1) * x ^ (2 * k + 2)) -
          (∑' k : ℕ, evenCoeff2 r k * x ^ (2 * k + 2)) -
          ∑' k : ℕ, evenCoeff1 r k * x ^ (2 * k + 2)) := by
        rw [h_x2d2, h_d2, h_xd1]; ring
    _ = evenCoeff2 r 0 + ∑' k : ℕ, (evenCoeff2 r (k + 1) - evenCoeff2 r k - evenCoeff1 r k) *
          x ^ (2 * k + 2) := by
        rw [← hs2_shift.tsum_sub hs2_x2, ← (hs2_shift.sub hs2_x2).tsum_sub hs1_x]
        congr 1; exact tsum_congr fun k ↦ by ring

private lemma evenCoeff2_succ_sub_eq (r k : ℕ) :
    evenCoeff2 r (k + 1) - evenCoeff2 r k - evenCoeff1 r k =
      (multipleHarmonicSum (k + 1) (List.replicate r 2) -
        multipleHarmonicSum k (List.replicate r 2)) /
        ((4 : ℝ) ^ r * Real.centralBinomHalf (k + 1)) := by
  rw [evenCoeff2, evenCoeff2, evenCoeff1, evenCoeff1]
  have hcb := Real.two_mul_succ_mul_centralBinomHalf_succ (k + 1)
  have hcb_eq : (2 * ((k : ℝ) + 2)) * Real.centralBinomHalf (k + 2) =
      (2 * (k : ℝ) + 3) * Real.centralBinomHalf (k + 1) := by push_cast at hcb; linarith
  have hne1 : Real.centralBinomHalf (k + 1) ≠ 0 := (Real.centralBinomHalf_pos (k + 1)).ne'
  have hne2 : Real.centralBinomHalf (k + 2) ≠ 0 := (Real.centralBinomHalf_pos (k + 2)).ne'
  have hne3 : (4 : ℝ) ^ r ≠ 0 := by positivity
  have hne5 : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  have hterm1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) *
      (multipleHarmonicSum (k + 1) (List.replicate r 2) /
        ((4 : ℝ) ^ r * Real.centralBinomHalf (k + 2) * (2 * (((k + 1 : ℕ) : ℝ) + 1)))) =
      multipleHarmonicSum (k + 1) (List.replicate r 2) /
        ((4 : ℝ) ^ r * Real.centralBinomHalf (k + 1)) := by
    push_cast
    rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    calc
      (2 * ((k : ℝ) + 1) + 1) * multipleHarmonicSum (k + 1) (List.replicate r 2) *
          ((4 : ℝ) ^ r * Real.centralBinomHalf (k + 1))
          = multipleHarmonicSum (k + 1) (List.replicate r 2) * (4 : ℝ) ^ r *
              ((2 * (k : ℝ) + 3) * Real.centralBinomHalf (k + 1)) := by ring
      _ = multipleHarmonicSum (k + 1) (List.replicate r 2) * (4 : ℝ) ^ r *
            ((2 * ((k : ℝ) + 2)) * Real.centralBinomHalf (k + 2)) := by rw [hcb_eq]
      _ = multipleHarmonicSum (k + 1) (List.replicate r 2) *
            ((4 : ℝ) ^ r * Real.centralBinomHalf (k + 2) * (2 * ((k : ℝ) + 1 + 1))) := by ring
  have hterm2 : (2 * (k : ℝ) + 1) *
      (multipleHarmonicSum k (List.replicate r 2) /
        ((4 : ℝ) ^ r * Real.centralBinomHalf (k + 1) * (2 * ((k : ℝ) + 1)))) +
      multipleHarmonicSum k (List.replicate r 2) /
        ((4 : ℝ) ^ r * Real.centralBinomHalf (k + 1) * (2 * ((k : ℝ) + 1))) =
      multipleHarmonicSum k (List.replicate r 2) /
        ((4 : ℝ) ^ r * Real.centralBinomHalf (k + 1)) := by
    field_simp [hne1, hne3, hne5]; ring
  rw [hterm1, sub_sub, hterm2, sub_div]

private lemma evenDeriv_ode_zero {R x : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hx : x ∈ Set.Ioo (-R) R) :
    (1 - x ^ 2) * evenDeriv2 0 x - x * evenDeriv1 0 x = 1 := by
  rw [evenDeriv_ode_expand 0 hR0 hR1 hx]
  have h0 : evenCoeff2 0 0 = 1 := by
    rw [evenCoeff2, evenCoeff1, List.replicate_zero, multipleHarmonicSum_nil]
    norm_num [Real.centralBinomHalf_one]
  have hterm : ∀ k : ℕ, evenCoeff2 0 (k + 1) - evenCoeff2 0 k - evenCoeff1 0 k = 0 := fun k ↦ by
    rw [evenCoeff2_succ_sub_eq 0 k, List.replicate_zero, multipleHarmonicSum_nil,
      multipleHarmonicSum_nil, sub_self, zero_div]
  simp [h0, hterm]

private lemma evenDeriv_ode_succ (r : ℕ) {R x : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hx : x ∈ Set.Ioo (-R) R) :
    (1 - x ^ 2) * evenDeriv2 (r + 1) x - x * evenDeriv1 (r + 1) x = evenSeries r x := by
  rw [evenDeriv_ode_expand (r + 1) hR0 hR1 hx, evenSeries]
  have h0 : evenCoeff2 (r + 1) 0 = 0 := by
    rw [evenCoeff2, evenCoeff1, multipleHarmonicSum_zero_of_ne_nil (by simp)]; simp
  rw [h0, zero_add]
  refine tsum_congr fun k ↦ ?_; congr 1
  rw [evenCoeff2_succ_sub_eq (r + 1) k, evenCoeff, multipleHarmonicSum_succ_upper k r 2,
    add_sub_cancel_left, pow_succ]
  have hne1 : Real.centralBinomHalf (k + 1) ≠ 0 := (Real.centralBinomHalf_pos (k + 1)).ne'
  have hne3 : (4 : ℝ) ^ r ≠ 0 := by positivity
  have hne5 : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  push_cast; field_simp [hne1, hne3, hne5]; ring

private noncomputable def arcsinSeries : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | m + 1 => if m % 2 = 0 then oddSeries (m / 2) else evenSeries (m / 2)

private noncomputable def arcsinSeriesDeriv1 : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | m + 1 => if m % 2 = 0 then oddDeriv1 (m / 2) else evenDeriv1 (m / 2)

private noncomputable def arcsinSeriesDeriv2 : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | m + 1 => if m % 2 = 0 then oddDeriv2 (m / 2) else evenDeriv2 (m / 2)

private lemma arcsinSeries_zero : arcsinSeries 0 = fun _ ↦ 1 := rfl

private lemma arcsinSeries_odd (r : ℕ) : arcsinSeries (2 * r + 1) = oddSeries r := by
  have hmod : (2 * r) % 2 = 0 := by omega
  have hdiv : (2 * r) / 2 = r := by omega
  simp [arcsinSeries, hmod, hdiv]

private lemma arcsinSeries_even (r : ℕ) : arcsinSeries (2 * r + 2) = evenSeries r := by
  have hdiv : (2 * r + 1) / 2 = r := by omega
  simp [arcsinSeries, hdiv]

private lemma arcsinSeriesDeriv1_odd (r : ℕ) : arcsinSeriesDeriv1 (2 * r + 1) = oddDeriv1 r := by
  have hmod : (2 * r) % 2 = 0 := by omega
  have hdiv : (2 * r) / 2 = r := by omega
  simp [arcsinSeriesDeriv1, hmod, hdiv]

private lemma arcsinSeriesDeriv1_even (r : ℕ) :
    arcsinSeriesDeriv1 (2 * r + 2) = evenDeriv1 r := by
  have hdiv : (2 * r + 1) / 2 = r := by omega
  simp [arcsinSeriesDeriv1, hdiv]

private lemma arcsinSeriesDeriv2_odd (r : ℕ) : arcsinSeriesDeriv2 (2 * r + 1) = oddDeriv2 r := by
  have hmod : (2 * r) % 2 = 0 := by omega
  have hdiv : (2 * r) / 2 = r := by omega
  simp [arcsinSeriesDeriv2, hmod, hdiv]

private lemma arcsinSeriesDeriv2_even (r : ℕ) :
    arcsinSeriesDeriv2 (2 * r + 2) = evenDeriv2 r := by
  have hdiv : (2 * r + 1) / 2 = r := by omega
  simp [arcsinSeriesDeriv2, hdiv]

private lemma hasDerivAt_arcsinSeries (m : ℕ) {R x : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hx : x ∈ Set.Ioo (-R) R) :
    HasDerivAt (arcsinSeries (m + 1)) (arcsinSeriesDeriv1 (m + 1) x) x := by
  rcases Nat.even_or_odd' (m + 1) with ⟨r, hr | hr⟩
  · rcases r with _ | r
    · omega
    · rw [show m + 1 = 2 * r + 2 by omega, arcsinSeries_even, arcsinSeriesDeriv1_even]
      exact hasDerivAt_evenSeries r hR0 hR1 hx
  · rw [show m + 1 = 2 * r + 1 by omega, arcsinSeries_odd, arcsinSeriesDeriv1_odd]
    exact hasDerivAt_oddSeries r hR0 hR1 hx

private lemma hasDerivAt_arcsinSeriesDeriv1 (m : ℕ) {R x : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hx : x ∈ Set.Ioo (-R) R) :
    HasDerivAt (arcsinSeriesDeriv1 (m + 1)) (arcsinSeriesDeriv2 (m + 1) x) x := by
  rcases Nat.even_or_odd' (m + 1) with ⟨r, hr | hr⟩
  · rcases r with _ | r
    · omega
    · rw [show m + 1 = 2 * r + 2 by omega, arcsinSeriesDeriv1_even, arcsinSeriesDeriv2_even]
      exact hasDerivAt_evenDeriv1 r hR0 hR1 hx
  · rw [show m + 1 = 2 * r + 1 by omega, arcsinSeriesDeriv1_odd, arcsinSeriesDeriv2_odd]
    exact hasDerivAt_oddDeriv1 r hR0 hR1 hx

private lemma arcsinSeries_eval_zero (m : ℕ) : arcsinSeries (m + 1) 0 = 0 := by
  rcases Nat.even_or_odd' (m + 1) with ⟨r, hr | hr⟩
  · rcases r with _ | r
    · omega
    · rw [show m + 1 = 2 * r + 2 by omega, arcsinSeries_even, evenSeries_zero]
  · rw [show m + 1 = 2 * r + 1 by omega, arcsinSeries_odd, oddSeries_zero]

private lemma arcsinSeriesDeriv1_eval_zero (m : ℕ) : arcsinSeriesDeriv1 (m + 2) 0 = 0 := by
  rcases Nat.even_or_odd' (m + 2) with ⟨r, hr | hr⟩
  · rcases r with _ | r
    · omega
    · rw [show m + 2 = 2 * r + 2 by omega, arcsinSeriesDeriv1_even, evenDeriv1_zero]
  · rcases r with _ | r
    · omega
    · rw [show m + 2 = 2 * (r + 1) + 1 by omega, arcsinSeriesDeriv1_odd, oddDeriv1_succ_zero]

private lemma arcsinSeries_ode (m : ℕ) {R x : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hx : x ∈ Set.Ioo (-R) R) :
    (1 - x ^ 2) * arcsinSeriesDeriv2 (m + 2) x - x * arcsinSeriesDeriv1 (m + 2) x =
      arcsinSeries m x := by
  rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
  · rcases r with _ | r
    · rw [show m = 0 by omega, arcsinSeries_zero, show 0 + 2 = 2 * 0 + 2 by rfl,
        arcsinSeriesDeriv2_even, arcsinSeriesDeriv1_even]
      exact evenDeriv_ode_zero hR0 hR1 hx
    · rw [show m = 2 * r + 2 by omega, show 2 * r + 2 + 2 = 2 * (r + 1) + 2 by omega,
        arcsinSeriesDeriv2_even, arcsinSeriesDeriv1_even, arcsinSeries_even]
      exact evenDeriv_ode_succ r hR0 hR1 hx
  · rw [show m = 2 * r + 1 by omega, show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega,
      arcsinSeriesDeriv2_odd, arcsinSeriesDeriv1_odd, arcsinSeries_odd]
    exact oddDeriv_ode r hR0 hR1 hx

private noncomputable def arcsinNormPow (m : ℕ) (x : ℝ) : ℝ :=
  Real.arcsin x ^ m / (m.factorial : ℝ)

private lemma arcsinNormPow_zero (x : ℝ) : arcsinNormPow 0 x = 1 := by simp [arcsinNormPow]

private lemma arcsinNormPow_eval_zero (m : ℕ) : arcsinNormPow (m + 1) 0 = 0 := by
  simp [arcsinNormPow]

private lemma one_sub_sq_pos_of_Ioo {R x : ℝ} (hR1 : R < 1) (hx : x ∈ Set.Ioo (-R) R) :
    0 < 1 - x ^ 2 := by
  have h1 : |x| < 1 := (abs_lt.mpr hx).trans hR1
  have h2 : |x| ^ 2 < 1 := by nlinarith [abs_nonneg x]
  rw [sq_abs] at h2
  linarith

private lemma hasDerivAt_sqrt_one_sub_sq {R x : ℝ} (hR1 : R < 1) (hx : x ∈ Set.Ioo (-R) R) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 - y ^ 2)) (-x / Real.sqrt (1 - x ^ 2)) x := by
  have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_Ioo hR1 hx
  have hs_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hpos
  have hu : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (1 - x ^ 2))) (1 - x ^ 2) :=
    Real.hasDerivAt_sqrt hpos.ne'
  refine (hsqrt.comp x hu).congr_deriv ?_
  field_simp [hs_pos.ne']

private lemma hasDerivAt_arcsinNormPow (m : ℕ) {R x : ℝ} (hR1 : R < 1)
    (hx : x ∈ Set.Ioo (-R) R) :
    HasDerivAt (arcsinNormPow (m + 1))
      (arcsinNormPow m x / Real.sqrt (1 - x ^ 2)) x := by
  have hasin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x ^ 2)) x :=
    Real.hasDerivAt_arcsin ((neg_lt_neg hR1).trans hx.1).ne' (hx.2.trans hR1).ne
  have h1 := (hasin.pow (m + 1)).div_const ((m + 1).factorial : ℝ)
  refine h1.congr_deriv ?_
  rw [arcsinNormPow, Nat.factorial_succ]
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hm_ne, hm1_ne]

private lemma arcsinNormPow_second_deriv (m : ℕ) {R x : ℝ} (hR1 : R < 1)
    (hx : x ∈ Set.Ioo (-R) R) :
    HasDerivAt (fun y ↦ arcsinNormPow (m + 1) y / Real.sqrt (1 - y ^ 2))
      ((arcsinNormPow m x + x * (arcsinNormPow (m + 1) x / Real.sqrt (1 - x ^ 2))) /
        (1 - x ^ 2)) x := by
  have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_Ioo hR1 hx
  have hs_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hpos
  have hf := hasDerivAt_arcsinNormPow m hR1 hx
  have hsqrt := hasDerivAt_sqrt_one_sub_sq hR1 hx
  refine (hf.fun_div hsqrt hs_pos.ne').congr_deriv ?_
  rw [Real.sq_sqrt hpos.le]
  field_simp [hs_pos.ne']
  ring

private lemma arcsinSeries_eq_arcsinNormPow_on_Ioo (m : ℕ) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    ∀ x ∈ Set.Ioo (-R) R, arcsinSeries m x = arcsinNormPow m x := by
  induction m using Nat.twoStepInduction with
  | zero => intro x _; rw [arcsinSeries_zero, arcsinNormPow_zero]
  | one =>
    have h0 : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨neg_lt_zero.mpr hR0, hR0⟩
    have h_eqOn : Set.EqOn (arcsinSeries 1) (arcsinNormPow 1) (Set.Ioo (-R) R) := by
      refine isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo ?_ ?_ ?_ h0 ?_
      · exact fun x hx ↦
          (hasDerivAt_arcsinSeries 0 hR0 hR1 hx).differentiableAt.differentiableWithinAt
      · exact fun x hx ↦
          (hasDerivAt_arcsinNormPow 0 hR1 hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hasDerivAt_arcsinSeries 0 hR0 hR1 hx).deriv,
          (hasDerivAt_arcsinNormPow 0 hR1 hx).deriv, arcsinSeriesDeriv1_odd 0, arcsinNormPow_zero]
        exact oddDeriv1_zero_eq_inv_sqrt ((abs_lt.mpr hx).trans hR1)
      · rw [arcsinSeries_eval_zero 0, arcsinNormPow_eval_zero 0]
    exact fun x hx ↦ h_eqOn hx
  | more m ih _ =>
    intro x hx
    let g : ℝ → ℝ := fun y ↦ arcsinSeries (m + 2) y - arcsinNormPow (m + 2) y
    let g' : ℝ → ℝ := fun y ↦
      arcsinSeriesDeriv1 (m + 2) y - arcsinNormPow (m + 1) y / Real.sqrt (1 - y ^ 2)
    let g'' : ℝ → ℝ := fun y ↦
      arcsinSeriesDeriv2 (m + 2) y -
        (arcsinNormPow m y + y * (arcsinNormPow (m + 1) y / Real.sqrt (1 - y ^ 2))) /
          (1 - y ^ 2)
    let w : ℝ → ℝ := fun y ↦ Real.sqrt (1 - y ^ 2) * g' y
    have h0 : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨neg_lt_zero.mpr hR0, hR0⟩
    have hg_deriv : ∀ y ∈ Set.Ioo (-R) R, HasDerivAt g (g' y) y := fun y hy ↦
      (hasDerivAt_arcsinSeries (m + 1) hR0 hR1 hy).sub (hasDerivAt_arcsinNormPow (m + 1) hR1 hy)
    have hg'_deriv : ∀ y ∈ Set.Ioo (-R) R, HasDerivAt g' (g'' y) y := fun y hy ↦
      (hasDerivAt_arcsinSeriesDeriv1 (m + 1) hR0 hR1 hy).sub
        (arcsinNormPow_second_deriv m hR1 hy)
    have hw_deriv : ∀ y ∈ Set.Ioo (-R) R, HasDerivAt w 0 y := fun y hy ↦ by
      have hpos : 0 < 1 - y ^ 2 := one_sub_sq_pos_of_Ioo hR1 hy
      have hs_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hpos
      refine ((hasDerivAt_sqrt_one_sub_sq hR1 hy).fun_mul (hg'_deriv y hy)).congr_deriv ?_
      have hsq : Real.sqrt (1 - y ^ 2) * Real.sqrt (1 - y ^ 2) = 1 - y ^ 2 :=
        Real.mul_self_sqrt hpos.le
      have h1 : (-y / Real.sqrt (1 - y ^ 2)) *
          (arcsinSeriesDeriv1 (m + 2) y - arcsinNormPow (m + 1) y / Real.sqrt (1 - y ^ 2)) =
          (-y * arcsinSeriesDeriv1 (m + 2) y) / Real.sqrt (1 - y ^ 2) +
            (y * arcsinNormPow (m + 1) y) / (1 - y ^ 2) := by
        field_simp [hpos.ne', hs_pos.ne']
        linear_combination -(y * arcsinNormPow (m + 1) y) * hsq
      have h2 : Real.sqrt (1 - y ^ 2) *
          (arcsinSeriesDeriv2 (m + 2) y -
            (arcsinNormPow m y + y * (arcsinNormPow (m + 1) y / Real.sqrt (1 - y ^ 2))) /
              (1 - y ^ 2)) =
          ((1 - y ^ 2) * arcsinSeriesDeriv2 (m + 2) y - arcsinNormPow m y) /
            Real.sqrt (1 - y ^ 2) - (y * arcsinNormPow (m + 1) y) / (1 - y ^ 2) := by
        field_simp [hpos.ne', hs_pos.ne']
        linear_combination
          ((1 - y ^ 2) * arcsinSeriesDeriv2 (m + 2) y - arcsinNormPow m y) * hsq
      dsimp only [g', g'']
      rw [h1, h2]
      have h3 : (-y * arcsinSeriesDeriv1 (m + 2) y) / Real.sqrt (1 - y ^ 2) +
          (y * arcsinNormPow (m + 1) y) / (1 - y ^ 2) +
          (((1 - y ^ 2) * arcsinSeriesDeriv2 (m + 2) y - arcsinNormPow m y) /
            Real.sqrt (1 - y ^ 2) - (y * arcsinNormPow (m + 1) y) / (1 - y ^ 2)) =
          ((1 - y ^ 2) * arcsinSeriesDeriv2 (m + 2) y - y * arcsinSeriesDeriv1 (m + 2) y -
            arcsinNormPow m y) / Real.sqrt (1 - y ^ 2) := by ring
      rw [h3, arcsinSeries_ode m hR0 hR1 hy, ih y hy, sub_self, zero_div]
    have hw_zero : ∀ y ∈ Set.Ioo (-R) R, w y = 0 := fun y hy ↦ by
      have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun z hz ↦ (hw_deriv z hz).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hw_deriv z hz).deriv) hy h0
      have hw0 : w 0 = 0 := by
        dsimp only [w, g']
        rw [arcsinSeriesDeriv1_eval_zero m, arcsinNormPow_eval_zero m]; simp
      exact hconst.trans hw0
    have hg'_zero : ∀ y ∈ Set.Ioo (-R) R, g' y = 0 := fun y hy ↦
      (mul_eq_zero.mp (hw_zero y hy)).resolve_left
        (Real.sqrt_pos.mpr (one_sub_sq_pos_of_Ioo hR1 hy)).ne'
    have hg_zero : g x = 0 := by
      have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ by simp [(hg_deriv z hz).deriv, hg'_zero z hz]) hx h0
      have hg0 : g 0 = 0 := by
        dsimp only [g]
        rw [arcsinSeries_eval_zero (m + 1), arcsinNormPow_eval_zero (m + 1), sub_self]
      exact hconst.trans hg0
    exact sub_eq_zero.mp hg_zero

private lemma arcsinSeries_eq_arcsinNormPow_on_Icc (m : ℕ)
    (hm : ContinuousOn (arcsinSeries m) (Set.Icc (-1 : ℝ) 1)) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, arcsinSeries m x = arcsinNormPow m x := by
  have h_open : Set.EqOn (arcsinSeries m) (arcsinNormPow m) (Set.Ioo (-1 : ℝ) 1) := by
    intro x hx
    have hx_abs : |x| < 1 := abs_lt.mpr hx
    let R : ℝ := (|x| + 1) / 2
    have hR0 : 0 < R := by dsimp [R]; linarith [abs_nonneg x]
    have hR1 : R < 1 := by dsimp [R]; linarith
    have hxR : x ∈ Set.Ioo (-R) R := by rw [Set.mem_Ioo, ← abs_lt]; dsimp [R]; linarith
    exact arcsinSeries_eq_arcsinNormPow_on_Ioo m hR0 hR1 x hxR
  have hcont_rhs : ContinuousOn (arcsinNormPow m) (Set.Icc (-1 : ℝ) 1) :=
    ((Real.continuous_arcsin.pow m).div_const _).continuousOn
  have hcl : Set.Icc (-1 : ℝ) 1 ⊆ closure (Set.Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  exact h_open.of_subset_closure hm hcont_rhs Set.Ioo_subset_Icc_self hcl

end ArcsinSeriesCore

section ArcsinMainTheorems

/-- Maclaurin series expansion of odd powers $(\arcsin x)^{2r+1}$ for $|x| \le 1$. -/
theorem hasSum_arcsin_odd_pow (r : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (arcsinOddTerm r x) (Real.arcsin x ^ (2 * r + 1)) := by
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
  have hcont : ContinuousOn (arcsinSeries (2 * r + 1)) (Set.Icc (-1 : ℝ) 1) := by
    rw [arcsinSeries_odd]; exact continuousOn_oddSeries r
  have heq := arcsinSeries_eq_arcsinNormPow_on_Icc (2 * r + 1) hcont x hx_mem
  rw [arcsinSeries_odd, oddSeries, arcsinNormPow] at heq
  have hsum := (summable_oddCoeff_mul_pow r hx).hasSum
  rw [heq] at hsum
  have hmul := hsum.mul_left ((2 * r + 1).factorial : ℝ)
  have hfac_ne : ((2 * r + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * r + 1))
  rw [mul_div_cancel₀ _ hfac_ne] at hmul
  exact hmul.congr_fun fun k ↦ arcsinOddTerm_eq_mul_oddCoeff r x k

/-- Maclaurin series expansion of even powers $(\arcsin x)^{2r+2}$ for $|x| \le 1$, indexed from
$k = 1$ (with vanishing term at $k = 0$). -/
theorem hasSum_arcsin_even_pow_succ (r : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k ↦ arcsinEvenTerm r x (k + 1)) (Real.arcsin x ^ (2 * r + 2)) := by
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
  have hcont : ContinuousOn (arcsinSeries (2 * r + 2)) (Set.Icc (-1 : ℝ) 1) := by
    rw [arcsinSeries_even]; exact continuousOn_evenSeries r
  have heq := arcsinSeries_eq_arcsinNormPow_on_Icc (2 * r + 2) hcont x hx_mem
  rw [arcsinSeries_even, evenSeries, arcsinNormPow] at heq
  have hsum := (summable_evenCoeff_mul_pow r hx).hasSum
  rw [heq] at hsum
  have hmul := hsum.mul_left ((2 * r + 2).factorial : ℝ)
  have hfac_ne : ((2 * r + 2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * r + 2))
  rw [mul_div_cancel₀ _ hfac_ne] at hmul
  exact hmul.congr_fun fun k ↦ arcsinEvenTerm_succ_eq_mul_evenCoeff r x k

/-- Maclaurin series expansion of even powers $(\arcsin x)^{2r+2}$ for $|x| \le 1$ over all
$k \in \mathbb{N}$. -/
theorem hasSum_arcsin_even_pow (r : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (arcsinEvenTerm r x) (Real.arcsin x ^ (2 * r + 2)) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [arcsinEvenTerm_zero] using hasSum_arcsin_even_pow_succ r hx

/-- Specialization at $r = 0$, $x = 1$ evaluating
$\sum_{k=0}^\infty \frac{4^{k+1}}{\binom{2k+2}{k+1} (k+1)^2} = \frac{\pi^2}{2}$. -/
theorem hasSum_four_pow_div_centralBinom_mul_sq :
    HasSum (fun k : ℕ ↦
      (4 : ℝ) ^ (k + 1) / ((Nat.centralBinom (k + 1) : ℝ) * ((k : ℝ) + 1) ^ 2))
      (Real.pi ^ 2 / 2) := by
  have h := (hasSum_arcsin_even_pow_succ 0 (x := 1) (by norm_num)).mul_left 2
  rw [Real.arcsin_one, show 2 * 0 + 2 = 2 by rfl] at h
  have hrhs : (2 : ℝ) * (Real.pi / 2) ^ 2 = Real.pi ^ 2 / 2 := by ring
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  rw [arcsinEvenTerm_succ, List.replicate_zero, multipleHarmonicSum_nil]
  have hcb_ne : (Nat.centralBinom (k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (k + 1)).ne'
  have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  norm_num
  field_simp [hcb_ne, hk_ne]

end ArcsinMainTheorems

section GeneralTheorem41

/-- General finite sum-product identity over an arbitrary field: for $\ell \le n$ and a sequence
$a : \mathbb{N} \to K$ satisfying $a_\ell = 1$ and $a_j \ne 1$ for $j \ge \ell + 1$,
$\sum_{k=\ell}^n \prod_{j=\ell}^{k-1} \frac{a_j}{a_{j+1}-1} =
a_n \prod_{j=\ell}^{n-1} \frac{a_j}{a_{j+1}-1}$. -/
theorem theorem_4_1 {K : Type*} [Field K] {l n : ℕ} (hln : l ≤ n) (a : ℕ → K)
    (ha_init : a l = 1) (ha_ne : ∀ j, l + 1 ≤ j → a j ≠ 1) :
    ∑ k ∈ Finset.Icc l n, ∏ j ∈ Finset.Ico l k, a j / (a (j + 1) - 1) =
      a n * ∏ j ∈ Finset.Ico l n, a j / (a (j + 1) - 1) := by
  induction n, hln using Nat.le_induction with
  | base => simp [ha_init]
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.prod_Ico_succ_top hm]
    have hne : a (m + 1) - 1 ≠ 0 := sub_ne_zero.mpr (ha_ne (m + 1) (by omega))
    field_simp [hne]; ring

/-- Real specialization of the finite sum-product identity. -/
theorem theorem_4_1_real {l n : ℕ} (hln : l ≤ n) (a : ℕ → ℝ) (ha_init : a l = 1)
    (ha_ne : ∀ j, l + 1 ≤ j → a j ≠ 1) :
    ∑ k ∈ Finset.Icc l n, ∏ j ∈ Finset.Ico l k, a j / (a (j + 1) - 1) =
      a n * ∏ j ∈ Finset.Ico l n, a j / (a (j + 1) - 1) :=
  theorem_4_1 hln a ha_init ha_ne

/-- Complex specialization of the finite sum-product identity. -/
theorem theorem_4_1_complex {l n : ℕ} (hln : l ≤ n) (a : ℕ → ℂ) (ha_init : a l = 1)
    (ha_ne : ∀ j, l + 1 ≤ j → a j ≠ 1) :
    ∑ k ∈ Finset.Icc l n, ∏ j ∈ Finset.Ico l k, a j / (a (j + 1) - 1) =
      a n * ∏ j ∈ Finset.Ico l n, a j / (a (j + 1) - 1) :=
  theorem_4_1 hln a ha_init ha_ne

private lemma recover_sum_of_step {l n : ℕ} (hln : l ≤ n) (a h : ℕ → ℝ)
    (ha_init : a l = 1) (ha_ne : ∀ j, l + 1 ≤ j → a j ≠ 1)
    (hstep : ∀ k, l ≤ k → h (k + 1) = h k * (a k / (a (k + 1) - 1))) :
    ∑ k ∈ Finset.Icc l n, h k = a n * h n := by
  have hprod : ∀ k, l ≤ k → h k = h l * ∏ j ∈ Finset.Ico l k, a j / (a (j + 1) - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih => rw [hstep m hm, ih, Finset.prod_Ico_succ_top hm, mul_assoc]
  have hsum_eq : ∑ k ∈ Finset.Icc l n, h k =
      h l * ∑ k ∈ Finset.Icc l n, ∏ j ∈ Finset.Ico l k, a j / (a (j + 1) - 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ hprod k (Finset.mem_Icc.mp hk).1
  rw [hsum_eq, theorem_4_1_real hln a ha_init ha_ne, mul_left_comm, ← hprod n hln]

private lemma choose_two_mul_succ_identity {k l : ℕ} (hlk : l ≤ k) :
    (Nat.choose (2 * k + 2) (k + 1 - l) : ℝ) * ((k : ℝ) + 1 - (l : ℝ)) *
        ((k : ℝ) + 1 + (l : ℝ)) =
      (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) (k - l) : ℝ) := by
  have h1 := Nat.add_one_mul_choose_eq (2 * k) (k - l)
  have h2 := Nat.choose_mul_succ_eq (2 * k + 1) (k - l + 1)
  have hsub1 : k - l + 1 = k + 1 - l := by omega
  have hsub2 : 2 * k + 2 - (k + 1 - l) = k + 1 + l := by omega
  rw [hsub1] at h1 h2; rw [hsub2] at h2
  have hnat : Nat.choose (2 * k + 2) (k + 1 - l) * (k + 1 - l) * (k + 1 + l) =
      (2 * k + 2) * (2 * k + 1) * Nat.choose (2 * k) (k - l) := by
    calc
      Nat.choose (2 * k + 2) (k + 1 - l) * (k + 1 - l) * (k + 1 + l)
          = (Nat.choose (2 * k + 2) (k + 1 - l) * (k + 1 + l)) * (k + 1 - l) := by ring
      _ = (Nat.choose (2 * k + 1) (k + 1 - l) * (2 * k + 2)) * (k + 1 - l) := by rw [← h2]
      _ = (Nat.choose (2 * k + 1) (k + 1 - l) * (k + 1 - l)) * (2 * k + 2) := by ring
      _ = ((2 * k + 1) * Nat.choose (2 * k) (k - l)) * (2 * k + 2) := by rw [← h1]
      _ = (2 * k + 2) * (2 * k + 1) * Nat.choose (2 * k) (k - l) := by ring
  have hcast := congr_arg (Nat.cast : ℕ → ℝ) hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (by omega : l ≤ k + 1)] at hcast
  push_cast at hcast; exact hcast

private lemma choose_two_mul_odd_succ_identity {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    (Nat.choose (2 * k + 1) (k + 1 - l) : ℝ) * ((k : ℝ) + 1 - (l : ℝ)) * ((k : ℝ) + (l : ℝ)) =
      (2 * (k : ℝ) + 1) * (2 * (k : ℝ)) * (Nat.choose (2 * k - 1) (k - l) : ℝ) := by
  have hk1 : 1 ≤ 2 * k := by omega
  have h1 := Nat.add_one_mul_choose_eq (2 * k - 1) (k - l)
  have h2 := Nat.choose_mul_succ_eq (2 * k) (k - l + 1)
  have hsub0 : 2 * k - 1 + 1 = 2 * k := by omega
  have hsub1 : k - l + 1 = k + 1 - l := by omega
  have hsub2 : 2 * k + 1 - (k + 1 - l) = k + l := by omega
  rw [hsub0, hsub1] at h1; rw [hsub1, hsub2] at h2
  have hnat : Nat.choose (2 * k + 1) (k + 1 - l) * (k + 1 - l) * (k + l) =
      (2 * k + 1) * (2 * k) * Nat.choose (2 * k - 1) (k - l) := by
    calc
      Nat.choose (2 * k + 1) (k + 1 - l) * (k + 1 - l) * (k + l)
          = (Nat.choose (2 * k + 1) (k + 1 - l) * (k + l)) * (k + 1 - l) := by ring
      _ = (Nat.choose (2 * k) (k + 1 - l) * (2 * k + 1)) * (k + 1 - l) := by rw [← h2]
      _ = (Nat.choose (2 * k) (k + 1 - l) * (k + 1 - l)) * (2 * k + 1) := by ring
      _ = (2 * k * Nat.choose (2 * k - 1) (k - l)) * (2 * k + 1) := by rw [← h1]
      _ = (2 * k + 1) * (2 * k) * Nat.choose (2 * k - 1) (k - l) := by ring
  have hcast := congr_arg (Nat.cast : ℕ → ℝ) hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (by omega : l ≤ k + 1)] at hcast
  push_cast at hcast; exact hcast

/-- Recovery of the finite central-binomial sum identity via `theorem_4_1_real` with
$a_j = j^2 / \ell^2$. -/
theorem theorem_4_1_recover_odd {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    ∑ k ∈ Finset.Icc l n,
        (Nat.choose (2 * k) (k - l) : ℝ) / ((Nat.centralBinom k : ℝ) * (k : ℝ) ^ 2) =
      (Nat.choose (2 * n) (n - l) : ℝ) / ((Nat.centralBinom n : ℝ) * (l : ℝ) ^ 2) := by
  let a : ℕ → ℝ := fun j ↦ (j : ℝ) ^ 2 / (l : ℝ) ^ 2
  let h : ℕ → ℝ := fun k ↦
    (Nat.choose (2 * k) (k - l) : ℝ) / ((Nat.centralBinom k : ℝ) * (k : ℝ) ^ 2)
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have ha_init : a l = 1 := div_self (pow_ne_zero 2 hl_pos.ne')
  have ha_ne : ∀ j, l + 1 ≤ j → a j ≠ 1 := fun j hj heq ↦ by
    have hj_gt : (l : ℝ) < j := by exact_mod_cast (by omega : l < j)
    dsimp only [a] at heq
    rw [div_eq_one_iff_eq (pow_ne_zero 2 hl_pos.ne')] at heq; nlinarith
  have hstep : ∀ k, l ≤ k → h (k + 1) = h k * (a k / (a (k + 1) - 1)) := fun k hlk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hcb_k : (Nat.centralBinom k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_pos k).ne'
    have hcb_k1 : (Nat.centralBinom (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (k + 1)).ne'
    have hcb_rel := congr_arg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ k)
    push_cast at hcb_rel
    have hch := choose_two_mul_succ_identity hlk
    have hsq_diff : ((k : ℝ) + 1) ^ 2 - (l : ℝ) ^ 2 =
        ((k : ℝ) + 1 - (l : ℝ)) * ((k : ℝ) + 1 + (l : ℝ)) := by ring
    have hsq_diff_ne : ((k : ℝ) + 1) ^ 2 - (l : ℝ) ^ 2 ≠ 0 := by
      have : (l : ℝ) < (k : ℝ) + 1 := by exact_mod_cast (by omega : l < k + 1)
      nlinarith
    have ha_ratio : a k / (a (k + 1) - 1) =
        (k : ℝ) ^ 2 / (((k : ℝ) + 1) ^ 2 - (l : ℝ) ^ 2) := by
      dsimp only [a]; push_cast; field_simp [hl_pos.ne', hsq_diff_ne]
    rw [ha_ratio]; dsimp only [h]
    rw [div_mul_div_comm, show 2 * (k + 1) = 2 * k + 2 by ring]; push_cast
    rw [div_eq_div_iff (by positivity)
      (mul_ne_zero (mul_ne_zero hcb_k (by positivity)) hsq_diff_ne)]
    calc
      (Nat.choose (2 * k + 2) (k + 1 - l) : ℝ) *
          ((Nat.centralBinom k : ℝ) * (k : ℝ) ^ 2 * (((k : ℝ) + 1) ^ 2 - (l : ℝ) ^ 2))
          = ((Nat.choose (2 * k + 2) (k + 1 - l) : ℝ) * ((k : ℝ) + 1 - (l : ℝ)) *
              ((k : ℝ) + 1 + (l : ℝ))) * (Nat.centralBinom k : ℝ) * (k : ℝ) ^ 2 := by
            rw [hsq_diff]; ring
      _ = ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) (k - l) : ℝ)) *
            (Nat.centralBinom k : ℝ) * (k : ℝ) ^ 2 := by rw [hch]
      _ = (Nat.choose (2 * k) (k - l) : ℝ) * (k : ℝ) ^ 2 * ((k : ℝ) + 1) *
            (2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ)) := by ring
      _ = (Nat.choose (2 * k) (k - l) : ℝ) * (k : ℝ) ^ 2 * ((k : ℝ) + 1) *
            (((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ)) := by rw [← hcb_rel]
      _ = (Nat.choose (2 * k) (k - l) : ℝ) * (k : ℝ) ^ 2 *
            ((Nat.centralBinom (k + 1) : ℝ) * ((k : ℝ) + 1) ^ 2) := by ring
  rw [recover_sum_of_step hln a h ha_init ha_ne hstep]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcb_n : (Nat.centralBinom n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
  dsimp only [a, h]; field_simp [hl_pos.ne', hn_pos.ne', hcb_n]

/-- Recovery of the finite weighted central-binomial sum identity via `theorem_4_1_real` with
$a_j = (2j-1)^2 / (2\ell-1)^2$. -/
theorem theorem_4_1_recover_even {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    ∑ k ∈ Finset.Icc l n,
        (Nat.centralBinom k : ℝ) * (Nat.choose (2 * k - 1) (k - l) : ℝ) * (k : ℝ) /
          ((4 : ℝ) ^ (2 * k) * (2 * (k : ℝ) - 1) ^ 2) =
      (Nat.centralBinom n : ℝ) * (Nat.choose (2 * n - 1) (n - l) : ℝ) * (n : ℝ) /
        ((4 : ℝ) ^ (2 * n) * (2 * (l : ℝ) - 1) ^ 2) := by
  let a : ℕ → ℝ := fun j ↦ (2 * (j : ℝ) - 1) ^ 2 / (2 * (l : ℝ) - 1) ^ 2
  let h : ℕ → ℝ := fun k ↦
    (Nat.centralBinom k : ℝ) * (Nat.choose (2 * k - 1) (k - l) : ℝ) * (k : ℝ) /
      ((4 : ℝ) ^ (2 * k) * (2 * (k : ℝ) - 1) ^ 2)
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl_odd_pos : (0 : ℝ) < 2 * (l : ℝ) - 1 := by linarith
  have ha_init : a l = 1 := div_self (pow_ne_zero 2 hl_odd_pos.ne')
  have ha_ne : ∀ j, l + 1 ≤ j → a j ≠ 1 := fun j hj heq ↦ by
    have hj_gt : (l : ℝ) < j := by exact_mod_cast (by omega : l < j)
    dsimp only [a] at heq
    rw [div_eq_one_iff_eq (pow_ne_zero 2 hl_odd_pos.ne')] at heq; nlinarith
  have hstep : ∀ k, l ≤ k → h (k + 1) = h k * (a k / (a (k + 1) - 1)) := fun k hlk ↦ by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hk_odd_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
    have hk1_odd_pos : (0 : ℝ) < 2 * ((k : ℝ) + 1) - 1 := by linarith
    have hcb_rel := congr_arg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ k)
    push_cast at hcb_rel
    have hch := choose_two_mul_odd_succ_identity hl hlk
    have hsq_diff : (2 * ((k : ℝ) + 1) - 1) ^ 2 - (2 * (l : ℝ) - 1) ^ 2 =
        4 * ((k : ℝ) + 1 - (l : ℝ)) * ((k : ℝ) + (l : ℝ)) := by ring
    have hsq_diff_ne : (2 * ((k : ℝ) + 1) - 1) ^ 2 - (2 * (l : ℝ) - 1) ^ 2 ≠ 0 := by
      have : (l : ℝ) < (k : ℝ) + 1 := by exact_mod_cast (by omega : l < k + 1)
      nlinarith
    have ha_ratio : a k / (a (k + 1) - 1) =
        (2 * (k : ℝ) - 1) ^ 2 / ((2 * ((k : ℝ) + 1) - 1) ^ 2 - (2 * (l : ℝ) - 1) ^ 2) := by
      dsimp only [a]; push_cast; field_simp [hl_odd_pos.ne', hsq_diff_ne]
    rw [ha_ratio]; dsimp only [h]
    rw [div_mul_div_comm, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      show 2 * (k + 1) = 2 * k + 2 by ring, pow_add (4 : ℝ) (2 * k) 2]
    push_cast
    rw [div_eq_div_iff (by positivity) (mul_ne_zero (by positivity) hsq_diff_ne)]
    calc
      (Nat.centralBinom (k + 1) : ℝ) * (Nat.choose (2 * k + 1) (k + 1 - l) : ℝ) *
          ((k : ℝ) + 1) * ((4 : ℝ) ^ (2 * k) * (2 * (k : ℝ) - 1) ^ 2 *
            ((2 * ((k : ℝ) + 1) - 1) ^ 2 - (2 * (l : ℝ) - 1) ^ 2))
          = (4 : ℝ) ^ (2 * k) * 4 *
              ((Nat.choose (2 * k + 1) (k + 1 - l) : ℝ) * ((k : ℝ) + 1 - (l : ℝ)) *
                ((k : ℝ) + (l : ℝ))) *
              (((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ)) * (2 * (k : ℝ) - 1) ^ 2 := by
            rw [hsq_diff]; ring
      _ = (4 : ℝ) ^ (2 * k) * 4 *
            ((2 * (k : ℝ) + 1) * (2 * (k : ℝ)) * (Nat.choose (2 * k - 1) (k - l) : ℝ)) *
            (2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ)) * (2 * (k : ℝ) - 1) ^ 2 := by
          rw [hch, hcb_rel]
      _ = (Nat.centralBinom k : ℝ) * (Nat.choose (2 * k - 1) (k - l) : ℝ) * (k : ℝ) *
            (2 * (k : ℝ) - 1) ^ 2 * ((4 : ℝ) ^ (2 * k) * (4 : ℝ) ^ 2 *
              (2 * ((k : ℝ) + 1) - 1) ^ 2) := by ring
  rw [recover_sum_of_step hln a h ha_init ha_ne hstep]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_odd_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  dsimp only [a, h]; field_simp [hl_odd_pos.ne', hn_odd_pos.ne']

/-- Instantiation of `theorem_4_1_real` with the literal sequence $a_j = (2j+1)^2 / (2\ell+1)^2$
printed at `harmonic4.tex:392`, yielding the $+1$-shifted version of `\eqref{2.10}` for
$0 \le \ell \le n$. -/
theorem theorem_4_1_recover_even_shifted {l n : ℕ} (hln : l ≤ n) :
    ∑ k ∈ Finset.Icc l n,
        (Nat.centralBinom (k + 1) : ℝ) * (Nat.choose (2 * k + 1) (k - l) : ℝ) *
            ((k : ℝ) + 1) /
          ((4 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) ^ 2) =
      (Nat.centralBinom (n + 1) : ℝ) * (Nat.choose (2 * n + 1) (n - l) : ℝ) *
          ((n : ℝ) + 1) /
        ((4 : ℝ) ^ (2 * (n + 1)) * (2 * (l : ℝ) + 1) ^ 2) := by
  have h := theorem_4_1_recover_even (l := l + 1) (n := n + 1) (by omega) (by omega)
  have hsum :
      ∑ k ∈ Finset.Icc (l + 1) (n + 1),
          (Nat.centralBinom k : ℝ) * (Nat.choose (2 * k - 1) (k - (l + 1)) : ℝ) * (k : ℝ) /
            ((4 : ℝ) ^ (2 * k) * (2 * (k : ℝ) - 1) ^ 2) =
        ∑ k ∈ Finset.Icc l n,
          (Nat.centralBinom (k + 1) : ℝ) * (Nat.choose (2 * k + 1) (k - l) : ℝ) *
              ((k : ℝ) + 1) /
            ((4 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) ^ 2) := by
    refine Finset.sum_nbij' (fun k ↦ k - 1) (fun j ↦ j + 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega)
      (fun _ _ ↦ by omega)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
        rw [Nat.add_sub_cancel, show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
          show j + 1 - (l + 1) = j - l by omega]
        push_cast
        congr 2; ring)
  rw [hsum] at h
  rw [h, show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show n + 1 - (l + 1) = n - l by omega]
  push_cast
  congr 2; ring

end GeneralTheorem41

end Papers.arxiv_2610_35021
