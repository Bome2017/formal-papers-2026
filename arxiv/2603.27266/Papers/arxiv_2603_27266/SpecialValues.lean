module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Singh Mehta, "A note on the multiple
   zeta functions and their variants at identical arguments", arXiv:2603.27266,
   https://arxiv.org/abs/2603.27266, DOI: https://doi.org/10.1007/s44007-026-00253-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2603_27266.BellIdentities

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Papers.arxiv_2603_27266.BellProperties

/-!
# Special Values at Integers, Rationality in $\mathbb{Q}^\times\pi^{2rk}$, and Zero Asymptotics

This module formalizes Section 4 (and the special-value remarks of Section 1) of Pawan Singh Mehta,
*A note on the multiple zeta functions and their variants at identical arguments*
(`arXiv:2603.27266`), covering:
* trivial zeros of $\zeta_r$, $\zeta_r^\star$, $t_r$, and $t_r^\star$ at negative even integers
  $-2k$ ($r, k \ge 1$);
* complete Bell–Bernoulli formulas at positive even integers $2k$ ($k \ge 1$) and nonzero
  rationality in $\mathbb{Q}^\times \pi^{2rk}$ for all four diagonal continuations and convergent
  series;
* special values, non-vanishing, and nonzero rationality at $s = 0$ ($t_r(0) = t_r^\star(0) = 0$
  for $r \ge 1$, $\zeta_r(0) = \frac{(-1)^r}{4^r}\binom{2r}{r} \in \mathbb{Q}^\times$,
  $\zeta_r^\star(0) = -\frac{1}{r 2^{2r-1}}\binom{2r-2}{r-1} \in \mathbb{Q}^\times$);
* asymptotic equivalents as $r \to \infty$ for $\binom{2r}{r}$, $\zeta_r(0)$, and $\zeta_r^\star(0)$
  via sharp Wallis central-binomial bounds.

## Main declarations

- `Papers.arxiv_2603_27266.mzfDiag_neg_two_mul_nat`,
  `Papers.arxiv_2603_27266.mzsfDiag_neg_two_mul_nat`,
  `Papers.arxiv_2603_27266.mtfDiag_neg_two_mul_nat`,
  `Papers.arxiv_2603_27266.mtsfDiag_neg_two_mul_nat`: trivial zeros at $-2k$ ($r, k \ge 1$).
- `Papers.arxiv_2603_27266.mzfDiag_two_mul_nat`,
  `Papers.arxiv_2603_27266.mzsfDiag_two_mul_nat`: complete Bell–Bernoulli formulas at $2k$.
- `Papers.arxiv_2603_27266.exists_rat_ne_zero_mzfDiag_two_mul_nat`,
  `Papers.arxiv_2603_27266.exists_rat_ne_zero_mzsfDiag_two_mul_nat`,
  `Papers.arxiv_2603_27266.exists_rat_ne_zero_mtfDiag_two_mul_nat`,
  `Papers.arxiv_2603_27266.exists_rat_ne_zero_mtsfDiag_two_mul_nat`,
  `Papers.arxiv_2603_27266.exists_rat_ne_zero_mzfSeries_const_two_mul_nat`,
  `Papers.arxiv_2603_27266.exists_rat_ne_zero_mzsfSeries_const_two_mul_nat`,
  `Papers.arxiv_2603_27266.exists_rat_ne_zero_mtfSeries_const_two_mul_nat`,
  `Papers.arxiv_2603_27266.exists_rat_ne_zero_mtsfSeries_const_two_mul_nat`: membership in
  $\mathbb{Q}^\times \pi^{2rk}$.
- `Papers.arxiv_2603_27266.mtfDiag_zero_eval`, `Papers.arxiv_2603_27266.mtsfDiag_zero_eval`,
  `Papers.arxiv_2603_27266.mzfDiag_zero_eval`, `Papers.arxiv_2603_27266.mzsfDiag_zero_eval`,
  `Papers.arxiv_2603_27266.mzfDiag_zero_ne_zero`,
  `Papers.arxiv_2603_27266.mzsfDiag_zero_ne_zero`,
  `Papers.arxiv_2603_27266.exists_rat_ne_zero_mzfDiag_zero`,
  `Papers.arxiv_2603_27266.exists_rat_ne_zero_mzsfDiag_zero`: special values, non-vanishing, and
  nonzero rationality at $s = 0$.
- `Papers.arxiv_2603_27266.isEquivalent_centralBinom_four_pow_div_sqrt`,
  `Papers.arxiv_2603_27266.isEquivalent_mzfDiag_zero_re`,
  `Papers.arxiv_2603_27266.isEquivalent_mzfDiag_zero`,
  `Papers.arxiv_2603_27266.isEquivalent_mzsfDiag_zero_re`,
  `Papers.arxiv_2603_27266.isEquivalent_mzsfDiag_zero`: asymptotic formulas as $r \to \infty$.

## Source correspondence

Corresponds to `Overleaf_MZF_identical_agrgument.tex`:
- Lines 246 and 475–489: trivial zeros at $-2k$, Bell–Bernoulli formulas at $2k$,
  $\mathbb{Q}^\times \pi^{2rk}$ rationality, and nonzero rationality of $\zeta_r(0)$,
  $\zeta_r^\star(0)$.
- Line 569 and Corollary `\label{cor-value-zero}` (`\label{eq-zero}`, lines 571–611): special
  values at $s = 0$.
- Lines 615–621: asymptotic formulas as $r \to \infty$.

## Formalization Notes

Two typographical/boundary points in
`Overleaf_MZF_identical_agrgument.tex`
are noted in this module:
1. On lines 246 and 475, the source writes $\zeta_r(2k), t_r(2k), \zeta_r^\star(2k),
   t_r^\star(2k) \in \mathbb{Q}^\ast \pi^{2k}$ instead of $\mathbb{Q}^\ast \pi^{2rk}$.
2. In lines 572–575 (`\label{cor-value-zero}` / `\label{eq-zero}`), the formula for $\zeta_r(0)$
   also holds at $r = 0$, whereas $\zeta_r^\star(0) = -\frac{1}{r 2^{2r-1}}\binom{2r-2}{r-1}$
   requires $r \ge 1$ (since $\zeta_0^\star(0) = 1$).
-/

@[expose] public section

open Filter Finset
open scoped Asymptotics Topology

namespace Papers.arxiv_2603_27266

/-! ### Trivial Zeros at Negative Even Integers -/

section NegativeEvenZeros

private lemma expCompleteBellPoly_eq_zero_of_forall_eq_zero {r : ℕ} (hr : 1 ≤ r) {x : ℕ → ℂ}
    (hx : ∀ m : ℕ, 1 ≤ m → x m = 0) : expCompleteBellPoly r x = 0 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [expCompleteBellPoly_succ]
  exact Finset.sum_eq_zero fun j hj ↦ by rw [hx j (Finset.mem_Icc.mp hj).1, mul_zero, zero_mul]

private lemma neg_two_mul_nat_mul_eq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ n : ℕ, (m : ℂ) * (-(2 * k : ℕ)) = -2 * ((n : ℂ) + 1) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (Nat.mul_pos hm hk)
  have hc : ((m * (2 * k) : ℕ) : ℂ) = ((2 * (n + 1) : ℕ) : ℂ) :=
    congrArg Nat.cast (by nlinarith : m * (2 * k) = 2 * (n + 1))
  exact ⟨n, by push_cast at hc ⊢; linear_combination -hc⟩

/-- Trivial zeros of `mzfDiag` at negative even integers: for $r \ge 1$ and $k \ge 1$,
$\zeta_r(-2k) = 0$. -/
theorem mzfDiag_neg_two_mul_nat {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    mzfDiag r (-(2 * k : ℕ)) = 0 := by
  rw [mzfDiag_def, expCompleteBellPoly_eq_zero_of_forall_eq_zero hr fun m hm ↦ ?_, mul_zero]
  obtain ⟨n, hn⟩ := neg_two_mul_nat_mul_eq hm hk
  rw [hn, riemannZeta_neg_two_mul_nat_add_one n, mul_zero, neg_zero]

/-- Trivial zeros of `mzsfDiag` at negative even integers: for $r \ge 1$ and $k \ge 1$,
$\zeta_r^\star(-2k) = 0$. -/
theorem mzsfDiag_neg_two_mul_nat {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    mzsfDiag r (-(2 * k : ℕ)) = 0 := by
  rw [mzsfDiag_def, expCompleteBellPoly_eq_zero_of_forall_eq_zero hr fun m hm ↦ ?_, mul_zero]
  obtain ⟨n, hn⟩ := neg_two_mul_nat_mul_eq hm hk
  rw [hn, riemannZeta_neg_two_mul_nat_add_one n, mul_zero]

/-- Trivial zeros of `mtfDiag` at negative even integers: for $r \ge 1$ and $k \ge 1$,
$t_r(-2k) = 0$. -/
theorem mtfDiag_neg_two_mul_nat {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    mtfDiag r (-(2 * k : ℕ)) = 0 := by
  rw [mtfDiag_def, expCompleteBellPoly_eq_zero_of_forall_eq_zero hr fun m hm ↦ ?_, mul_zero]
  obtain ⟨n, hn⟩ := neg_two_mul_nat_mul_eq hm hk
  rw [hn, show -2 * ((n : ℂ) + 1) = -(2 * ((n : ℂ) + 1)) by ring,
    mtfFun_neg_two_mul_nat_add_one n, mul_zero, neg_zero]

/-- Trivial zeros of `mtsfDiag` at negative even integers: for $r \ge 1$ and $k \ge 1$,
$t_r^\star(-2k) = 0$. -/
theorem mtsfDiag_neg_two_mul_nat {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    mtsfDiag r (-(2 * k : ℕ)) = 0 := by
  rw [mtsfDiag_def, expCompleteBellPoly_eq_zero_of_forall_eq_zero hr fun m hm ↦ ?_, mul_zero]
  obtain ⟨n, hn⟩ := neg_two_mul_nat_mul_eq hm hk
  rw [hn, show -2 * ((n : ℂ) + 1) = -(2 * ((n : ℂ) + 1)) by ring,
    mtfFun_neg_two_mul_nat_add_one n, mul_zero]

end NegativeEvenZeros

/-! ### Bell–Bernoulli Formulas at Positive Even Integers and Rationality -/

section PositiveEvenValues

private lemma riemannZeta_two_mul_nat_mul {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    riemannZeta ((m : ℂ) * (2 * k : ℕ)) =
      -((-1 : ℂ) ^ k * (2 * (Real.pi : ℂ)) ^ (2 * k)) ^ m *
        ((bernoulli (2 * m * k) : ℂ) / (2 * ((2 * m * k).factorial : ℂ))) := by
  have hmk : m * k ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  rw [show (m : ℂ) * (2 * k : ℕ) = 2 * ((m * k : ℕ) : ℂ) by push_cast; ring,
    riemannZeta_two_mul_nat hmk]
  rw [show (-1 : ℂ) ^ (m * k + 1) = -(((-1 : ℂ) ^ k) ^ m) by
      rw [pow_succ, ← pow_mul, mul_comm k m, mul_neg_one],
    show (Real.pi : ℂ) ^ (2 * (m * k)) = ((Real.pi : ℂ) ^ (2 * k)) ^ m by
      rw [← pow_mul, show 2 * k * m = 2 * (m * k) by ring],
    mul_pow ((-1 : ℂ) ^ k), mul_pow (2 : ℂ), mul_pow ((2 : ℂ) ^ (2 * k)),
    show ((2 : ℂ) ^ (2 * k)) ^ m = (2 : ℂ) ^ (2 * (m * k)) by
      rw [← pow_mul, show 2 * k * m = 2 * (m * k) by ring],
    show (2 : ℂ) ^ (2 * (m * k)) = (2 : ℂ) * (2 : ℂ) ^ (2 * (m * k) - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by nlinarith : 1 ≤ 2 * (m * k))],
    show 2 * (m * k) = 2 * m * k by ring]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m * k))]

private lemma one_lt_re_two_mul_nat {k : ℕ} (hk : 1 ≤ k) : 1 < (((2 * k : ℕ) : ℂ)).re := by
  have hle : (2 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
  simp only [Complex.natCast_re]; linarith

/-- Complete Bell–Bernoulli evaluation of `mzfDiag` at positive even integers $2k$ ($k \ge 1$):
$\zeta_r(2k) = \frac{(-1)^{r(k+1)}}{r!} (2\pi)^{2rk}
Y_r\bigl(0!\frac{B_{2k}}{2(2k)!}, 1!\frac{B_{4k}}{2(4k)!}, \dots,
(r-1)!\frac{B_{2rk}}{2(2rk)!}\bigr)$. -/
theorem mzfDiag_two_mul_nat (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    mzfDiag r (2 * k : ℕ) =
      ((-1 : ℂ) ^ (r * (k + 1)) / (r.factorial : ℂ)) * (2 * (Real.pi : ℂ)) ^ (2 * r * k) *
        expCompleteBellPoly r
          (fun m ↦ ((m - 1).factorial : ℂ) *
            ((bernoulli (2 * m * k) : ℂ) / (2 * ((2 * m * k).factorial : ℂ)))) := by
  rw [mzfDiag_def, expCompleteBellPoly_congr (y := fun m ↦
      ((-1 : ℂ) ^ k * (2 * (Real.pi : ℂ)) ^ (2 * k)) ^ m * (((m - 1).factorial : ℂ) *
        ((bernoulli (2 * m * k) : ℂ) / (2 * ((2 * m * k).factorial : ℂ)))))
      fun m hm _ ↦ by rw [riemannZeta_two_mul_nat_mul hm hk]; ring,
    expCompleteBellPoly_pow_mul, mul_pow, ← pow_mul, ← pow_mul,
    show 2 * k * r = 2 * r * k by ring,
    ← show (-1 : ℂ) ^ r * (-1 : ℂ) ^ (k * r) = (-1 : ℂ) ^ (r * (k + 1)) by
      rw [← pow_add, show r + k * r = r * (k + 1) by ring]]
  ring

/-- Complete Bell–Bernoulli evaluation of `mzsfDiag` at positive even integers $2k$ ($k \ge 1$):
$\zeta_r^\star(2k) = \frac{(-1)^{rk}}{r!} (2\pi)^{2rk}
Y_r\bigl(-0!\frac{B_{2k}}{2(2k)!}, -1!\frac{B_{4k}}{2(4k)!}, \dots,
-(r-1)!\frac{B_{2rk}}{2(2rk)!}\bigr)$. -/
theorem mzsfDiag_two_mul_nat (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    mzsfDiag r (2 * k : ℕ) =
      ((-1 : ℂ) ^ (r * k) / (r.factorial : ℂ)) * (2 * (Real.pi : ℂ)) ^ (2 * r * k) *
        expCompleteBellPoly r
          (fun m ↦ -(((m - 1).factorial : ℂ) *
            ((bernoulli (2 * m * k) : ℂ) / (2 * ((2 * m * k).factorial : ℂ))))) := by
  rw [mzsfDiag_def, expCompleteBellPoly_congr (y := fun m ↦
      ((-1 : ℂ) ^ k * (2 * (Real.pi : ℂ)) ^ (2 * k)) ^ m * (-(((m - 1).factorial : ℂ) *
        ((bernoulli (2 * m * k) : ℂ) / (2 * ((2 * m * k).factorial : ℂ))))))
      fun m hm _ ↦ by rw [riemannZeta_two_mul_nat_mul hm hk]; ring,
    expCompleteBellPoly_pow_mul, mul_pow, ← pow_mul, ← pow_mul,
    show k * r = r * k by ring, show 2 * k * r = 2 * r * k by ring]
  ring

private lemma map_expCompleteBellPoly_rat' (r : ℕ) (f : ℕ → ℚ) :
    ((expCompleteBellPoly r f : ℚ) : ℂ) = expCompleteBellPoly r (fun m ↦ (f m : ℂ)) := by
  have h := map_expCompleteBellPoly (algebraMap ℚ ℂ) r f
  simp only [eq_ratCast] at h; exact h

private lemma exists_rat_mzf_or_mzsf_two_mul_nat (r : ℕ) {k : ℕ} (hk : 1 ≤ k) (sgn : ℚ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ q : ℚ, (if sgn = 1 then mzfDiag r (2 * k : ℕ) else mzsfDiag r (2 * k : ℕ)) =
      (q : ℂ) * (Real.pi : ℂ) ^ (2 * r * k) := by
  let f : ℕ → ℚ := fun m ↦
    sgn * (((m - 1).factorial : ℚ) * (bernoulli (2 * m * k) / (2 * ((2 * m * k).factorial : ℚ))))
  refine ⟨((-1 : ℚ) ^ (if sgn = 1 then r * (k + 1) else r * k) / (r.factorial : ℚ)) *
    (2 : ℚ) ^ (2 * r * k) * expCompleteBellPoly r f, ?_⟩
  rcases hsgn with rfl | rfl
  · have hc : expCompleteBellPoly r (fun m ↦ (f m : ℂ)) =
        expCompleteBellPoly r (fun m ↦ ((m - 1).factorial : ℂ) *
          ((bernoulli (2 * m * k) : ℂ) / (2 * ((2 * m * k).factorial : ℂ)))) :=
      expCompleteBellPoly_congr fun m _ _ ↦ by simp only [f]; push_cast; ring
    simp only [↓reduceIte, mzfDiag_two_mul_nat r hk, ← hc, ← map_expCompleteBellPoly_rat' r f,
      mul_pow]; push_cast; ring
  · have hc : expCompleteBellPoly r (fun m ↦ (f m : ℂ)) =
        expCompleteBellPoly r (fun m ↦ -(((m - 1).factorial : ℂ) *
          ((bernoulli (2 * m * k) : ℂ) / (2 * ((2 * m * k).factorial : ℂ))))) :=
      expCompleteBellPoly_congr fun m _ _ ↦ by simp only [f]; push_cast; ring
    simp only [show (-1 : ℚ) ≠ 1 by norm_num, ↓reduceIte, mzsfDiag_two_mul_nat r hk, ← hc,
      ← map_expCompleteBellPoly_rat' r f, mul_pow]; push_cast; ring

private lemma two_cpow_neg_mul_two_mul_nat (m k : ℕ) :
    (2 : ℂ) ^ (-((m : ℂ) * ((2 * k : ℕ) : ℂ))) = (((2 : ℚ) ^ (-(2 * m * k : ℤ)) : ℚ) : ℂ) := by
  rw [show -((m : ℂ) * ((2 * k : ℕ) : ℂ)) = ((-(2 * m * k : ℤ) : ℤ) : ℂ) by push_cast; ring,
    Complex.cpow_intCast]; push_cast; rfl

private lemma exists_rat_mtf_or_mtsf_aux {r k : ℕ} (hk : 1 ≤ k) (swap : Bool) :
    ∃ q : ℚ, (∑ j ∈ Finset.range (r + 1),
      (-1 : ℂ) ^ (r - j) * (2 : ℂ) ^ (-((r - j : ℂ) * ((2 * k : ℕ) : ℂ))) *
        (if swap then mzfDiag (r - j) (2 * k : ℕ) * mzsfDiag j (2 * k : ℕ)
        else mzfDiag j (2 * k : ℕ) * mzsfDiag (r - j) (2 * k : ℕ))) =
      (q : ℂ) * (Real.pi : ℂ) ^ (2 * r * k) := by
  choose a ha using fun j : ℕ ↦ by
    have h := exists_rat_mzf_or_mzsf_two_mul_nat j hk 1 (Or.inl rfl)
    simp only [↓reduceIte] at h; exact h
  choose b hb using fun j : ℕ ↦ by
    have h := exists_rat_mzf_or_mzsf_two_mul_nat j hk (-1) (Or.inr rfl)
    simp only [show (-1 : ℚ) ≠ 1 by norm_num, ↓reduceIte] at h; exact h
  let G : ℕ → ℚ := fun j ↦ (-1 : ℚ) ^ (r - j) * (2 : ℚ) ^ (-(2 * ((r - j : ℕ) : ℤ) * k)) *
    (if swap then a (r - j) * b j else a j * b (r - j))
  refine ⟨∑ j ∈ Finset.range (r + 1), G j, ?_⟩
  rw [Rat.cast_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpi : (Real.pi : ℂ) ^ (2 * j * k) * (Real.pi : ℂ) ^ (2 * (r - j) * k) =
      (Real.pi : ℂ) ^ (2 * r * k) := by
    rw [← pow_add, show 2 * j * k + 2 * (r - j) * k = 2 * (j + (r - j)) * k by ring,
      Nat.add_sub_of_le hj_le]
  rw [← Nat.cast_sub hj_le, two_cpow_neg_mul_two_mul_nat]
  have hG : (G j : ℂ) =
      (-1 : ℂ) ^ (r - j) * (((2 : ℚ) ^ (-(2 * ((r - j : ℕ) : ℤ) * k)) : ℚ) : ℂ) *
        (if swap then (a (r - j) : ℂ) * (b j : ℂ) else (a j : ℂ) * (b (r - j) : ℂ)) := by
    simp only [G]; split_ifs <;> simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  rw [hG]; cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [ha j, hb (r - j), ← hpi]; ring
  · rw [ha (r - j), hb j, ← hpi]; ring

private lemma tsum_inv_pow_pos_re {r k : ℕ} {P : (Fin r → ℕ) → Prop} (a : ℕ → ℕ)
    (ha : ∀ m, 1 ≤ a m) (n0 : {n : Fin r → ℕ // P n})
    (hs : Summable (fun n : {n : Fin r → ℕ // P n} ↦
      ∏ i : Fin r, (((a (n.1 i) : ℕ) : ℂ) ^ ((2 * k : ℕ) : ℂ))⁻¹)) :
    0 < (∑' n : {n : Fin r → ℕ // P n},
      ∏ i : Fin r, (((a (n.1 i) : ℕ) : ℂ) ^ ((2 * k : ℕ) : ℂ))⁻¹).re := by
  let termR : {n : Fin r → ℕ // P n} → ℝ := fun n ↦ ∏ i : Fin r, ((a (n.1 i) : ℝ) ^ (2 * k))⁻¹
  have hcast : (fun n : {n : Fin r → ℕ // P n} ↦
      ∏ i : Fin r, (((a (n.1 i) : ℕ) : ℂ) ^ ((2 * k : ℕ) : ℂ))⁻¹) = fun n ↦ (termR n : ℂ) := by
    ext n; simp only [termR, Complex.cpow_natCast]; push_cast; rfl
  rw [hcast, ← Complex.ofReal_tsum, Complex.ofReal_re]
  exact lt_of_lt_of_le
    (Finset.prod_pos fun i _ ↦ inv_pos.mpr (pow_pos (by exact_mod_cast ha (n0.1 i)) _))
    ((Complex.summable_ofReal.mp (hcast ▸ hs)).le_tsum n0 fun n _ ↦
      Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))

private lemma rat_ne_zero_of_pos_re_eq_mul_pi {z : ℂ} {q : ℚ} {e : ℕ}
    (hre : 0 < z.re) (hz : z = (q : ℂ) * (Real.pi : ℂ) ^ e) : q ≠ 0 := by
  intro hq0; rw [hq0, Rat.cast_zero, zero_mul] at hz; rw [hz, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

private def strictAnti_n0 (r : ℕ) : {n : Fin r → ℕ // StrictAnti n} :=
  ⟨fun i ↦ r - 1 - i.1, fun _ j hij ↦ Nat.sub_lt_sub_left (by have := j.isLt; omega) hij⟩

/-- Non-zero rationality of `mzfDiag` at positive even integers (repaired lines 246 and 475):
for $r \in \mathbb{N}$ and $k \ge 1$, $\zeta_r(2k) \in \mathbb{Q}^\times \pi^{2rk}$. -/
theorem exists_rat_ne_zero_mzfDiag_two_mul_nat (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℚ, q ≠ 0 ∧ mzfDiag r (2 * k : ℕ) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * r * k) := by
  obtain ⟨q, hq⟩ := by
    have h := exists_rat_mzf_or_mzsf_two_mul_nat r hk 1 (Or.inl rfl); simp only [↓reduceIte] at h
    exact h
  have hpos : 0 < (mzfDiag r (2 * k : ℕ)).re := by
    rw [← mzfSeries_const_eq_mzfDiag r (one_lt_re_two_mul_nat hk), mzfSeries_def,
      tsum_congr (g := fun n : {n : Fin r → ℕ // StrictAnti n} ↦
        ∏ i : Fin r, ((((n.1 i + 1 : ℕ) : ℂ)) ^ ((2 * k : ℕ) : ℂ))⁻¹)
        fun _ ↦ Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl]
    exact tsum_inv_pow_pos_re (fun m ↦ m + 1) (fun _ ↦ Nat.succ_pos _) (strictAnti_n0 r)
      ((summable_mzfSeries_of_mem
        (mem_mzfDomain_of_one_lt_re fun _ ↦ one_lt_re_two_mul_nat hk)).congr fun _ ↦
        Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl)
  exact ⟨q, rat_ne_zero_of_pos_re_eq_mul_pi hpos hq, hq⟩

/-- Non-zero rationality of `mzsfDiag` at positive even integers (repaired lines 246 and 475):
for $r \in \mathbb{N}$ and $k \ge 1$, $\zeta_r^\star(2k) \in \mathbb{Q}^\times \pi^{2rk}$. -/
theorem exists_rat_ne_zero_mzsfDiag_two_mul_nat (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℚ, q ≠ 0 ∧ mzsfDiag r (2 * k : ℕ) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * r * k) := by
  obtain ⟨q, hq⟩ := by
    have h := exists_rat_mzf_or_mzsf_two_mul_nat r hk (-1) (Or.inr rfl)
    simp only [show (-1 : ℚ) ≠ 1 by norm_num, ↓reduceIte] at h; exact h
  have hpos : 0 < (mzsfDiag r (2 * k : ℕ)).re := by
    rw [← mzsfSeries_const_eq_mzsfDiag r (one_lt_re_two_mul_nat hk), mzsfSeries_def,
      tsum_congr (g := fun n : {n : Fin r → ℕ // Antitone n} ↦
        ∏ i : Fin r, ((((n.1 i + 1 : ℕ) : ℂ)) ^ ((2 * k : ℕ) : ℂ))⁻¹)
        fun _ ↦ Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl]
    exact tsum_inv_pow_pos_re (fun m ↦ m + 1) (fun _ ↦ Nat.succ_pos _)
      ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩ ((summable_mzsfSeries_of_mem
        (mem_mzfDomain_of_one_lt_re fun _ ↦ one_lt_re_two_mul_nat hk)).congr fun _ ↦
        Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl)
  exact ⟨q, rat_ne_zero_of_pos_re_eq_mul_pi hpos hq, hq⟩

/-- Non-zero rationality of `mtfDiag` at positive even integers (repaired lines 246 and 475):
for $r \in \mathbb{N}$ and $k \ge 1$, $t_r(2k) \in \mathbb{Q}^\times \pi^{2rk}$. -/
theorem exists_rat_ne_zero_mtfDiag_two_mul_nat (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℚ, q ≠ 0 ∧ mtfDiag r (2 * k : ℕ) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * r * k) := by
  obtain ⟨q, hq⟩ := exists_rat_mtf_or_mtsf_aux (r := r) hk false
  simp only [Bool.false_eq_true, ↓reduceIte, ← mul_assoc, ← mtfDiag_eq_sum] at hq
  have hpos : 0 < (mtfDiag r (2 * k : ℕ)).re := by
    rw [← mtfSeries_const_eq_mtfDiag r (one_lt_re_two_mul_nat hk), mtfSeries_def]
    exact tsum_inv_pow_pos_re (fun m ↦ 2 * m + 1) (fun _ ↦ Nat.succ_pos _) (strictAnti_n0 r)
      (summable_mtfSeries_of_mem (mem_mzfDomain_of_one_lt_re fun _ ↦ one_lt_re_two_mul_nat hk))
  exact ⟨q, rat_ne_zero_of_pos_re_eq_mul_pi hpos hq, hq⟩

/-- Non-zero rationality of `mtsfDiag` at positive even integers (repaired lines 246 and 475):
for $r \in \mathbb{N}$ and $k \ge 1$, $t_r^\star(2k) \in \mathbb{Q}^\times \pi^{2rk}$. -/
theorem exists_rat_ne_zero_mtsfDiag_two_mul_nat (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℚ, q ≠ 0 ∧ mtsfDiag r (2 * k : ℕ) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * r * k) := by
  obtain ⟨q, hq⟩ := exists_rat_mtf_or_mtsf_aux (r := r) hk true
  simp only [↓reduceIte, ← mul_assoc, ← mtsfDiag_eq_sum] at hq
  have hpos : 0 < (mtsfDiag r (2 * k : ℕ)).re := by
    rw [← mtsfSeries_const_eq_mtsfDiag r (one_lt_re_two_mul_nat hk), mtsfSeries_def]
    exact tsum_inv_pow_pos_re (fun m ↦ 2 * m + 1) (fun _ ↦ Nat.succ_pos _)
      ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
      (summable_mtsfSeries_of_mem (mem_mzfDomain_of_one_lt_re fun _ ↦ one_lt_re_two_mul_nat hk))
  exact ⟨q, rat_ne_zero_of_pos_re_eq_mul_pi hpos hq, hq⟩

/-- Series counterpart of `exists_rat_ne_zero_mzfDiag_two_mul_nat`. -/
theorem exists_rat_ne_zero_mzfSeries_const_two_mul_nat (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℚ, q ≠ 0 ∧
      mzfSeries (fun _ : Fin r ↦ (2 * k : ℕ)) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * r * k) := by
  simpa only [mzfSeries_const_eq_mzfDiag r (one_lt_re_two_mul_nat hk)] using
    exists_rat_ne_zero_mzfDiag_two_mul_nat r hk

/-- Series counterpart of `exists_rat_ne_zero_mzsfDiag_two_mul_nat`. -/
theorem exists_rat_ne_zero_mzsfSeries_const_two_mul_nat (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℚ, q ≠ 0 ∧
      mzsfSeries (fun _ : Fin r ↦ (2 * k : ℕ)) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * r * k) := by
  simpa only [mzsfSeries_const_eq_mzsfDiag r (one_lt_re_two_mul_nat hk)] using
    exists_rat_ne_zero_mzsfDiag_two_mul_nat r hk

/-- Series counterpart of `exists_rat_ne_zero_mtfDiag_two_mul_nat`. -/
theorem exists_rat_ne_zero_mtfSeries_const_two_mul_nat (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℚ, q ≠ 0 ∧
      mtfSeries (fun _ : Fin r ↦ (2 * k : ℕ)) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * r * k) := by
  simpa only [mtfSeries_const_eq_mtfDiag r (one_lt_re_two_mul_nat hk)] using
    exists_rat_ne_zero_mtfDiag_two_mul_nat r hk

/-- Series counterpart of `exists_rat_ne_zero_mtsfDiag_two_mul_nat`. -/
theorem exists_rat_ne_zero_mtsfSeries_const_two_mul_nat (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℚ, q ≠ 0 ∧
      mtsfSeries (fun _ : Fin r ↦ (2 * k : ℕ)) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * r * k) := by
  simpa only [mtsfSeries_const_eq_mtsfDiag r (one_lt_re_two_mul_nat hk)] using
    exists_rat_ne_zero_mtsfDiag_two_mul_nat r hk

end PositiveEvenValues

/-! ### Special Values at $s = 0$ -/

section ZeroValues

private lemma prod_range_half_add_div_factorial (r : ℕ) :
    (∏ j ∈ Finset.range r, (1 / 2 + (j : ℚ))) / (r.factorial : ℚ) =
      ((2 * r).choose r : ℚ) / (4 : ℚ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]; push_cast
    have hbinom_nat : (r + 1) * (2 * (r + 1)).choose (r + 1) =
        2 * (2 * r + 1) * (2 * r).choose r := by
      have h1 := Nat.add_one_mul_choose_eq (2 * r + 1) r
      have h2 := Nat.add_one_mul_choose_eq (2 * r) r
      have hsymm : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r := by
        have hs := Nat.choose_symm (by omega : r ≤ 2 * r + 1)
        rwa [show 2 * r + 1 - r = r + 1 by omega] at hs
      rw [hsymm] at h2
      have h1' : (2 * r + 2).choose (r + 1) * (r + 1) = (2 * (2 * r + 1).choose r) * (r + 1) := by
        linarith
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, Nat.mul_right_cancel (Nat.succ_pos r) h1']
      linarith
    have hbinom : ((r : ℚ) + 1) * ((2 * (r + 1)).choose (r + 1) : ℚ) =
        2 * (2 * (r : ℚ) + 1) * ((2 * r).choose r : ℚ) := by exact_mod_cast hbinom_nat
    rw [show ((∏ j ∈ Finset.range r, (1 / 2 + (j : ℚ))) * (1 / 2 + (r : ℚ))) /
          (((r : ℚ) + 1) * (r.factorial : ℚ)) =
        ((∏ j ∈ Finset.range r, (1 / 2 + (j : ℚ))) / (r.factorial : ℚ)) *
          ((1 / 2 + (r : ℚ)) / ((r : ℚ) + 1)) by
      field_simp [show (r.factorial : ℚ) ≠ 0 by positivity, show (r : ℚ) + 1 ≠ 0 by positivity], ih]
    field_simp [show (r : ℚ) + 1 ≠ 0 by positivity, show (4 : ℚ) ^ r ≠ 0 by positivity]; linarith

/-- Vanishing of `mtfDiag` at $s = 0$ for $r \ge 1$ (line 569): $t_r(0) = 0$. -/
theorem mtfDiag_zero_eval {r : ℕ} (hr : 1 ≤ r) : mtfDiag r 0 = 0 := by
  rw [mtfDiag_def, expCompleteBellPoly_eq_zero_of_forall_eq_zero hr fun m _ ↦ ?_, mul_zero]
  rw [mul_zero, mtfFun_zero, mul_zero, neg_zero]

/-- Vanishing of `mtsfDiag` at $s = 0$ for $r \ge 1$ (line 569): $t_r^\star(0) = 0$. -/
theorem mtsfDiag_zero_eval {r : ℕ} (hr : 1 ≤ r) : mtsfDiag r 0 = 0 := by
  rw [mtsfDiag_def, expCompleteBellPoly_eq_zero_of_forall_eq_zero hr fun m _ ↦ ?_, mul_zero]
  rw [mul_zero, mtfFun_zero, mul_zero]

/-- Special value of `mzfDiag` at $s = 0$:
$\zeta_r(0) = \frac{(-1)^r}{4^r}\binom{2r}{r}$ for all $r \in \mathbb{N}$. -/
theorem mzfDiag_zero_eval (r : ℕ) :
    mzfDiag r 0 = ((-1 : ℂ) ^ r / (4 : ℂ) ^ r) * ((2 * r).choose r : ℂ) := by
  rw [mzfDiag_def, expCompleteBellPoly_congr (y := fun m ↦
      (1 / 2 : ℂ) * ((m - 1).factorial : ℂ)) fun m _ _ ↦ by
        rw [mul_zero, riemannZeta_zero]; ring,
    expCompleteBellPoly_smul_factorial_sub_one]
  have hq := congrArg (algebraMap ℚ ℂ) (prod_range_half_add_div_factorial r)
  simp only [eq_ratCast] at hq; push_cast at hq
  rw [div_mul_eq_mul_div, mul_comm ((-1 : ℂ) ^ r), mul_div_right_comm, hq]; ring

/-- Special value of `mzsfDiag` at $s = 0$:
for $r \ge 1$, $\zeta_r^\star(0) = -\frac{1}{r 2^{2r-1}}\binom{2r-2}{r-1}$. -/
theorem mzsfDiag_zero_eval {r : ℕ} (hr : 1 ≤ r) :
    mzsfDiag r 0 =
      -(((2 * r - 2).choose (r - 1) : ℂ) / ((r : ℂ) * (2 : ℂ) ^ (2 * r - 1))) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [mzsfDiag_def, expCompleteBellPoly_congr (y := fun m ↦
      (-1 / 2 : ℂ) * ((m - 1).factorial : ℂ)) fun m _ _ ↦ by
        rw [mul_zero, riemannZeta_zero]; ring,
    expCompleteBellPoly_smul_factorial_sub_one, Finset.prod_range_succ']
  have hshift : ∏ j ∈ Finset.range r', ((-1 / 2 : ℂ) + ((j + 1 : ℕ) : ℂ)) =
      ∏ j ∈ Finset.range r', (1 / 2 + (j : ℂ)) :=
    Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
  have hq := congrArg (algebraMap ℚ ℂ) (prod_range_half_add_div_factorial r')
  simp only [eq_ratCast] at hq; push_cast at hq
  rw [hshift, Nat.cast_zero, add_zero, Nat.factorial_succ,
    show 2 * (r' + 1) - 2 = 2 * r' by omega, Nat.add_sub_cancel]
  calc (1 : ℂ) / (((r' + 1) * r'.factorial : ℕ) : ℂ) *
        ((∏ j ∈ Finset.range r', (1 / 2 + (j : ℂ))) * (-1 / 2))
      = -(1 / (2 * ((r' : ℂ) + 1))) *
          ((∏ j ∈ Finset.range r', (1 / 2 + (j : ℂ))) / (r'.factorial : ℂ)) := by
        push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r')]
    _ = -(1 / (2 * ((r' : ℂ) + 1))) * (((2 * r').choose r' : ℂ) / (4 : ℂ) ^ r') := by rw [hq]
    _ = _ := by
        rw [show (4 : ℂ) ^ r' = (2 : ℂ) ^ (2 * r') by
            rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul],
          ← show (2 : ℂ) * (2 : ℂ) ^ (2 * r') = (2 : ℂ) ^ (2 * (r' + 1) - 1) by
            rw [← pow_succ', show 2 * r' + 1 = 2 * (r' + 1) - 1 by omega]]
        push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r'),
          pow_ne_zero (2 * (r' + 1) - 1) (two_ne_zero' ℂ)]

/-- Non-vanishing of `mzfDiag` at $s = 0$ (line 246): $\zeta_r(0) \ne 0$ for all $r \in \mathbb{N}$.
-/
theorem mzfDiag_zero_ne_zero (r : ℕ) : mzfDiag r 0 ≠ 0 := by
  rw [mzfDiag_zero_eval]
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')

/-- Non-vanishing of `mzsfDiag` at $s = 0$ (line 246): $\zeta_r^\star(0) \ne 0$ for all $r \ge 1$.
-/
theorem mzsfDiag_zero_ne_zero {r : ℕ} (hr : 1 ≤ r) : mzsfDiag r 0 ≠ 0 := by
  rw [mzsfDiag_zero_eval hr]
  exact neg_ne_zero.mpr (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
    (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ two_ne_zero)))

/-- Nonzero rationality of `mzfDiag r 0` (line 246): $\zeta_r(0) \in \mathbb{Q}^\times$ for all
$r \in \mathbb{N}$. -/
theorem exists_rat_ne_zero_mzfDiag_zero (r : ℕ) :
    ∃ q : ℚ, q ≠ 0 ∧ mzfDiag r 0 = (q : ℂ) := by
  refine ⟨((-1 : ℚ) ^ r / (4 : ℚ) ^ r) * ((2 * r).choose r : ℚ), ?_, ?_⟩
  · exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  · rw [mzfDiag_zero_eval]; push_cast; rfl

/-- Nonzero rationality of `mzsfDiag r 0` (line 246): $\zeta_r^\star(0) \in \mathbb{Q}^\times$ for
all $r \ge 1$. -/
theorem exists_rat_ne_zero_mzsfDiag_zero {r : ℕ} (hr : 1 ≤ r) :
    ∃ q : ℚ, q ≠ 0 ∧ mzsfDiag r 0 = (q : ℂ) := by
  refine ⟨-(((2 * r - 2).choose (r - 1) : ℚ) / ((r : ℚ) * (2 : ℚ) ^ (2 * r - 1))), ?_, ?_⟩
  · exact neg_ne_zero.mpr (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
      (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ two_ne_zero)))
  · rw [mzsfDiag_zero_eval hr]; push_cast; rfl

end ZeroValues

/-! ### Asymptotics as $r \to \infty$ -/

section ZeroAsymptotics

private lemma tendsto_sqrt_div_sqrt_half :
    Tendsto (fun r : ℕ ↦ Real.sqrt (Real.pi * r) / Real.sqrt (Real.pi * (r + 1 / 2)))
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℕ ↦ (1 : ℝ) + (1 / 2 : ℝ) / (r : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h1
  have hinv := h1.inv₀ one_ne_zero; rw [inv_one] at hinv
  have hratio : Tendsto (fun r : ℕ ↦ (r : ℝ) / ((r : ℝ) + 1 / 2)) atTop (𝓝 1) := by
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    field_simp [Nat.cast_ne_zero.mpr (by omega : r ≠ 0)]
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hratio
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  simp only [Function.comp_apply]
  rw [← Real.sqrt_div (by positivity), mul_div_mul_left _ _ Real.pi_pos.ne']

/-- Asymptotic formula for the central binomial coefficients (lines 616–617):
$\binom{2r}{r} \sim \frac{4^r}{\sqrt{\pi r}}$ as $r \to \infty$. -/
theorem isEquivalent_centralBinom_four_pow_div_sqrt :
    (fun r : ℕ ↦ ((2 * r).choose r : ℝ)) ~[atTop]
      fun r : ℕ ↦ (4 : ℝ) ^ r / Real.sqrt (Real.pi * r) := by
  refine Asymptotics.isEquivalent_of_tendsto_one
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_sqrt_div_sqrt_half tendsto_const_nhds ?_ ?_)
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hnum : 0 < (4 : ℝ) ^ r / Real.sqrt (Real.pi * r) := by positivity
    simp only [Pi.div_apply]; rw [le_div_iff₀ hnum, ← Nat.centralBinom_eq_two_mul_choose]
    have hsr : Real.sqrt (Real.pi * r) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [show Real.sqrt (Real.pi * r) / Real.sqrt (Real.pi * (r + 1 / 2)) *
        ((4 : ℝ) ^ r / Real.sqrt (Real.pi * r)) =
        (4 : ℝ) ^ r / Real.sqrt (Real.pi * (r + 1 / 2)) by field_simp [hsr]]
    exact (Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom r).le
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hnum : 0 < (4 : ℝ) ^ r / Real.sqrt (Real.pi * r) := by positivity
    simp only [Pi.div_apply]; rw [div_le_one hnum, ← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.centralBinom_le_four_pow_div_sqrt_pi_mul hr

private lemma isEquivalent_complex_of_re {U : ℕ → ℂ} {v : ℕ → ℝ}
    (him : ∀ᶠ r in atTop, (U r).im = 0)
    (hre : (fun r ↦ (U r).re) ~[atTop] v) (hv : ∀ᶠ r in atTop, v r ≠ 0) :
    U ~[atTop] fun r ↦ (v r : ℂ) := by
  have hreal : U =ᶠ[atTop] fun r ↦ ((U r).re : ℂ) :=
    him.mono fun r hr ↦ Complex.ext rfl (by simp [hr])
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((Asymptotics.isEquivalent_iff_tendsto_one hv).mp hre)
  rw [Complex.ofReal_one] at hc
  refine hreal.trans_isEquivalent (Asymptotics.isEquivalent_of_tendsto_one (hc.congr fun r ↦ ?_))
  simp only [Function.comp_apply, Pi.div_apply]; push_cast; rfl

/-- Real-part asymptotic formula for `mzfDiag r 0` (lines 618–620):
$\Re\,\zeta_r(0) \sim \frac{(-1)^r}{\sqrt{\pi r}}$ as $r \to \infty$. -/
theorem isEquivalent_mzfDiag_zero_re :
    (fun r : ℕ ↦ (mzfDiag r 0).re) ~[atTop]
      fun r : ℕ ↦ (-1 : ℝ) ^ r / Real.sqrt (Real.pi * r) := by
  have heq : (fun r : ℕ ↦ (mzfDiag r 0).re) =
      fun r : ℕ ↦ ((-1 : ℝ) ^ r / (4 : ℝ) ^ r) * ((2 * r).choose r : ℝ) := by
    ext r; rw [mzfDiag_zero_eval]
    rw [show ((-1 : ℂ) ^ r / (4 : ℂ) ^ r) * ((2 * r).choose r : ℂ) =
        ((((-1 : ℝ) ^ r / (4 : ℝ) ^ r) * ((2 * r).choose r : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [heq]
  refine ((Asymptotics.IsEquivalent.refl (u := fun r : ℕ ↦ (-1 : ℝ) ^ r / (4 : ℝ) ^ r)).mul
    isEquivalent_centralBinom_four_pow_div_sqrt).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with r _
  simp only [Pi.mul_apply]; field_simp [show (4 : ℝ) ^ r ≠ 0 by positivity]

/-- Complex asymptotic formula for `mzfDiag r 0` (lines 618–620):
$\zeta_r(0) \sim \frac{(-1)^r}{\sqrt{\pi r}}$ as $r \to \infty$. -/
theorem isEquivalent_mzfDiag_zero :
    (fun r : ℕ ↦ mzfDiag r 0) ~[atTop]
      fun r : ℕ ↦ (-1 : ℂ) ^ r / (Real.sqrt (Real.pi * r) : ℂ) := by
  rw [show (fun r : ℕ ↦ (-1 : ℂ) ^ r / (Real.sqrt (Real.pi * r) : ℂ)) =
      fun r : ℕ ↦ (((-1 : ℝ) ^ r / Real.sqrt (Real.pi * r) : ℝ) : ℂ) by ext r; push_cast; rfl]
  refine isEquivalent_complex_of_re (Eventually.of_forall fun r ↦ ?_)
    isEquivalent_mzfDiag_zero_re ?_
  · rw [mzfDiag_zero_eval, show ((-1 : ℂ) ^ r / (4 : ℂ) ^ r) * ((2 * r).choose r : ℂ) =
        ((((-1 : ℝ) ^ r / (4 : ℝ) ^ r) * ((2 * r).choose r : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_im]
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma isEquivalent_sqrt_pi_sub_one :
    (fun r : ℕ ↦ Real.sqrt (Real.pi * ((r - 1 : ℕ) : ℝ))) ~[atTop]
      fun r : ℕ ↦ Real.sqrt (Real.pi * r) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h1 : Tendsto (fun r : ℕ ↦ (1 : ℝ) - (1 : ℝ) / (r : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h1
  have hratio : Tendsto (fun r : ℕ ↦ ((r - 1 : ℕ) : ℝ) / (r : ℝ)) atTop (𝓝 1) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [Nat.cast_sub hr, Nat.cast_one]; field_simp [Nat.cast_ne_zero.mpr (by omega : r ≠ 0)]
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hratio
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with r hr
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hrm1_nonneg : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [Pi.div_apply, Function.comp_apply]
  rw [← Real.sqrt_div (by positivity), mul_div_mul_left _ _ Real.pi_pos.ne']

/-- Real-part asymptotic formula for `mzsfDiag r 0` (lines 618–620):
$\Re\,\zeta_r^\star(0) \sim -\frac{1}{2\sqrt{\pi r^3}}$ as $r \to \infty$. -/
theorem isEquivalent_mzsfDiag_zero_re :
    (fun r : ℕ ↦ (mzsfDiag r 0).re) ~[atTop]
      fun r : ℕ ↦ -1 / (2 * Real.sqrt (Real.pi * (r : ℝ) ^ 3)) := by
  have hev : (fun r : ℕ ↦ (mzsfDiag r 0).re) =ᶠ[atTop] fun r : ℕ ↦
      -(((2 * (r - 1)).choose (r - 1) : ℝ) / ((r : ℝ) * (2 : ℝ) ^ (2 * r - 1))) := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [mzsfDiag_zero_eval hr, show -(((2 * r - 2).choose (r - 1) : ℂ) /
        ((r : ℂ) * (2 : ℂ) ^ (2 * r - 1))) = ((-(((2 * (r - 1)).choose (r - 1) : ℝ) /
        ((r : ℝ) * (2 : ℝ) ^ (2 * r - 1))) : ℝ) : ℂ) by
      rw [show 2 * r - 2 = 2 * (r - 1) by omega]; push_cast; rfl, Complex.ofReal_re]
  have hcb_clean : (fun r : ℕ ↦ ((2 * (r - 1)).choose (r - 1) : ℝ)) ~[atTop]
      fun r : ℕ ↦ (4 : ℝ) ^ (r - 1) / Real.sqrt (Real.pi * r) :=
    ((isEquivalent_centralBinom_four_pow_div_sqrt.isLittleO.comp_tendsto
      (tendsto_sub_atTop_nat 1)).isEquivalent).trans
      ((Asymptotics.IsEquivalent.refl).div isEquivalent_sqrt_pi_sub_one)
  have hdiv := hcb_clean.div
    (Asymptotics.IsEquivalent.refl (u := fun r : ℕ ↦ -((r : ℝ) * (2 : ℝ) ^ (2 * r - 1))))
  refine hev.trans_isEquivalent (hdiv.congr_left ?_ |>.congr_right ?_)
  · filter_upwards [eventually_ge_atTop 1] with r _; simp only [Pi.div_apply]; ring
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    simp only [Pi.div_apply]
    rw [show (2 : ℝ) ^ (2 * r - 1) = 2 * (4 : ℝ) ^ (r - 1) by
        rw [show 2 * r - 1 = 2 * (r - 1) + 1 by omega, pow_succ',
          show (2 : ℝ) ^ (2 * (r - 1)) = (4 : ℝ) ^ (r - 1) by rw [pow_mul]; norm_num],
      show Real.sqrt (Real.pi * (r : ℝ) ^ 3) = (r : ℝ) * Real.sqrt (Real.pi * r) by
        rw [show Real.pi * (r : ℝ) ^ 3 = (r : ℝ) ^ 2 * (Real.pi * r) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr_pos.le]]
    field_simp [hr_pos.ne', show (4 : ℝ) ^ (r - 1) ≠ 0 by positivity,
      (Real.sqrt_pos.mpr (by positivity)).ne']

/-- Complex asymptotic formula for `mzsfDiag r 0` (lines 618–620):
$\zeta_r^\star(0) \sim -\frac{1}{2\sqrt{\pi r^3}}$ as $r \to \infty$. -/
theorem isEquivalent_mzsfDiag_zero :
    (fun r : ℕ ↦ mzsfDiag r 0) ~[atTop]
      fun r : ℕ ↦ -1 / (2 * (Real.sqrt (Real.pi * (r : ℝ) ^ 3) : ℂ)) := by
  rw [show (fun r : ℕ ↦ -1 / (2 * (Real.sqrt (Real.pi * (r : ℝ) ^ 3) : ℂ))) =
      fun r : ℕ ↦ ((-1 / (2 * Real.sqrt (Real.pi * (r : ℝ) ^ 3)) : ℝ) : ℂ) by
    ext r; push_cast; rfl]
  refine isEquivalent_complex_of_re ?_ isEquivalent_mzsfDiag_zero_re ?_
  · filter_upwards [eventually_ge_atTop 1] with r hr
    rw [mzsfDiag_zero_eval hr, show -(((2 * r - 2).choose (r - 1) : ℂ) /
        ((r : ℂ) * (2 : ℂ) ^ (2 * r - 1))) = ((-(((2 * (r - 1)).choose (r - 1) : ℝ) /
        ((r : ℝ) * (2 : ℝ) ^ (2 * r - 1))) : ℝ) : ℂ) by
      rw [show 2 * r - 2 = 2 * (r - 1) by omega]; push_cast; rfl, Complex.ofReal_im]
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    exact div_ne_zero (by norm_num)
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')

end ZeroAsymptotics

end Papers.arxiv_2603_27266
