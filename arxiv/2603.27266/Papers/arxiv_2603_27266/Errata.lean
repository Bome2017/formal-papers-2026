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

public import PaperLib.Analysis.Complex.IsolatedSingularity
public import PaperLib.Combinatorics.Derangements.Excedance
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2603_27266.Singularities
public import Papers.arxiv_2603_27266.SpecialValues
public import Papers.arxiv_2603_27266.TwoValues

import PaperLib.NumberTheory.SiegelShidlovsky.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Source Discrepancy Counterexamples and Joint Intended-Domain Witnesses

This module formalizes compiling Lean disproofs for four statement and typographical discrepancies
in Pawan Singh Mehta, *A note on the multiple zeta functions and their variants at identical
arguments* (`arXiv:2603.27266`,
`Overleaf_MZF_identical_agrgument.tex`), together with a joint
intended-domain non-vacuity witness exercising the full formalization on concrete non-degenerate
parameters:

1. **Missing factor $3$ in `\label{zeta_2-zeta_3}` (line 168)**: the source writes
   $\zeta_3(s) = \frac{1}{6}\{\zeta(s)^3 - \zeta(s)\zeta(2s) + 2\zeta(3s)\}$ instead of
   $-3\zeta(s)\zeta(2s)$. We evaluate $\zeta(2) = \pi^2/6$, $\zeta(4) = \pi^4/90$, and
   $\zeta(6) = \pi^6/945$ and prove that the printed formula fails at $s = 2$ (where the true
   value is $\pi^6/5040$ whereas the printed RHS equals $37\pi^6/45360$).
2. **Wrong subscript in `\label{cor-int-rel}` (line 219)**: the source writes
   $t_r^\star(s) = \sum_{j=0}^r (-1)^{r-j} 2^{-(r-j)s}\zeta_{r-j}(s)\zeta_r^\star(s)$ with
   $\zeta_r^\star(s)$ instead of $\zeta_j^\star(s)$. At $r = 1, s = 2$, the true LHS is $\pi^2/8$
   whereas the printed RHS equals $\pi^2/6 - \pi^4/144$, forcing $\pi^2 = 6$, which contradicts
   $\pi > 3$.
3. **Missing depth factor $r$ in $\pi^{2k}$ (lines 246 and 475)**: the source writes
   $\zeta_r(2k), t_r(2k), \zeta_r^\star(2k), t_r^\star(2k) \in \mathbb{Q}^\ast \pi^{2k}$ instead
   of $\mathbb{Q}^\ast \pi^{2rk}$. Using transcendence of $\pi$ (`Real.transcendental_rat_pi`), we
   prove `irrational_pi_sq` and refute $\in \mathbb{Q} \cdot \pi^2$ at depth $r = 2$ and $s = 2$
   ($k = 1$) for all four functions (both diagonal continuations and convergent series), as well
   as the universally quantified claims over $r, k \ge 1$.
4. **Index mismatch and Eulerian-number confusion in `\label{at-22}` (lines 118–120)**: the source
   writes $t_r^\star(2) = \frac{\pi^{2r}}{2^{2r}(2r)!}(-1)^n E_{2n}$ and calls $E_n$ the "$n$-th
   Eulerian number". At $r = 2$ (where $t_2^\star(2) = \frac{5\pi^4}{384}$), we prove both the
   index-mismatch counterexample $n = 1 \neq r$ for classical Euler numbers `eulerNumber` and the
   universal inequality against Eulerian numbers `Nat.eulerianNumber m k` for all $m, k \in
   \mathbb{N}$ (and in particular `Nat.eulerianNumber (2 * n) k` for all $n, k \in \mathbb{N}$).
5. **Joint intended-domain non-vacuity witness**: simultaneously verifies domain membership,
   summability, depth-$2$ stuffle relations on distinct arguments, Newton recurrences, Bell and
   partition expansions, functional relations, regular analyticity, exact pole order $1$ and
   nonvanishing leading coefficient at $s = 1/2$, trivial zeros at $s = -2$, $\pi^{2r}$ special
   values at $s = 2$, and non-zero/vanishing values at $s = 0$.

## Main declarations

- `Papers.arxiv_2603_27266.erratum_mzfSeries_const_three_ne_at_two`,
  `Papers.arxiv_2603_27266.erratum_mzfSeries_const_three_formula_false`: disproofs of Item 1
  (`\label{zeta_2-zeta_3}`, line 168).
- `Papers.arxiv_2603_27266.erratum_mtsfSeries_const_one_two_ne`,
  `Papers.arxiv_2603_27266.erratum_mtsfSeries_const_formula_false`: disproofs of Item 2
  (`\label{cor-int-rel}`, line 219).
- `Papers.arxiv_2603_27266.irrational_pi_sq`,
  `Papers.arxiv_2603_27266.erratum_mzfDiag_two_not_mem_rat_mul_pi_sq`,
  `Papers.arxiv_2603_27266.erratum_mzsfDiag_two_not_mem_rat_mul_pi_sq`,
  `Papers.arxiv_2603_27266.erratum_mtfDiag_two_not_mem_rat_mul_pi_sq`,
  `Papers.arxiv_2603_27266.erratum_mtsfDiag_two_not_mem_rat_mul_pi_sq`,
  `Papers.arxiv_2603_27266.erratum_mzfSeries_const_two_not_mem_rat_mul_pi_sq`,
  `Papers.arxiv_2603_27266.erratum_mzsfSeries_const_two_not_mem_rat_mul_pi_sq`,
  `Papers.arxiv_2603_27266.erratum_mtfSeries_const_two_not_mem_rat_mul_pi_sq`,
  `Papers.arxiv_2603_27266.erratum_mtsfSeries_const_two_not_mem_rat_mul_pi_sq`,
  `Papers.arxiv_2603_27266.erratum_mzfDiag_two_mul_nat_rat_pi_sq_false`,
  `Papers.arxiv_2603_27266.erratum_mzsfDiag_two_mul_nat_rat_pi_sq_false`,
  `Papers.arxiv_2603_27266.erratum_mtfDiag_two_mul_nat_rat_pi_sq_false`,
  `Papers.arxiv_2603_27266.erratum_mtsfDiag_two_mul_nat_rat_pi_sq_false`: irrationality of
  $\pi^2$ and disproofs of Item 3 (lines 246 and 475).
- `Papers.arxiv_2603_27266.erratum_mtsfDiag_two_index_mismatch`,
  `Papers.arxiv_2603_27266.erratum_mtsfDiag_two_ne_eulerianNumber`,
  `Papers.arxiv_2603_27266.erratum_mtsfDiag_two_ne_any_eulerianNumber`,
  `Papers.arxiv_2603_27266.erratum_mtsfSeries_const_two_ne_eulerianNumber`: disproofs of Item 4
  (`\label{at-22}`, lines 118–120).
- `Papers.arxiv_2603_27266.joint_domain_nonvacuity_witnesses`: joint intended-domain witness
  across the formalization.

## Source correspondence

Corresponds to `Overleaf_MZF_identical_agrgument.tex` and
`README.md#formalization-notes`:
- Item 1 (`\label{zeta_2-zeta_3}`, line 168; repaired in `mzfDiag_three`,
  `mzfSeries_const_three`): `erratum_mzfSeries_const_three_ne_at_two`,
  `erratum_mzfSeries_const_three_formula_false`.
- Item 2 (`\label{cor-int-rel}`, line 219; repaired in `mtsfDiag_eq_sum`,
  `mtsfSeries_const_eq_sum_mzfSeries_mul_mzsfSeries`): `erratum_mtsfSeries_const_one_two_ne`,
  `erratum_mtsfSeries_const_formula_false`.
- Item 3 (lines 246 and 475; repaired in `exists_rat_ne_zero_*_two_mul_nat`):
  `irrational_pi_sq`, `erratum_*_two_not_mem_rat_mul_pi_sq`,
  `erratum_*_two_mul_nat_rat_pi_sq_false`.
- Item 4 (`\label{at-22}`, lines 118–120; repaired in `mtsfDiag_two_eval`,
  `mtsfSeries_const_two_eval`): `erratum_mtsfDiag_two_index_mismatch`,
  `erratum_mtsfDiag_two_ne_eulerianNumber`, `erratum_mtsfDiag_two_ne_any_eulerianNumber`,
  `erratum_mtsfSeries_const_two_ne_eulerianNumber`.

## Formalization Notes

See `README.md#formalization-notes` for full documentation of every discrepancy refuted here.
-/

@[expose] public section

open Filter Finset
open scoped Asymptotics Topology

namespace Papers.arxiv_2603_27266

/-! ### Discrepancy 1: Missing Factor $3$ in `\label{zeta_2-zeta_3}` (line 168) -/

section ErratumOne

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have hsum := sum_bernoulli 7
  simp only [show (7 : ℕ) ≠ 1 by decide, ↓reduceIte] at hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  rw [bernoulli_zero, bernoulli_one, bernoulli_two, hb3, hb4, hb5] at hsum
  norm_num [Nat.choose] at hsum
  linarith

private lemma riemannZeta_six_eq : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have hz := riemannZeta_two_mul_nat (k := 3) (by decide)
  rw [show (2 : ℂ) * ((3 : ℕ) : ℂ) = 6 by norm_num, bernoulli_six_eq] at hz
  rw [hz]
  norm_num [Nat.factorial]
  ring

/-- Counterexample disproving Item 1 (`\label{zeta_2-zeta_3}`, line 168) at $s = 2$:
$\zeta_3(2) = \frac{\pi^6}{5040} \ne \frac{37\pi^6}{45360} =
\frac{1}{6}(\zeta(2)^3 - \zeta(2)\zeta(4) + 2\zeta(6))$. -/
theorem erratum_mzfSeries_const_three_ne_at_two :
    mzfSeries (fun _ : Fin 3 ↦ (2 : ℂ)) ≠
      (1 / 6 : ℂ) * (riemannZeta 2 ^ 3 - riemannZeta 2 * riemannZeta 4 + 2 * riemannZeta 6) := by
  have htrue : mzfSeries (fun _ : Fin 3 ↦ (2 : ℂ)) = (Real.pi : ℂ) ^ 6 / 5040 := by
    rw [mzfSeries_const_two_eval 3]
    norm_num [Nat.factorial]
  have herr :
      (1 / 6 : ℂ) * (riemannZeta 2 ^ 3 - riemannZeta 2 * riemannZeta 4 + 2 * riemannZeta 6) =
        37 * (Real.pi : ℂ) ^ 6 / 45360 := by
    rw [riemannZeta_two, riemannZeta_four, riemannZeta_six_eq]
    ring
  rw [htrue, herr]
  intro heq
  have hpi6 : (Real.pi : ℂ) ^ 6 = 0 := by linear_combination -45360 / 28 * heq
  exact pow_ne_zero 6 (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') hpi6

/-- Refutation of the universally quantified Section 1 depth-$3$ formula on $1 < s$ in
`\label{zeta_2-zeta_3}` (line 168). -/
theorem erratum_mzfSeries_const_three_formula_false :
    ¬ ∀ s : ℝ, 1 < s →
      mzfSeries (fun _ : Fin 3 ↦ (s : ℂ)) =
        (1 / 6 : ℂ) *
          (riemannZeta s ^ 3 - riemannZeta s * riemannZeta (2 * (s : ℂ)) +
            2 * riemannZeta (3 * (s : ℂ))) := by
  intro h
  have h2 := h 2 (by norm_num)
  have h2_cast : ((2 : ℝ) : ℂ) = 2 := by norm_num
  have h4 : (2 : ℂ) * 2 = 4 := by norm_num
  have h6 : (3 : ℂ) * 2 = 6 := by norm_num
  rw [h2_cast, h4, h6] at h2
  exact erratum_mzfSeries_const_three_ne_at_two h2

end ErratumOne

/-! ### Discrepancy 2: Wrong Subscript in `\label{cor-int-rel}` (line 219) -/

section ErratumTwo

/-- Counterexample disproving Item 2 (`\label{cor-int-rel}`, line 219) at $r = 1, s = 2$:
the true value $t_1^\star(2) = \pi^2/8$ disagrees with the printed RHS
$(1 - \zeta(2)/4)\zeta(2) = \pi^2/6 - \pi^4/144$ since $\pi^2 \ne 6$. -/
theorem erratum_mtsfSeries_const_one_two_ne :
    mtsfSeries (fun _ : Fin 1 ↦ (2 : ℂ)) ≠
      ∑ j ∈ Finset.range (1 + 1),
        (-1 : ℂ) ^ (1 - j) * (2 : ℂ) ^ (-((1 - j : ℂ) * 2)) *
          mzfSeries (fun _ : Fin (1 - j) ↦ (2 : ℂ)) * mzsfSeries (fun _ : Fin 1 ↦ (2 : ℂ)) := by
  have hlhs : mtsfSeries (fun _ : Fin 1 ↦ (2 : ℂ)) = (Real.pi : ℂ) ^ 2 / 8 := by
    rw [mtsfSeries_const_two_eval 1, eulerNumber_two]
    norm_num [Nat.factorial]
  have hrhs :
      (∑ j ∈ Finset.range (1 + 1),
          (-1 : ℂ) ^ (1 - j) * (2 : ℂ) ^ (-((1 - j : ℂ) * 2)) *
            mzfSeries (fun _ : Fin (1 - j) ↦ (2 : ℂ)) * mzsfSeries (fun _ : Fin 1 ↦ (2 : ℂ))) =
        (Real.pi : ℂ) ^ 2 / 6 - (Real.pi : ℂ) ^ 4 / 144 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, Nat.cast_one, pow_zero, one_mul,
      mul_one, pow_one, mzfSeries_zero]
    rw [mzfSeries_one _ (by norm_num), mzsfSeries_one _ (by norm_num), riemannZeta_two]
    have hpow1 : (2 : ℂ) ^ (-((1 - (0 : ℂ)) * 2)) = (1 / 4 : ℂ) := by
      rw [show -((1 - (0 : ℂ)) * 2) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
      norm_num
    have hpow0 : (2 : ℂ) ^ (-((1 - (1 : ℂ)) * 2)) = 1 := by
      rw [show -((1 - (1 : ℂ)) * 2) = 0 by norm_num, Complex.cpow_zero]
    rw [hpow1, hpow0]
    ring
  rw [hlhs, hrhs]
  intro heq
  have hre := congrArg Complex.re heq
  have hcast2 : ((Real.pi : ℂ) ^ 2).re = Real.pi ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hcast4 : ((Real.pi : ℂ) ^ 4).re = Real.pi ^ 4 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [Complex.div_ofNat_re, Complex.sub_re, hcast2, hcast4] at hre
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi2_gt : 9 < Real.pi ^ 2 := by nlinarith
  have hmul : Real.pi ^ 2 * (Real.pi ^ 2 - 6) = 0 := by linarith
  nlinarith

/-- Refutation of the universally quantified Section 1 functional relation for $t_r^\star(s)$ in
`\label{cor-int-rel}` (line 219). -/
theorem erratum_mtsfSeries_const_formula_false :
    ¬ ∀ r : ℕ, 1 ≤ r → ∀ s : ℝ, 1 < s →
      mtsfSeries (fun _ : Fin r ↦ (s : ℂ)) =
        ∑ j ∈ Finset.range (r + 1),
          (-1 : ℂ) ^ (r - j) * (2 : ℂ) ^ (-((r - j : ℂ) * (s : ℂ))) *
            mzfSeries (fun _ : Fin (r - j) ↦ (s : ℂ)) * mzsfSeries (fun _ : Fin r ↦ (s : ℂ)) := by
  intro h
  have h12 := h 1 le_rfl 2 (by norm_num)
  norm_num at h12
  exact erratum_mtsfSeries_const_one_two_ne h12

end ErratumTwo

/-! ### Discrepancy 3: Missing Depth Factor $r$ in $\pi^{2k}$ (lines 246 and 475) -/

section ErratumThree

/-- $\pi^2 \in \mathbb{R}$ is irrational, derived from Hermite–Lindemann transcendence of $\pi$
(`Real.transcendental_rat_pi`). -/
theorem irrational_pi_sq : Irrational (Real.pi ^ 2) :=
  (Real.transcendental_rat_pi.pow (by decide)).irrational

private lemma not_exists_rat_mul_pi_sq_of_eq_rat_mul_pi_pow_four {z : ℂ} {c : ℚ} (hc : c ≠ 0)
    (hz : z = (c : ℂ) * (Real.pi : ℂ) ^ 4) :
    ¬ ∃ q : ℚ, z = (q : ℂ) * (Real.pi : ℂ) ^ 2 := by
  rintro ⟨q, hq⟩
  have hdiff : ((c : ℂ) * (Real.pi : ℂ) ^ 2 - (q : ℂ)) * (Real.pi : ℂ) ^ 2 = 0 := by
    linear_combination hq - hz
  have hpi2_ne : (Real.pi : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hpi2_eq : (Real.pi : ℂ) ^ 2 = ((q / c : ℚ) : ℂ) := by
    have hc_ne : (c : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hc
    have hzero := (mul_eq_zero.mp hdiff).resolve_right hpi2_ne
    rw [Rat.cast_div]
    exact eq_div_of_mul_eq hc_ne
      (by linear_combination mul_comm (c : ℂ) ((Real.pi : ℂ) ^ 2) + hzero)
  have hreal : Real.pi ^ 2 = ((q / c : ℚ) : ℝ) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_pow, Complex.ofReal_ratCast] using hpi2_eq
  exact irrational_pi_sq ⟨q / c, hreal.symm⟩

/-- Disproof of lines 246 and 475 for `mzfDiag` at $r = 2, k = 1$:
$\zeta_2(2) = \frac{\pi^4}{120} \notin \mathbb{Q} \cdot \pi^2$. -/
theorem erratum_mzfDiag_two_not_mem_rat_mul_pi_sq :
    ¬ ∃ q : ℚ, mzfDiag 2 2 = (q : ℂ) * (Real.pi : ℂ) ^ 2 := by
  obtain ⟨c, hc, hval⟩ := exists_rat_ne_zero_mzfDiag_two_mul_nat 2 (k := 1) le_rfl
  norm_num at hval
  exact not_exists_rat_mul_pi_sq_of_eq_rat_mul_pi_pow_four hc hval

/-- Disproof of lines 246 and 475 for `mzsfDiag` at $r = 2, k = 1$:
$\zeta_2^\star(2) = \frac{7\pi^4}{360} \notin \mathbb{Q} \cdot \pi^2$. -/
theorem erratum_mzsfDiag_two_not_mem_rat_mul_pi_sq :
    ¬ ∃ q : ℚ, mzsfDiag 2 2 = (q : ℂ) * (Real.pi : ℂ) ^ 2 := by
  obtain ⟨c, hc, hval⟩ := exists_rat_ne_zero_mzsfDiag_two_mul_nat 2 (k := 1) le_rfl
  norm_num at hval
  exact not_exists_rat_mul_pi_sq_of_eq_rat_mul_pi_pow_four hc hval

/-- Disproof of lines 246 and 475 for `mtfDiag` at $r = 2, k = 1$:
$t_2(2) = \frac{\pi^4}{384} \notin \mathbb{Q} \cdot \pi^2$. -/
theorem erratum_mtfDiag_two_not_mem_rat_mul_pi_sq :
    ¬ ∃ q : ℚ, mtfDiag 2 2 = (q : ℂ) * (Real.pi : ℂ) ^ 2 := by
  obtain ⟨c, hc, hval⟩ := exists_rat_ne_zero_mtfDiag_two_mul_nat 2 (k := 1) le_rfl
  norm_num at hval
  exact not_exists_rat_mul_pi_sq_of_eq_rat_mul_pi_pow_four hc hval

/-- Disproof of lines 246 and 475 for `mtsfDiag` at $r = 2, k = 1$:
$t_2^\star(2) = \frac{5\pi^4}{384} \notin \mathbb{Q} \cdot \pi^2$. -/
theorem erratum_mtsfDiag_two_not_mem_rat_mul_pi_sq :
    ¬ ∃ q : ℚ, mtsfDiag 2 2 = (q : ℂ) * (Real.pi : ℂ) ^ 2 := by
  obtain ⟨c, hc, hval⟩ := exists_rat_ne_zero_mtsfDiag_two_mul_nat 2 (k := 1) le_rfl
  norm_num at hval
  exact not_exists_rat_mul_pi_sq_of_eq_rat_mul_pi_pow_four hc hval

/-- Series form of `erratum_mzfDiag_two_not_mem_rat_mul_pi_sq`:
$\zeta_2(2, 2) \notin \mathbb{Q} \cdot \pi^2$. -/
theorem erratum_mzfSeries_const_two_not_mem_rat_mul_pi_sq :
    ¬ ∃ q : ℚ, mzfSeries (fun _ : Fin 2 ↦ (2 : ℂ)) = (q : ℂ) * (Real.pi : ℂ) ^ 2 := by
  rw [mzfSeries_const_eq_mzfDiag 2 (by norm_num : 1 < (2 : ℂ).re)]
  exact erratum_mzfDiag_two_not_mem_rat_mul_pi_sq

/-- Series form of `erratum_mzsfDiag_two_not_mem_rat_mul_pi_sq`:
$\zeta_2^\star(2, 2) \notin \mathbb{Q} \cdot \pi^2$. -/
theorem erratum_mzsfSeries_const_two_not_mem_rat_mul_pi_sq :
    ¬ ∃ q : ℚ, mzsfSeries (fun _ : Fin 2 ↦ (2 : ℂ)) = (q : ℂ) * (Real.pi : ℂ) ^ 2 := by
  rw [mzsfSeries_const_eq_mzsfDiag 2 (by norm_num : 1 < (2 : ℂ).re)]
  exact erratum_mzsfDiag_two_not_mem_rat_mul_pi_sq

/-- Series form of `erratum_mtfDiag_two_not_mem_rat_mul_pi_sq`:
$t_2(2, 2) \notin \mathbb{Q} \cdot \pi^2$. -/
theorem erratum_mtfSeries_const_two_not_mem_rat_mul_pi_sq :
    ¬ ∃ q : ℚ, mtfSeries (fun _ : Fin 2 ↦ (2 : ℂ)) = (q : ℂ) * (Real.pi : ℂ) ^ 2 := by
  rw [mtfSeries_const_eq_mtfDiag 2 (by norm_num : 1 < (2 : ℂ).re)]
  exact erratum_mtfDiag_two_not_mem_rat_mul_pi_sq

/-- Series form of `erratum_mtsfDiag_two_not_mem_rat_mul_pi_sq`:
$t_2^\star(2, 2) \notin \mathbb{Q} \cdot \pi^2$. -/
theorem erratum_mtsfSeries_const_two_not_mem_rat_mul_pi_sq :
    ¬ ∃ q : ℚ, mtsfSeries (fun _ : Fin 2 ↦ (2 : ℂ)) = (q : ℂ) * (Real.pi : ℂ) ^ 2 := by
  rw [mtsfSeries_const_eq_mtsfDiag 2 (by norm_num : 1 < (2 : ℂ).re)]
  exact erratum_mtsfDiag_two_not_mem_rat_mul_pi_sq

/-- Refutation of the universal claim $\zeta_r(2k) \in \mathbb{Q}^\ast \pi^{2k}$ for all
$r, k \ge 1$ (lines 246 and 475). -/
theorem erratum_mzfDiag_two_mul_nat_rat_pi_sq_false :
    ¬ ∀ r k : ℕ, 1 ≤ r → 1 ≤ k →
      ∃ q : ℚ, q ≠ 0 ∧ mzfDiag r (2 * k : ℕ) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * k) := by
  intro h
  obtain ⟨q, -, hq⟩ := h 2 1 (by decide) le_rfl
  norm_num at hq
  exact erratum_mzfDiag_two_not_mem_rat_mul_pi_sq ⟨q, hq⟩

/-- Refutation of the universal claim $\zeta_r^\star(2k) \in \mathbb{Q}^\ast \pi^{2k}$ for all
$r, k \ge 1$ (lines 246 and 475). -/
theorem erratum_mzsfDiag_two_mul_nat_rat_pi_sq_false :
    ¬ ∀ r k : ℕ, 1 ≤ r → 1 ≤ k →
      ∃ q : ℚ, q ≠ 0 ∧ mzsfDiag r (2 * k : ℕ) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * k) := by
  intro h
  obtain ⟨q, -, hq⟩ := h 2 1 (by decide) le_rfl
  norm_num at hq
  exact erratum_mzsfDiag_two_not_mem_rat_mul_pi_sq ⟨q, hq⟩

/-- Refutation of the universal claim $t_r(2k) \in \mathbb{Q}^\ast \pi^{2k}$ for all $r, k \ge 1$
(lines 246 and 475). -/
theorem erratum_mtfDiag_two_mul_nat_rat_pi_sq_false :
    ¬ ∀ r k : ℕ, 1 ≤ r → 1 ≤ k →
      ∃ q : ℚ, q ≠ 0 ∧ mtfDiag r (2 * k : ℕ) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * k) := by
  intro h
  obtain ⟨q, -, hq⟩ := h 2 1 (by decide) le_rfl
  norm_num at hq
  exact erratum_mtfDiag_two_not_mem_rat_mul_pi_sq ⟨q, hq⟩

/-- Refutation of the universal claim $t_r^\star(2k) \in \mathbb{Q}^\ast \pi^{2k}$ for all
$r, k \ge 1$ (lines 246 and 475). -/
theorem erratum_mtsfDiag_two_mul_nat_rat_pi_sq_false :
    ¬ ∀ r k : ℕ, 1 ≤ r → 1 ≤ k →
      ∃ q : ℚ, q ≠ 0 ∧ mtsfDiag r (2 * k : ℕ) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * k) := by
  intro h
  obtain ⟨q, -, hq⟩ := h 2 1 (by decide) le_rfl
  norm_num at hq
  exact erratum_mtsfDiag_two_not_mem_rat_mul_pi_sq ⟨q, hq⟩

end ErratumThree

/-! ### Discrepancy 4: Index Mismatch and Eulerian-Number Confusion in `\label{at-22}` -/

section ErratumFour

private lemma eleven_le_eulerianNumber {m k : ℕ} (hm : 4 ≤ m) (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ m) :
    11 ≤ Nat.eulerianNumber m k := by
  induction m, hm using Nat.le_induction generalizing k with
  | base =>
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl <;> decide
  | succ m hm ih =>
    rcases k with _ | j
    · omega
    · rw [Nat.eulerianNumber_succ_succ]
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have ih1 := ih (k := 1) le_rfl (by omega)
        simp only [zero_add]
        omega
      · have ihj := ih (k := j) hj_pos (by omega)
        have hdiff : 2 ≤ m - j := by omega
        nlinarith

private lemma eulerianNumber_ne_five (m k : ℕ) : Nat.eulerianNumber m k ≠ 5 := by
  by_cases hm4 : m < 4
  · by_cases hk4 : k < 4
    · have hfin : ∀ a < 4, ∀ b < 4, Nat.eulerianNumber a b ≠ 5 := by decide
      exact hfin m hm4 k hk4
    · rcases m with _ | m'
      · rcases k with _ | k'
        · omega
        · rw [Nat.eulerianNumber_zero_succ]
          decide
      · rw [Nat.eulerianNumber_eq_zero_of_le (Nat.succ_pos m') (by omega)]
        decide
  · have hm_ge : 4 ≤ m := by omega
    rcases k with _ | k'
    · rcases m with _ | m'
      · omega
      · rw [Nat.eulerianNumber_succ_zero]
        decide
    · have hk_pos : 1 ≤ k' + 1 := Nat.succ_pos k'
      by_cases hkm : (k' + 1) + 2 ≤ m
      · have h11 := eleven_le_eulerianNumber hm_ge hk_pos hkm
        omega
      · by_cases hk_eq : k' + 1 = m - 1
        · rw [hk_eq]
          have hsym := Nat.eulerianNumber_sub (n := m) (k := 0) (by omega) (by omega)
          rw [Nat.sub_zero] at hsym
          rw [hsym]
          rcases m with _ | m'
          · omega
          · rw [Nat.eulerianNumber_succ_zero]
            decide
        · rw [Nat.eulerianNumber_eq_zero_of_le (by omega) (by omega)]
          decide

private lemma mtsfDiag_two_prefactor_ne_zero :
    (Real.pi : ℂ) ^ (2 * 2) / ((2 : ℂ) ^ (2 * 2) * ((2 * 2).factorial : ℂ)) ≠ 0 := by
  refine div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) ?_
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Disproof of the index mismatch $(-1)^n E_{2n}$ in `\label{at-22}` (lines 118–120): at $r = 2$,
taking $n = 1$ with classical Euler numbers `eulerNumber` yields a different value
($t_2^\star(2) = \frac{5\pi^4}{384} \ne \frac{\pi^4}{384} = \frac{\pi^4}{2^4\cdot 4!}(-1)^1 E_2$).
-/
theorem erratum_mtsfDiag_two_index_mismatch :
    mtsfDiag 2 2 ≠
      (Real.pi : ℂ) ^ (2 * 2) / ((2 : ℂ) ^ (2 * 2) * ((2 * 2).factorial : ℂ)) *
        (-1 : ℂ) ^ 1 * (eulerNumber (2 * 1) : ℂ) := by
  rw [mtsfDiag_two_eval 2, eulerNumber_four, eulerNumber_two]
  intro heq
  have hcancel :
      (-1 : ℂ) ^ 2 * ((5 : ℚ) : ℂ) = (-1 : ℂ) ^ 1 * ((-1 : ℚ) : ℂ) :=
    mul_left_cancel₀ mtsfDiag_two_prefactor_ne_zero (by linear_combination heq)
  norm_num at hcancel

/-- Disproof of the Eulerian-number identification in `\label{at-22}` (lines 118–120) at $r = 2$:
for all $m, k \in \mathbb{N}$ and all $n \in \mathbb{N}$,
$t_2^\star(2) \ne \frac{\pi^4}{2^4 \cdot 4!} (-1)^n E(m, k)$. -/
theorem erratum_mtsfDiag_two_ne_any_eulerianNumber (n m k : ℕ) :
    mtsfDiag 2 2 ≠
      (Real.pi : ℂ) ^ (2 * 2) / ((2 : ℂ) ^ (2 * 2) * ((2 * 2).factorial : ℂ)) *
        (-1 : ℂ) ^ n * (Nat.eulerianNumber m k : ℂ) := by
  rw [mtsfDiag_two_eval 2, eulerNumber_four]
  intro heq
  have hcancel :
      (-1 : ℂ) ^ 2 * ((5 : ℚ) : ℂ) = (-1 : ℂ) ^ n * (Nat.eulerianNumber m k : ℂ) :=
    mul_left_cancel₀ mtsfDiag_two_prefactor_ne_zero (by linear_combination heq)
  have hre := congrArg Complex.re hcancel
  have hneg : ((-1 : ℂ) ^ n).re = (-1 : ℝ) ^ n := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [pow_two, neg_mul, one_mul, neg_neg, Rat.cast_ofNat, Complex.re_ofNat,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, hneg] at hre
  have hnat : (5 : ℝ) = (-1 : ℝ) ^ n * (Nat.eulerianNumber m k : ℝ) := hre
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow, one_mul] at hnat
    have hnat' : Nat.eulerianNumber m k = 5 := by exact_mod_cast hnat.symm
    exact eulerianNumber_ne_five m k hnat'
  · rw [hn.neg_one_pow, neg_one_mul] at hnat
    have hnn : (0 : ℝ) ≤ (Nat.eulerianNumber m k : ℝ) := Nat.cast_nonneg _
    linarith

/-- Disproof of the Eulerian-number identification in `\label{at-22}` (lines 118–120) at $r = 2$:
for all $n, k \in \mathbb{N}$,
$t_2^\star(2) \ne \frac{\pi^4}{2^4 \cdot 4!} (-1)^n E(2n, k)$. -/
theorem erratum_mtsfDiag_two_ne_eulerianNumber (n k : ℕ) :
    mtsfDiag 2 2 ≠
      (Real.pi : ℂ) ^ (2 * 2) / ((2 : ℂ) ^ (2 * 2) * ((2 * 2).factorial : ℂ)) *
        (-1 : ℂ) ^ n * (Nat.eulerianNumber (2 * n) k : ℂ) :=
  erratum_mtsfDiag_two_ne_any_eulerianNumber n (2 * n) k

/-- Series form of `erratum_mtsfDiag_two_ne_eulerianNumber`: for all $n, k \in \mathbb{N}$,
$t_2^\star(2, 2) \ne \frac{\pi^4}{2^4 \cdot 4!} (-1)^n E(2n, k)$. -/
theorem erratum_mtsfSeries_const_two_ne_eulerianNumber (n k : ℕ) :
    mtsfSeries (fun _ : Fin 2 ↦ (2 : ℂ)) ≠
      (Real.pi : ℂ) ^ (2 * 2) / ((2 : ℂ) ^ (2 * 2) * ((2 * 2).factorial : ℂ)) *
        (-1 : ℂ) ^ n * (Nat.eulerianNumber (2 * n) k : ℂ) := by
  rw [mtsfSeries_const_eq_mtsfDiag 2 (by norm_num : 1 < (2 : ℂ).re)]
  exact erratum_mtsfDiag_two_ne_eulerianNumber n k

end ErratumFour

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section JointNonVacuity

/-- Joint intended-domain non-vacuity witness across the formalization on genuine non-degenerate
parameters:
* $r = 3, s = 2$ (and $(2, 3) \in U_2$) for domain membership, unconditional summability,
  depth-$2$ harmonic stuffle identities, Newton recurrences, Bell and partition expansions,
  functional relations, and analytic regularity;
* $r = 3, k = 2$ ($s = 1/2$) for exact pole order $1$, absence of a pole at $s = 2$, strict
  negativity and reality of $\zeta_1(1/2) = \zeta(1/2) < 0$, and the leading Laurent equivalent;
* $r = 2$ at $s = -2$, $s = 2$, and $s = 0$ for trivial zeros, distinct $\pi^{2r} = \pi^4$ values,
  and non-zero/vanishing evaluations at the origin. -/
theorem joint_domain_nonvacuity_witnesses :
    ((fun _ : Fin 3 ↦ (2 : ℂ)) ∈ mzfDomain 3 ∧
      ![(2 : ℂ), 3] ∈ mzfDomain 2 ∧
      Summable (fun n : {n : Fin 3 → ℕ // StrictAnti n} ↦
        ∏ i : Fin 3, ((n.1 i + 1 : ℂ) ^ (2 : ℂ))⁻¹) ∧
      riemannZeta 2 * riemannZeta 3 =
        mzfSeries ![2, 3] + mzfSeries ![3, 2] + riemannZeta 5 ∧
      mtfFun 2 * mtfFun 3 = mtfSeries ![2, 3] + mtfSeries ![3, 2] + mtfFun 5 ∧
      (3 : ℂ) * mzfSeries (fun _ : Fin 3 ↦ (2 : ℂ)) =
        ∑ j ∈ Finset.Icc 1 3,
          (-1 : ℂ) ^ (j - 1) * mzfSeries (fun _ : Fin (3 - j) ↦ (2 : ℂ)) *
            riemannZeta ((j : ℂ) * 2)) ∧
    (mzfSeries (fun _ : Fin 3 ↦ (2 : ℂ)) = mzfDiag 3 2 ∧
      mzfDiag 3 2 =
        (1 / 6 : ℂ) *
          (riemannZeta 2 ^ 3 - 3 * riemannZeta 2 * riemannZeta 4 + 2 * riemannZeta 6) ∧
      mtfDiag 3 2 =
        ∑ j ∈ Finset.range 4,
          (-1 : ℂ) ^ (3 - j) * (2 : ℂ) ^ (-((3 - j : ℂ) * 2)) *
            mzfDiag j 2 * mzsfDiag (3 - j) 2 ∧
      mtsfDiag 3 2 =
        ∑ j ∈ Finset.range 4,
          (-1 : ℂ) ^ (3 - j) * (2 : ℂ) ^ (-((3 - j : ℂ) * 2)) *
            mzfDiag (3 - j) 2 * mzsfDiag j 2 ∧
      (2 : ℂ) ∈ mzfDiagRegularSet 3 ∧
      AnalyticAt ℂ (mzfDiag 3) 2) ∧
    (Complex.IsPoleOfOrderAt (mzfDiag 3) (1 / 2) 1 ∧
      ¬ Complex.IsPoleAt (mzfDiag 3) 2 ∧
      (mzfDiag 1 (1 / 2)).re < 0 ∧
      (mzfDiag 1 (1 / 2)).im = 0 ∧
      mzfDiag 1 (1 / 2) ≠ 0 ∧
      mzfDiag 3 ~[𝓝[≠] (1 / 2 : ℂ)]
        fun s : ℂ ↦ (-(1 / 2 : ℂ) * mzfDiag 1 (1 / 2)) * (s * 2 - 1) ^ (-1 : ℤ)) ∧
    (mzfDiag 2 (-2) = 0 ∧ mzsfDiag 2 (-2) = 0 ∧
      mtfDiag 2 (-2) = 0 ∧ mtsfDiag 2 (-2) = 0 ∧
      mzfDiag 2 2 = (Real.pi : ℂ) ^ 4 / 120 ∧
      mzsfDiag 2 2 = 7 * (Real.pi : ℂ) ^ 4 / 360 ∧
      mtfDiag 2 2 = (Real.pi : ℂ) ^ 4 / 384 ∧
      mtsfDiag 2 2 = 5 * (Real.pi : ℂ) ^ 4 / 384 ∧
      mzfDiag 2 0 = 3 / 8 ∧ mzfDiag 2 0 ≠ 0 ∧
      mzsfDiag 2 0 = -(1 / 8) ∧ mzsfDiag 2 0 ≠ 0 ∧
      mtfDiag 2 0 = 0 ∧ mtsfDiag 2 0 = 0) := by
  have hmem3 : (fun _ : Fin 3 ↦ (2 : ℂ)) ∈ mzfDomain 3 :=
    mem_mzfDomain_of_one_lt_re fun _ ↦ by norm_num
  have hmem23 : ![(2 : ℂ), 3] ∈ mzfDomain 2 :=
    mem_mzfDomain_of_one_lt_re fun i ↦ by fin_cases i <;> norm_num
  have hreg2 : (2 : ℂ) ∈ mzfDiagRegularSet 3 :=
    mem_mzfDiagRegularSet_of_one_lt_re 3 (by norm_num)
  have hstuffle_z : riemannZeta 2 * riemannZeta 3 =
      mzfSeries ![2, 3] + mzfSeries ![3, 2] + riemannZeta 5 := by
    simpa [show (2 : ℂ) + 3 = 5 by norm_num] using
      riemannZeta_mul_riemannZeta_eq_mzfSeries (s₁ := 2) (s₂ := 3) (by norm_num) (by norm_num)
  have hstuffle_t : mtfFun 2 * mtfFun 3 = mtfSeries ![2, 3] + mtfSeries ![3, 2] + mtfFun 5 := by
    simpa [show (2 : ℂ) + 3 = 5 by norm_num] using
      mtfFun_mul_mtfFun_eq_mtfSeries (s₁ := 2) (s₂ := 3) (by norm_num) (by norm_num)
  have hsign1 := zero_lt_neg_one_pow_mul_mzfDiag_inv_natCast_re (m := 1) (k := 2) (by decide)
  have hre1 : (mzfDiag 1 (1 / 2)).re < 0 := by
    simpa only [pow_one, neg_mul, one_mul, Nat.cast_ofNat, neg_pos] using hsign1
  have him1 : (mzfDiag 1 (1 / 2)).im = 0 := by
    simpa only [Nat.cast_ofNat] using mzfDiag_inv_natCast_im_eq_zero 1 2
  have hne1 : mzfDiag 1 (1 / 2) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using mzfDiag_inv_natCast_ne_zero (m := 1) (k := 2) (by decide)
  obtain ⟨hpole, -, -, hequiv⟩ := mzfDiag_three_pole_one_half
  have hequiv' : mzfDiag 3 ~[𝓝[≠] (1 / 2 : ℂ)]
      fun s : ℂ ↦ (-(1 / 2 : ℂ) * mzfDiag 1 (1 / 2)) * (s * 2 - 1) ^ (-1 : ℤ) := by
    simpa only [mzfDiag_one] using hequiv
  have hmz2 : mzfDiag 2 2 = (Real.pi : ℂ) ^ 4 / 120 := by
    rw [mzfDiag_two_eval 2]
    norm_num [Nat.factorial]
  have hmzs2 : mzsfDiag 2 2 = 7 * (Real.pi : ℂ) ^ 4 / 360 := by
    rw [mzsfDiag_two_eval 2, show bernoulli (2 * 2) = -1 / 30 by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]]
    norm_num [Nat.factorial]
    ring
  have hmt2 : mtfDiag 2 2 = (Real.pi : ℂ) ^ 4 / 384 := by
    rw [mtfDiag_two_eval 2]
    norm_num [Nat.factorial]
  have hmts2 : mtsfDiag 2 2 = 5 * (Real.pi : ℂ) ^ 4 / 384 := by
    rw [mtsfDiag_two_eval 2, eulerNumber_four]
    norm_num [Nat.factorial]
    ring
  have hmz0 : mzfDiag 2 0 = 3 / 8 := by
    rw [mzfDiag_zero_eval 2]
    norm_num [Nat.choose]
  have hmzs0 : mzsfDiag 2 0 = -(1 / 8) := by
    rw [mzsfDiag_zero_eval (r := 2) (by decide)]
    norm_num [Nat.choose]
  have hmzf3 :
      mzfDiag 3 2 =
        (1 / 6 : ℂ) *
          (riemannZeta 2 ^ 3 - 3 * riemannZeta 2 * riemannZeta 4 + 2 * riemannZeta 6) := by
    simpa only [show (2 : ℂ) * 2 = 4 by norm_num, show (3 : ℂ) * 2 = 6 by norm_num] using
      mzfDiag_three 2
  refine ⟨⟨hmem3, hmem23, summable_mzfSeries_of_mem hmem3, hstuffle_z, hstuffle_t,
      natCast_mul_mzfSeries_const_eq_sum 3 (by norm_num : 1 < (2 : ℂ).re)⟩,
    ⟨mzfSeries_const_eq_mzfDiag 3 (by norm_num : 1 < (2 : ℂ).re), hmzf3,
      mtfDiag_eq_sum 3 2, mtsfDiag_eq_sum 3 2, hreg2, analyticOnNhd_mzfDiag 3 2 hreg2⟩,
    ⟨hpole, not_isPoleAt_mzfDiag_of_mem_regularSet hreg2, hre1, him1, hne1, hequiv'⟩,
    ⟨?_, ?_, ?_, ?_, hmz2, hmzs2, hmt2, hmts2, hmz0, mzfDiag_zero_ne_zero 2, hmzs0,
      mzsfDiag_zero_ne_zero (by decide), mtfDiag_zero_eval (by decide),
      mtsfDiag_zero_eval (by decide)⟩⟩
  · simpa only [show ((2 * 1 : ℕ) : ℂ) = 2 by norm_num] using
      mzfDiag_neg_two_mul_nat (r := 2) (k := 1) (by decide) le_rfl
  · simpa only [show ((2 * 1 : ℕ) : ℂ) = 2 by norm_num] using
      mzsfDiag_neg_two_mul_nat (r := 2) (k := 1) (by decide) le_rfl
  · simpa only [show ((2 * 1 : ℕ) : ℂ) = 2 by norm_num] using
      mtfDiag_neg_two_mul_nat (r := 2) (k := 1) (by decide) le_rfl
  · simpa only [show ((2 * 1 : ℕ) : ℂ) = 2 by norm_num] using
      mtsfDiag_neg_two_mul_nat (r := 2) (k := 1) (by decide) le_rfl

end JointNonVacuity

end Papers.arxiv_2603_27266
