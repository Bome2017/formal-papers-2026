module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philemon Urbain Mballa, "Potential Relation
   Between the Riemann Zeta Function and the Polynomial Function $F$ of the Generalized
   Erdős--Straus Conjecture, Subject to its Analytic Continuation", arXiv:2602.21112,
   https://arxiv.org/abs/2602.21112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21112.QuadParam
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Real Parametrization and Zeta-Series Representation

This module formalizes the real-variable parametrization, explicit double-root and distinct-root
canonical families, and the zeta-function series representation of Philemon Urbain Mballa's
preprint `arXiv:2602.21112` under standard Lean axioms.

## Main declarations

- `IsRealPerfectSquare`, `isRealPerfectSquare_def`, `isRealPerfectSquare_iff_nonneg`: real
  perfect-square predicate (`∃ m ≥ 0, r = m ^ 2`), equivalent to `0 ≤ r`.
- `real_inv_decomp_of_quadParam`, `real_inv_decomp_of_quadParam_general`,
  `real_quadRoot_pos_of_quadParam`: real inverse decomposition $k / n^s = 1 / x + 1 / y + 1 / z$
  and positivity of both roots under $(n : \mathbb{R})^s < k x$.
- `exists_pos_t_quadParam_eq_zero`, `exists_pos_quadParam_real_square`,
  `quadParam_neg_of_mul_eq_rpow`, `not_isRealPerfectSquare_two_half`,
  `quadParam_eq_zero_t_roots_distinct`: existence of positive real solutions whenever $k x \neq n^s$
  together with the exact boundary obstruction at $k x = n^s$ and the distinctness of the $t$-roots.
- `canonX`, `canonT`, `canonY`, `canonZ`, `distinctT`, `distinctM`, `distinctY`, `distinctZ`:
  explicit double-root ($m = 0$) and distinct-root ($m > 0$) canonical real families for $k \ge 2$.
- `realDecompSeries`, `complexDecompSeries`, `IsRealQuadDecomp`, `IsComplexQuadDecomp`,
  `isRealQuadDecomp_canon`, `isRealQuadDecomp_distinct`: the series $G_k(s)$ and admissibility
  predicates together with non-vacuous instantiations.
- `summable_realDecompSeries`, `realDecompSeries_eq_mul_riemannZeta_re`,
  `ofReal_realDecompSeries_eq_mul_riemannZeta`, `realDecompSeries_eq_of_eq`,
  `complexDecompSeries_eq_mul_riemannZeta`: convergence and the identity $G_k(s) = k \zeta(s)$ for
  real $s > 1$ and complex $\mathrm{Re}(s) > 1$.

## Source correspondence

- `main.tex`, Section 2 (Extension to $n^s$ and real
  parametrization):
  - Definition 1 (`IsRealPerfectSquare`), Lemma 1 (`real_inv_decomp_of_quadParam`), existence of
    real solutions (`exists_pos_t_quadParam_eq_zero`, `exists_pos_quadParam_real_square`), and
    positivity under $n^s < k x$ (`real_quadRoot_pos_of_quadParam`).
- `main.tex`, Section 3 (Summation over all integers and appearance
  of $\zeta(s)$):
  - Definition 2 (`realDecompSeries`, `complexDecompSeries`, `IsRealQuadDecomp`,
    `IsComplexQuadDecomp`) and Theorem 1 (`summable_realDecompSeries`,
    `realDecompSeries_eq_mul_riemannZeta_re`, `ofReal_realDecompSeries_eq_mul_riemannZeta`).

## Formalization Notes

- Section 2 (`main.tex`) remarks that taking $m_s(n) = 0$ yields a positive discriminant in $t$ and
  a double root $t$ for any chosen $x > 0$. In fact, when $k x = n^s$ the quadratic term in $t$
  vanishes and $F_{x,t}^{(k)}(n^s) = -2 n^s x t < 0$ for all $t > 0$
  (`quadParam_neg_of_mul_eq_rpow`, `not_isRealPerfectSquare_two_half`), while for $k x \neq n^s$
  the equation $F_{x,t}^{(k)}(n^s) = 0$ has two distinct roots $t = 0$ and
  $t = 2 n^s x / (k x - n^s)^2$ (`quadParam_eq_zero_t_roots_distinct`); the double root occurs in
  the quadratic polynomial in $V$ rather than in $t$.
- Lemma 1 (`main.tex`, Section 2) establishes the reciprocal identity whenever $F = m^2$ with
  $x, t > 0$, whereas strict positivity of both roots $y_s(n), z_s(n) > 0$ additionally requires
  $n^s < k x$ (`real_quadRoot_pos_of_quadParam`).
-/

@[expose] public section

namespace Papers.arxiv_2602_21112

/-! ### Real perfect squares, real reciprocal decomposition, and boundary behavior -/

/-- A real number `r` is a real perfect square if `r = m ^ 2` for some `m ≥ 0`. -/
def IsRealPerfectSquare (r : ℝ) : Prop :=
  ∃ m : ℝ, 0 ≤ m ∧ r = m ^ 2

/-- Definitional equality for `IsRealPerfectSquare`. -/
theorem isRealPerfectSquare_def (r : ℝ) :
    IsRealPerfectSquare r = (∃ m : ℝ, 0 ≤ m ∧ r = m ^ 2) :=
  rfl

/-- A real number is a real perfect square if and only if it is nonnegative. -/
@[simp, grind =]
theorem isRealPerfectSquare_iff_nonneg {r : ℝ} : IsRealPerfectSquare r ↔ 0 ≤ r := by
  constructor
  · rintro ⟨m, _, rfl⟩
    exact sq_nonneg m
  · intro hr
    exact ⟨Real.sqrt r, Real.sqrt_nonneg r, (Real.sq_sqrt hr).symm⟩

/-- Real reciprocal decomposition for arbitrary real exponent `s`: whenever `1 ≤ n`, `0 < x`,
`0 < t`, and `quadParam k x t ((n : ℝ) ^ s) = m ^ 2`, both quadratic roots are nonzero and their
reciprocals together with `1 / x` sum to `(k : ℝ) / (n : ℝ) ^ s`. -/
theorem real_inv_decomp_of_quadParam_general {k n : ℕ} {s x t m : ℝ}
    (hn : 1 ≤ n) (hx : 0 < x) (ht : 0 < t)
    (hm : quadParam k x t ((n : ℝ) ^ s) = m ^ 2) :
    quadRootMinus k x t ((n : ℝ) ^ s) m ≠ 0 ∧
      quadRootPlus k x t ((n : ℝ) ^ s) m ≠ 0 ∧
      (k : ℝ) / (n : ℝ) ^ s =
        1 / x + 1 / quadRootMinus k x t ((n : ℝ) ^ s) m +
          1 / quadRootPlus k x t ((n : ℝ) ^ s) m := by
  have hns : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
  exact field_decomp_of_quadParam hns.ne' hx.ne' ht.ne' hm

/-- Real reciprocal decomposition for `1 < s`: whenever `1 ≤ n`, `1 < s`, `0 < x`, `0 < t`, and
`quadParam k x t ((n : ℝ) ^ s) = m ^ 2`, both roots are nonzero and
`(k : ℝ) / (n : ℝ) ^ s = 1 / x + 1 / y + 1 / z`. -/
theorem real_inv_decomp_of_quadParam {k n : ℕ} {s x t m : ℝ}
    (hn : 1 ≤ n) (hs : 1 < s) (hx : 0 < x) (ht : 0 < t)
    (hm : quadParam k x t ((n : ℝ) ^ s) = m ^ 2) :
    quadRootMinus k x t ((n : ℝ) ^ s) m ≠ 0 ∧
      quadRootPlus k x t ((n : ℝ) ^ s) m ≠ 0 ∧
      (k : ℝ) / (n : ℝ) ^ s =
        1 / x + 1 / quadRootMinus k x t ((n : ℝ) ^ s) m +
          1 / quadRootPlus k x t ((n : ℝ) ^ s) m := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hns_ge : 1 ≤ (n : ℝ) ^ s := Real.one_le_rpow hn1 (zero_le_one.trans hs.le)
  have hns : (n : ℝ) ^ s ≠ 0 := (lt_of_lt_of_le zero_lt_one hns_ge).ne'
  exact field_decomp_of_quadParam hns hx.ne' ht.ne' hm

/-- Positivity refinement: under `1 ≤ n`, `0 < x`, `0 < t`, `0 ≤ m`, `(n : ℝ) ^ s < (k : ℝ) * x`,
and `quadParam k x t ((n : ℝ) ^ s) = m ^ 2`, both roots `quadRootMinus` and `quadRootPlus` are
strictly positive. -/
theorem real_quadRoot_pos_of_quadParam {k n : ℕ} {s x t m : ℝ}
    (hn : 1 ≤ n) (hx : 0 < x) (ht : 0 < t) (hm_nonneg : 0 ≤ m)
    (hnkx : (n : ℝ) ^ s < (k : ℝ) * x)
    (hm : quadParam k x t ((n : ℝ) ^ s) = m ^ 2) :
    0 < quadRootMinus k x t ((n : ℝ) ^ s) m ∧
      0 < quadRootPlus k x t ((n : ℝ) ^ s) m := by
  have hns : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
  have hmid : 0 < t * ((k : ℝ) * x - (n : ℝ) ^ s) := mul_pos ht (sub_pos.mpr hnkx)
  have hprod : 0 < 2 * (n : ℝ) ^ s * x * t := by positivity
  have hsq : m ^ 2 < (t * ((k : ℝ) * x - (n : ℝ) ^ s)) ^ 2 := by
    rw [← hm, quadParam_def]
    linear_combination hprod
  have hm_lt : m < t * ((k : ℝ) * x - (n : ℝ) ^ s) := by nlinarith
  rw [quadRootMinus_def, quadRootPlus_def]
  exact ⟨sub_pos.mpr hm_lt, by linarith⟩

private theorem quadParam_eq_zero_at_t {k n : ℕ} {s x : ℝ}
    (hne : (k : ℝ) * x ≠ (n : ℝ) ^ s) :
    quadParam k x (2 * (n : ℝ) ^ s * x / ((k : ℝ) * x - (n : ℝ) ^ s) ^ 2) ((n : ℝ) ^ s) = 0 := by
  have hsub : (k : ℝ) * x - (n : ℝ) ^ s ≠ 0 := sub_ne_zero.mpr hne
  rw [quadParam_def]
  field_simp
  ring

/-- Whenever `1 ≤ n`, `0 < x`, and `(k : ℝ) * x ≠ (n : ℝ) ^ s`, there exists `t > 0` making
`quadParam k x t ((n : ℝ) ^ s) = 0 ^ 2`. -/
theorem exists_pos_t_quadParam_eq_zero {k n : ℕ} {s x : ℝ}
    (hn : 1 ≤ n) (hx : 0 < x) (hne : (k : ℝ) * x ≠ (n : ℝ) ^ s) :
    ∃ t : ℝ, 0 < t ∧ quadParam k x t ((n : ℝ) ^ s) = 0 ^ 2 := by
  have hns : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
  have hden : 0 < ((k : ℝ) * x - (n : ℝ) ^ s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  refine ⟨2 * (n : ℝ) ^ s * x / ((k : ℝ) * x - (n : ℝ) ^ s) ^ 2, by positivity, ?_⟩
  simp only [zero_pow two_ne_zero]
  exact quadParam_eq_zero_at_t hne

/-- For every `k ≥ 2`, `n ≥ 1`, and real `s`, there exist `x, t > 0` and `m ≥ 0` such that
`quadParam k x t ((n : ℝ) ^ s) = m ^ 2` and both roots `quadRootMinus` and `quadRootPlus` are
strictly positive. -/
theorem exists_pos_quadParam_real_square {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (s : ℝ) :
    ∃ x t m : ℝ, 0 < x ∧ 0 < t ∧ 0 ≤ m ∧
      quadParam k x t ((n : ℝ) ^ s) = m ^ 2 ∧
      0 < quadRootMinus k x t ((n : ℝ) ^ s) m ∧
      0 < quadRootPlus k x t ((n : ℝ) ^ s) m := by
  have hns : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hnkx : (n : ℝ) ^ s < (k : ℝ) * (n : ℝ) ^ s := by nlinarith
  obtain ⟨t, ht, hqt⟩ := exists_pos_t_quadParam_eq_zero hn hns hnkx.ne'
  obtain ⟨hy, hz⟩ := real_quadRoot_pos_of_quadParam hn hns ht le_rfl hnkx hqt
  exact ⟨(n : ℝ) ^ s, t, 0, hns, ht, le_rfl, hqt, hy, hz⟩

/-- At the boundary `(k : ℝ) * x = (n : ℝ) ^ s`, `quadParam k x t ((n : ℝ) ^ s)` is strictly
negative for every `t > 0`. -/
theorem quadParam_neg_of_mul_eq_rpow {k n : ℕ} {s x t : ℝ}
    (hn : 1 ≤ n) (hx : 0 < x) (ht : 0 < t) (heq : (k : ℝ) * x = (n : ℝ) ^ s) :
    quadParam k x t ((n : ℝ) ^ s) < 0 := by
  have hns : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
  have hpos : 0 < 2 * (n : ℝ) ^ s * x * t := by positivity
  rw [quadParam_def, heq, sub_self]
  linarith [show t ^ 2 * (0 : ℝ) ^ 2 = 0 by norm_num]

/-- At `(k : ℝ) * x = (n : ℝ) ^ s` with `1 ≤ n`, `0 < x`, and `0 < t`, `quadParam` is never a
real perfect square. -/
theorem not_isRealPerfectSquare_of_mul_eq_rpow {k n : ℕ} {s x t : ℝ}
    (hn : 1 ≤ n) (hx : 0 < x) (ht : 0 < t) (heq : (k : ℝ) * x = (n : ℝ) ^ s) :
    ¬ IsRealPerfectSquare (quadParam k x t ((n : ℝ) ^ s)) := by
  rw [isRealPerfectSquare_iff_nonneg]
  exact (quadParam_neg_of_mul_eq_rpow hn hx ht heq).not_ge

/-- Explicit boundary counterexample at `(k, n, s, x) = (2, 1, 2, 1 / 2)`: for every `t > 0`,
`quadParam 2 (1 / 2) t ((1 : ℝ) ^ (2 : ℝ))` fails to be a real perfect square. -/
theorem not_isRealPerfectSquare_two_half :
    ∀ t : ℝ, 0 < t → ¬ IsRealPerfectSquare (quadParam 2 (1 / 2) t ((1 : ℝ) ^ (2 : ℝ))) := by
  intro t ht
  have h : ¬ IsRealPerfectSquare (quadParam 2 (1 / 2) t (((1 : ℕ) : ℝ) ^ (2 : ℝ))) :=
    not_isRealPerfectSquare_of_mul_eq_rpow (k := 2) (n := 1) (s := 2) (x := 1 / 2)
      (le_refl 1) (by norm_num) ht (by rw [Nat.cast_one, Real.one_rpow]; norm_num)
  rw [Nat.cast_one] at h
  exact h

/-- When `1 ≤ n`, `0 < x`, and `(k : ℝ) * x ≠ (n : ℝ) ^ s`, the function
`t ↦ quadParam k x t ((n : ℝ) ^ s)` vanishes precisely at `0` and
`2 * (n : ℝ) ^ s * x / ((k : ℝ) * x - (n : ℝ) ^ s) ^ 2`, which are two distinct real numbers. -/
theorem quadParam_eq_zero_t_roots_distinct {k n : ℕ} {s x : ℝ}
    (hn : 1 ≤ n) (hx : 0 < x) (hne : (k : ℝ) * x ≠ (n : ℝ) ^ s) :
    (∀ t : ℝ, quadParam k x t ((n : ℝ) ^ s) = 0 ↔
      t = 0 ∨ t = 2 * (n : ℝ) ^ s * x / ((k : ℝ) * x - (n : ℝ) ^ s) ^ 2) ∧
      (0 : ℝ) ≠ 2 * (n : ℝ) ^ s * x / ((k : ℝ) * x - (n : ℝ) ^ s) ^ 2 := by
  have hns : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
  have hsub : (k : ℝ) * x - (n : ℝ) ^ s ≠ 0 := sub_ne_zero.mpr hne
  have hden : ((k : ℝ) * x - (n : ℝ) ^ s) ^ 2 ≠ 0 := pow_ne_zero 2 hsub
  have hpos_root : 0 < 2 * (n : ℝ) ^ s * x / ((k : ℝ) * x - (n : ℝ) ^ s) ^ 2 := by positivity
  refine ⟨fun t ↦ ?_, hpos_root.ne⟩
  have hfac :
      quadParam k x t ((n : ℝ) ^ s) =
        t * (t * ((k : ℝ) * x - (n : ℝ) ^ s) ^ 2 - 2 * (n : ℝ) ^ s * x) := by
    rw [quadParam_def]
    ring
  rw [hfac, mul_eq_zero, sub_eq_zero, eq_div_iff hden]

/-! ### Explicit canonical real parametrizations (double-root and distinct-root) -/

/-- Canonical choice $x_s(n) = n^s$ used in both explicit real parametrizations. -/
noncomputable def canonX (s : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ s

/-- Definitional equality for `canonX`. -/
theorem canonX_def (s : ℝ) (n : ℕ) : canonX s n = (n : ℝ) ^ s :=
  rfl

/-- Strict positivity of `canonX s n` for `1 ≤ n`. -/
theorem canonX_pos {s : ℝ} {n : ℕ} (hn : 1 ≤ n) : 0 < canonX s n := by
  rw [canonX_def]
  exact Real.rpow_pos_of_pos (by positivity) s

/-- Canonical double-root parameter $t = 2 / (k - 1)^2$. -/
noncomputable def canonT (k : ℕ) : ℝ :=
  2 / ((k : ℝ) - 1) ^ 2

/-- Definitional equality for `canonT`. -/
theorem canonT_def (k : ℕ) : canonT k = 2 / ((k : ℝ) - 1) ^ 2 :=
  rfl

/-- Strict positivity of `canonT k` for `2 ≤ k`. -/
theorem canonT_pos {k : ℕ} (hk : 2 ≤ k) : 0 < canonT k := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  rw [canonT_def]
  positivity

/-- Canonical double-root second denominator `y = quadRootMinus k (canonX s n) (canonT k) (n^s) 0`.
-/
noncomputable def canonY (k : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  quadRootMinus k (canonX s n) (canonT k) ((n : ℝ) ^ s) 0

/-- Definitional equality for `canonY`. -/
theorem canonY_def (k : ℕ) (s : ℝ) (n : ℕ) :
    canonY k s n = quadRootMinus k (canonX s n) (canonT k) ((n : ℝ) ^ s) 0 :=
  rfl

/-- Canonical double-root third denominator `z = quadRootPlus k (canonX s n) (canonT k) (n^s) 0`.
-/
noncomputable def canonZ (k : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  quadRootPlus k (canonX s n) (canonT k) ((n : ℝ) ^ s) 0

/-- Definitional equality for `canonZ`. -/
theorem canonZ_def (k : ℕ) (s : ℝ) (n : ℕ) :
    canonZ k s n = quadRootPlus k (canonX s n) (canonT k) ((n : ℝ) ^ s) 0 :=
  rfl

/-- Closed form of `canonY` for `2 ≤ k`: `canonY k s n = 2 * (n : ℝ) ^ s / ((k : ℝ) - 1)`. -/
theorem canonY_eq {k : ℕ} (hk : 2 ≤ k) (s : ℝ) (n : ℕ) :
    canonY k s n = 2 * (n : ℝ) ^ s / ((k : ℝ) - 1) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [canonY_def, quadRootMinus_def, canonX_def, canonT_def]
  field_simp
  ring

/-- Closed form of `canonZ` for `2 ≤ k`: `canonZ k s n = 2 * (n : ℝ) ^ s / ((k : ℝ) - 1)`. -/
theorem canonZ_eq {k : ℕ} (hk : 2 ≤ k) (s : ℝ) (n : ℕ) :
    canonZ k s n = 2 * (n : ℝ) ^ s / ((k : ℝ) - 1) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [canonZ_def, quadRootPlus_def, canonX_def, canonT_def]
  field_simp
  ring

/-- Strict positivity of `canonY k s n` for `2 ≤ k` and `1 ≤ n`. -/
theorem canonY_pos {k n : ℕ} {s : ℝ} (hk : 2 ≤ k) (hn : 1 ≤ n) : 0 < canonY k s n := by
  have hns : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  rw [canonY_eq hk]
  positivity

/-- Strict positivity of `canonZ k s n` for `2 ≤ k` and `1 ≤ n`. -/
theorem canonZ_pos {k n : ℕ} {s : ℝ} (hk : 2 ≤ k) (hn : 1 ≤ n) : 0 < canonZ k s n := by
  have hns : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  rw [canonZ_eq hk]
  positivity

/-- Vanishing of `quadParam` on the canonical double-root family for `2 ≤ k`. -/
theorem quadParam_canon_eq_zero {k : ℕ} (hk : 2 ≤ k) (s : ℝ) (n : ℕ) :
    quadParam k (canonX s n) (canonT k) ((n : ℝ) ^ s) = 0 := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [quadParam_def, canonX_def, canonT_def]
  field_simp
  ring

/-- Canonical distinct-root parameter $t = 9 / (4 (k - 1)^2)$. -/
noncomputable def distinctT (k : ℕ) : ℝ :=
  9 / (4 * ((k : ℝ) - 1) ^ 2)

/-- Definitional equality for `distinctT`. -/
theorem distinctT_def (k : ℕ) : distinctT k = 9 / (4 * ((k : ℝ) - 1) ^ 2) :=
  rfl

/-- Strict positivity of `distinctT k` for `2 ≤ k`. -/
theorem distinctT_pos {k : ℕ} (hk : 2 ≤ k) : 0 < distinctT k := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  rw [distinctT_def]
  positivity

/-- Canonical distinct-root square root $m = (3 / (4 (k - 1))) n^s$. -/
noncomputable def distinctM (k : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  (3 / (4 * ((k : ℝ) - 1))) * (n : ℝ) ^ s

/-- Definitional equality for `distinctM`. -/
theorem distinctM_def (k : ℕ) (s : ℝ) (n : ℕ) :
    distinctM k s n = (3 / (4 * ((k : ℝ) - 1))) * (n : ℝ) ^ s :=
  rfl

/-- Strict positivity of `distinctM k s n` for `2 ≤ k` and `1 ≤ n`. -/
theorem distinctM_pos {k n : ℕ} {s : ℝ} (hk : 2 ≤ k) (hn : 1 ≤ n) : 0 < distinctM k s n := by
  have hns : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  rw [distinctM_def]
  positivity

/-- Canonical distinct-root smaller denominator `y`. -/
noncomputable def distinctY (k : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  quadRootMinus k (canonX s n) (distinctT k) ((n : ℝ) ^ s) (distinctM k s n)

/-- Definitional equality for `distinctY`. -/
theorem distinctY_def (k : ℕ) (s : ℝ) (n : ℕ) :
    distinctY k s n =
      quadRootMinus k (canonX s n) (distinctT k) ((n : ℝ) ^ s) (distinctM k s n) :=
  rfl

/-- Canonical distinct-root larger denominator `z`. -/
noncomputable def distinctZ (k : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  quadRootPlus k (canonX s n) (distinctT k) ((n : ℝ) ^ s) (distinctM k s n)

/-- Definitional equality for `distinctZ`. -/
theorem distinctZ_def (k : ℕ) (s : ℝ) (n : ℕ) :
    distinctZ k s n =
      quadRootPlus k (canonX s n) (distinctT k) ((n : ℝ) ^ s) (distinctM k s n) :=
  rfl

/-- Closed form of `distinctY` for `2 ≤ k`:
`distinctY k s n = 3 * (n : ℝ) ^ s / (2 * ((k : ℝ) - 1))`. -/
theorem distinctY_eq {k : ℕ} (hk : 2 ≤ k) (s : ℝ) (n : ℕ) :
    distinctY k s n = 3 * (n : ℝ) ^ s / (2 * ((k : ℝ) - 1)) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [distinctY_def, quadRootMinus_def, canonX_def, distinctT_def, distinctM_def]
  field_simp
  ring

/-- Closed form of `distinctZ` for `2 ≤ k`: `distinctZ k s n = 3 * (n : ℝ) ^ s / ((k : ℝ) - 1)`.
-/
theorem distinctZ_eq {k : ℕ} (hk : 2 ≤ k) (s : ℝ) (n : ℕ) :
    distinctZ k s n = 3 * (n : ℝ) ^ s / ((k : ℝ) - 1) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [distinctZ_def, quadRootPlus_def, canonX_def, distinctT_def, distinctM_def]
  field_simp
  ring

/-- `quadParam` evaluates to `(distinctM k s n) ^ 2` on the canonical distinct-root family for
`2 ≤ k`. -/
theorem quadParam_distinct_eq {k : ℕ} (hk : 2 ≤ k) (s : ℝ) (n : ℕ) :
    quadParam k (canonX s n) (distinctT k) ((n : ℝ) ^ s) = (distinctM k s n) ^ 2 := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [quadParam_def, canonX_def, distinctT_def, distinctM_def]
  field_simp
  ring

/-- Strict positivity and strict separation `0 < distinctY k s n < distinctZ k s n` for `2 ≤ k`
and `1 ≤ n`. -/
theorem distinctY_pos_and_lt_distinctZ {k n : ℕ} {s : ℝ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    0 < distinctY k s n ∧ distinctY k s n < distinctZ k s n := by
  have hns : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  rw [distinctY_eq hk, distinctZ_eq hk]
  refine ⟨by positivity, ?_⟩
  have hpos : 0 < 3 * (n : ℝ) ^ s / (2 * ((k : ℝ) - 1)) := by positivity
  have htwo : 3 * (n : ℝ) ^ s / ((k : ℝ) - 1) =
      2 * (3 * (n : ℝ) ^ s / (2 * ((k : ℝ) - 1))) := by
    field_simp
  linarith

/-- Strict positivity of `distinctY k s n` for `2 ≤ k` and `1 ≤ n`. -/
theorem distinctY_pos {k n : ℕ} {s : ℝ} (hk : 2 ≤ k) (hn : 1 ≤ n) : 0 < distinctY k s n :=
  (distinctY_pos_and_lt_distinctZ hk hn).1

/-- Strict positivity of `distinctZ k s n` for `2 ≤ k` and `1 ≤ n`. -/
theorem distinctZ_pos {k n : ℕ} {s : ℝ} (hk : 2 ≤ k) (hn : 1 ≤ n) : 0 < distinctZ k s n :=
  (distinctY_pos_and_lt_distinctZ hk hn).1.trans (distinctY_pos_and_lt_distinctZ hk hn).2

/-! ### Series $G_k(s)$, admissibility predicates, and identification with $k\,\zeta(s)$ -/

/-- The real reciprocal series
$G_k(s) = \sum_{n=1}^{\infty} (1 / x_s(n) + 1 / y_s(n) + 1 / z_s(n))$. -/
noncomputable def realDecompSeries (x y z : ℝ → ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / x s (n + 1) + 1 / y s (n + 1) + 1 / z s (n + 1))

/-- Definitional equality for `realDecompSeries`. -/
theorem realDecompSeries_def (x y z : ℝ → ℕ → ℝ) (s : ℝ) :
    realDecompSeries x y z s =
      ∑' n : ℕ, (1 / x s (n + 1) + 1 / y s (n + 1) + 1 / z s (n + 1)) :=
  rfl

/-- The complex reciprocal series
$G_k(s) = \sum_{n=1}^{\infty} (1 / x_s(n) + 1 / y_s(n) + 1 / z_s(n))$. -/
noncomputable def complexDecompSeries (x y z : ℂ → ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (1 / x s (n + 1) + 1 / y s (n + 1) + 1 / z s (n + 1))

/-- Definitional equality for `complexDecompSeries`. -/
theorem complexDecompSeries_def (x y z : ℂ → ℕ → ℂ) (s : ℂ) :
    complexDecompSeries x y z s =
      ∑' n : ℕ, (1 / x s (n + 1) + 1 / y s (n + 1) + 1 / z s (n + 1)) :=
  rfl

/-- A triple `(x, y, z)` forms an admissible real quadratic decomposition family for `k` if for
every `s > 1` and `n ≥ 1`, `x s n, y s n, z s n > 0` and `(y s n, z s n)` arise as
`quadRootMinus`/`quadRootPlus` from some `t > 0` and `m ≥ 0` with
`quadParam k (x s n) t ((n : ℝ) ^ s) = m ^ 2`. -/
def IsRealQuadDecomp (k : ℕ) (x y z : ℝ → ℕ → ℝ) : Prop :=
  ∀ s : ℝ, 1 < s → ∀ n : ℕ, 1 ≤ n →
    0 < x s n ∧ 0 < y s n ∧ 0 < z s n ∧
      ∃ t m : ℝ, 0 < t ∧ 0 ≤ m ∧
        quadParam k (x s n) t ((n : ℝ) ^ s) = m ^ 2 ∧
        y s n = quadRootMinus k (x s n) t ((n : ℝ) ^ s) m ∧
        z s n = quadRootPlus k (x s n) t ((n : ℝ) ^ s) m

/-- Definitional equality for `IsRealQuadDecomp`. -/
theorem isRealQuadDecomp_def (k : ℕ) (x y z : ℝ → ℕ → ℝ) :
    IsRealQuadDecomp k x y z =
      (∀ s : ℝ, 1 < s → ∀ n : ℕ, 1 ≤ n →
        0 < x s n ∧ 0 < y s n ∧ 0 < z s n ∧
          ∃ t m : ℝ, 0 < t ∧ 0 ≤ m ∧
            quadParam k (x s n) t ((n : ℝ) ^ s) = m ^ 2 ∧
            y s n = quadRootMinus k (x s n) t ((n : ℝ) ^ s) m ∧
            z s n = quadRootPlus k (x s n) t ((n : ℝ) ^ s) m) :=
  rfl

/-- Unfolding equivalence for `IsRealQuadDecomp`. -/
theorem isRealQuadDecomp_iff {k : ℕ} {x y z : ℝ → ℕ → ℝ} :
    IsRealQuadDecomp k x y z ↔
      ∀ s : ℝ, 1 < s → ∀ n : ℕ, 1 ≤ n →
        0 < x s n ∧ 0 < y s n ∧ 0 < z s n ∧
          ∃ t m : ℝ, 0 < t ∧ 0 ≤ m ∧
            quadParam k (x s n) t ((n : ℝ) ^ s) = m ^ 2 ∧
            y s n = quadRootMinus k (x s n) t ((n : ℝ) ^ s) m ∧
            z s n = quadRootPlus k (x s n) t ((n : ℝ) ^ s) m :=
  Iff.rfl

/-- Termwise reciprocal identity deduced from `IsRealQuadDecomp`. -/
theorem IsRealQuadDecomp.inv_sum_eq {k : ℕ} {x y z : ℝ → ℕ → ℝ}
    (h : IsRealQuadDecomp k x y z) {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : 1 ≤ n) :
    1 / x s n + 1 / y s n + 1 / z s n = (k : ℝ) / (n : ℝ) ^ s := by
  obtain ⟨hx, _, _, t, m, ht, _, hm, hy, hz⟩ := h s hs n hn
  have hdecomp := (real_inv_decomp_of_quadParam hn hs hx ht hm).2.2
  rw [← hy, ← hz] at hdecomp
  exact hdecomp.symm

/-- A triple `(x, y, z)` of complex families forms an admissible complex quadratic decomposition
family for `k` on the half-plane `1 < s.re` if for every `1 < s.re` and `n ≥ 1`, `x s n`, `y s n`,
`z s n` are nonzero and arise as `quadRootMinus`/`quadRootPlus` from some nonzero `t : ℂ` and
`m : ℂ` with `quadParam k (x s n) t ((n : ℂ) ^ s) = m ^ 2`. -/
def IsComplexQuadDecomp (k : ℕ) (x y z : ℂ → ℕ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re → ∀ n : ℕ, 1 ≤ n →
    x s n ≠ 0 ∧ y s n ≠ 0 ∧ z s n ≠ 0 ∧
      ∃ t m : ℂ, t ≠ 0 ∧
        quadParam k (x s n) t ((n : ℂ) ^ s) = m ^ 2 ∧
        y s n = quadRootMinus k (x s n) t ((n : ℂ) ^ s) m ∧
        z s n = quadRootPlus k (x s n) t ((n : ℂ) ^ s) m

/-- Definitional equality for `IsComplexQuadDecomp`. -/
theorem isComplexQuadDecomp_def (k : ℕ) (x y z : ℂ → ℕ → ℂ) :
    IsComplexQuadDecomp k x y z =
      (∀ s : ℂ, 1 < s.re → ∀ n : ℕ, 1 ≤ n →
        x s n ≠ 0 ∧ y s n ≠ 0 ∧ z s n ≠ 0 ∧
          ∃ t m : ℂ, t ≠ 0 ∧
            quadParam k (x s n) t ((n : ℂ) ^ s) = m ^ 2 ∧
            y s n = quadRootMinus k (x s n) t ((n : ℂ) ^ s) m ∧
            z s n = quadRootPlus k (x s n) t ((n : ℂ) ^ s) m) :=
  rfl

/-- Unfolding equivalence for `IsComplexQuadDecomp`. -/
theorem isComplexQuadDecomp_iff {k : ℕ} {x y z : ℂ → ℕ → ℂ} :
    IsComplexQuadDecomp k x y z ↔
      ∀ s : ℂ, 1 < s.re → ∀ n : ℕ, 1 ≤ n →
        x s n ≠ 0 ∧ y s n ≠ 0 ∧ z s n ≠ 0 ∧
          ∃ t m : ℂ, t ≠ 0 ∧
            quadParam k (x s n) t ((n : ℂ) ^ s) = m ^ 2 ∧
            y s n = quadRootMinus k (x s n) t ((n : ℂ) ^ s) m ∧
            z s n = quadRootPlus k (x s n) t ((n : ℂ) ^ s) m :=
  Iff.rfl

/-- Termwise reciprocal identity deduced from `IsComplexQuadDecomp`. -/
theorem IsComplexQuadDecomp.inv_sum_eq {k : ℕ} {x y z : ℂ → ℕ → ℂ}
    (h : IsComplexQuadDecomp k x y z) {s : ℂ} (hs : 1 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    1 / x s n + 1 / y s n + 1 / z s n = (k : ℂ) / (n : ℂ) ^ s := by
  obtain ⟨hx, _, _, t, m, ht, hm, hy, hz⟩ := h s hs n hn
  have hns : (n : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
  have hdecomp := (field_decomp_of_quadParam hns hx ht hm).2.2
  rw [← hy, ← hz] at hdecomp
  exact hdecomp.symm

/-- The canonical double-root family satisfies `IsRealQuadDecomp` for every `k ≥ 2`. -/
theorem isRealQuadDecomp_canon {k : ℕ} (hk : 2 ≤ k) :
    IsRealQuadDecomp k canonX (canonY k) (canonZ k) := by
  intro s _ n hn
  refine ⟨canonX_pos hn, canonY_pos hk hn, canonZ_pos hk hn, canonT k, 0, canonT_pos hk, le_rfl,
    ?_, rfl, rfl⟩
  rw [sq, mul_zero]
  exact quadParam_canon_eq_zero hk s n

/-- The canonical distinct-root family satisfies `IsRealQuadDecomp` for every `k ≥ 2`. -/
theorem isRealQuadDecomp_distinct {k : ℕ} (hk : 2 ≤ k) :
    IsRealQuadDecomp k canonX (distinctY k) (distinctZ k) := by
  intro s _ n hn
  refine ⟨canonX_pos hn, distinctY_pos hk hn, distinctZ_pos hk hn, distinctT k, distinctM k s n,
    distinctT_pos hk, (distinctM_pos hk hn).le, quadParam_distinct_eq hk s n, rfl, rfl⟩

/-- Existence of a complex quadratic decomposition family on `1 < s.re` for every `k ≥ 2`. -/
theorem exists_isComplexQuadDecomp {k : ℕ} (hk : 2 ≤ k) :
    ∃ x y z : ℂ → ℕ → ℂ, IsComplexQuadDecomp k x y z := by
  let x : ℂ → ℕ → ℂ := fun s n ↦ (n : ℂ) ^ s
  let t : ℂ := (canonT k : ℂ)
  let y : ℂ → ℕ → ℂ := fun s n ↦ quadRootMinus k (x s n) t ((n : ℂ) ^ s) 0
  let z : ℂ → ℕ → ℂ := fun s n ↦ quadRootPlus k (x s n) t ((n : ℂ) ^ s) 0
  refine ⟨x, y, z, fun s _ n hn ↦ ?_⟩
  have hns : (n : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
  have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr (canonT_pos hk).ne'
  have hq : quadParam k (x s n) t ((n : ℂ) ^ s) = (0 : ℂ) ^ 2 := by
    have hk1R : (k : ℝ) - 1 ≠ 0 := by
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hk1 : (k : ℂ) - 1 ≠ 0 := by
      simpa using Complex.ofReal_ne_zero.mpr hk1R
    have hq0 : quadParam k (x s n) t ((n : ℂ) ^ s) = 0 := by
      rw [quadParam_def]
      simp only [x, t, canonT_def]
      push_cast
      field_simp
      ring
    simpa using hq0
  have hy0 : y s n ≠ 0 := quadRootMinus_ne_zero_of_quadParam hns hns ht hq
  have hz0 : z s n ≠ 0 := quadRootPlus_ne_zero_of_quadParam hns hns ht hq
  exact ⟨hns, hy0, hz0, t, 0, ht, hq, rfl, rfl⟩

private theorem hasSum_realDecompSeries_of_eq {k : ℕ} {x y z : ℝ → ℕ → ℝ} {s : ℝ}
    (hs : 1 < s)
    (heq : ∀ n : ℕ, 1 ≤ n → 1 / x s n + 1 / y s n + 1 / z s n = (k : ℝ) / (n : ℝ) ^ s) :
    HasSum (fun n : ℕ ↦ 1 / x s (n + 1) + 1 / y s (n + 1) + 1 / z s (n + 1))
      ((k : ℝ) * (riemannZeta (s : ℂ)).re) := by
  have hbase : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s)) (riemannZeta (s : ℂ)).re :=
    TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  refine (hbase.mul_left (k : ℝ)).congr_fun fun n ↦ ?_
  rw [heq (n + 1) (Nat.succ_pos n)]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [Nat.cast_add_one, div_eq_mul_inv, ← Real.rpow_neg hn1]

/-- Summability of `realDecompSeries` assuming only the termwise reciprocal identity. -/
theorem summable_realDecompSeries_of_eq {k : ℕ} {x y z : ℝ → ℕ → ℝ} {s : ℝ} (hs : 1 < s)
    (heq : ∀ n : ℕ, 1 ≤ n → 1 / x s n + 1 / y s n + 1 / z s n = (k : ℝ) / (n : ℝ) ^ s) :
    Summable (fun n : ℕ ↦ 1 / x s (n + 1) + 1 / y s (n + 1) + 1 / z s (n + 1)) :=
  (hasSum_realDecompSeries_of_eq hs heq).summable

/-- General series evaluation assuming only the termwise reciprocal identity
`1 / x s n + 1 / y s n + 1 / z s n = k / n ^ s` for `n ≥ 1`. -/
theorem realDecompSeries_eq_of_eq {k : ℕ} {x y z : ℝ → ℕ → ℝ} {s : ℝ} (hs : 1 < s)
    (heq : ∀ n : ℕ, 1 ≤ n → 1 / x s n + 1 / y s n + 1 / z s n = (k : ℝ) / (n : ℝ) ^ s) :
    realDecompSeries x y z s = (k : ℝ) * (riemannZeta (s : ℂ)).re := by
  rw [realDecompSeries_def]
  exact (hasSum_realDecompSeries_of_eq hs heq).tsum_eq

/-- Summability of `realDecompSeries` for any admissible real quadratic decomposition family and
`1 < s`. -/
theorem summable_realDecompSeries {k : ℕ} {x y z : ℝ → ℕ → ℝ}
    (h : IsRealQuadDecomp k x y z) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦ 1 / x s (n + 1) + 1 / y s (n + 1) + 1 / z s (n + 1)) :=
  summable_realDecompSeries_of_eq hs fun _ hn ↦ h.inv_sum_eq hs hn

/-- Real-valued identification $G_k(s) = k \, \mathrm{Re}\,\zeta(s)$ for `1 < s`. -/
theorem realDecompSeries_eq_mul_riemannZeta_re {k : ℕ} {x y z : ℝ → ℕ → ℝ}
    (h : IsRealQuadDecomp k x y z) {s : ℝ} (hs : 1 < s) :
    realDecompSeries x y z s = (k : ℝ) * (riemannZeta (s : ℂ)).re :=
  realDecompSeries_eq_of_eq hs fun _ hn ↦ h.inv_sum_eq hs hn

/-- Complex-cast identification $G_k(s) = k\,\zeta(s)$ for real `1 < s`. -/
theorem ofReal_realDecompSeries_eq_mul_riemannZeta {k : ℕ} {x y z : ℝ → ℕ → ℝ}
    (h : IsRealQuadDecomp k x y z) {s : ℝ} (hs : 1 < s) :
    ((realDecompSeries x y z s : ℝ) : ℂ) = (k : ℂ) * riemannZeta (s : ℂ) := by
  rw [realDecompSeries_eq_mul_riemannZeta_re h hs, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  exact Complex.ext rfl (riemannZeta_im_eq_zero_of_one_lt hs).symm

private theorem hasSum_complexDecompSeries_of_eq {k : ℕ} {x y z : ℂ → ℕ → ℂ} {s : ℂ}
    (hs : 1 < s.re)
    (heq : ∀ n : ℕ, 1 ≤ n → 1 / x s n + 1 / y s n + 1 / z s n = (k : ℂ) / (n : ℂ) ^ s) :
    HasSum (fun n : ℕ ↦ 1 / x s (n + 1) + 1 / y s (n + 1) + 1 / z s (n + 1))
      ((k : ℂ) * riemannZeta s) := by
  have hsum : Summable (fun n : ℕ ↦ 1 / (n + 1 : ℂ) ^ s) := by
    have h0 := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.mpr hs)
    simpa [Nat.cast_add_one] using h0
  have hzeta : HasSum (fun n : ℕ ↦ 1 / (n + 1 : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    exact hsum.hasSum
  refine (hzeta.mul_left (k : ℂ)).congr_fun fun n ↦ ?_
  rw [heq (n + 1) (Nat.succ_pos n)]
  simp only [Nat.cast_add_one, mul_one_div]

/-- Summability of `complexDecompSeries` on `1 < s.re` assuming the termwise reciprocal identity.
-/
theorem summable_complexDecompSeries_of_eq {k : ℕ} {x y z : ℂ → ℕ → ℂ} {s : ℂ} (hs : 1 < s.re)
    (heq : ∀ n : ℕ, 1 ≤ n → 1 / x s n + 1 / y s n + 1 / z s n = (k : ℂ) / (n : ℂ) ^ s) :
    Summable (fun n : ℕ ↦ 1 / x s (n + 1) + 1 / y s (n + 1) + 1 / z s (n + 1)) :=
  (hasSum_complexDecompSeries_of_eq hs heq).summable

/-- Complex half-plane evaluation assuming only the termwise reciprocal identity on `1 < s.re`.
-/
theorem complexDecompSeries_eq_of_eq {k : ℕ} {x y z : ℂ → ℕ → ℂ} {s : ℂ} (hs : 1 < s.re)
    (heq : ∀ n : ℕ, 1 ≤ n → 1 / x s n + 1 / y s n + 1 / z s n = (k : ℂ) / (n : ℂ) ^ s) :
    complexDecompSeries x y z s = (k : ℂ) * riemannZeta s := by
  rw [complexDecompSeries_def]
  exact (hasSum_complexDecompSeries_of_eq hs heq).tsum_eq

/-- Summability of `complexDecompSeries` for an admissible complex quadratic decomposition family
on `1 < s.re`. -/
theorem summable_complexDecompSeries {k : ℕ} {x y z : ℂ → ℕ → ℂ}
    (h : IsComplexQuadDecomp k x y z) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ 1 / x s (n + 1) + 1 / y s (n + 1) + 1 / z s (n + 1)) :=
  summable_complexDecompSeries_of_eq hs fun _ hn ↦ h.inv_sum_eq hs hn

/-- Complex half-plane identification $G_k(s) = k\,\zeta(s)$ for `1 < s.re`. -/
theorem complexDecompSeries_eq_mul_riemannZeta {k : ℕ} {x y z : ℂ → ℕ → ℂ}
    (h : IsComplexQuadDecomp k x y z) {s : ℂ} (hs : 1 < s.re) :
    complexDecompSeries x y z s = (k : ℂ) * riemannZeta s :=
  complexDecompSeries_eq_of_eq hs fun _ hn ↦ h.inv_sum_eq hs hn

/-- Concrete zeta-series evaluation for the canonical double-root family ($k \ge 2$, $s > 1$). -/
theorem realDecompSeries_canon_eq {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 1 < s) :
    realDecompSeries canonX (canonY k) (canonZ k) s = (k : ℝ) * (riemannZeta (s : ℂ)).re :=
  realDecompSeries_eq_mul_riemannZeta_re (isRealQuadDecomp_canon hk) hs

/-- Complex-cast zeta-series evaluation for the canonical double-root family ($k \ge 2$, $s > 1$).
-/
theorem ofReal_realDecompSeries_canon_eq {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 1 < s) :
    ((realDecompSeries canonX (canonY k) (canonZ k) s : ℝ) : ℂ) =
      (k : ℂ) * riemannZeta (s : ℂ) :=
  ofReal_realDecompSeries_eq_mul_riemannZeta (isRealQuadDecomp_canon hk) hs

/-- Concrete zeta-series evaluation for the canonical distinct-root family ($k \ge 2$, $s > 1$).
-/
theorem realDecompSeries_distinct_eq {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 1 < s) :
    realDecompSeries canonX (distinctY k) (distinctZ k) s =
      (k : ℝ) * (riemannZeta (s : ℂ)).re :=
  realDecompSeries_eq_mul_riemannZeta_re (isRealQuadDecomp_distinct hk) hs

/-- Complex-cast zeta-series evaluation for the canonical distinct-root family ($k \ge 2$, $s > 1$).
-/
theorem ofReal_realDecompSeries_distinct_eq {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 1 < s) :
    ((realDecompSeries canonX (distinctY k) (distinctZ k) s : ℝ) : ℂ) =
      (k : ℂ) * riemannZeta (s : ℂ) :=
  ofReal_realDecompSeries_eq_mul_riemannZeta (isRealQuadDecomp_distinct hk) hs

end Papers.arxiv_2602_21112
