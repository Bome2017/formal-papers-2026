module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bosco Nyandwi, Christian Hägg, Celestin
   Kurujyibwami, Leon Fidele Ruganzu Uwimbabazi, "Voronoi limit measures for iterates of
   constant-coefficient differential operators on rational functions with simple poles",
   arXiv:2604.05189v1, https://arxiv.org/abs/2604.05189. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Derivative Numerators and Differential Operator Iterates on Rational Functions

This module formalizes the algebraic and differential identities for constant-coefficient linear
differential operators $P(D) = \sum_{j=0}^m c_j D^j$ and their $n$-fold iterates $P(D)^n$ acting
on reduced complex rational functions $h(z) = A(z)/B(z)$ with simple poles, together with the
exponential-rational derivative numerators of $(A(z)/B(z)) e^{T(z)}$.

## Main declarations

* `Papers.arxiv_2604_05189.descPochhammer_eval_neg_nat`,
  `Papers.arxiv_2604_05189.descPochhammer_eval_neg_nat_ne_zero`,
  `Papers.arxiv_2604_05189.norm_descPochhammer_eval_neg_one`, and
  `Papers.arxiv_2604_05189.tendsto_inv_mul_log_descPochhammer_sub_log_factorial`: negative-integer
  factorial ratios and logarithmic factorial asymptotics for Mathlib's falling factorial
  `(descPochhammer ℂ k).eval x`.
* `Papers.arxiv_2604_05189.diffOp` and `Papers.arxiv_2604_05189.diffOpPoly`:
  constant-coefficient differential operators $q(D)$ on functions $\mathbb{C} \to \mathbb{C}$ and
  on $\mathbb{C}[X]$, with holomorphy preservation, symbol multiplicativity (`diffOp_mul`), and the
  $n$-fold iterate identities `diffOp_iterate_eq` and `diffOpPoly_iterate_eq`.
* `Papers.arxiv_2604_05189.ratEval` and `Papers.arxiv_2604_05189.derivNum`: rational function
  evaluation $A(z)/B(z)$, the recursive derivative numerators $A_k$ satisfying
  $h^{(k)}(z) = A_k(z)/B(z)^{k+1}$ (`iteratedDeriv_ratEval`), root evaluations
  (`derivNum_eval_of_eval_eq_zero`), coprimality with $B$ (`isCoprime_derivNum`), non-constancy for
  $\deg B \ge 2$ and $k \ge 1$ (`one_le_natDegree_derivNum`), and exact degree and leading
  coefficient in the proper case $\deg A < \deg B$ (`natDegree_derivNum_of_lt`,
  `leadingCoeff_derivNum_of_lt`).
* `Papers.arxiv_2604_05189.iterNum`: the numerator polynomial $\widetilde{A}_n$ of $P(D)^n(h)$
  satisfying $P(D)^n(h)(z) = \widetilde{A}_n(z)/B(z)^{mn+1}$ (`diffOp_iterate_ratEval`), coprimality
  with $B$ (`isCoprime_iterNum`), exact degree $a + n(bm - r)$ (`natDegree_iterNum`), and leading
  coefficient $c_r^n \mathrm{LC}(A) (a - b)_{rn}$ (`leadingCoeff_iterNum`).
* `Papers.arxiv_2604_05189.isCoprime_modByMonic`,
  `Papers.arxiv_2604_05189.natDegree_modByMonic_lt`,
  `Papers.arxiv_2604_05189.diffOpPoly_iterate_eq_zero_of_lt`, and
  `Papers.arxiv_2604_05189.diffOp_iterate_ratEval_eq_modByMonic`: Euclidean reduction to the
  proper part and annihilation of the polynomial part when $r n > \deg Q$.
* `Papers.arxiv_2604_05189.diffOp_X_add_C_iterate`: the exponential conjugation identity
  $(D + c_0)^n(f)(z) = e^{-c_0 z} D^n(e^{c_0 w} f(w))(z)$.
* `Papers.arxiv_2604_05189.expDerivNum`: recursive derivative numerators for $(A/B) e^T$, with
  `iteratedDeriv_ratEval_mul_exp`, `isCoprime_expDerivNum`, `natDegree_expDerivNum`, and
  `leadingCoeff_expDerivNum`.

## Source correspondence

* Subsection 2.2 (falling factorial notation, via `descPochhammer`): `descPochhammer_eval_neg_nat`,
  `descPochhammer_eval_neg_nat_ne_zero`, `norm_descPochhammer_eval_neg_one`,
  `tendsto_inv_mul_log_descPochhammer_sub_log_factorial`.
* Constant-coefficient operators and iterates: `diffOp`, `diffOp_eq_sum_range`, `diffOp_X_pow`,
  `diffOp_congr_nhds`, `differentiableOn_diffOp`, `diffOp_add`, `diffOp_smul`, `diffOp_symbol_add`,
  `diffOp_mul`, `diffOp_iterate_eq`, `diffOpPoly`, `eval_diffOpPoly`, `diffOpPoly_mul`,
  `diffOpPoly_iterate_eq`, `natDegree_diffOpPoly_le`.
* `\label{lem:Ak}`: `ratEval`, `ne_zero_of_isCoprime_of_pos_natDegree`, `derivNum`,
  `iteratedDeriv_ratEval`, `derivNum_eval_of_eval_eq_zero`, `derivNum_eval_ne_zero_of_root`,
  `isCoprime_derivNum`, `derivative_derivNum_eval_of_eval_eq_zero`, `one_le_natDegree_derivNum`.
* `\label{lem:Ak_degree_LC}`: `natDegree_derivNum_le`, `derivNum_ne_zero_of_lt`,
  `natDegree_derivNum_of_lt`, `leadingCoeff_derivNum_of_lt`.
* `\label{lem_deg_Pm}`: `iterNum`, `diffOp_iterate_ratEval`, `iterNum_eval_of_eval_eq_zero`,
  `isCoprime_iterNum`, `iterNum_ne_zero`, `natDegree_iterNum`, `leadingCoeff_iterNum`,
  `natDegree_iterNum_one_pole_X_pow`.
* `\label{rem:specialcases}`: `diffOp_X_add_C_iterate`.
* `\label{lem:kill_poly_part}`: `isCoprime_modByMonic`, `natDegree_modByMonic_lt`,
  `diffOpPoly_iterate_eq_zero_of_lt`, `diffOp_iterate_eval_eq_zero_of_degree_lt`,
  `diffOpPoly_iterate_eq_zero_of_natDegree_lt`, `diffOp_iterate_ratEval_eq_modByMonic`,
  `iterNum_eq_modByMonic`.
* `\label{thr1}` and `\label{thr2}` numerator algebra: `one_le_natDegree_derivNum`, `expDerivNum`,
  `iteratedDeriv_ratEval_mul_exp`, `isCoprime_expDerivNum`, `expDerivNum_ne_zero`,
  `natDegree_expDerivNum`, `leadingCoeff_expDerivNum`.

-/

@[expose] public section

namespace Papers.arxiv_2604_05189

open Polynomial
open scoped Topology

/-! ### Falling factorials (via `descPochhammer`) -/

section FallingFactorial

/-- For a positive integer $\gamma \ge 1$, the falling factorial at $-\gamma$ satisfies
$(-\gamma)_k = (-1)^k \frac{(k + \gamma - 1)!}{(\gamma - 1)!}$. -/
theorem descPochhammer_eval_neg_nat {γ : ℕ} (hγ : 1 ≤ γ) (k : ℕ) :
    (descPochhammer ℂ k).eval (-(γ : ℂ)) =
      (-1 : ℂ) ^ k * (((k + γ - 1).factorial : ℂ) / ((γ - 1).factorial : ℂ)) := by
  have hfact_ne : (((γ - 1).factorial : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  induction k with
  | zero => simp [div_self hfact_ne]
  | succ k ih =>
    rw [descPochhammer_succ_eval, ih, show k + 1 + γ - 1 = (k + γ - 1) + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul,
      show ((k + γ - 1 + 1 : ℕ) : ℂ) = (γ : ℂ) + (k : ℂ) by exact_mod_cast (by omega), pow_succ]
    field_simp [hfact_ne]
    ring

/-- For a positive integer $\gamma \ge 1$, $(-\gamma)_k \neq 0$ for all $k \in \mathbb{N}$. -/
theorem descPochhammer_eval_neg_nat_ne_zero {γ : ℕ} (hγ : 1 ≤ γ) (k : ℕ) :
    (descPochhammer ℂ k).eval (-(γ : ℂ)) ≠ 0 := by
  rw [descPochhammer_eval_neg_nat hγ]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num))
    (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

/-- At $x = -1$, the modulus of $(-1)_k$ equals $k!$. -/
theorem norm_descPochhammer_eval_neg_one (k : ℕ) :
    ‖(descPochhammer ℂ k).eval (-1 : ℂ)‖ = (k.factorial : ℝ) := by
  have h := descPochhammer_eval_neg_nat (γ := 1) le_rfl k
  simp only [Nat.cast_one, Nat.sub_self, Nat.factorial_zero, div_one, Nat.add_sub_cancel] at h
  rw [h, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]

private lemma tendsto_div_add_mul_atTop {a d : ℕ} (hd : 0 < d) (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ c / ((a + n * d : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
  refine tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_mono (fun n ↦ ?_)
    (tendsto_natCast_atTop_atTop.atTop_mul_const (Nat.cast_pos.mpr hd)))
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) a]

private lemma tendsto_log_linear_div_add_mul_atTop {a d r j : ℕ} (hd : 0 < d) :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log ((r * n + j + 1 : ℕ) : ℝ) / ((a + n * d : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  by_cases hr : r = 0
  · subst hr
    simpa using tendsto_div_add_mul_atTop hd (Real.log ((j + 1 : ℕ) : ℝ))
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    set C : ℕ := r + j + 1
    have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_o : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
      simpa [div_eq_inv_mul] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h_upper : Filter.Tendsto
        (fun n : ℕ ↦ ((C : ℝ) / (d : ℝ)) * (Real.log ((C : ℝ) * (n : ℝ)) / ((C : ℝ) * (n : ℝ))))
        Filter.atTop (nhds 0) := by
      simpa using (hlog_o.comp (Filter.Tendsto.const_mul_atTop hC_pos
        tendsto_natCast_atTop_atTop)).const_mul ((C : ℝ) / (d : ℝ))
    refine squeeze_zero' ?_ ?_ h_upper
    · filter_upwards [Filter.eventually_ge_atTop 1] with n _
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ r * n + j + 1 by omega)))
        (Nat.cast_nonneg _)
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have harg_le : ((r * n + j + 1 : ℕ) : ℝ) ≤ (C : ℝ) * (n : ℝ) :=
        by exact_mod_cast (show r * n + j + 1 ≤ (r + j + 1) * n by nlinarith)
      have hlog_le : Real.log ((r * n + j + 1 : ℕ) : ℝ) ≤ Real.log ((C : ℝ) * (n : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) harg_le
      have hlogC_nn : 0 ≤ Real.log ((C : ℝ) * (n : ℝ)) :=
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ r * n + j + 1 by omega))).trans hlog_le
      have hden_ge : (n : ℝ) * (d : ℝ) ≤ ((a + n * d : ℕ) : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
      calc Real.log ((r * n + j + 1 : ℕ) : ℝ) / ((a + n * d : ℕ) : ℝ)
          ≤ Real.log ((C : ℝ) * (n : ℝ)) / ((a + n * d : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hlog_le (Nat.cast_nonneg _)
        _ ≤ Real.log ((C : ℝ) * (n : ℝ)) / ((n : ℝ) * (d : ℝ)) :=
            div_le_div_of_nonneg_left hlogC_nn (mul_pos hn_pos hd_pos) hden_ge
        _ = ((C : ℝ) / (d : ℝ)) * (Real.log ((C : ℝ) * (n : ℝ)) / ((C : ℝ) * (n : ℝ))) := by
            field_simp [hC_pos.ne', hd_pos.ne', hn_pos.ne']

/-- When $a < b$ and $b m - r > 0$, the normalized difference between $\log |{(a - b)}_{rn}|$ and
$\log((rn)!)$ divided by $d_n = a + n(bm - r)$ tends to $0$ as $n \to \infty$. -/
theorem tendsto_inv_mul_log_descPochhammer_sub_log_factorial {a b m r : ℕ}
    (hab : a < b) (hd : 0 < b * m - r) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Real.log ‖(descPochhammer ℂ (r * n)).eval ((a : ℂ) - (b : ℂ))‖ -
          Real.log ((r * n).factorial : ℝ)) / ((a + n * (b * m - r) : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  set γ : ℕ := b - a
  have hγ : 1 ≤ γ := Nat.sub_pos_of_lt hab
  have hcast : (a : ℂ) - (b : ℂ) = -(γ : ℂ) := by
    rw [show (b : ℂ) = (a : ℂ) + (γ : ℂ) from mod_cast (Nat.add_sub_of_le hab.le).symm]; ring
  have hprod : ∀ K : ℕ, ((K + γ - 1).factorial : ℝ) =
      (K.factorial : ℝ) * ∏ j ∈ Finset.range (γ - 1), ((K + j + 1 : ℕ) : ℝ) := by
    intro K
    rw [show K + γ - 1 = K + (γ - 1) by omega]
    induction (γ - 1) with
    | zero => simp
    | succ t iht =>
      rw [Finset.prod_range_succ, ← mul_assoc, ← iht, ← Nat.add_assoc, Nat.factorial_succ,
        Nat.cast_mul]
      ring
  have hrewrite :
      (fun n : ℕ ↦
        (Real.log ‖(descPochhammer ℂ (r * n)).eval ((a : ℂ) - (b : ℂ))‖ -
          Real.log ((r * n).factorial : ℝ)) / ((a + n * (b * m - r) : ℕ) : ℝ)) =
      fun n : ℕ ↦
        (∑ j ∈ Finset.range (γ - 1),
          Real.log ((r * n + j + 1 : ℕ) : ℝ) / ((a + n * (b * m - r) : ℕ) : ℝ)) -
        Real.log (((γ - 1).factorial : ℝ)) / ((a + n * (b * m - r) : ℕ) : ℝ) := by
    ext n
    rw [hcast, descPochhammer_eval_neg_nat hγ (r * n), norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hf1 : (0 : ℝ) < (((r * n + γ - 1).factorial : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hf2 : (0 : ℝ) < (((γ - 1).factorial : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hf3 : (0 : ℝ) < (((r * n).factorial : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpr_pos : (0 : ℝ) < ∏ j ∈ Finset.range (γ - 1), ((r * n + j + 1 : ℕ) : ℝ) :=
      Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (by omega)
    rw [Real.log_div hf1.ne' hf2.ne', hprod (r * n), Real.log_mul hf3.ne' hpr_pos.ne',
      Real.log_prod (fun j _ ↦ (Nat.cast_pos.mpr (by omega)).ne'), ← Finset.sum_div, ← sub_div]
    congr 1; ring
  rw [hrewrite]
  have hsum : Filter.Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range (γ - 1),
        Real.log ((r * n + j + 1 : ℕ) : ℝ) / ((a + n * (b * m - r) : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    induction (γ - 1) with
    | zero => simp
    | succ t iht =>
      simp_rw [Finset.sum_range_succ]
      simpa using iht.add (tendsto_log_linear_div_add_mul_atTop hd)
  simpa using hsum.sub (tendsto_div_add_mul_atTop hd _)

end FallingFactorial

/-! ### Constant-coefficient differential operators -/

section DiffOp

/-- The constant-coefficient linear differential operator $q(D)$ associated with a polynomial
symbol $q(x) = \sum_{j=0}^m c_j x^j \in \mathbb{C}[X]$, acting on $f : \mathbb{C} \to \mathbb{C}$ by
$q(D)(f)(z) = \sum_{j=0}^{\deg q} c_j f^{(j)}(z)$. -/
noncomputable def diffOp (q : ℂ[X]) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * iteratedDeriv j f z

theorem diffOp_def (q : ℂ[X]) (f : ℂ → ℂ) (z : ℂ) :
    diffOp q f z = ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * iteratedDeriv j f z := rfl

/-- Extending the summation range of `diffOp q f z` past `q.natDegree` leaves the value unchanged.
-/
theorem diffOp_eq_sum_range {q : ℂ[X]} {M : ℕ} (hq : q.natDegree ≤ M) (f : ℂ → ℂ) (z : ℂ) :
    diffOp q f z = ∑ j ∈ Finset.range (M + 1), q.coeff j * iteratedDeriv j f z := by
  rw [diffOp]
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hq 1)) fun j _ hj ↦ ?_
  rw [Finset.mem_range, not_lt, Nat.add_one_le_iff] at hj
  rw [coeff_eq_zero_of_natDegree_lt hj, zero_mul]

@[simp]
theorem diffOp_zero (f : ℂ → ℂ) (z : ℂ) : diffOp 0 f z = 0 := by simp [diffOp]

@[simp]
theorem diffOp_C (c : ℂ) (f : ℂ → ℂ) (z : ℂ) : diffOp (C c) f z = c * f z := by
  rw [diffOp_eq_sum_range (M := 0) (by simp)]; simp

@[simp]
theorem diffOp_one (f : ℂ → ℂ) (z : ℂ) : diffOp 1 f z = f z := by simpa using diffOp_C 1 f z

/-- The monomial symbol $X^k$ acts as the $k$-th iterated derivative $D^k$. -/
theorem diffOp_X_pow (k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    diffOp (X ^ k) f z = iteratedDeriv k f z := by
  rw [diffOp_eq_sum_range (M := k) (natDegree_X_pow_le k), Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; rw [coeff_X_pow, ite_eq_right hjk, zero_mul]
  · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk

@[simp]
theorem diffOp_X (f : ℂ → ℂ) (z : ℂ) : diffOp X f z = deriv f z := by
  simpa using diffOp_X_pow 1 f z

/-- `diffOp q` depends only on the germ of $f$ in a neighborhood of $z$. -/
theorem diffOp_congr_nhds {q : ℂ[X]} {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h : f₁ =ᶠ[𝓝 z] f₂) : diffOp q f₁ z = diffOp q f₂ z :=
  Finset.sum_congr rfl fun j _ ↦ by rw [h.iteratedDeriv_eq j]

private lemma differentiableOn_iteratedDeriv {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (j : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv j f) U := by
  have hsmooth : ContDiffOn ℂ ((j + 1 : ℕ) : WithTop ℕ∞) f U := hf.contDiffOn hU
  exact (hsmooth.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr (Nat.lt_succ_self j))
    hU.uniqueDiffOn).congr (iteratedDerivWithin_of_isOpen hU).symm

private lemma contDiffAt_of_differentiableOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) (n : ℕ) :
    ContDiffAt ℂ n f z :=
  ((hf.contDiffOn hU).contDiffWithinAt hz).contDiffAt (hU.mem_nhds hz)

/-- Constant-coefficient differential operators preserve complex differentiability on open sets. -/
theorem differentiableOn_diffOp (q : ℂ[X]) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (diffOp q f) U :=
  DifferentiableOn.fun_sum fun j _ ↦ (differentiableOn_iteratedDeriv hU hf j).const_mul (q.coeff j)

/-- Linearity of `diffOp q` with respect to function addition on an open set where both functions
are holomorphic. -/
theorem diffOp_add (q : ℂ[X]) {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) {z : ℂ} (hz : z ∈ U) :
    diffOp q (f + g) z = diffOp q f z + diffOp q g z := by
  rw [diffOp, diffOp, diffOp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_add (contDiffAt_of_differentiableOn hU hf hz j)
    (contDiffAt_of_differentiableOn hU hg hz j), mul_add]

/-- Scalar linearity of `diffOp q`. -/
theorem diffOp_smul (q : ℂ[X]) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    diffOp q (c • f) z = c * diffOp q f z := by
  rw [diffOp, diffOp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_const_smul_field, smul_eq_mul]; ring

/-- Additivity of `diffOp` in the polynomial symbol. -/
theorem diffOp_symbol_add (q₁ q₂ : ℂ[X]) (f : ℂ → ℂ) (z : ℂ) :
    diffOp (q₁ + q₂) f z = diffOp q₁ f z + diffOp q₂ f z := by
  set M := max (q₁ + q₂).natDegree (max q₁.natDegree q₂.natDegree)
  rw [diffOp_eq_sum_range (M := M) (le_max_left _ _),
    diffOp_eq_sum_range (M := M) ((le_max_left _ _).trans (le_max_right _ _)),
    diffOp_eq_sum_range (M := M) ((le_max_right _ _).trans (le_max_right _ _)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_add, add_mul]

/-- Scalar multiplication in the polynomial symbol of `diffOp`. -/
theorem diffOp_C_mul (c : ℂ) (q : ℂ[X]) (f : ℂ → ℂ) (z : ℂ) :
    diffOp (C c * q) f z = c * diffOp q f z := by
  rw [diffOp_eq_sum_range (M := q.natDegree) (natDegree_C_mul_le c q), diffOp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_C_mul, mul_assoc]

private lemma iteratedDeriv_add_eq (j k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    iteratedDeriv j (iteratedDeriv k f) z = iteratedDeriv (j + k) f z := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply]

private lemma iteratedDeriv_diffOp {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (k : ℕ) (q : ℂ[X]) {z : ℂ} (hz : z ∈ U) :
    iteratedDeriv k (diffOp q f) z = diffOp (X ^ k * q) f z := by
  have hfn : diffOp q f =
      fun w ↦ ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * iteratedDeriv j f w := rfl
  have hdeg : (X ^ k * q).natDegree ≤ k + q.natDegree :=
    natDegree_mul_le.trans (by rw [natDegree_X_pow])
  have hrhs : diffOp (X ^ k * q) f z =
      ∑ j ∈ Finset.range (q.natDegree + 1),
        (X ^ k * q).coeff (k + j) * iteratedDeriv (k + j) f z := by
    rw [diffOp_eq_sum_range (M := k + q.natDegree) hdeg,
      show k + q.natDegree + 1 = k + (q.natDegree + 1) by omega, Finset.sum_range_add]
    have hzero : ∑ i ∈ Finset.range k, (X ^ k * q).coeff i * iteratedDeriv i f z = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [coeff_X_pow_mul', ite_eq_right (not_le_of_gt (Finset.mem_range.mp hi)), zero_mul]
    rw [hzero, zero_add]
  rw [hrhs, hfn, iteratedDeriv_fun_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_add_eq, add_comm k j, coeff_X_pow_mul]
  · intro j _
    exact contDiffAt_const.mul
      (contDiffAt_of_differentiableOn hU (differentiableOn_iteratedDeriv hU hf j) hz k)

/-- Multiplicativity of `diffOp` in the symbol: $(q_1 q_2)(D)(f) = q_1(D)(q_2(D)(f))$ for
holomorphic functions on an open set $U$. -/
theorem diffOp_mul (q₁ q₂ : ℂ[X]) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    diffOp (q₁ * q₂) f z = diffOp q₁ (diffOp q₂ f) z := by
  induction q₁ using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [add_mul, diffOp_symbol_add, diffOp_symbol_add, ih₁, ih₂]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, diffOp_C_mul,
      (iteratedDeriv_diffOp hU hf k q₂ hz).symm, diffOp_C_mul, diffOp_X_pow]

/-- The $n$-fold iterate of the differential operator `diffOp q` on an open set $U$ equals
`diffOp (q ^ n)`. -/
theorem diffOp_iterate_eq (q : ℂ[X]) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (n : ℕ) {z : ℂ} (hz : z ∈ U) :
    ((diffOp q)^[n] f) z = diffOp (q ^ n) f z := by
  induction n generalizing z with
  | zero => simp
  | succ n ihn =>
    rw [Function.iterate_succ', Function.comp_apply]
    have heq : Set.EqOn ((diffOp q)^[n] f) (diffOp (q ^ n) f) U := fun w hw ↦ ihn hw
    rw [diffOp_congr_nhds (heq.eventuallyEq_of_mem (hU.mem_nhds hz)), pow_succ',
      diffOp_mul q (q ^ n) hU hf hz]

/-- Algebraic action of a constant-coefficient differential operator $q(D)$ on polynomials
$Q \in \mathbb{C}[X]$. -/
noncomputable def diffOpPoly (q Q : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (q.natDegree + 1), C (q.coeff j) * (Polynomial.derivative^[j] Q)

theorem diffOpPoly_def (q Q : ℂ[X]) :
    diffOpPoly q Q =
      ∑ j ∈ Finset.range (q.natDegree + 1), C (q.coeff j) * (Polynomial.derivative^[j] Q) := rfl

private lemma iteratedDeriv_eval_poly (j : ℕ) (Q : ℂ[X]) (z : ℂ) :
    iteratedDeriv j (fun w ↦ Q.eval w) z = (Polynomial.derivative^[j] Q).eval z := by
  induction j generalizing Q z with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply,
      show (deriv fun w ↦ Q.eval w) = fun w ↦ Q.derivative.eval w from
        _root_.funext (fun _ ↦ Q.deriv), ih]

/-- Evaluating `diffOpPoly q Q` at $z$ agrees with applying `diffOp q` to $w \mapsto Q(w)$. -/
theorem eval_diffOpPoly (q Q : ℂ[X]) (z : ℂ) :
    (diffOpPoly q Q).eval z = diffOp q (fun w ↦ Q.eval w) z := by
  rw [diffOpPoly, eval_finsetSum, diffOp]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [eval_mul, eval_C, iteratedDeriv_eval_poly]

/-- Multiplicativity of `diffOpPoly` in the symbol: $(q_1 q_2)(D)(Q) = q_1(D)(q_2(D)(Q))$. -/
theorem diffOpPoly_mul (q₁ q₂ Q : ℂ[X]) :
    diffOpPoly (q₁ * q₂) Q = diffOpPoly q₁ (diffOpPoly q₂ Q) := by
  refine Polynomial.funext fun z ↦ ?_
  rw [eval_diffOpPoly, eval_diffOpPoly,
    diffOp_mul q₁ q₂ isOpen_univ Q.differentiableOn (Set.mem_univ z)]
  exact diffOp_congr_nhds (Filter.Eventually.of_forall fun w ↦ (eval_diffOpPoly q₂ Q w).symm)

/-- The $n$-fold iterate of `diffOpPoly q` equals `diffOpPoly (q ^ n)`. -/
theorem diffOpPoly_iterate_eq (q Q : ℂ[X]) (n : ℕ) :
    (diffOpPoly q)^[n] Q = diffOpPoly (q ^ n) Q := by
  induction n with
  | zero => exact Polynomial.funext fun z ↦ by simp [eval_diffOpPoly]
  | succ n ih => rw [Function.iterate_succ', Function.comp_apply, ih, ← diffOpPoly_mul, pow_succ']

/-- Applying `diffOpPoly q` does not increase polynomial degree. -/
theorem natDegree_diffOpPoly_le (q Q : ℂ[X]) :
    (diffOpPoly q Q).natDegree ≤ Q.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative Q j).trans (Nat.sub_le _ _))

end DiffOp

/-! ### Rational functions and derivative numerators -/

section DerivNum

/-- Evaluation of the rational function $h(z) = A(z)/B(z)$ on $\mathbb{C}$ (using totalized field
division at poles). -/
noncomputable def ratEval (A B : ℂ[X]) (z : ℂ) : ℂ :=
  A.eval z / B.eval z

theorem ratEval_def (A B : ℂ[X]) (z : ℂ) : ratEval A B z = A.eval z / B.eval z := rfl

@[simp]
theorem ratEval_apply (A B : ℂ[X]) (z : ℂ) : ratEval A B z = A.eval z / B.eval z := rfl

/-- `ratEval A B` is complex differentiable on the complement of the zero set of $B$. -/
theorem differentiableOn_ratEval (A B : ℂ[X]) :
    DifferentiableOn ℂ (ratEval A B) {z : ℂ | B.eval z ≠ 0} :=
  A.differentiableOn.div B.differentiableOn fun _ hz ↦ hz

/-- If $A$ and $B$ are coprime and $\deg B \ge 1$, then $A \neq 0$. -/
theorem ne_zero_of_isCoprime_of_pos_natDegree {A B : ℂ[X]} (hcop : IsCoprime A B)
    (hB : 1 ≤ B.natDegree) : A ≠ 0 := by
  rintro rfl
  exact not_isUnit_of_natDegree_pos B hB (isCoprime_zero_left.mp hcop)

/-- Recursive sequence of numerator polynomials $A_k$ for the $k$-th derivative of $A/B$:
$A_0 = A$ and $A_{k+1} = A_k' B - (k + 1) A_k B'$. -/
noncomputable def derivNum (A B : ℂ[X]) : ℕ → ℂ[X]
  | 0 => A
  | k + 1 =>
    (derivNum A B k).derivative * B - ((k + 1 : ℕ) : ℂ[X]) * derivNum A B k * B.derivative

@[simp]
theorem derivNum_zero (A B : ℂ[X]) : derivNum A B 0 = A := rfl

@[simp]
theorem derivNum_succ (A B : ℂ[X]) (k : ℕ) :
    derivNum A B (k + 1) =
      (derivNum A B k).derivative * B - ((k + 1 : ℕ) : ℂ[X]) * derivNum A B k * B.derivative := rfl

private lemma hasDerivAt_poly_div_pow (P B : ℂ[X]) (k : ℕ) {z : ℂ} (hz : B.eval z ≠ 0) :
    HasDerivAt (fun w ↦ P.eval w / (B.eval w) ^ (k + 1))
      ((P.derivative * B - ((k + 1 : ℕ) : ℂ[X]) * P * B.derivative).eval z /
        (B.eval z) ^ (k + 2)) z := by
  refine ((P.hasDerivAt z).div ((B.hasDerivAt z).pow (k + 1))
    (pow_ne_zero (k + 1) hz)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.add_sub_cancel, eval_sub, eval_mul, eval_natCast]
  field_simp [hz]; ring

/-- Away from the zeros of $B$, the $k$-th derivative of $h = A/B$ equals $A_k(z) / B(z)^{k+1}$. -/
theorem iteratedDeriv_ratEval (A B : ℂ[X]) (k : ℕ) {z : ℂ} (hz : B.eval z ≠ 0) :
    iteratedDeriv k (ratEval A B) z = (derivNum A B k).eval z / (B.eval z) ^ (k + 1) := by
  induction k generalizing z with
  | zero => simp [ratEval]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {w : ℂ | B.eval w ≠ 0} := isOpen_compl_singleton.preimage B.continuous
    have heq : iteratedDeriv k (ratEval A B) =ᶠ[𝓝 z]
        fun w ↦ (derivNum A B k).eval w / (B.eval w) ^ (k + 1) := by
      filter_upwards [hopen.mem_nhds hz] with w hw using ih hw
    rw [heq.deriv_eq, (hasDerivAt_poly_div_pow (derivNum A B k) B k hz).deriv, derivNum_succ]

/-- At any zero $z_0$ of $B$, $A_k(z_0) = (-1)^k k!\, A(z_0) B'(z_0)^k$. -/
theorem derivNum_eval_of_eval_eq_zero (A B : ℂ[X]) (k : ℕ) {z₀ : ℂ} (hz₀ : B.eval z₀ = 0) :
    (derivNum A B k).eval z₀ =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) * A.eval z₀ * (B.derivative.eval z₀) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [derivNum_succ, eval_sub, eval_mul, eval_natCast, hz₀, mul_zero, zero_sub, ih,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

private lemma eval_ne_zero_of_isCoprime_of_root {A B : ℂ[X]} (hcop : IsCoprime A B) {z₀ : ℂ}
    (hz₀ : B.eval z₀ = 0) : A.eval z₀ ≠ 0 := by
  intro hA₀
  rcases hcop with ⟨u, v, huv⟩
  have h1 := congr_arg (eval z₀) huv
  simp [hA₀, hz₀] at h1

/-- If $\gcd(A, B) = 1$, $B$ is separable, and $B(z_0) = 0$, then $A_k(z_0) \neq 0$. -/
theorem derivNum_eval_ne_zero_of_root {A B : ℂ[X]} (hcop : IsCoprime A B) (hsep : B.Separable)
    (k : ℕ) {z₀ : ℂ} (hz₀ : B.eval z₀ = 0) :
    (derivNum A B k).eval z₀ ≠ 0 := by
  rw [derivNum_eval_of_eval_eq_zero A B k hz₀]
  have hB' : B.derivative.eval z₀ ≠ 0 :=
    hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) (by simpa using hz₀)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
    (eval_ne_zero_of_isCoprime_of_root hcop hz₀)) (pow_ne_zero k hB')

private lemma isCoprime_of_no_common_root {P B : ℂ[X]} (hB : B ≠ 0)
    (hroot : ∀ z₀ : ℂ, B.eval z₀ = 0 → P.eval z₀ ≠ 0) :
    IsCoprime P B := by
  refine EuclideanDomain.isCoprime_of_dvd (fun ⟨_, hB0⟩ ↦ hB hB0) fun g hgu hg0 hdvdP hdvdB ↦ ?_
  obtain ⟨z₀, hz₀⟩ := Complex.exists_root (degree_pos_of_ne_zero_of_nonunit hg0 hgu)
  exact hroot z₀ (eval_eq_zero_of_dvd_of_eval_eq_zero hdvdB hz₀)
    (eval_eq_zero_of_dvd_of_eval_eq_zero hdvdP hz₀)

/-- If $\gcd(A, B) = 1$ and $B$ is separable, then $\gcd(A_k, B) = 1$ for every $k \in \mathbb{N}$.
-/
theorem isCoprime_derivNum {A B : ℂ[X]} (hcop : IsCoprime A B) (hsep : B.Separable) (k : ℕ) :
    IsCoprime (derivNum A B k) B :=
  isCoprime_of_no_common_root hsep.ne_zero fun _ hz₀ ↦ derivNum_eval_ne_zero_of_root hcop hsep k hz₀

/-- At any zero $z_0$ of $B$, for $k \ge 1$ the derivative of $A_k$ satisfies
$A_k'(z_0) = (-1)^k \frac{(k + 1)!}{2} A(z_0) B'(z_0)^{k - 1} B''(z_0)$. -/
theorem derivative_derivNum_eval_of_eval_eq_zero (A B : ℂ[X]) {k : ℕ} (hk : 1 ≤ k) {z₀ : ℂ}
    (hz₀ : B.eval z₀ = 0) :
    (derivNum A B k).derivative.eval z₀ =
      (-1 : ℂ) ^ k * (((k + 1).factorial : ℂ) / 2) * A.eval z₀ *
        (B.derivative.eval z₀) ^ (k - 1) * B.derivative.derivative.eval z₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp only [zero_add, derivNum_succ, derivNum_zero, derivative_sub, derivative_mul,
      derivative_natCast, zero_mul, zero_add, eval_sub, eval_mul, eval_add, eval_natCast, hz₀,
      mul_zero, Nat.sub_self, pow_zero, Nat.factorial]
    ring
  | succ m ih =>
    have ih' := ih (Nat.succ_pos m)
    simp only [Nat.add_sub_cancel] at ih' ⊢
    rw [derivNum_succ]
    simp only [derivative_sub, derivative_mul, derivative_natCast, zero_mul, zero_add, eval_sub,
      eval_mul, eval_add, eval_natCast, hz₀, mul_zero]
    rw [ih', derivNum_eval_of_eval_eq_zero A B (m + 1) hz₀,
      Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1)]
    push_cast
    rw [pow_succ (-1 : ℂ) (m + 1), pow_succ (B.derivative.eval z₀) m]
    ring

/-- When $\gcd(A, B) = 1$, $B$ is monic and separable with $\deg B \ge 2$, and $k \ge 1$, the
derivative numerator $A_k$ is nonconstant ($\deg A_k \ge 1$), without any properness restriction on
$\deg A$. -/
theorem one_le_natDegree_derivNum {A B : ℂ[X]} (hcop : IsCoprime A B) (hmonic : B.Monic)
    (hsep : B.Separable) (hB : 2 ≤ B.natDegree) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ (derivNum A B k).natDegree := by
  by_contra hlt
  have hderiv0 : (derivNum A B k).derivative = 0 := derivative_eq_zero.mpr (by omega)
  have hB_dd_lc : B.derivative.derivative.leadingCoeff ≠ 0 := by
    rw [leadingCoeff_derivative, leadingCoeff_derivative, hmonic.leadingCoeff, one_mul,
      natDegree_derivative]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  have hB_dd_ne : B.derivative.derivative ≠ 0 := leadingCoeff_ne_zero.mp hB_dd_lc
  have hB_dd_deg : B.derivative.derivative.natDegree = B.natDegree - 2 := by
    rw [natDegree_derivative, natDegree_derivative]; omega
  have hcard : Fintype.card (B.rootSet ℂ) = B.natDegree :=
    card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hex_root : ∃ z₀ ∈ B.rootSet ℂ, B.derivative.derivative.eval z₀ ≠ 0 := by
    by_contra! hall
    have hsub : B.rootSet ℂ ⊆ (B.derivative.derivative.roots.toFinset : Set ℂ) := fun z₀ hz₀ ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hB_dd_ne]
      exact hall z₀ hz₀
    have hcard_le : Fintype.card (B.rootSet ℂ) ≤ B.derivative.derivative.natDegree :=
      (Set.card_le_card hsub).trans ((Fintype.card_coe _).trans_le
        ((Multiset.toFinset_card_le _).trans (card_roots' _)))
    omega
  obtain ⟨z₀, hz₀_mem, hdd_ne⟩ := hex_root
  have hz₀ : B.eval z₀ = 0 := by simpa [mem_rootSet_of_ne hsep.ne_zero] using hz₀_mem
  have hA : A.eval z₀ ≠ 0 := eval_ne_zero_of_isCoprime_of_root hcop hz₀
  have hB' : B.derivative.eval z₀ ≠ 0 :=
    hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) (by simpa using hz₀)
  have heval := derivative_derivNum_eval_of_eval_eq_zero A B hk hz₀
  rw [hderiv0, eval_zero] at heval
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num))
    (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) two_ne_zero)) hA)
    (pow_ne_zero (k - 1) hB')) hdd_ne) heval.symm

/-! ### Degree and leading coefficient of $A_k$ in the proper case -/

/-- General upper bound $\deg(A_k) \le \deg A + k(\deg B - 1)$ for all polynomials $A, B$. -/
theorem natDegree_derivNum_le (A B : ℂ[X]) (k : ℕ) :
    (derivNum A B k).natDegree ≤ A.natDegree + k * (B.natDegree - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [derivNum_succ]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · by_cases hd0 : (derivNum A B k).derivative = 0
      · simp [hd0]
      · by_cases hB0 : B = 0
        · simp [hB0]
        · rw [natDegree_mul hd0 hB0, natDegree_derivative]
          have hd_pos : 1 ≤ (derivNum A B k).natDegree :=
            Nat.pos_of_ne_zero (derivative_ne_zero.mp hd0)
          have h1 : (derivNum A B k).natDegree - 1 + B.natDegree ≤
              (derivNum A B k).natDegree + (B.natDegree - 1) := by omega
          exact h1.trans ((Nat.add_le_add_right ih _).trans_eq (by ring))
    · calc (((k + 1 : ℕ) : ℂ[X]) * derivNum A B k * B.derivative).natDegree
          ≤ (((k + 1 : ℕ) : ℂ[X]) * derivNum A B k).natDegree + B.derivative.natDegree :=
            natDegree_mul_le
        _ ≤ (derivNum A B k).natDegree + (B.natDegree - 1) := by
            rw [← C_eq_natCast]
            exact Nat.add_le_add (natDegree_C_mul_le _ _) (natDegree_derivative_le B)
        _ ≤ A.natDegree + (k + 1) * (B.natDegree - 1) :=
            (Nat.add_le_add_right ih _).trans_eq (by ring)

private lemma derivNum_proper_aux {A B : ℂ[X]} (hA : A ≠ 0) (hmonic : B.Monic)
    (hab : A.natDegree < B.natDegree) (k : ℕ) :
    derivNum A B k ≠ 0 ∧
      (derivNum A B k).natDegree = A.natDegree + k * (B.natDegree - 1) ∧
      (derivNum A B k).leadingCoeff =
        A.leadingCoeff * (descPochhammer ℂ k).eval ((A.natDegree : ℂ) - (B.natDegree : ℂ)) := by
  have hB_pos : 1 ≤ B.natDegree := by omega
  have hB_ne : B ≠ 0 := hmonic.ne_zero
  induction k with
  | zero => simp [hA]
  | succ k ih =>
    rcases ih with ⟨hk_ne, hk_deg, hk_lc⟩
    set P := derivNum A B k
    set d := A.natDegree + k * (B.natDegree - 1)
    set N := A.natDegree + (k + 1) * (B.natDegree - 1)
    have hN_eq : N = d + (B.natDegree - 1) := by dsimp [N, d]; ring
    have hsub_deg_le : (derivNum A B (k + 1)).natDegree ≤ N :=
      natDegree_derivNum_le A B (k + 1)
    have hcoeff1 : (P.derivative * B).coeff N = P.leadingCoeff * (d : ℂ) := by
      by_cases hd : d = 0
      · rw [derivative_eq_zero.mpr (hk_deg.trans hd), zero_mul, coeff_zero, hd, Nat.cast_zero,
          mul_zero]
      · have hPd_ne : P.derivative ≠ 0 := derivative_ne_zero.mpr (hk_deg ▸ hd)
        have hdeg_mul : (P.derivative * B).natDegree = N := by
          rw [natDegree_mul hPd_ne hB_ne, natDegree_derivative, hk_deg, hN_eq]; omega
        rw [← hdeg_mul, ← leadingCoeff, leadingCoeff_mul, leadingCoeff_derivative,
          hmonic.leadingCoeff, mul_one, hk_deg]
    have hcoeff2 : (((k + 1 : ℕ) : ℂ[X]) * P * B.derivative).coeff N =
        P.leadingCoeff * ((k + 1 : ℕ) : ℂ) * (B.natDegree : ℂ) := by
      have hk1_ne : (((k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hB'_ne : B.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
      have hkP_ne : ((k + 1 : ℕ) : ℂ[X]) * P ≠ 0 := by
        rw [← C_eq_natCast]; exact mul_ne_zero (C_ne_zero.mpr hk1_ne) hk_ne
      have hdeg_mul : (((k + 1 : ℕ) : ℂ[X]) * P * B.derivative).natDegree = N := by
        rw [natDegree_mul hkP_ne hB'_ne, ← C_eq_natCast, natDegree_C_mul hk1_ne, hk_deg,
          natDegree_derivative, hN_eq]
      rw [← hdeg_mul, ← leadingCoeff, leadingCoeff_mul, ← C_eq_natCast, leadingCoeff_mul,
        leadingCoeff_C, leadingCoeff_derivative, hmonic.leadingCoeff, one_mul]
      ring
    have hcoeff_top : (derivNum A B (k + 1)).coeff N =
        A.leadingCoeff *
          (descPochhammer ℂ (k + 1)).eval ((A.natDegree : ℂ) - (B.natDegree : ℂ)) := by
      rw [derivNum_succ, coeff_sub, hcoeff1, hcoeff2, hk_lc, descPochhammer_succ_eval]
      have hd_cast : (d : ℂ) = (A.natDegree : ℂ) + (k : ℂ) * ((B.natDegree : ℂ) - 1) := by
        have hsub : ((B.natDegree - 1 : ℕ) : ℂ) = (B.natDegree : ℂ) - 1 := by
          simpa using Nat.cast_sub (R := ℂ) hB_pos
        dsimp [d]; push_cast; rw [hsub]
      rw [hd_cast]; push_cast; ring
    have htop_ne : A.leadingCoeff *
        (descPochhammer ℂ (k + 1)).eval ((A.natDegree : ℂ) - (B.natDegree : ℂ)) ≠ 0 := by
      refine mul_ne_zero (leadingCoeff_ne_zero.mpr hA) ?_
      rw [show (A.natDegree : ℂ) - (B.natDegree : ℂ) = -((B.natDegree - A.natDegree : ℕ) : ℂ) by
        rw [show (B.natDegree : ℂ) = (A.natDegree : ℂ) + ((B.natDegree - A.natDegree : ℕ) : ℂ)
          from mod_cast (Nat.add_sub_of_le hab.le).symm]; ring]
      exact descPochhammer_eval_neg_nat_ne_zero (Nat.sub_pos_of_lt hab) (k + 1)
    have hcoeff_ne : (derivNum A B (k + 1)).coeff N ≠ 0 := hcoeff_top ▸ htop_ne
    have hdeg_eq : (derivNum A B (k + 1)).natDegree = N :=
      le_antisymm hsub_deg_le (le_natDegree_of_ne_zero hcoeff_ne)
    exact ⟨fun h0 ↦ hcoeff_ne (by rw [h0, coeff_zero]), hdeg_eq,
      by rw [leadingCoeff, hdeg_eq, hcoeff_top]⟩

/-- In the proper case $\deg A < \deg B$ with $A \neq 0$ and $B$ monic, every derivative numerator
$A_k$ is nonzero. -/
theorem derivNum_ne_zero_of_lt {A B : ℂ[X]} (hA : A ≠ 0) (hmonic : B.Monic)
    (hab : A.natDegree < B.natDegree) (k : ℕ) :
    derivNum A B k ≠ 0 :=
  (derivNum_proper_aux hA hmonic hab k).1

/-- In the proper case $\deg A < \deg B$ with $A \neq 0$ and $B$ monic,
$\deg(A_k) = \deg A + k(\deg B - 1)$. -/
theorem natDegree_derivNum_of_lt {A B : ℂ[X]} (hA : A ≠ 0) (hmonic : B.Monic)
    (hab : A.natDegree < B.natDegree) (k : ℕ) :
    (derivNum A B k).natDegree = A.natDegree + k * (B.natDegree - 1) :=
  (derivNum_proper_aux hA hmonic hab k).2.1

/-- In the proper case $\deg A < \deg B$ with $A \neq 0$ and $B$ monic,
$\mathrm{LC}(A_k) = \mathrm{LC}(A)\, (\deg A - \deg B)_k$. -/
theorem leadingCoeff_derivNum_of_lt {A B : ℂ[X]} (hA : A ≠ 0) (hmonic : B.Monic)
    (hab : A.natDegree < B.natDegree) (k : ℕ) :
    (derivNum A B k).leadingCoeff =
      A.leadingCoeff * (descPochhammer ℂ k).eval ((A.natDegree : ℂ) - (B.natDegree : ℂ)) :=
  (derivNum_proper_aux hA hmonic hab k).2.2

end DerivNum

/-! ### Iterate numerators of constant-coefficient differential operators -/

section IterNum

/-- Numerator polynomial $\widetilde{A}_n$ of the $n$-fold iterate $P(D)^n(A/B)$ cleared against
$B^{mn+1}$:
$\widetilde{A}_n = \sum_{k=0}^{mn} [x^k](q(x)^n)\, A_k\, B^{mn - k}$, where $m = \deg q$. -/
noncomputable def iterNum (q A B : ℂ[X]) (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (q.natDegree * n + 1),
    C ((q ^ n).coeff k) * derivNum A B k * B ^ (q.natDegree * n - k)

theorem iterNum_def (q A B : ℂ[X]) (n : ℕ) :
    iterNum q A B n =
      ∑ k ∈ Finset.range (q.natDegree * n + 1),
        C ((q ^ n).coeff k) * derivNum A B k * B ^ (q.natDegree * n - k) := rfl

/-- Away from the zeros of $B$, the $n$-fold iterate $P(D)^n(h)(z)$ equals
$\widetilde{A}_n(z) / B(z)^{mn+1}$. -/
theorem diffOp_iterate_ratEval (q A B : ℂ[X]) (n : ℕ) {z : ℂ} (hz : B.eval z ≠ 0) :
    ((diffOp q)^[n] (ratEval A B)) z =
      (iterNum q A B n).eval z / (B.eval z) ^ (q.natDegree * n + 1) := by
  have hopen : IsOpen {w : ℂ | B.eval w ≠ 0} := isOpen_compl_singleton.preimage B.continuous
  rw [diffOp_iterate_eq q hopen (differentiableOn_ratEval A B) n hz]
  have hdeg : (q ^ n).natDegree ≤ q.natDegree * n := by
    rw [mul_comm]; exact natDegree_pow_le
  rw [diffOp_eq_sum_range hdeg, iterNum, eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range, Nat.lt_add_one_iff] at hk
  rw [iteratedDeriv_ratEval A B k hz, eval_mul, eval_mul, eval_C, eval_pow,
    show (B.eval z) ^ (q.natDegree * n + 1) =
      (B.eval z) ^ (k + 1) * (B.eval z) ^ (q.natDegree * n - k) by
      rw [← pow_add]; congr 1; omega]
  field_simp [hz]

/-- When $q$ is monic and $B(z_0) = 0$, $\widetilde{A}_n(z_0) = A_{mn}(z_0)$. -/
theorem iterNum_eval_of_eval_eq_zero {q : ℂ[X]} (hq : q.Monic) (A B : ℂ[X]) (n : ℕ) {z₀ : ℂ}
    (hz₀ : B.eval z₀ = 0) :
    (iterNum q A B n).eval z₀ = (derivNum A B (q.natDegree * n)).eval z₀ := by
  rw [iterNum, eval_finsetSum, Finset.sum_eq_single (q.natDegree * n)]
  · have hdeg_pow : (q ^ n).natDegree = q.natDegree * n := by rw [hq.natDegree_pow, mul_comm]
    have hcoeff_top : (q ^ n).coeff (q.natDegree * n) = 1 := by
      rw [← hdeg_pow, ← leadingCoeff, (hq.pow n).leadingCoeff]
    simp [hcoeff_top]
  · intro k hk hne
    rw [Finset.mem_range, Nat.lt_add_one_iff] at hk
    have hpos : 0 < q.natDegree * n - k := by omega
    simp [hz₀, zero_pow hpos.ne']
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hmem

/-- If $q$ is monic, $\gcd(A, B) = 1$, and $B$ is separable, then $\gcd(\widetilde{A}_n, B) = 1$. -/
theorem isCoprime_iterNum {q A B : ℂ[X]} (hq : q.Monic) (hcop : IsCoprime A B)
    (hsep : B.Separable) (n : ℕ) :
    IsCoprime (iterNum q A B n) B := by
  refine isCoprime_of_no_common_root hsep.ne_zero fun z₀ hz₀ ↦ ?_
  rw [iterNum_eval_of_eval_eq_zero hq A B n hz₀]
  exact derivNum_eval_ne_zero_of_root hcop hsep (q.natDegree * n) hz₀

private lemma natTrailingDegree_pow_eq {q : ℂ[X]} (hq : q ≠ 0) (n : ℕ) :
    (q ^ n).natTrailingDegree = q.natTrailingDegree * n ∧
      (q ^ n).coeff (q.natTrailingDegree * n) = q.trailingCoeff ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨hdeg, hcoeff⟩
    have hdeg' : (q ^ (n + 1)).natTrailingDegree = q.natTrailingDegree * (n + 1) := by
      rw [pow_succ, natTrailingDegree_mul (pow_ne_zero n hq) hq, hdeg]; ring
    refine ⟨hdeg', ?_⟩
    have htc : (q ^ n).trailingCoeff = q.trailingCoeff ^ n := by rw [trailingCoeff, hdeg, hcoeff]
    have hmul := coeff_mul_natTrailingDegree_add_natTrailingDegree (p := q ^ n) (q := q)
    rw [hdeg, show q.natTrailingDegree * n + q.natTrailingDegree = q.natTrailingDegree * (n + 1)
      by ring, htc] at hmul
    rw [pow_succ, hmul, pow_succ]

private lemma iterNum_deg_lc_aux {q A B : ℂ[X]} (hq_ne : q ≠ 0)
    (hcop : IsCoprime A B) (hB_monic : B.Monic) (hB_deg : 1 ≤ B.natDegree)
    (hcase : q.natTrailingDegree = 0 ∨ A.natDegree < B.natDegree) (n : ℕ) :
    iterNum q A B n ≠ 0 ∧
      (iterNum q A B n).natDegree =
        A.natDegree + n * (B.natDegree * q.natDegree - q.natTrailingDegree) ∧
      (iterNum q A B n).leadingCoeff =
        q.trailingCoeff ^ n * A.leadingCoeff *
          (descPochhammer ℂ (q.natTrailingDegree * n)).eval
            ((A.natDegree : ℂ) - (B.natDegree : ℂ)) := by
  have hA_ne : A ≠ 0 := ne_zero_of_isCoprime_of_pos_natDegree hcop hB_deg
  set m := q.natDegree; set r := q.natTrailingDegree; set a := A.natDegree; set b := B.natDegree
  have hrm : r ≤ m := natTrailingDegree_le_natDegree q
  have hbm_ge_r : r ≤ b * m :=
    hrm.trans ((one_mul m).symm.trans_le (Nat.mul_le_mul_right m hB_deg))
  set k₀ := r * n
  have hk₀_le : k₀ ≤ m * n := Nat.mul_le_mul_right n hrm
  set d_n := a + n * (b * m - r)
  have hd_n_eq : d_n = a + b * (m * n) - k₀ := by
    dsimp [d_n, k₀]
    have h1 : n * (b * m - r) = n * (b * m) - n * r := Nat.mul_sub_left_distrib n (b * m) r
    have h2 : n * r ≤ n * (b * m) := Nat.mul_le_mul_left n hbm_ge_r
    have h3 : n * (b * m) = b * (m * n) := by ring
    have h4 : n * r = r * n := by ring
    omega
  obtain ⟨htrail_deg, htrail_coeff⟩ := natTrailingDegree_pow_eq hq_ne n
  have hterm_zero_lt : ∀ k < k₀,
      C ((q ^ n).coeff k) * derivNum A B k * B ^ (m * n - k) = 0 := fun k hk ↦ by
    rw [coeff_eq_zero_of_lt_natTrailingDegree (htrail_deg.symm ▸ hk)]; simp
  have hdeg_comb : ∀ k ≤ m * n, (a + k * (b - 1)) + (m * n - k) * b = a + b * (m * n) - k := by
    intro k hk
    have hb1 : k * (b - 1) = k * b - k := by rw [Nat.mul_sub_left_distrib, mul_one]
    have hmn : (m * n - k) * b = m * n * b - k * b := Nat.sub_mul (m * n) k b
    have hk_le_kb : k ≤ k * b := le_mul_of_one_le_right (Nat.zero_le k) hB_deg
    have hkb_le : k * b ≤ m * n * b := Nat.mul_le_mul_right b hk
    have hmnb : m * n * b = b * (m * n) := by ring
    omega
  have hterm_deg_le : ∀ k ≤ m * n,
      (C ((q ^ n).coeff k) * derivNum A B k * B ^ (m * n - k)).natDegree ≤
        a + b * (m * n) - k := fun k hk ↦
    calc (C ((q ^ n).coeff k) * derivNum A B k * B ^ (m * n - k)).natDegree
        ≤ (derivNum A B k).natDegree + (m * n - k) * b :=
          natDegree_mul_le.trans (Nat.add_le_add (natDegree_C_mul_le _ _)
            (by rw [hB_monic.natDegree_pow]))
      _ ≤ (a + k * (b - 1)) + (m * n - k) * b :=
          Nat.add_le_add_right (natDegree_derivNum_le A B k) _
      _ = a + b * (m * n) - k := hdeg_comb k hk
  have hk₀_coeff : (C ((q ^ n).coeff k₀) * derivNum A B k₀ * B ^ (m * n - k₀)).coeff d_n =
      q.trailingCoeff ^ n * A.leadingCoeff *
        (descPochhammer ℂ k₀).eval ((a : ℂ) - (b : ℂ)) := by
    have hck₀_ne : (q ^ n).coeff k₀ ≠ 0 :=
      htrail_coeff ▸ pow_ne_zero n (trailingCoeff_ne_zero.mpr hq_ne)
    have hBpow_monic : (B ^ (m * n - k₀)).Monic := hB_monic.pow _
    rcases hcase with hr0 | hab
    · have hk₀0 : k₀ = 0 := by simp [k₀, r, hr0]
      have hCA_ne : C ((q ^ n).coeff k₀) * derivNum A B k₀ ≠ 0 := by
        have hderiv0 : derivNum A B k₀ = A := by rw [hk₀0, derivNum_zero]
        rw [hderiv0]
        exact mul_ne_zero (C_ne_zero.mpr hck₀_ne) hA_ne
      have hdeg_eq :
          (C ((q ^ n).coeff k₀) * derivNum A B k₀ * B ^ (m * n - k₀)).natDegree = d_n := by
        rw [natDegree_mul hCA_ne hBpow_monic.ne_zero, natDegree_C_mul hck₀_ne, hk₀0,
          derivNum_zero, Nat.sub_zero, hB_monic.natDegree_pow, hd_n_eq, hk₀0, Nat.sub_zero]
        dsimp [a, b]; ring
      rw [← hdeg_eq, ← leadingCoeff, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
        hBpow_monic.leadingCoeff, mul_one, htrail_coeff]
      simp [hk₀0]
    · have hAk₀_ne : derivNum A B k₀ ≠ 0 := derivNum_ne_zero_of_lt hA_ne hB_monic hab k₀
      have hCA_ne : C ((q ^ n).coeff k₀) * derivNum A B k₀ ≠ 0 :=
        mul_ne_zero (C_ne_zero.mpr hck₀_ne) hAk₀_ne
      have hdeg_eq :
          (C ((q ^ n).coeff k₀) * derivNum A B k₀ * B ^ (m * n - k₀)).natDegree = d_n := by
        rw [natDegree_mul hCA_ne hBpow_monic.ne_zero, natDegree_C_mul hck₀_ne,
          natDegree_derivNum_of_lt hA_ne hB_monic hab k₀, hB_monic.natDegree_pow, hd_n_eq]
        exact hdeg_comb k₀ hk₀_le
      rw [← hdeg_eq, ← leadingCoeff, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
        hBpow_monic.leadingCoeff, mul_one, htrail_coeff,
        leadingCoeff_derivNum_of_lt hA_ne hB_monic hab k₀]
      ring
  have hsum_deg_le : (iterNum q A B n).natDegree ≤ d_n := by
    refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    rw [Finset.mem_range, Nat.lt_add_one_iff] at hk
    by_cases hlt : k < k₀
    · rw [hterm_zero_lt k hlt, natDegree_zero]; exact Nat.zero_le _
    · exact (hterm_deg_le k hk).trans ((Nat.sub_le_sub_left (le_of_not_gt hlt) _).trans_eq
        hd_n_eq.symm)
  have hsum_coeff : (iterNum q A B n).coeff d_n =
      q.trailingCoeff ^ n * A.leadingCoeff *
        (descPochhammer ℂ k₀).eval ((a : ℂ) - (b : ℂ)) := by
    rw [iterNum, finsetSum_coeff, Finset.sum_eq_single k₀]
    · exact hk₀_coeff
    · intro k hk hne
      rw [Finset.mem_range, Nat.lt_add_one_iff] at hk
      rcases lt_trichotomy k k₀ with hlt | rfl | hgt
      · rw [hterm_zero_lt k hlt, coeff_zero]
      · exact absurd rfl hne
      · apply coeff_eq_zero_of_natDegree_lt
        have hk_le_abmn : k ≤ a + b * (m * n) :=
          hk.trans ((one_mul _).symm.trans_le ((Nat.mul_le_mul_right _ hB_deg).trans
            (Nat.le_add_left _ _)))
        exact (hterm_deg_le k hk).trans_lt (by omega)
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀_le)) hmem
  have hlc_val_ne :
      q.trailingCoeff ^ n * A.leadingCoeff *
        (descPochhammer ℂ k₀).eval ((a : ℂ) - (b : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero n (trailingCoeff_ne_zero.mpr hq_ne))
      (leadingCoeff_ne_zero.mpr hA_ne)) ?_
    rcases hcase with hr0 | hab
    · simp [k₀, r, hr0]
    · rw [show (a : ℂ) - (b : ℂ) = -((b - a : ℕ) : ℂ) by
        rw [show (b : ℂ) = (a : ℂ) + ((b - a : ℕ) : ℂ) from
          mod_cast (Nat.add_sub_of_le hab.le).symm]; ring]
      exact descPochhammer_eval_neg_nat_ne_zero (Nat.sub_pos_of_lt hab) k₀
  have hcoeff_dn_ne : (iterNum q A B n).coeff d_n ≠ 0 := hsum_coeff ▸ hlc_val_ne
  have hdeg_final : (iterNum q A B n).natDegree = d_n :=
    le_antisymm hsum_deg_le (le_natDegree_of_ne_zero hcoeff_dn_ne)
  exact ⟨fun h0 ↦ hcoeff_dn_ne (by rw [h0, coeff_zero]), hdeg_final,
    by rw [leadingCoeff, hdeg_final, hsum_coeff]⟩

/-- When $q \neq 0$, $\gcd(A, B) = 1$, $B$ is monic of degree $\ge 1$, and either
$\mathrm{ord}_0(q) = 0$ or $\deg A < \deg B$, every iterate numerator $\widetilde{A}_n$ is nonzero.
-/
theorem iterNum_ne_zero {q A B : ℂ[X]} (hq_ne : q ≠ 0)
    (hcop : IsCoprime A B) (hB_monic : B.Monic) (hB_deg : 1 ≤ B.natDegree)
    (hcase : q.natTrailingDegree = 0 ∨ A.natDegree < B.natDegree) (n : ℕ) :
    iterNum q A B n ≠ 0 :=
  (iterNum_deg_lc_aux hq_ne hcop hB_monic hB_deg hcase n).1

/-- When $q \neq 0$, $\gcd(A, B) = 1$, $B$ is monic of degree $\ge 1$, and either
$\mathrm{ord}_0(q) = 0$ or $\deg A < \deg B$, the degree of $\widetilde{A}_n$ equals
$\deg A + n(\deg B \cdot \deg q - \mathrm{ord}_0(q))$. -/
theorem natDegree_iterNum {q A B : ℂ[X]} (hq_ne : q ≠ 0)
    (hcop : IsCoprime A B) (hB_monic : B.Monic) (hB_deg : 1 ≤ B.natDegree)
    (hcase : q.natTrailingDegree = 0 ∨ A.natDegree < B.natDegree) (n : ℕ) :
    (iterNum q A B n).natDegree =
      A.natDegree + n * (B.natDegree * q.natDegree - q.natTrailingDegree) :=
  (iterNum_deg_lc_aux hq_ne hcop hB_monic hB_deg hcase n).2.1

/-- When $q \neq 0$, $\gcd(A, B) = 1$, $B$ is monic of degree $\ge 1$, and either
$\mathrm{ord}_0(q) = 0$ or $\deg A < \deg B$, the leading coefficient of $\widetilde{A}_n$ equals
$c_r^n\, \mathrm{LC}(A)\, (\deg A - \deg B)_{rn}$, where $r = \mathrm{ord}_0(q)$ and $c_r$ is the
trailing coefficient of $q$. -/
theorem leadingCoeff_iterNum {q A B : ℂ[X]} (hq_ne : q ≠ 0)
    (hcop : IsCoprime A B) (hB_monic : B.Monic) (hB_deg : 1 ≤ B.natDegree)
    (hcase : q.natTrailingDegree = 0 ∨ A.natDegree < B.natDegree) (n : ℕ) :
    (iterNum q A B n).leadingCoeff =
      q.trailingCoeff ^ n * A.leadingCoeff *
        (descPochhammer ℂ (q.natTrailingDegree * n)).eval
          ((A.natDegree : ℂ) - (B.natDegree : ℂ)) :=
  (iterNum_deg_lc_aux hq_ne hcop hB_monic hB_deg hcase n).2.2

/-- Degenerate single-pole pure-derivative case ($b = 1$, $a = 0$, $q(x) = x^m$): when $A$ is a
nonzero constant and $B(z) = z - z_1$, the iterate numerator $\widetilde{A}_n$ is a nonzero
constant polynomial for every $n$. -/
theorem natDegree_iterNum_one_pole_X_pow {A : ℂ[X]} (hA_deg : A.natDegree = 0) (hA_ne : A ≠ 0)
    (z₁ : ℂ) (m n : ℕ) :
    (iterNum (X ^ m) A (X - C z₁) n).natDegree = 0 ∧ iterNum (X ^ m) A (X - C z₁) n ≠ 0 := by
  have hB_monic : (X - C z₁).Monic := monic_X_sub_C z₁
  have hB_deg : (X - C z₁).natDegree = 1 := natDegree_X_sub_C z₁
  have hq_ne : (X ^ m : ℂ[X]) ≠ 0 := (monic_X_pow m).ne_zero
  have hcop : IsCoprime A (X - C z₁) := by
    rw [eq_C_of_natDegree_eq_zero hA_deg] at hA_ne ⊢
    have hc_ne : A.coeff 0 ≠ 0 := fun h ↦ hA_ne (by simp [h])
    exact ⟨C (A.coeff 0)⁻¹, 0, by simp [← C_mul, inv_mul_cancel₀ hc_ne]⟩
  have hab : A.natDegree < (X - C z₁).natDegree := by omega
  refine ⟨?_, iterNum_ne_zero hq_ne hcop hB_monic (by omega) (Or.inr hab) n⟩
  rw [natDegree_iterNum hq_ne hcop hB_monic (by omega) (Or.inr hab) n, hA_deg, hB_deg,
    natDegree_X_pow, natTrailingDegree_X_pow, one_mul, Nat.sub_self, mul_zero, add_zero]

end IterNum

/-! ### Polynomial-part annihilation and exponential conjugation -/

section PolyPartAndConjugation

/-- Euclidean remainder `A %ₘ B` by a polynomial $B$ preserves coprimality with $B$. -/
theorem isCoprime_modByMonic {A B : ℂ[X]} (hcop : IsCoprime A B) :
    IsCoprime (A %ₘ B) B := by
  have heq : A = A %ₘ B + (A /ₘ B) * B := by rw [mul_comm, modByMonic_add_div A B]
  rw [heq] at hcop
  exact hcop.of_add_mul_right_left

/-- For monic $B$ with $\deg B \ge 1$, the Euclidean remainder `A %ₘ B` satisfies
$\deg(A \%_m B) < \deg B$. -/
theorem natDegree_modByMonic_lt (A : ℂ[X]) {B : ℂ[X]} (hmonic : B.Monic)
    (hB : 1 ≤ B.natDegree) :
    (A %ₘ B).natDegree < B.natDegree :=
  Polynomial.natDegree_modByMonic_lt A hmonic fun h1 ↦ by rw [h1, natDegree_one] at hB; omega

/-- If $q \neq 0$ and $\deg Q < \mathrm{ord}_0(q) \cdot n$ (in `WithBot ℕ`, covering $Q = 0$ even
when $\mathrm{ord}_0(q) \cdot n = 0$), then the $n$-fold iterate `(diffOpPoly q)^[n] Q` vanishes. -/
theorem diffOpPoly_iterate_eq_zero_of_lt {q Q : ℂ[X]} (hq : q ≠ 0) {n : ℕ}
    (hdeg : Q.degree < ((q.natTrailingDegree * n : ℕ) : WithBot ℕ)) :
    (diffOpPoly q)^[n] Q = 0 := by
  by_cases hQ : Q = 0
  · subst hQ; simp [diffOpPoly_iterate_eq, diffOpPoly]
  · rw [degree_eq_natDegree hQ, Nat.cast_lt] at hdeg
    rw [diffOpPoly_iterate_eq, diffOpPoly]
    obtain ⟨htrail, _⟩ := natTrailingDegree_pow_eq hq n
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j < q.natTrailingDegree * n
    · rw [coeff_eq_zero_of_lt_natTrailingDegree (htrail.symm ▸ hj)]; simp
    · rw [iterate_derivative_eq_zero (lt_of_lt_of_le hdeg (le_of_not_gt hj)), mul_zero]

/-- Function-level corollary of `diffOpPoly_iterate_eq_zero_of_lt`: when $q \neq 0$ and
$\deg Q < \mathrm{ord}_0(q) \cdot n$ in `WithBot ℕ`, `((diffOp q)^[n] (fun w ↦ Q.eval w)) = 0`. -/
theorem diffOp_iterate_eval_eq_zero_of_degree_lt {q Q : ℂ[X]} (hq : q ≠ 0) {n : ℕ}
    (hdeg : Q.degree < ((q.natTrailingDegree * n : ℕ) : WithBot ℕ)) :
    (diffOp q)^[n] (fun w ↦ Q.eval w) = 0 := by
  ext z
  rw [Pi.zero_apply, diffOp_iterate_eq q isOpen_univ Q.differentiableOn n (Set.mem_univ z),
    ← eval_diffOpPoly, ← diffOpPoly_iterate_eq, diffOpPoly_iterate_eq_zero_of_lt hq hdeg,
    eval_zero]

/-- `natDegree` corollary of `diffOpPoly_iterate_eq_zero_of_lt`: when $q \neq 0$ and
`Q.natDegree < q.natTrailingDegree * n`, both `(diffOpPoly q)^[n] Q = 0` and
`(diffOp q)^[n] (fun w ↦ Q.eval w) = 0`. -/
theorem diffOpPoly_iterate_eq_zero_of_natDegree_lt {q Q : ℂ[X]} (hq : q ≠ 0) {n : ℕ}
    (hdeg : Q.natDegree < q.natTrailingDegree * n) :
    (diffOpPoly q)^[n] Q = 0 ∧ (diffOp q)^[n] (fun w ↦ Q.eval w) = 0 := by
  have hdeg' : Q.degree < ((q.natTrailingDegree * n : ℕ) : WithBot ℕ) := by
    by_cases hQ : Q = 0
    · rw [hQ, degree_zero]; exact WithBot.bot_lt_coe _
    · rwa [degree_eq_natDegree hQ, Nat.cast_lt]
  exact ⟨diffOpPoly_iterate_eq_zero_of_lt hq hdeg',
    diffOp_iterate_eval_eq_zero_of_degree_lt hq hdeg'⟩

/-- Polynomial-part annihilation for rational functions: if $q \neq 0$ and
$\deg(A /_m B) < \mathrm{ord}_0(q) \cdot n$, then away from the zeros of $B$ the $n$-fold iterate
$P(D)^n(A/B)$ coincides with $P(D)^n((A \%_m B)/B)$. -/
theorem diffOp_iterate_ratEval_eq_modByMonic {q A B : ℂ[X]} (hq : q ≠ 0)
    {n : ℕ} (hdeg : (A /ₘ B).natDegree < q.natTrailingDegree * n) {z : ℂ} (hz : B.eval z ≠ 0) :
    ((diffOp q)^[n] (ratEval A B)) z = ((diffOp q)^[n] (ratEval (A %ₘ B) B)) z := by
  set U : Set ℂ := {w : ℂ | B.eval w ≠ 0}
  have hopen : IsOpen U := isOpen_compl_singleton.preimage B.continuous
  have hdecomp : Set.EqOn (ratEval A B)
      ((fun w ↦ (A /ₘ B).eval w) + ratEval (A %ₘ B) B) U := by
    intro w hw
    have hBeval : B.eval w ≠ 0 := hw
    change A.eval w / B.eval w = (A /ₘ B).eval w + (A %ₘ B).eval w / B.eval w
    have hdiv := congr_arg (eval w) (modByMonic_add_div A B)
    simp only [eval_add, eval_mul] at hdiv
    rw [← hdiv]
    field_simp [hBeval]
    ring
  rw [diffOp_iterate_eq q hopen (differentiableOn_ratEval A B) n hz,
    diffOp_iterate_eq q hopen (differentiableOn_ratEval (A %ₘ B) B) n hz,
    diffOp_congr_nhds (hdecomp.eventuallyEq_of_mem (hopen.mem_nhds hz)),
    diffOp_add (q ^ n) hopen (A /ₘ B).differentiableOn (differentiableOn_ratEval (A %ₘ B) B) hz]
  have hkill_z : diffOp (q ^ n) (fun w ↦ (A /ₘ B).eval w) z = 0 := by
    rw [← diffOp_iterate_eq q isOpen_univ (A /ₘ B).differentiableOn n (Set.mem_univ z),
      (diffOpPoly_iterate_eq_zero_of_natDegree_lt hq hdeg).2, Pi.zero_apply]
  rw [hkill_z, zero_add]

/-- Algebraic numerator identity accompanying `diffOp_iterate_ratEval_eq_modByMonic`: when $B$ is
monic, $q \neq 0$, and $\deg(A /_m B) < \mathrm{ord}_0(q) \cdot n$, the iterate numerators of $A/B$
and $(A \%_m B)/B$ are equal as polynomials. -/
theorem iterNum_eq_modByMonic {q A B : ℂ[X]} (hmonic : B.Monic) (hq : q ≠ 0) {n : ℕ}
    (hdeg : (A /ₘ B).natDegree < q.natTrailingDegree * n) :
    iterNum q A B n = iterNum q (A %ₘ B) B n := by
  by_cases hsub : (iterNum q A B n - iterNum q (A %ₘ B) B n) = 0
  · exact sub_eq_zero.mp hsub
  · exfalso
    set D := iterNum q A B n - iterNum q (A %ₘ B) B n
    have hvanish : ∀ z : ℂ, B.eval z ≠ 0 → D.eval z = 0 := fun z hz ↦ by
      have h := diffOp_iterate_ratEval_eq_modByMonic hq hdeg hz
      rw [diffOp_iterate_ratEval q A B n hz, diffOp_iterate_ratEval q (A %ₘ B) B n hz,
        div_eq_div_iff (pow_ne_zero _ hz) (pow_ne_zero _ hz)] at h
      simp [D, eval_sub, mul_right_cancel₀ (pow_ne_zero _ hz) h]
    have hprod_zero : D * B = 0 := Polynomial.funext fun z ↦ by
      by_cases hz : B.eval z = 0 <;> simp [hz, hvanish z]
    exact mul_ne_zero hsub hmonic.ne_zero hprod_zero

/-- Exponential conjugation identity for first-order shifts: on any open set $U$ where $f$ is
holomorphic, $(D + c_0)^n(f)(z) = e^{-c_0 z} D^n(w \mapsto e^{c_0 w} f(w))(z)$. -/
theorem diffOp_X_add_C_iterate (c₀ : ℂ) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (n : ℕ) {z : ℂ} (hz : z ∈ U) :
    ((diffOp (X + C c₀))^[n] f) z =
      Complex.exp (-c₀ * z) * iteratedDeriv n (fun w ↦ Complex.exp (c₀ * w) * f w) z := by
  have hexp_cancel : ∀ w : ℂ, Complex.exp (-c₀ * w) * Complex.exp (c₀ * w) = 1 := fun w ↦ by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hsingle : ∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g U → ∀ {w : ℂ}, w ∈ U →
      diffOp (X + C c₀) g w =
        Complex.exp (-c₀ * w) * deriv (fun ζ ↦ Complex.exp (c₀ * ζ) * g ζ) w := by
    intro g hg w hw
    rw [diffOp_symbol_add, diffOp_X, diffOp_C]
    have hg_at : DifferentiableAt ℂ g w := hg.differentiableAt (hU.mem_nhds hw)
    have hcexp_has : HasDerivAt (fun ζ ↦ Complex.exp (c₀ * ζ))
        (Complex.exp (c₀ * w) * c₀) w := by simpa using ((hasDerivAt_id w).const_mul c₀).cexp
    have hprod_deriv : deriv (fun ζ ↦ Complex.exp (c₀ * ζ) * g ζ) w =
        Complex.exp (c₀ * w) * c₀ * g w + Complex.exp (c₀ * w) * deriv g w :=
      (hcexp_has.mul hg_at.hasDerivAt).deriv
    rw [hprod_deriv]
    calc deriv g w + c₀ * g w
        = (Complex.exp (-c₀ * w) * Complex.exp (c₀ * w)) * (deriv g w + c₀ * g w) := by
          rw [hexp_cancel w, one_mul]
      _ = Complex.exp (-c₀ * w) *
            (Complex.exp (c₀ * w) * c₀ * g w + Complex.exp (c₀ * w) * deriv g w) := by ring
  induction n generalizing z with
  | zero =>
    simp only [Function.iterate_zero_apply, iteratedDeriv_zero, ← mul_assoc, hexp_cancel z, one_mul]
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply]
    have hiter_diff : DifferentiableOn ℂ ((diffOp (X + C c₀))^[n] f) U := by
      clear ih z hz
      induction n with
      | zero => simpa using hf
      | succ k ihk => rw [Function.iterate_succ']; exact differentiableOn_diffOp (X + C c₀) hU ihk
    rw [hsingle hiter_diff hz, iteratedDeriv_succ]
    congr 1
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hU.mem_nhds hz] with w hw
    rw [ih hw, ← mul_assoc, mul_comm (Complex.exp (c₀ * w)), hexp_cancel w, one_mul]

end PolyPartAndConjugation

/-! ### Exponential-rational derivative numerators -/

section ExpDerivNum

/-- Recursive sequence of numerator polynomials $E_n$ for the $n$-th derivative of
$f(z) = \frac{A(z)}{B(z)} e^{T(z)}$:
$E_0 = A$ and $E_{n+1} = (E_n' + E_n T') B - (n + 1) E_n B'$. -/
noncomputable def expDerivNum (A B T : ℂ[X]) : ℕ → ℂ[X]
  | 0 => A
  | n + 1 =>
    ((expDerivNum A B T n).derivative + expDerivNum A B T n * T.derivative) * B -
      ((n + 1 : ℕ) : ℂ[X]) * expDerivNum A B T n * B.derivative

@[simp]
theorem expDerivNum_zero (A B T : ℂ[X]) : expDerivNum A B T 0 = A := rfl

@[simp]
theorem expDerivNum_succ (A B T : ℂ[X]) (n : ℕ) :
    expDerivNum A B T (n + 1) =
      ((expDerivNum A B T n).derivative + expDerivNum A B T n * T.derivative) * B -
        ((n + 1 : ℕ) : ℂ[X]) * expDerivNum A B T n * B.derivative := rfl

private lemma hasDerivAt_poly_div_pow_mul_exp (P B T : ℂ[X]) (n : ℕ) {z : ℂ}
    (hz : B.eval z ≠ 0) :
    HasDerivAt (fun w ↦ P.eval w / (B.eval w) ^ (n + 1) * Complex.exp (T.eval w))
      (((P.derivative + P * T.derivative) * B - ((n + 1 : ℕ) : ℂ[X]) * P * B.derivative).eval z /
        (B.eval z) ^ (n + 2) * Complex.exp (T.eval z)) z := by
  refine ((hasDerivAt_poly_div_pow P B n hz).mul (T.hasDerivAt z).cexp).congr_deriv ?_
  simp only [eval_sub, eval_add, eval_mul, eval_natCast]
  field_simp [hz]; ring

/-- Away from the zeros of $B$, the $n$-th derivative of $(A(w)/B(w)) e^{T(w)}$ equals
$(E_n(z) / B(z)^{n+1}) e^{T(z)}$. -/
theorem iteratedDeriv_ratEval_mul_exp (A B T : ℂ[X]) (n : ℕ) {z : ℂ} (hz : B.eval z ≠ 0) :
    iteratedDeriv n (fun w ↦ ratEval A B w * Complex.exp (T.eval w)) z =
      (expDerivNum A B T n).eval z / (B.eval z) ^ (n + 1) * Complex.exp (T.eval z) := by
  induction n generalizing z with
  | zero => simp [ratEval]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {w : ℂ | B.eval w ≠ 0} := isOpen_compl_singleton.preimage B.continuous
    have heq : iteratedDeriv n (fun w ↦ ratEval A B w * Complex.exp (T.eval w)) =ᶠ[𝓝 z]
        fun w ↦ (expDerivNum A B T n).eval w / (B.eval w) ^ (n + 1) * Complex.exp (T.eval w) := by
      filter_upwards [hopen.mem_nhds hz] with w hw using ih hw
    rw [heq.deriv_eq, (hasDerivAt_poly_div_pow_mul_exp (expDerivNum A B T n) B T n hz).deriv,
      expDerivNum_succ]

private lemma expDerivNum_eval_of_eval_eq_zero (A B T : ℂ[X]) (n : ℕ) {z₀ : ℂ}
    (hz₀ : B.eval z₀ = 0) :
    (expDerivNum A B T n).eval z₀ =
      (-1 : ℂ) ^ n * (n.factorial : ℂ) * A.eval z₀ * (B.derivative.eval z₀) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [expDerivNum_succ, eval_sub, eval_mul, eval_natCast, hz₀, mul_zero, zero_sub, ih,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

/-- If $\gcd(A, B) = 1$ and $B$ is separable, then $\gcd(E_n, B) = 1$ for every $n \in \mathbb{N}$.
-/
theorem isCoprime_expDerivNum {A B : ℂ[X]} (T : ℂ[X]) (hcop : IsCoprime A B)
    (hsep : B.Separable) (n : ℕ) :
    IsCoprime (expDerivNum A B T n) B := by
  refine isCoprime_of_no_common_root hsep.ne_zero fun z₀ hz₀ ↦ ?_
  rw [expDerivNum_eval_of_eval_eq_zero A B T n hz₀]
  have hB' : B.derivative.eval z₀ ≠ 0 :=
    hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) (by simpa using hz₀)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
    (eval_ne_zero_of_isCoprime_of_root hcop hz₀)) (pow_ne_zero n hB')

private lemma expDerivNum_deg_lc_aux {A B T : ℂ[X]} (hcop : IsCoprime A B) (hmonic : B.Monic)
    (hB : 1 ≤ B.natDegree) (hT : 1 ≤ T.natDegree) (n : ℕ) :
    expDerivNum A B T n ≠ 0 ∧
      (expDerivNum A B T n).natDegree =
        A.natDegree + n * (B.natDegree + T.natDegree - 1) ∧
      (expDerivNum A B T n).leadingCoeff =
        A.leadingCoeff * ((T.natDegree : ℂ) * T.leadingCoeff) ^ n := by
  have hA_ne : A ≠ 0 := ne_zero_of_isCoprime_of_pos_natDegree hcop hB
  have hB_ne : B ≠ 0 := hmonic.ne_zero
  have hT'_ne : T.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hT'_deg : T.derivative.natDegree = T.natDegree - 1 := natDegree_derivative T
  induction n with
  | zero => simp [hA_ne]
  | succ n ih =>
    rcases ih with ⟨hn_ne, hn_deg, hn_lc⟩
    set P := expDerivNum A B T n
    set d := A.natDegree + n * (B.natDegree + T.natDegree - 1)
    set N := A.natDegree + (n + 1) * (B.natDegree + T.natDegree - 1)
    have hN_eq : N = d + (B.natDegree + T.natDegree - 1) := by dsimp [N, d]; ring
    have hPT'B_ne : P * T.derivative * B ≠ 0 := mul_ne_zero (mul_ne_zero hn_ne hT'_ne) hB_ne
    have hPT'B_deg : (P * T.derivative * B).natDegree = N := by
      rw [natDegree_mul (mul_ne_zero hn_ne hT'_ne) hB_ne, natDegree_mul hn_ne hT'_ne,
        hn_deg, hT'_deg, hN_eq]
      omega
    have hrest_deg_lt :
        (P.derivative * B - ((n + 1 : ℕ) : ℂ[X]) * P * B.derivative).natDegree < N := by
      refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · by_cases hd0 : P.derivative = 0
        · rw [hd0, zero_mul, natDegree_zero, hN_eq]; omega
        · rw [natDegree_mul hd0 hB_ne, natDegree_derivative, hn_deg, hN_eq]
          have hd_pos : 1 ≤ d := by
            rw [← hn_deg]
            exact Nat.pos_of_ne_zero (derivative_ne_zero.mp hd0)
          omega
      · calc (((n + 1 : ℕ) : ℂ[X]) * P * B.derivative).natDegree
            ≤ (((n + 1 : ℕ) : ℂ[X]) * P).natDegree + B.derivative.natDegree := natDegree_mul_le
          _ ≤ d + (B.natDegree - 1) := by
              rw [← C_eq_natCast, ← hn_deg]
              exact Nat.add_le_add (natDegree_C_mul_le _ _) (natDegree_derivative_le B)
          _ < N := by rw [hN_eq]; omega
    have hsplit : expDerivNum A B T (n + 1) =
        P * T.derivative * B +
          (P.derivative * B - ((n + 1 : ℕ) : ℂ[X]) * P * B.derivative) := by
      rw [expDerivNum_succ]; ring
    have hdeg_lt' :
        (P.derivative * B - ((n + 1 : ℕ) : ℂ[X]) * P * B.derivative).degree <
          (P * T.derivative * B).degree := by
      by_cases hr0 : P.derivative * B - ((n + 1 : ℕ) : ℂ[X]) * P * B.derivative = 0
      · rw [hr0, degree_zero, degree_eq_natDegree hPT'B_ne]; exact WithBot.bot_lt_coe _
      · rwa [degree_eq_natDegree hr0, degree_eq_natDegree hPT'B_ne, Nat.cast_lt, hPT'B_deg]
    have hdeg_eq : (expDerivNum A B T (n + 1)).natDegree = N := by
      rw [hsplit, natDegree_add_eq_left_of_degree_lt hdeg_lt', hPT'B_deg]
    have hlc_eq : (expDerivNum A B T (n + 1)).leadingCoeff =
        A.leadingCoeff * ((T.natDegree : ℂ) * T.leadingCoeff) ^ (n + 1) := by
      rw [hsplit, leadingCoeff_add_of_degree_lt' hdeg_lt', leadingCoeff_mul, leadingCoeff_mul,
        hmonic.leadingCoeff, mul_one, leadingCoeff_derivative, hn_lc, pow_succ]
      ring
    have hne : expDerivNum A B T (n + 1) ≠ 0 := by
      rw [← leadingCoeff_ne_zero, hlc_eq]
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hA_ne) (pow_ne_zero _
        (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
          (leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hT)))
    exact ⟨hne, hdeg_eq, hlc_eq⟩

/-- When $\gcd(A, B) = 1$, $B$ is monic with $\deg B \ge 1$, and $\deg T \ge 1$, every
exponential-rational derivative numerator $E_n$ is nonzero. -/
theorem expDerivNum_ne_zero {A B T : ℂ[X]} (hcop : IsCoprime A B) (hmonic : B.Monic)
    (hB : 1 ≤ B.natDegree) (hT : 1 ≤ T.natDegree) (n : ℕ) :
    expDerivNum A B T n ≠ 0 :=
  (expDerivNum_deg_lc_aux hcop hmonic hB hT n).1

/-- When $\gcd(A, B) = 1$, $B$ is monic with $\deg B \ge 1$, and $\deg T \ge 1$,
$\deg(E_n) = \deg A + n(\deg B + \deg T - 1)$. -/
theorem natDegree_expDerivNum {A B T : ℂ[X]} (hcop : IsCoprime A B) (hmonic : B.Monic)
    (hB : 1 ≤ B.natDegree) (hT : 1 ≤ T.natDegree) (n : ℕ) :
    (expDerivNum A B T n).natDegree =
      A.natDegree + n * (B.natDegree + T.natDegree - 1) :=
  (expDerivNum_deg_lc_aux hcop hmonic hB hT n).2.1

/-- When $\gcd(A, B) = 1$, $B$ is monic with $\deg B \ge 1$, and $\deg T \ge 1$,
$\mathrm{LC}(E_n) = \mathrm{LC}(A) (\deg T \cdot \mathrm{LC}(T))^n$. -/
theorem leadingCoeff_expDerivNum {A B T : ℂ[X]} (hcop : IsCoprime A B) (hmonic : B.Monic)
    (hB : 1 ≤ B.natDegree) (hT : 1 ≤ T.natDegree) (n : ℕ) :
    (expDerivNum A B T n).leadingCoeff =
      A.leadingCoeff * ((T.natDegree : ℂ) * T.leadingCoeff) ^ n :=
  (expDerivNum_deg_lc_aux hcop hmonic hB hT n).2.2

end ExpDerivNum

end Papers.arxiv_2604_05189
