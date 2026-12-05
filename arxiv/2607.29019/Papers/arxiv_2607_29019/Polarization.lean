module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Gao, Gang Quan, Scott Piersall, Qian
   Lou, Dongdong Wang, Liqiang Wang, "GoldenRetriever: Non-Interactive Homomorphic Encrypted
   Retrieval for Privacy-Preserving RAG", arXiv:2607.29019, https://arxiv.org/abs/2607.29019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2607_29019.Defs
import CslibFrontier.Foundations.Data.Polynomial.HermiteInterpolation
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GoldenRetriever: Precision-Stable Mask Polarization

Complete formalization of Section 4.4 (*Precision-Stable Mask Polarization*,
`main.tex`, lines 232–308, Eqs. (6)–(18)) of
`arXiv:2607.29019`.

## Main results

- `Papers.arxiv_2607_29019.polarizationPoly_boundary_zero`,
  `Papers.arxiv_2607_29019.polarizationPoly_boundary_one`,
  `Papers.arxiv_2607_29019.polarizationPoly_iteratedDeriv_zero`,
  `Papers.arxiv_2607_29019.polarizationPoly_iteratedDeriv_one`:
  the eight Hermite boundary constraints (Eqs. (10)–(13)).
- `Papers.arxiv_2607_29019.no_degree_le_six_polarization`,
  `Papers.arxiv_2607_29019.polarizationPoly_unique_of_natDegree_le_seven`:
  degree minimality (`deg ≥ 7`) and uniqueness of `f(x) = 35x^4 - 84x^5 + 70x^6 - 20x^7`
  (Eq. (14)), proved via `CslibFrontier.Foundations.Data.Polynomial.HermiteInterpolation`.
- `Papers.arxiv_2607_29019.smoothstepPoly_four_eq_polarizationPoly`,
  `Papers.arxiv_2607_29019.smoothstepPoly_unique`,
  `Papers.arxiv_2607_29019.smoothstepPoly_minimal_degree`:
  general order-`r` Hermite polarization family of minimal degree `2r - 1` (lines 297–306).
- `Papers.arxiv_2607_29019.polarizationPoly_taylor_isBigO`,
  `Papers.arxiv_2607_29019.polarizationPoly_error_isBigO`,
  `Papers.arxiv_2607_29019.abs_eval_polarizationPoly_sub_le`:
  Taylor expansion (Eq. (15)), quartic asymptotic error contraction `O(ε^4)` (Eq. (16)), and
  explicit non-asymptotic contraction bound.
- `Papers.arxiv_2607_29019.abs_eval_smoothstepPoly_sub_le`,
  `Papers.arxiv_2607_29019.exists_smoothstepPoly_for_vocab`:
  order-`r` error contraction and existence of a polarization degree meeting `1 / (2V)` for any
  vocabulary size `V > 0` and any input deviation `δ` with `4 δ (1 + δ) < 1`.
- `Papers.arxiv_2607_29019.eq9_decimal_discrepancy`,
  `Papers.arxiv_2607_29019.polarizationPoly_at_002_gt_typo_bound`,
  `Papers.arxiv_2607_29019.polarizationPoly_error_lt_true_tolerance`:
  formalization note on Eq. (9) (`0.5 / 60000 = 1 / 120000 ≠ 8.33 × 10^{-7}`), showing that
  under the true threshold `0.5 / 60000`, `|f(b + ε) - b| < 0.5 / 60000` holds strictly for
  all `b ∈ {0, 1}` and `|ε| ≤ 0.02`.
-/

public section

namespace Papers.arxiv_2607_29019

open Asymptotics Filter Polynomial Topology

/-! ### Analytic-Algebraic Derivative Bridge for Real Polynomials -/

/-- The `k`-th analytic iterated derivative of a real polynomial's evaluation function equals the
evaluation of its `k`-th formal polynomial derivative. -/
theorem iteratedDeriv_eval_eq (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t => p.eval t) x = (Polynomial.derivative^[k] p).eval x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hfun : iteratedDeriv k (fun t => p.eval t) =
        fun t => (Polynomial.derivative^[k] p).eval t :=
      _root_.funext ih
    rw [hfun]
    exact (Polynomial.hasDerivAt (Polynomial.derivative^[k] p) x).deriv

/-- Iterated formal derivative distributes over polynomial subtraction. -/
private theorem iterate_derivative_sub (j : ℕ) (p q : ℝ[X]) :
    Polynomial.derivative^[j] (p - q) =
      Polynomial.derivative^[j] p - Polynomial.derivative^[j] q := by
  induction j with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, derivative_sub]

/-- Formal derivative commutes with Taylor translation `p ↦ p(X + a)`. -/
private theorem taylor_derivative_comm (a : ℝ) (p : ℝ[X]) :
    Polynomial.taylor a (Polynomial.derivative p) =
      Polynomial.derivative (Polynomial.taylor a p) := by
  rw [Polynomial.taylor_apply, Polynomial.taylor_apply, Polynomial.derivative_comp]
  simp [derivative_add, derivative_X, derivative_C]

/-- Evaluating the `j`-th formal derivative at `a` equals `j! * (taylor a p).coeff j`. -/
private theorem eval_iterate_derivative_eq_factorial_mul_taylor (p : ℝ[X]) (a : ℝ) (j : ℕ) :
    (Polynomial.derivative^[j] p).eval a =
      (Nat.factorial j : ℝ) * (Polynomial.taylor a p).coeff j := by
  have h1 : ∀ m : ℕ, Polynomial.taylor a (Polynomial.derivative^[m] p) =
      Polynomial.derivative^[m] (Polynomial.taylor a p) := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, taylor_derivative_comm]
  have h2 : (Polynomial.derivative^[j] p).eval a =
      (Polynomial.taylor a (Polynomial.derivative^[j] p)).coeff 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.taylor_eval, zero_add]
  rw [h2, h1 j, Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]

/-- For any real polynomial `p`, vanishing of the first `n` iterated derivatives at `a` is
equivalent to divisibility by `(X - C a) ^ n`. -/
theorem X_sub_C_pow_dvd_iff_iteratedDeriv_eq_zero (p : ℝ[X]) (a : ℝ) (n : ℕ) :
    (X - C a) ^ n ∣ p ↔ ∀ j < n, iteratedDeriv j (fun t => p.eval t) a = 0 := by
  rw [Polynomial.X_sub_C_pow_dvd_iff_taylor_coeff]
  constructor
  · intro h j hj
    rw [iteratedDeriv_eval_eq, eval_iterate_derivative_eq_factorial_mul_taylor, h j hj, mul_zero]
  · intro h j hj
    have hdj := h j hj
    rw [iteratedDeriv_eval_eq, eval_iterate_derivative_eq_factorial_mul_taylor] at hdj
    have hfac : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    exact (mul_eq_zero.mp hdj).resolve_left hfac

/-- The pair of boundary nodes `0, 1 : ℝ` has pairwise unit differences. -/
private theorem pairwise_isUnit_zero_one :
    (({(0 : Fin 2), 1} : Finset (Fin 2)) : Set (Fin 2)).Pairwise
      fun i j => IsUnit (((fun k : Fin 2 => (k : ℝ)) i) - ((fun k : Fin 2 => (k : ℝ)) j)) := by
  intro i _ j _ hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simp [isUnit_iff_ne_zero]
  · simp [isUnit_iff_ne_zero]
  · exact (hij rfl).elim

/-! ### General Order-`r` Hermite Smoothstep Family (`main.tex`, lines 297–306) -/

/-- Exact reflection symmetry `S_r(X) + S_r(1 - X) = 1` for every `r ≥ 1`. -/
theorem smoothstepPoly_add_comp_one_sub {r : ℕ} (hr : 1 ≤ r) :
    smoothstepPoly r + (smoothstepPoly r).comp (1 - X) = 1 := by
  have hcomp : (smoothstepPoly r).comp (1 - X) =
      ∑ k ∈ Finset.Icc 0 (r - 1),
        C ((Nat.choose (2 * r - 1) k : ℕ) : ℝ) * X ^ k * (1 - X) ^ (2 * r - 1 - k) := by
    rw [smoothstepPoly_eq, Polynomial.sum_comp]
    refine Finset.sum_bij (fun k _ => 2 * r - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨2 * r - 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hsub : 2 * r - 1 - (2 * r - 1 - k) = k := by omega
      have hch : Nat.choose (2 * r - 1) (2 * r - 1 - k) = Nat.choose (2 * r - 1) k :=
        Nat.choose_symm hk.2
      simp only [mul_comp, pow_comp, C_comp, X_comp, sub_comp, one_comp, sub_sub_cancel, hsub, hch]
      ring
  rw [hcomp, smoothstepPoly_eq, add_comm]
  have hunion : Finset.Icc 0 (r - 1) ∪ Finset.Icc r (2 * r - 1) = Finset.range (2 * r) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_range]
    omega
  have hdisj : Disjoint (Finset.Icc 0 (r - 1)) (Finset.Icc r (2 * r - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Finset.mem_Icc] at hk₁ hk₂
    omega
  rw [← Finset.sum_union hdisj, hunion]
  have hbin := add_pow (X : ℝ[X]) (1 - X) (2 * r - 1)
  have h2r : 2 * r - 1 + 1 = 2 * r := by omega
  rw [add_sub_cancel, one_pow, h2r] at hbin
  conv_rhs => rw [hbin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [C_eq_natCast]
  ring

/-- Pointwise reflection symmetry `S_r(1 - x) = 1 - S_r(x)` for every `r ≥ 1`. -/
theorem eval_smoothstepPoly_one_sub {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    (smoothstepPoly r).eval (1 - x) = 1 - (smoothstepPoly r).eval x := by
  have h := congrArg (Polynomial.eval x) (smoothstepPoly_add_comp_one_sub hr)
  simp only [eval_add, eval_comp, eval_sub, eval_one, eval_X] at h
  linarith

/-- `X ^ r` divides `smoothstepPoly r`. -/
theorem X_pow_dvd_smoothstepPoly (r : ℕ) : X ^ r ∣ smoothstepPoly r := by
  rw [smoothstepPoly_eq]
  refine Finset.dvd_sum fun k hk => ?_
  simp only [Finset.mem_Icc] at hk
  have hpow : (X : ℝ[X]) ^ r ∣ X ^ k := pow_dvd_pow X hk.1
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow (C ((Nat.choose (2 * r - 1) k : ℕ) : ℝ))) _

/-- `(X - 1) ^ r` divides `1 - smoothstepPoly r` for every `r ≥ 1`. -/
theorem X_sub_one_pow_dvd_one_sub_smoothstepPoly {r : ℕ} (hr : 1 ≤ r) :
    (X - 1) ^ r ∣ 1 - smoothstepPoly r := by
  have hsymm : 1 - smoothstepPoly r = (smoothstepPoly r).comp (1 - X) :=
    (eq_sub_of_add_eq' (smoothstepPoly_add_comp_one_sub hr)).symm
  rw [hsymm]
  obtain ⟨q, hq⟩ := X_pow_dvd_smoothstepPoly r
  refine ⟨C ((-1 : ℝ) ^ r) * q.comp (1 - X), ?_⟩
  rw [hq, mul_comp, pow_comp, X_comp]
  have hneg : (1 - X : ℝ[X]) ^ r = (X - 1) ^ r * C ((-1 : ℝ) ^ r) := by
    have h1 : (1 - X : ℝ[X]) = (X - 1) * C (-1 : ℝ) := by rw [map_neg, map_one]; ring
    rw [h1, mul_pow, ← map_pow]
  rw [hneg, mul_assoc]

/-- Boundary values and vanishing derivatives of `smoothstepPoly r` at `0`. -/
theorem smoothstepPoly_iteratedDeriv_zero (r : ℕ) {j : ℕ} (hj : j < r) :
    iteratedDeriv j (fun t => (smoothstepPoly r).eval t) 0 = 0 := by
  have hdvd : (X - C (0 : ℝ)) ^ r ∣ smoothstepPoly r := by
    simpa only [map_zero, sub_zero] using X_pow_dvd_smoothstepPoly r
  exact (X_sub_C_pow_dvd_iff_iteratedDeriv_eq_zero _ 0 r).mp hdvd j hj

/-- Value of `smoothstepPoly r` at `0` for `r ≥ 1`. -/
theorem eval_smoothstepPoly_zero {r : ℕ} (hr : 1 ≤ r) : (smoothstepPoly r).eval 0 = 0 := by
  simpa using smoothstepPoly_iteratedDeriv_zero r (show 0 < r by omega)

/-- Value of `smoothstepPoly r` at `1` for `r ≥ 1`. -/
theorem eval_smoothstepPoly_one {r : ℕ} (hr : 1 ≤ r) : (smoothstepPoly r).eval 1 = 1 := by
  have h := eval_smoothstepPoly_one_sub hr 0
  rw [sub_zero, eval_smoothstepPoly_zero hr, sub_zero] at h
  exact h

/-- Vanishing derivatives of orders `1 ≤ j < r` of `smoothstepPoly r` at `1`. -/
theorem smoothstepPoly_iteratedDeriv_one {r : ℕ} (hr : 1 ≤ r) {j : ℕ} (hj0 : 1 ≤ j) (hj : j < r) :
    iteratedDeriv j (fun t => (smoothstepPoly r).eval t) 1 = 0 := by
  have hdvd : (X - C (1 : ℝ)) ^ r ∣ 1 - smoothstepPoly r := by
    simpa only [map_one] using X_sub_one_pow_dvd_one_sub_smoothstepPoly hr
  have h0 := (X_sub_C_pow_dvd_iff_iteratedDeriv_eq_zero _ 1 r).mp hdvd j hj
  rw [iteratedDeriv_eval_eq] at h0 ⊢
  have hder : Polynomial.derivative^[j] (1 - smoothstepPoly r) =
      -(Polynomial.derivative^[j] (smoothstepPoly r)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_sub, derivative_one,
      zero_sub]
    clear hj hj0 h0
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_neg]
  rw [hder, eval_neg, neg_eq_zero] at h0
  exact h0

/-- Degree upper bound `(smoothstepPoly r).natDegree ≤ 2 * r - 1`. -/
theorem smoothstepPoly_natDegree_le (r : ℕ) : (smoothstepPoly r).natDegree ≤ 2 * r - 1 := by
  rw [smoothstepPoly_eq]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk => ?_⟩
  simp only [Finset.mem_Icc, Function.comp_apply] at hk ⊢
  have h1 : (C ((Nat.choose (2 * r - 1) k : ℕ) : ℝ) * X ^ k).natDegree ≤ k :=
    (natDegree_C_mul_le _ _).trans (by simp)
  have h2 : ((1 - X : ℝ[X]) ^ (2 * r - 1 - k)).natDegree ≤ 2 * r - 1 - k := by
    refine natDegree_pow_le.trans ?_
    have h1x : (1 - X : ℝ[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_
      simp
    have := Nat.mul_le_mul_left (2 * r - 1 - k) h1x
    omega
  have := (natDegree_mul_le (p := C ((Nat.choose (2 * r - 1) k : ℕ) : ℝ) * X ^ k)
    (q := (1 - X) ^ (2 * r - 1 - k))).trans (Nat.add_le_add h1 h2)
  omega

/-- **Uniqueness of the order-`r` Hermite polarization polynomial** via
`CslibFrontier.Foundations.Data.Polynomial.HermiteInterpolation`: any polynomial `p` of degree
at most `2r - 1` satisfying `p(0) = 0`, `p(1) = 1`, and vanishing derivatives of orders
`1, …, r - 1` at `0` and `1` must equal `smoothstepPoly r`. -/
theorem smoothstepPoly_unique {r : ℕ} (hr : 1 ≤ r) {p : ℝ[X]} (hdeg : p.natDegree ≤ 2 * r - 1)
    (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 1)
    (hd0 : ∀ j, 1 ≤ j → j < r → iteratedDeriv j (fun t => p.eval t) 0 = 0)
    (hd1 : ∀ j, 1 ≤ j → j < r → iteratedDeriv j (fun t => p.eval t) 1 = 0) :
    p = smoothstepPoly r := by
  have hdvd0 : (X - C (0 : ℝ)) ^ r ∣ p - smoothstepPoly r := by
    rw [X_sub_C_pow_dvd_iff_iteratedDeriv_eq_zero]
    intro j hj
    rw [iteratedDeriv_eval_eq, iterate_derivative_sub, eval_sub, ← iteratedDeriv_eval_eq,
      ← iteratedDeriv_eval_eq, smoothstepPoly_iteratedDeriv_zero r hj, sub_zero]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa using h0
    · exact hd0 j hjpos hj
  have hdvd1 : (X - C (1 : ℝ)) ^ r ∣ p - smoothstepPoly r := by
    rw [X_sub_C_pow_dvd_iff_iteratedDeriv_eq_zero]
    intro j hj
    rw [iteratedDeriv_eval_eq, iterate_derivative_sub, eval_sub, ← iteratedDeriv_eval_eq,
      ← iteratedDeriv_eval_eq]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [h1, eval_smoothstepPoly_one hr]
    · rw [hd1 j hjpos hj, smoothstepPoly_iteratedDeriv_one hr hjpos hj, sub_self]
  have hsubdeg : (p - smoothstepPoly r).degree <
      ↑(∑ _i ∈ ({(0 : Fin 2), 1} : Finset (Fin 2)), r) := by
    have hsum : ∑ _i ∈ ({(0 : Fin 2), 1} : Finset (Fin 2)), r = 2 * r := by
      simp [two_mul]
    rw [hsum]
    refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
    have := (natDegree_sub_le p (smoothstepPoly r)).trans
      (max_le hdeg (smoothstepPoly_natDegree_le r))
    omega
  have hzero : p - smoothstepPoly r = 0 :=
    Polynomial.eq_zero_of_forall_X_sub_C_pow_dvd
      (s := ({0, 1} : Finset (Fin 2))) (t := fun k : Fin 2 => (k : ℝ)) (J := fun _ => r)
      pairwise_isUnit_zero_one hsubdeg fun i _ => by
        fin_cases i
        · simpa using hdvd0
        · simpa using hdvd1
  exact sub_eq_zero.mp hzero

/-- **Degree minimality of order-`r` Hermite polarization**: no polynomial of degree `< 2r - 1`
satisfies `p(0) = 0`, `p(1) = 1`, and vanishing derivatives of orders `1, …, r - 1` at `0` and
`1`. -/
theorem smoothstepPoly_minimal_degree {r : ℕ} (hr : 1 ≤ r) {p : ℝ[X]}
    (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 1)
    (hd0 : ∀ j, 1 ≤ j → j < r → iteratedDeriv j (fun t => p.eval t) 0 = 0)
    (hd1 : ∀ j, 1 ≤ j → j < r → iteratedDeriv j (fun t => p.eval t) 1 = 0) :
    2 * r - 1 ≤ p.natDegree := by
  by_contra hlt
  push Not at hlt
  have hdvd0 : (X - C (0 : ℝ)) ^ (r - 1) ∣ Polynomial.derivative p := by
    rw [X_sub_C_pow_dvd_iff_iteratedDeriv_eq_zero]
    intro j hj
    rw [iteratedDeriv_eval_eq, ← Function.iterate_succ_apply Polynomial.derivative,
      ← iteratedDeriv_eval_eq]
    exact hd0 (j + 1) (Nat.succ_pos j) (by omega)
  have hdvd1 : (X - C (1 : ℝ)) ^ (r - 1) ∣ Polynomial.derivative p := by
    rw [X_sub_C_pow_dvd_iff_iteratedDeriv_eq_zero]
    intro j hj
    rw [iteratedDeriv_eval_eq, ← Function.iterate_succ_apply Polynomial.derivative,
      ← iteratedDeriv_eval_eq]
    exact hd1 (j + 1) (Nat.succ_pos j) (by omega)
  have hdeg : (Polynomial.derivative p).degree <
      ↑(∑ _i ∈ ({(0 : Fin 2), 1} : Finset (Fin 2)), (r - 1)) := by
    have hsum : ∑ _i ∈ ({(0 : Fin 2), 1} : Finset (Fin 2)), (r - 1) = 2 * (r - 1) := by
      simp [two_mul]
    rw [hsum]
    rcases eq_or_ne (Polynomial.derivative p) 0 with hdp0 | hdpne
    · rw [hdp0, degree_zero]
      exact WithBot.bot_lt_coe _
    · refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
      have hnd : p.natDegree ≠ 0 := by
        intro h
        exact hdpne (Polynomial.derivative_eq_zero.mpr h)
      have hdp := natDegree_derivative_lt hnd
      omega
  have hdp_zero : Polynomial.derivative p = 0 :=
    Polynomial.eq_zero_of_forall_X_sub_C_pow_dvd
      (s := ({0, 1} : Finset (Fin 2))) (t := fun k : Fin 2 => (k : ℝ)) (J := fun _ => r - 1)
      pairwise_isUnit_zero_one hdeg fun i _ => by
        fin_cases i
        · simpa using hdvd0
        · simpa using hdvd1
  have hconst : p = C (p.coeff 0) :=
    eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hdp_zero)
  rw [hconst, eval_C] at h0 h1
  linarith

/-- Exact degree of `smoothstepPoly r` is `2 * r - 1` for every `r ≥ 1`. -/
theorem smoothstepPoly_natDegree {r : ℕ} (hr : 1 ≤ r) :
    (smoothstepPoly r).natDegree = 2 * r - 1 :=
  le_antisymm (smoothstepPoly_natDegree_le r)
    (smoothstepPoly_minimal_degree hr (eval_smoothstepPoly_zero hr) (eval_smoothstepPoly_one hr)
      (fun _ _ hj => smoothstepPoly_iteratedDeriv_zero r hj)
      (fun _ hj0 hj => smoothstepPoly_iteratedDeriv_one hr hj0 hj))

/-! ### Specialization to `r = 4`: GoldenRetriever's Degree-7 Polynomial (`main.tex`, Eq. (14)) -/

/-- The `r = 4` member of the Hermite smoothstep family equals GoldenRetriever's explicit
degree-7 polarization polynomial `f(x) = 35x^4 - 84x^5 + 70x^6 - 20x^7` (Eq. (14)). -/
theorem smoothstepPoly_four_eq_polarizationPoly : smoothstepPoly 4 = polarizationPoly := by
  rw [smoothstepPoly_eq, polarizationPoly_eq]
  have hIcc : Finset.Icc 4 (2 * 4 - 1) = Finset.Icc 4 7 := rfl
  rw [hIcc]
  simp only [Finset.sum_Icc_succ_top (by decide : 4 ≤ 7),
    Finset.sum_Icc_succ_top (by decide : 4 ≤ 6),
    Finset.sum_Icc_succ_top (by decide : 4 ≤ 5), Finset.Icc_self, Finset.sum_singleton]
  norm_num [Nat.choose]
  simp only [map_ofNat]
  ring

/-- `polarizationPoly` has degree `7` (`main.tex`, lines 271–274). -/
theorem polarizationPoly_natDegree : polarizationPoly.natDegree = 7 := by
  rw [← smoothstepPoly_four_eq_polarizationPoly]
  exact smoothstepPoly_natDegree (by omega)

/-- Boundary constraint `f(0) = 0` (Eq. (10)). -/
theorem polarizationPoly_boundary_zero : polarizationPoly.eval 0 = 0 := by
  simp [eval_polarizationPoly]

/-- Boundary constraint `f(1) = 1` (Eq. (10)). -/
theorem polarizationPoly_boundary_one : polarizationPoly.eval 1 = 1 := by
  rw [eval_polarizationPoly]
  norm_num

/-- Reflection symmetry `f(1 - x) = 1 - f(x)`. -/
theorem eval_polarizationPoly_one_sub (x : ℝ) :
    polarizationPoly.eval (1 - x) = 1 - polarizationPoly.eval x := by
  simp only [eval_polarizationPoly]
  ring

/-- Boundary flatness constraints `f'(0) = f''(0) = f'''(0) = 0` (Eqs. (11)–(13)). -/
theorem polarizationPoly_iteratedDeriv_zero {j : ℕ} (hj : j < 4) :
    iteratedDeriv j (fun t => polarizationPoly.eval t) 0 = 0 := by
  rw [← smoothstepPoly_four_eq_polarizationPoly]
  exact smoothstepPoly_iteratedDeriv_zero 4 hj

/-- Boundary flatness constraints `f'(1) = f''(1) = f'''(1) = 0` (Eqs. (11)–(13)). -/
theorem polarizationPoly_iteratedDeriv_one {j : ℕ} (hj0 : 1 ≤ j) (hj : j < 4) :
    iteratedDeriv j (fun t => polarizationPoly.eval t) 1 = 0 := by
  rw [← smoothstepPoly_four_eq_polarizationPoly]
  exact smoothstepPoly_iteratedDeriv_one (by omega) hj0 hj

/-- Explicit first derivative `f'(x) = 140 x^3 (1 - x)^3`. -/
theorem hasDerivAt_eval_polarizationPoly (x : ℝ) :
    HasDerivAt (fun t => polarizationPoly.eval t) (140 * x ^ 3 * (1 - x) ^ 3) x := by
  have hfun : (fun t => polarizationPoly.eval t) =
      fun t => 35 * t ^ 4 - 84 * t ^ 5 + 70 * t ^ 6 - 20 * t ^ 7 :=
    _root_.funext eval_polarizationPoly
  rw [hfun]
  have h4 := (hasDerivAt_pow 4 x).const_mul (35 : ℝ)
  have h5 := (hasDerivAt_pow 5 x).const_mul (84 : ℝ)
  have h6 := (hasDerivAt_pow 6 x).const_mul (70 : ℝ)
  have h7 := (hasDerivAt_pow 7 x).const_mul (20 : ℝ)
  convert ((h4.sub h5).add h6).sub h7 using 1
  ring

/-- `f'(x) = 140 x^3 (1 - x)^3` for all `x : ℝ`. -/
theorem deriv_eval_polarizationPoly (x : ℝ) :
    deriv (fun t => polarizationPoly.eval t) x = 140 * x ^ 3 * (1 - x) ^ 3 :=
  (hasDerivAt_eval_polarizationPoly x).deriv

/-- `polarizationPoly` is monotone nondecreasing on `[0, 1]`. -/
theorem monotoneOn_eval_polarizationPoly :
    MonotoneOn (fun t => polarizationPoly.eval t) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) ?_ ?_ ?_
  · exact fun x _ => (hasDerivAt_eval_polarizationPoly x).continuousAt.continuousWithinAt
  · exact fun x _ => (hasDerivAt_eval_polarizationPoly x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [deriv_eval_polarizationPoly]
    have hx0 : 0 ≤ x := le_of_lt hx.1
    have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
    positivity

/-- `polarizationPoly` maps `[0, 1]` into `[0, 1]`. -/
theorem eval_polarizationPoly_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    polarizationPoly.eval x ∈ Set.Icc 0 1 := by
  constructor
  · rw [← polarizationPoly_boundary_zero]
    exact monotoneOn_eval_polarizationPoly (Set.left_mem_Icc.mpr zero_le_one) hx hx.1
  · rw [← polarizationPoly_boundary_one]
    exact monotoneOn_eval_polarizationPoly hx (Set.right_mem_Icc.mpr zero_le_one) hx.2

/-- **Degree minimality (`main.tex`, line 271)**: the eight Hermite boundary constraints
(Eqs. (10)–(13)) cannot be satisfied by any polynomial of degree at most `6`. -/
theorem no_degree_le_six_polarization {p : ℝ[X]} (hdeg : p.natDegree ≤ 6)
    (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 1)
    (hd0 : ∀ j, 1 ≤ j → j < 4 → iteratedDeriv j (fun t => p.eval t) 0 = 0)
    (hd1 : ∀ j, 1 ≤ j → j < 4 → iteratedDeriv j (fun t => p.eval t) 1 = 0) :
    False := by
  have hge := smoothstepPoly_minimal_degree (r := 4) (by omega) h0 h1 hd0 hd1
  omega

/-- **Uniqueness of GoldenRetriever's minimal-degree polarization polynomial (`main.tex`,
lines 271–274, Eq. (14))**: `polarizationPoly` is the unique polynomial of degree at most `7`
satisfying Eqs. (10)–(13). -/
theorem polarizationPoly_unique_of_natDegree_le_seven {p : ℝ[X]} (hdeg : p.natDegree ≤ 7)
    (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 1)
    (hd0 : ∀ j, 1 ≤ j → j < 4 → iteratedDeriv j (fun t => p.eval t) 0 = 0)
    (hd1 : ∀ j, 1 ≤ j → j < 4 → iteratedDeriv j (fun t => p.eval t) 1 = 0) :
    p = polarizationPoly := by
  rw [← smoothstepPoly_four_eq_polarizationPoly]
  exact smoothstepPoly_unique (r := 4) (by omega) hdeg h0 h1 hd0 hd1

/-! ### Taylor Expansion and Quartic Error Contraction (`main.tex`, Eqs. (15)–(17)) -/

/-- Exact fourth derivative at `b = 0`: `f^{(4)}(0) / 4! = 35`. -/
theorem polarizationPoly_fourth_deriv_zero :
    iteratedDeriv 4 (fun t => polarizationPoly.eval t) 0 / (Nat.factorial 4 : ℝ) = 35 := by
  rw [iteratedDeriv_eval_eq, polarizationPoly_eq]
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, derivative_sub,
    derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
    eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  norm_num [Nat.factorial]

/-- Exact fourth derivative at `b = 1`: `f^{(4)}(1) / 4! = -35`. -/
theorem polarizationPoly_fourth_deriv_one :
    iteratedDeriv 4 (fun t => polarizationPoly.eval t) 1 / (Nat.factorial 4 : ℝ) = -35 := by
  rw [iteratedDeriv_eval_eq, polarizationPoly_eq]
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, derivative_sub,
    derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
    eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  norm_num [Nat.factorial]

/-- Exact perturbation expansion around `b = 0`. -/
theorem eval_polarizationPoly_zero_add (ε : ℝ) :
    polarizationPoly.eval (0 + ε) = 0 + 35 * ε ^ 4 - 84 * ε ^ 5 + 70 * ε ^ 6 - 20 * ε ^ 7 := by
  rw [zero_add, zero_add, eval_polarizationPoly]

/-- Exact perturbation expansion around `b = 1`. -/
theorem eval_polarizationPoly_one_add (ε : ℝ) :
    polarizationPoly.eval (1 + ε) = 1 - 35 * ε ^ 4 - 84 * ε ^ 5 - 70 * ε ^ 6 - 20 * ε ^ 7 := by
  rw [eval_polarizationPoly]
  ring

/-- **Taylor expansion (Eq. (15), `main.tex`, lines 282–283)**: for `b ∈ {0, 1}`,
`f(b + ε) = b + (f^{(4)}(b) / 4!) ε^4 + O(ε^5)` as `ε → 0`. -/
theorem polarizationPoly_taylor_isBigO {b : ℝ} (hb : b = 0 ∨ b = 1) :
    (fun ε : ℝ =>
      polarizationPoly.eval (b + ε) -
        (b + iteratedDeriv 4 (fun t => polarizationPoly.eval t) b / (Nat.factorial 4 : ℝ) *
          ε ^ 4)) =O[𝓝 0] (fun ε : ℝ => ε ^ 5) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨174, ?_⟩
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
  filter_upwards [hball] with ε hε
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  have hε1 : |ε| ≤ 1 := le_of_lt hε
  have hε2 : |ε| ^ 2 ≤ 1 := by nlinarith [abs_nonneg ε]
  rcases hb with rfl | rfl
  · rw [eval_polarizationPoly_zero_add, polarizationPoly_fourth_deriv_zero]
    have hrew : 0 + 35 * ε ^ 4 - 84 * ε ^ 5 + 70 * ε ^ 6 - 20 * ε ^ 7 - (0 + 35 * ε ^ 4) =
        ε ^ 5 * (-84 + 70 * ε - 20 * ε ^ 2) := by ring
    rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hcoeff : |-84 + 70 * ε - 20 * ε ^ 2| ≤ 174 := by
      have h1 : |(-84 + 70 * ε) + -(20 * ε ^ 2)| ≤ |-84 + 70 * ε| + |-(20 * ε ^ 2)| :=
        abs_add_le _ _
      have h2 : |-84 + 70 * ε| ≤ |-84| + |70 * ε| := abs_add_le _ _
      have h3 : |-84| = (84 : ℝ) := by norm_num
      have h4 : |70 * ε| = 70 * |ε| := by rw [abs_mul]; norm_num
      have h5 : |-(20 * ε ^ 2)| = 20 * |ε| ^ 2 := by rw [abs_neg, abs_mul, abs_pow]; norm_num
      rw [h3, h4] at h2
      rw [h5] at h1
      have heq : -84 + 70 * ε - 20 * ε ^ 2 = (-84 + 70 * ε) + -(20 * ε ^ 2) := by ring
      rw [heq]
      linarith [hε1, hε2]
    nlinarith [abs_nonneg (ε ^ 5)]
  · rw [eval_polarizationPoly_one_add, polarizationPoly_fourth_deriv_one]
    have hrew : 1 - 35 * ε ^ 4 - 84 * ε ^ 5 - 70 * ε ^ 6 - 20 * ε ^ 7 - (1 + -35 * ε ^ 4) =
        ε ^ 5 * (-84 - 70 * ε - 20 * ε ^ 2) := by ring
    rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hcoeff : |-84 - 70 * ε - 20 * ε ^ 2| ≤ 174 := by
      have h1 : |(-84 + -(70 * ε)) + -(20 * ε ^ 2)| ≤
          |-84 + -(70 * ε)| + |-(20 * ε ^ 2)| := abs_add_le _ _
      have h2 : |-84 + -(70 * ε)| ≤ |-84| + |-(70 * ε)| := abs_add_le _ _
      have h3 : |-84| = (84 : ℝ) := by norm_num
      have h4 : |-(70 * ε)| = 70 * |ε| := by rw [abs_neg, abs_mul]; norm_num
      have h5 : |-(20 * ε ^ 2)| = 20 * |ε| ^ 2 := by rw [abs_neg, abs_mul, abs_pow]; norm_num
      rw [h3, h4] at h2
      rw [h5] at h1
      have heq : -84 - 70 * ε - 20 * ε ^ 2 = (-84 + -(70 * ε)) + -(20 * ε ^ 2) := by ring
      rw [heq]
      linarith [hε1, hε2]
    nlinarith [abs_nonneg (ε ^ 5)]

/-- **Explicit non-asymptotic quartic error bound**: for `b ∈ {0, 1}` and `|ε| ≤ δ`,
`|f(b + ε) - b| ≤ 35 δ^4 + 84 δ^5 + 70 δ^6 + 20 δ^7`. -/
theorem abs_eval_polarizationPoly_sub_le {b ε δ : ℝ} (hb : b = 0 ∨ b = 1) (hε : |ε| ≤ δ) :
    |polarizationPoly.eval (b + ε) - b| ≤
      35 * δ ^ 4 + 84 * δ ^ 5 + 70 * δ ^ 6 + 20 * δ ^ 7 := by
  have hp4 : |ε| ^ 4 ≤ δ ^ 4 := pow_le_pow_left₀ (abs_nonneg ε) hε 4
  have hp5 : |ε| ^ 5 ≤ δ ^ 5 := pow_le_pow_left₀ (abs_nonneg ε) hε 5
  have hp6 : |ε| ^ 6 ≤ δ ^ 6 := pow_le_pow_left₀ (abs_nonneg ε) hε 6
  have hp7 : |ε| ^ 7 ≤ δ ^ 7 := pow_le_pow_left₀ (abs_nonneg ε) hε 7
  have ha4 : |35 * ε ^ 4| = 35 * |ε| ^ 4 := by rw [abs_mul, abs_pow]; norm_num
  have ha5 : |84 * ε ^ 5| = 84 * |ε| ^ 5 := by rw [abs_mul, abs_pow]; norm_num
  have ha6 : |70 * ε ^ 6| = 70 * |ε| ^ 6 := by rw [abs_mul, abs_pow]; norm_num
  have ha7 : |20 * ε ^ 7| = 20 * |ε| ^ 7 := by rw [abs_mul, abs_pow]; norm_num
  rcases hb with rfl | rfl
  · rw [eval_polarizationPoly_zero_add]
    have hrew : 0 + 35 * ε ^ 4 - 84 * ε ^ 5 + 70 * ε ^ 6 - 20 * ε ^ 7 - 0 =
        ((35 * ε ^ 4 + -(84 * ε ^ 5)) + 70 * ε ^ 6) + -(20 * ε ^ 7) := by ring
    rw [hrew]
    have h1 := abs_add_le ((35 * ε ^ 4 + -(84 * ε ^ 5)) + 70 * ε ^ 6) (-(20 * ε ^ 7))
    have h2 := abs_add_le (35 * ε ^ 4 + -(84 * ε ^ 5)) (70 * ε ^ 6)
    have h3 := abs_add_le (35 * ε ^ 4) (-(84 * ε ^ 5))
    rw [abs_neg, ha7] at h1
    rw [ha6] at h2
    rw [abs_neg, ha4, ha5] at h3
    linarith
  · rw [eval_polarizationPoly_one_add]
    have hrew : 1 - 35 * ε ^ 4 - 84 * ε ^ 5 - 70 * ε ^ 6 - 20 * ε ^ 7 - 1 =
        -(((35 * ε ^ 4 + 84 * ε ^ 5) + 70 * ε ^ 6) + 20 * ε ^ 7) := by ring
    rw [hrew, abs_neg]
    have h1 := abs_add_le ((35 * ε ^ 4 + 84 * ε ^ 5) + 70 * ε ^ 6) (20 * ε ^ 7)
    have h2 := abs_add_le (35 * ε ^ 4 + 84 * ε ^ 5) (70 * ε ^ 6)
    have h3 := abs_add_le (35 * ε ^ 4) (84 * ε ^ 5)
    rw [ha7] at h1
    rw [ha6] at h2
    rw [ha4, ha5] at h3
    linarith

/-- **Asymptotic quartic error contraction (Eq. (16), `main.tex`, line 288)**: for `b ∈ {0, 1}`,
`|f(b + ε) - b| = O(ε^4)` as `ε → 0`. -/
theorem polarizationPoly_error_isBigO {b : ℝ} (hb : b = 0 ∨ b = 1) :
    (fun ε : ℝ => polarizationPoly.eval (b + ε) - b) =O[𝓝 0] (fun ε : ℝ => ε ^ 4) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨209, ?_⟩
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
  filter_upwards [hball] with ε hε
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have hle := abs_eval_polarizationPoly_sub_le hb (le_refl |ε|)
  have h1 : |ε| ≤ 1 := le_of_lt hε
  have h4nn : 0 ≤ |ε| ^ 4 := pow_nonneg (abs_nonneg ε) 4
  have h5 : |ε| ^ 5 ≤ |ε| ^ 4 := by
    calc |ε| ^ 5 = |ε| ^ 4 * |ε| := pow_succ _ 4
      _ ≤ |ε| ^ 4 * 1 := mul_le_mul_of_nonneg_left h1 h4nn
      _ = |ε| ^ 4 := mul_one _
  have h6 : |ε| ^ 6 ≤ |ε| ^ 4 := by
    calc |ε| ^ 6 = |ε| ^ 5 * |ε| := pow_succ _ 5
      _ ≤ |ε| ^ 4 * 1 := mul_le_mul h5 h1 (abs_nonneg ε) h4nn
      _ = |ε| ^ 4 := mul_one _
  have h7 : |ε| ^ 7 ≤ |ε| ^ 4 := by
    calc |ε| ^ 7 = |ε| ^ 6 * |ε| := pow_succ _ 6
      _ ≤ |ε| ^ 4 * 1 := mul_le_mul h6 h1 (abs_nonneg ε) h4nn
      _ = |ε| ^ 4 := mul_one _
  linarith

/-! ### Concrete Parameters (`V = 60000`, `δ = 0.02`) and Eq. (9) Formalization Note -/

/-- Exact quartic scaling at `δ = 0.02`: `(0.02)^4 = 1.6 × 10^{-7}` (`main.tex`, Eq. (17)). -/
theorem empirical_delta_pow_four : (0.02 : ℝ) ^ 4 = 1.6e-7 := by
  norm_num

/-- **Source discrepancy witness for Eq. (9) (`main.tex`, line 255)**: for `V = 60000`,
`0.5 / V = 1 / 120000 = 8.333… × 10^{-6}`, which is ten times larger than the printed value
`8.33 × 10^{-7}` in Eq. (9). -/
theorem eq9_decimal_discrepancy :
    (0.5 : ℝ) / 60000 = 1 / 120000 ∧ (0.5 : ℝ) / 60000 ≠ 8.33e-7 ∧
      (8.33e-6 : ℝ) < (0.5 : ℝ) / 60000 := by
  norm_num

/-- **Consequence of the Eq. (9) decimal slip**: at `ε = 0.02`, `f(0.02) > 8.33 × 10^{-7}`, so
the printed decimal tolerance in Eq. (9) would not be satisfied at `δ = 0.02`. -/
theorem polarizationPoly_at_002_gt_typo_bound :
    (8.33e-7 : ℝ) < polarizationPoly.eval 0.02 := by
  rw [eval_polarizationPoly]
  norm_num

/-- **Exact precision guarantee under the true tolerance `0.5 / 60000 = 1 / 120000`**:
for every `b ∈ {0, 1}` and every `|ε| ≤ 0.02`, the degree-7 polynomial satisfies
`|f(b + ε) - b| < 0.5 / 60000` strictly (with no extra constant factor required). -/
theorem polarizationPoly_error_lt_true_tolerance {b ε : ℝ} (hb : b = 0 ∨ b = 1)
    (hε : |ε| ≤ 0.02) :
    |polarizationPoly.eval (b + ε) - b| < (0.5 : ℝ) / 60000 := by
  calc |polarizationPoly.eval (b + ε) - b|
      ≤ 35 * (0.02 : ℝ) ^ 4 + 84 * (0.02 : ℝ) ^ 5 + 70 * (0.02 : ℝ) ^ 6 + 20 * (0.02 : ℝ) ^ 7 :=
        abs_eval_polarizationPoly_sub_le hb hε
    _ < (0.5 : ℝ) / 60000 := by norm_num

/-! ### General Order-`r` Error Contraction & Arbitrary-Vocabulary Generalization -/

/-- Half-sum of odd-row binomial coefficients: `∑_{k = r}^{2r - 1} C(2r - 1, k) = 4^{r - 1}`. -/
private theorem sum_choose_upper_half {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ Finset.Icc r (2 * r - 1), Nat.choose (2 * r - 1) k = 4 ^ (r - 1) := by
  have hsym : ∑ k ∈ Finset.Icc 0 (r - 1), Nat.choose (2 * r - 1) k =
      ∑ k ∈ Finset.Icc r (2 * r - 1), Nat.choose (2 * r - 1) k := by
    refine Finset.sum_bij (fun k _ => 2 * r - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨2 * r - 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact (Nat.choose_symm (by omega)).symm
  have hunion : Finset.Icc 0 (r - 1) ∪ Finset.Icc r (2 * r - 1) = Finset.range (2 * r) := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_range]; omega
  have hdisj : Disjoint (Finset.Icc 0 (r - 1)) (Finset.Icc r (2 * r - 1)) := by
    rw [Finset.disjoint_left]; intro k hk₁ hk₂; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
  have htot : ∑ k ∈ Finset.range (2 * r), Nat.choose (2 * r - 1) k = 2 ^ (2 * r - 1) := by
    have h2r : 2 * r = (2 * r - 1) + 1 := by omega
    rw [h2r]
    exact Nat.sum_range_choose (2 * r - 1)
  rw [← hunion, Finset.sum_union hdisj, hsym, ← two_mul] at htot
  have hpow : 2 ^ (2 * r - 1) = 2 * 4 ^ (r - 1) := by
    have h1 : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
    rw [h1, pow_succ', pow_mul]
    norm_num
  omega

/-- **Explicit geometric error contraction for general order `r ≥ 1`**: for any `b ∈ {0, 1}` and
`|ε| ≤ δ`, `|S_r(b + ε) - b| ≤ δ * (4 * δ * (1 + δ)) ^ (r - 1)`. -/
theorem abs_eval_smoothstepPoly_sub_le {r : ℕ} (hr : 1 ≤ r) {b ε δ : ℝ} (hb : b = 0 ∨ b = 1)
    (hε : |ε| ≤ δ) :
    |(smoothstepPoly r).eval (b + ε) - b| ≤ δ * (4 * δ * (1 + δ)) ^ (r - 1) := by
  have hδ0 : 0 ≤ δ := (abs_nonneg ε).trans hε
  suffices hzero : ∀ η : ℝ, |η| ≤ δ →
      |(smoothstepPoly r).eval η| ≤ δ * (4 * δ * (1 + δ)) ^ (r - 1) by
    rcases hb with rfl | rfl
    · simpa using hzero ε hε
    · have h1 : (smoothstepPoly r).eval (1 + ε) - 1 = -((smoothstepPoly r).eval (-ε)) := by
        have h := eval_smoothstepPoly_one_sub hr (-ε)
        rw [sub_neg_eq_add] at h
        linarith
      rw [h1, abs_neg]
      exact hzero (-ε) (by simpa using hε)
  intro η hη
  rw [eval_smoothstepPoly]
  calc |∑ k ∈ Finset.Icc r (2 * r - 1),
          ((Nat.choose (2 * r - 1) k : ℕ) : ℝ) * η ^ k * (1 - η) ^ (2 * r - 1 - k)|
      ≤ ∑ k ∈ Finset.Icc r (2 * r - 1),
          |((Nat.choose (2 * r - 1) k : ℕ) : ℝ) * η ^ k * (1 - η) ^ (2 * r - 1 - k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc r (2 * r - 1),
          ((Nat.choose (2 * r - 1) k : ℕ) : ℝ) * (δ ^ r * (1 + δ) ^ (r - 1)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        rw [abs_mul, abs_mul, abs_pow, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg (Nat.choose (2 * r - 1) k)), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h1η : |1 - η| ≤ 1 + δ := by
          calc |1 - η| = |1 + -η| := by ring_nf
            _ ≤ |1| + |-η| := abs_add_le _ _
            _ = 1 + |η| := by rw [abs_one, abs_neg]
            _ ≤ 1 + δ := by linarith
        have hpow1 : |η| ^ k ≤ δ ^ k := pow_le_pow_left₀ (abs_nonneg η) hη k
        have hpow2 : |1 - η| ^ (2 * r - 1 - k) ≤ (1 + δ) ^ (2 * r - 1 - k) :=
          pow_le_pow_left₀ (abs_nonneg _) h1η _
        have hmul : |η| ^ k * |1 - η| ^ (2 * r - 1 - k) ≤ δ ^ k * (1 + δ) ^ (2 * r - 1 - k) :=
          mul_le_mul hpow1 hpow2 (pow_nonneg (abs_nonneg _) _) (pow_nonneg hδ0 _)
        have hsplit : δ ^ k = δ ^ r * δ ^ (k - r) := by
          rw [← pow_add, Nat.add_sub_of_le hk.1]
        have hstep : δ ^ (k - r) ≤ (1 + δ) ^ (k - r) :=
          pow_le_pow_left₀ hδ0 (by linarith) _
        have hexp : (k - r) + (2 * r - 1 - k) = r - 1 := by omega
        calc |η| ^ k * |1 - η| ^ (2 * r - 1 - k)
            ≤ δ ^ r * δ ^ (k - r) * (1 + δ) ^ (2 * r - 1 - k) := by rwa [← hsplit]
          _ ≤ δ ^ r * (1 + δ) ^ (k - r) * (1 + δ) ^ (2 * r - 1 - k) := by
              gcongr
          _ = δ ^ r * (1 + δ) ^ (r - 1) := by
              rw [mul_assoc, ← pow_add, hexp]
    _ = ((∑ k ∈ Finset.Icc r (2 * r - 1), Nat.choose (2 * r - 1) k : ℕ) : ℝ) *
          (δ ^ r * (1 + δ) ^ (r - 1)) := by
        rw [← Finset.sum_mul, Nat.cast_sum]
    _ = δ * (4 * δ * (1 + δ)) ^ (r - 1) := by
        rw [sum_choose_upper_half hr, Nat.cast_pow, Nat.cast_ofNat]
        have hr1 : δ ^ r = δ * δ ^ (r - 1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
        rw [hr1, mul_pow, mul_pow]
        ring

/-- **Arbitrary-vocabulary generalization (`main.tex`, Section 4.4, lines 297–306)**:
for any vocabulary bound `V > 0` and any input mask deviation `δ ≥ 0` satisfying
`4 * δ * (1 + δ) < 1` (e.g., any `δ ≤ 0.2`, including the empirical `δ = 0.02`), there exists
a flatness order `r ≥ 1` (polynomial degree `2r - 1`) such that `smoothstepPoly r` contracts
mask error strictly below `1 / (2V)`. -/
theorem exists_smoothstepPoly_for_vocab {V δ : ℝ} (hV : 0 < V) (hδ0 : 0 ≤ δ)
    (hδ : 4 * δ * (1 + δ) < 1) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ b : ℝ, (b = 0 ∨ b = 1) → ∀ ε : ℝ, |ε| ≤ δ →
      |(smoothstepPoly r).eval (b + ε) - b| < 1 / (2 * V) := by
  have hq0 : 0 ≤ 4 * δ * (1 + δ) := by positivity
  have hlim : Tendsto (fun n : ℕ => δ * (4 * δ * (1 + δ)) ^ n) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hδ
    simpa only [mul_zero] using hpow.const_mul δ
  have hpos : 0 < 1 / (2 * V) := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, δ * (4 * δ * (1 + δ)) ^ n < 1 / (2 * V) :=
    (tendsto_order.mp hlim).2 _ hpos
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N + 1, Nat.succ_pos N, fun b hb ε hε => ?_⟩
  exact (abs_eval_smoothstepPoly_sub_le (Nat.succ_pos N) hb hε).trans_lt (by
    simpa using hN N le_rfl)

end Papers.arxiv_2607_29019
