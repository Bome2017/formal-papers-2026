module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "The transcendence of
   $\mathrm{e}$ via formal power series", arXiv:2601.01019, https://arxiv.org/abs/2601.01019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Hilbert Auxiliary Polynomial and Transcendence of $\mathrm{e}$

This module formalizes Hilbert's auxiliary polynomial
$p_r(x) = x^r ((x - 1)(x - 2) \cdots (x - n))^{r + 1} \in \mathbb{Z}[x]$,
its Taylor expansions at $j \in \{0, 1, \dots, n\}$, degree and coefficient bounds, the shared
factorial-divisible integer sum $B_r$, general transcendence bridges reducing transcendence of
$\mathrm{e}$ over $\mathbb{Z}$ and $\mathbb{Q}$ (in $\mathbb{R}$ and $\mathbb{C}$) to nonzero
integer exponential relations with nonzero constant term, and Hilbert's classical analytic proof
of the transcendence of $\mathrm{e}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_01019.hilbertPoly`: Hilbert's auxiliary integer polynomial $p_r(x)$.
* `Papers.arxiv_2601_01019.hilbertPoly_def`: defining equation of `hilbertPoly`.
* `Papers.arxiv_2601_01019.eval_hilbertPoly`: evaluation of `hilbertPoly` in $\mathbb{Z}$.
* `Papers.arxiv_2601_01019.aeval_hilbertPoly`: evaluation of `hilbertPoly` in any commutative
  ring.
* `Papers.arxiv_2601_01019.hilbertPoly_coeff_lt`: vanishing of coefficients of `hilbertPoly`
  below degree $r$.
* `Papers.arxiv_2601_01019.hilbertPoly_coeff_self`: exact formula for the degree-$r$ coefficient
  of `hilbertPoly`.
* `Papers.arxiv_2601_01019.X_pow_succ_dvd_taylor_hilbertPoly`: divisibility of the Taylor shift
  at $1 \le j \le n$ by $X^{r + 1}$.
* `Papers.arxiv_2601_01019.coeff_taylor_hilbertPoly_lt`: vanishing of coefficients of the
  Taylor shift at $1 \le j \le n$ below degree $r + 1$.
* `Papers.arxiv_2601_01019.natDegree_hilbertPoly_le`: upper bound $(n + 1)(r + 1)$ on the degree
  of `hilbertPoly`.
* `Papers.arxiv_2601_01019.natDegree_taylor_hilbertPoly_le`: upper bound $(n + 1)(r + 1)$ on
  the degree of the Taylor shift of `hilbertPoly`.
* `Papers.arxiv_2601_01019.exists_coeff_bound_hilbertPoly`: exponential coefficient bound
  $L^{r + 1}$ depending only on $n$.
* `Papers.arxiv_2601_01019.hilbertB`: integer combination $B_r$ formed from the Taylor
  coefficients of `hilbertPoly`.
* `Papers.arxiv_2601_01019.hilbertB_def`: defining equation of `hilbertB`.
* `Papers.arxiv_2601_01019.factorial_dvd_hilbertB`: divisibility $r! \mid B_r$.
* `Papers.arxiv_2601_01019.exists_hilbertB_ne_zero`: existence of arbitrarily large $r > 0$
  with $B_r \ne 0$ and $r! \le |B_r|$.
* `Papers.arxiv_2601_01019.exists_nonzero_const_exp_relation_of_not_transcendental`: extracts an
  integer relation $\sum_{j=0}^n a_j \mathrm{e}^j = 0$ with $n > 0$ and $a_0 \ne 0$ from
  algebraicity of $\mathrm{e}$.
* `Papers.arxiv_2601_01019.transcendental_exp_one_of_forall_relation_ne_zero`: deduces
  transcendence of $\mathrm{e}$ over $\mathbb{Z}$ and $\mathbb{Q}$ in $\mathbb{R}$ and $\mathbb{C}$
  from nonvanishing of integer exponential relations with nonzero constant term.
* `Papers.arxiv_2601_01019.integral_Ioi_pow_mul_exp_neg`: Euler's improper integral identity
  $\int_0^{+\infty} x^s \mathrm{e}^{-x} \,\mathrm{d}x = s!$.
* `Papers.arxiv_2601_01019.integral_Ioi_poly_mul_exp_neg`: generalized Euler integral identity
  $\int_0^{+\infty} q(x) \mathrm{e}^{-x} \,\mathrm{d}x = \sum_{s=0}^{\deg q} q_s \cdot s!$ for
  $q \in \mathbb{Z}[x]$.
* `Papers.arxiv_2601_01019.hilbert_exp_relation_ne_zero`: nonvanishing of
  $\sum_{j=0}^n a_j \mathrm{e}^j$ for $n > 0$ and $a_0 \ne 0$ via Hilbert's analytic integral
  splitting.
* `Papers.arxiv_2601_01019.hilbert_transcendental_exp_one`: transcendence of $\mathrm{e}$ over
  $\mathbb{Z}$ and $\mathbb{Q}$ via Hilbert's proof.

## Source correspondence

`SFtwoP.tex` (`arXiv:2601.01019v8`):

- Section 1 (, lines 49–155): `integral_Ioi_pow_mul_exp_neg`,
  `Papers.arxiv_2601_01019.integral_Ioi_poly_mul_exp_neg`, `hilbert_exp_relation_ne_zero`,
  `hilbert_transcendental_exp_one`, and the classical analytic proof structure.
- Section 3 (lines 955–1022; shared auxiliary polynomial $p_r(x)$ and degree/coefficient bounds):
  `hilbertPoly`, `hilbertPoly_def`, `eval_hilbertPoly`, `aeval_hilbertPoly`,
  `hilbertPoly_coeff_lt`, `hilbertPoly_coeff_self`, `X_pow_succ_dvd_taylor_hilbertPoly`,
  `coeff_taylor_hilbertPoly_lt`, `natDegree_hilbertPoly_le`, `natDegree_taylor_hilbertPoly_le`,
  `exists_coeff_bound_hilbertPoly`, `hilbertB`, `hilbertB_def`, `factorial_dvd_hilbertB`,
  `exists_hilbertB_ne_zero`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_01019

open MeasureTheory Polynomial
open scoped Nat

/-! ### Shared Hilbert Auxiliary Polynomial -/

/-- Hilbert's auxiliary integer polynomial $p_r(x) = x^r \prod_{j=1}^n (x - j)^{r + 1}$. -/
noncomputable def hilbertPoly (n r : ℕ) : ℤ[X] :=
  X ^ r * (∏ j ∈ Finset.Icc 1 n, (X - C (j : ℤ))) ^ (r + 1)

/-- Defining equation of `hilbertPoly`. -/
theorem hilbertPoly_def (n r : ℕ) :
    hilbertPoly n r = X ^ r * (∏ j ∈ Finset.Icc 1 n, (X - C (j : ℤ))) ^ (r + 1) :=
  rfl

/-- Evaluation of `hilbertPoly` at an integer. -/
@[simp]
theorem eval_hilbertPoly (n r : ℕ) (x : ℤ) :
    (hilbertPoly n r).eval x =
      x ^ r * (∏ j ∈ Finset.Icc 1 n, (x - (j : ℤ))) ^ (r + 1) := by
  simp [hilbertPoly, eval_prod]

/-- Evaluation of `hilbertPoly` in any commutative ring via `Polynomial.aeval`. -/
@[simp]
theorem aeval_hilbertPoly {R : Type*} [CommRing R] (n r : ℕ) (x : R) :
    Polynomial.aeval x (hilbertPoly n r) =
      x ^ r * (∏ j ∈ Finset.Icc 1 n, (x - (j : R))) ^ (r + 1) := by
  simp [hilbertPoly, map_prod]

/-- Every coefficient of `hilbertPoly n r` of index strictly less than `r` vanishes. -/
theorem hilbertPoly_coeff_lt {n r k : ℕ} (hk : k < r) :
    (hilbertPoly n r).coeff k = 0 := by
  rw [hilbertPoly]
  exact Polynomial.X_pow_dvd_iff.mp (dvd_mul_right _ _) k hk

/-- The coefficient of $X^r$ in `hilbertPoly n r` equals $(-1)^{n(r+1)} (n!)^{r+1}$. -/
theorem hilbertPoly_coeff_self (n r : ℕ) :
    (hilbertPoly n r).coeff r = (-1 : ℤ) ^ (n * (r + 1)) * (n ! : ℤ) ^ (r + 1) := by
  let Q : ℤ[X] := (∏ j ∈ Finset.Icc 1 n, (X - C (j : ℤ))) ^ (r + 1)
  have hcoeff : (hilbertPoly n r).coeff r = Q.coeff 0 := by
    rw [hilbertPoly]
    simpa only [zero_add] using Polynomial.coeff_X_pow_mul Q r 0
  rw [hcoeff, Polynomial.coeff_zero_eq_eval_zero]
  simp only [Q, eval_pow, eval_prod, eval_sub, eval_X, eval_C, zero_sub]
  have hprod : (∏ j ∈ Finset.Icc 1 n, -(j : ℤ)) = (-1 : ℤ) ^ n * (n ! : ℤ) := by
    rw [Finset.prod_neg, Nat.card_Icc, Nat.add_sub_cancel]
    congr 1
    rw [← Nat.cast_prod, ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
      Finset.prod_Ico_id_eq_factorial]
  rw [hprod, mul_pow, ← pow_mul]

/-- For $1 \le j \le n$, $X^{r + 1}$ divides the Taylor shift `Polynomial.taylor (j : ℤ)` of
`hilbertPoly n r`. -/
theorem X_pow_succ_dvd_taylor_hilbertPoly {n r j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    X ^ (r + 1) ∣ Polynomial.taylor (j : ℤ) (hilbertPoly n r) := by
  have hj_mem : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hj1, hjn⟩
  have hprod :
      Polynomial.taylor (j : ℤ) (∏ i ∈ Finset.Icc 1 n, (X - C (i : ℤ))) =
        X * ∏ i ∈ (Finset.Icc 1 n).erase j, (X + C (j : ℤ) - C (i : ℤ)) := by
    change (Polynomial.taylorAlgHom (j : ℤ)) (∏ i ∈ Finset.Icc 1 n, (X - C (i : ℤ))) = _
    rw [map_prod, ← Finset.mul_prod_erase (Finset.Icc 1 n) _ hj_mem]
    simp only [map_sub, Polynomial.taylorAlgHom_apply, Polynomial.taylor_X, Polynomial.taylor_C,
      add_sub_cancel_right]
  rw [hilbertPoly, Polynomial.taylor_mul, Polynomial.taylor_pow (j : ℤ) _ (r + 1), hprod, mul_pow]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- For $1 \le j \le n$ and $k < r + 1$, the $k$-th coefficient of the Taylor shift of
`hilbertPoly n r` at $j$ vanishes. -/
theorem coeff_taylor_hilbertPoly_lt {n r j k : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (hk : k < r + 1) :
    (Polynomial.taylor (j : ℤ) (hilbertPoly n r)).coeff k = 0 :=
  Polynomial.X_pow_dvd_iff.mp (X_pow_succ_dvd_taylor_hilbertPoly hj1 hjn) k hk

/-- The degree of `hilbertPoly n r` is at most $(n + 1)(r + 1)$. -/
theorem natDegree_hilbertPoly_le (n r : ℕ) :
    (hilbertPoly n r).natDegree ≤ (n + 1) * (r + 1) := by
  rw [hilbertPoly]
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (X ^ r : ℤ[X]).natDegree ≤ r := Polynomial.natDegree_X_pow_le r
  have hsum_deg : ∑ j ∈ Finset.Icc 1 n, (X - C (j : ℤ)).natDegree ≤ n := by
    have hle : ∀ j ∈ Finset.Icc 1 n, (X - C (j : ℤ)).natDegree ≤ 1 :=
      fun j _ ↦ (Polynomial.natDegree_X_sub_C (j : ℤ)).le
    exact (Finset.sum_le_sum hle).trans (by simp)
  have h2 : ((∏ j ∈ Finset.Icc 1 n, (X - C (j : ℤ))) ^ (r + 1)).natDegree ≤ (r + 1) * n := by
    refine Polynomial.natDegree_pow_le.trans ?_
    exact Nat.mul_le_mul_left (r + 1) ((Polynomial.natDegree_prod_le _ _).trans hsum_deg)
  calc
    (X ^ r : ℤ[X]).natDegree +
        ((∏ j ∈ Finset.Icc 1 n, (X - C (j : ℤ))) ^ (r + 1)).natDegree
        ≤ r + (r + 1) * n := Nat.add_le_add h1 h2
    _ ≤ (r + 1) + (r + 1) * n := Nat.add_le_add_right (Nat.le_succ r) _
    _ = (n + 1) * (r + 1) := by ring

/-- The degree of the Taylor shift `Polynomial.taylor (j : ℤ) (hilbertPoly n r)` is at most
$(n + 1)(r + 1)$. -/
theorem natDegree_taylor_hilbertPoly_le (n r j : ℕ) :
    (Polynomial.taylor (j : ℤ) (hilbertPoly n r)).natDegree ≤ (n + 1) * (r + 1) := by
  rw [Polynomial.natDegree_taylor]
  exact natDegree_hilbertPoly_le n r

private def coeffL1Norm (p : ℤ[X]) : ℕ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).natAbs

private lemma coeffL1Norm_eq_sum_range {p : ℤ[X]} {N : ℕ} (hN : p.natDegree < N) :
    coeffL1Norm p = ∑ i ∈ Finset.range N, (p.coeff i).natAbs := by
  rw [coeffL1Norm]
  refine Finset.sum_subset (Finset.range_mono hN) fun i _ hi2 ↦ ?_
  rw [Finset.mem_range, not_lt] at hi2
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi2, Int.natAbs_zero]

private lemma natAbs_coeff_le_coeffL1Norm (p : ℤ[X]) (k : ℕ) :
    (p.coeff k).natAbs ≤ coeffL1Norm p := by
  by_cases hk : k < p.natDegree + 1
  · rw [coeffL1Norm]
    have hmem : k ∈ Finset.range (p.natDegree + 1) := Finset.mem_range.mpr hk
    exact Finset.single_le_sum (f := fun i ↦ (p.coeff i).natAbs) (fun _ _ ↦ Nat.zero_le _) hmem
  · rw [not_lt] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, Int.natAbs_zero]
    exact Nat.zero_le _

private lemma coeffL1Norm_mul_le (p q : ℤ[X]) :
    coeffL1Norm (p * q) ≤ coeffL1Norm p * coeffL1Norm q := by
  let N := p.natDegree + q.natDegree + 1
  have hpq : (p * q).natDegree < N := Nat.lt_succ_of_le Polynomial.natDegree_mul_le
  have hp : p.natDegree < N := by omega
  have hq : q.natDegree < N := by omega
  rw [coeffL1Norm_eq_sum_range hpq, coeffL1Norm_eq_sum_range hp, coeffL1Norm_eq_sum_range hq]
  calc
    ∑ k ∈ Finset.range N, ((p * q).coeff k).natAbs
        ≤ ∑ k ∈ Finset.range N,
            ∑ ij ∈ Finset.antidiagonal k, (p.coeff ij.1).natAbs * (q.coeff ij.2).natAbs := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Polynomial.coeff_mul]
          refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun ij _ ↦ ?_)
          rw [Int.natAbs_mul]
    _ = ∑ ij ∈ (Finset.range N).biUnion Finset.antidiagonal,
          (p.coeff ij.1).natAbs * (q.coeff ij.2).natAbs := by
          refine (Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ ?_).symm
          rw [Function.onFun, Finset.disjoint_left]
          intro ij hij1 hij2
          rw [Finset.mem_antidiagonal] at hij1 hij2
          exact hne (hij1.symm.trans hij2)
    _ ≤ ∑ ij ∈ Finset.range N ×ˢ Finset.range N,
          (p.coeff ij.1).natAbs * (q.coeff ij.2).natAbs := by
          refine Finset.sum_le_sum_of_subset fun ij hij ↦ ?_
          rw [Finset.mem_biUnion] at hij
          obtain ⟨k, hk, hmem⟩ := hij
          rw [Finset.mem_range] at hk
          rw [Finset.mem_antidiagonal] at hmem
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          omega
    _ = (∑ i ∈ Finset.range N, (p.coeff i).natAbs) *
          (∑ j ∈ Finset.range N, (q.coeff j).natAbs) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]

private lemma coeffL1Norm_pow_le (p : ℤ[X]) (m : ℕ) :
    coeffL1Norm (p ^ m) ≤ coeffL1Norm p ^ m := by
  induction m with
  | zero => simp [coeffL1Norm]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (coeffL1Norm_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

private lemma coeffL1Norm_X_pow (r : ℕ) :
    coeffL1Norm (X ^ r : ℤ[X]) = 1 := by
  rw [coeffL1Norm, Polynomial.natDegree_X_pow]
  have hsum : (∑ i ∈ Finset.range (r + 1), ((X ^ r : ℤ[X]).coeff i).natAbs) =
      ∑ i ∈ Finset.range (r + 1), if i = r then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coeff_X_pow]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- For each $n \in \mathbb{N}$, there exists a positive integer $L$ such that every coefficient of
`hilbertPoly n r` has absolute value at most $L^{r + 1}$ for all $r \in \mathbb{N}$. -/
theorem exists_coeff_bound_hilbertPoly (n : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ r k : ℕ, |(hilbertPoly n r).coeff k| ≤ (L : ℤ) ^ (r + 1) := by
  let Q : ℤ[X] := ∏ j ∈ Finset.Icc 1 n, (X - C (j : ℤ))
  refine ⟨coeffL1Norm Q + 1, Nat.succ_pos _, fun r k ↦ ?_⟩
  have hnat : ((hilbertPoly n r).coeff k).natAbs ≤ (coeffL1Norm Q + 1) ^ (r + 1) := by
    rw [hilbertPoly]
    calc
      ((X ^ r * Q ^ (r + 1)).coeff k).natAbs
          ≤ coeffL1Norm (X ^ r * Q ^ (r + 1)) := natAbs_coeff_le_coeffL1Norm _ k
      _ ≤ coeffL1Norm (X ^ r) * coeffL1Norm (Q ^ (r + 1)) := coeffL1Norm_mul_le _ _
      _ ≤ 1 * coeffL1Norm Q ^ (r + 1) := by
          rw [coeffL1Norm_X_pow]
          exact Nat.mul_le_mul_left 1 (coeffL1Norm_pow_le Q (r + 1))
      _ = coeffL1Norm Q ^ (r + 1) := one_mul _
      _ ≤ (coeffL1Norm Q + 1) ^ (r + 1) := Nat.pow_le_pow_left (Nat.le_succ _) (r + 1)
  rw [← Int.natCast_natAbs]
  exact_mod_cast hnat

/-! ### Shared Integer Sum $B_r$ and Divisibility -/

/-- Shared integer combination $B_r$ formed from the Taylor coefficients of `hilbertPoly n r`
at $j = 0, \dots, n$. -/
noncomputable def hilbertB (n : ℕ) (a : Fin (n + 1) → ℤ) (r : ℕ) : ℤ :=
  ∑ j : Fin (n + 1), a j *
    ∑ s ∈ Finset.range ((n + 1) * (r + 1) + 1),
      (Polynomial.taylor (j : ℤ) (hilbertPoly n r)).coeff s * (s ! : ℤ)

/-- Defining equation of `hilbertB`. -/
theorem hilbertB_def (n : ℕ) (a : Fin (n + 1) → ℤ) (r : ℕ) :
    hilbertB n a r =
      ∑ j : Fin (n + 1), a j *
        ∑ s ∈ Finset.range ((n + 1) * (r + 1) + 1),
          (Polynomial.taylor (j : ℤ) (hilbertPoly n r)).coeff s * (s ! : ℤ) :=
  rfl

private noncomputable def hilbertTerm (n r : ℕ) (j : ℤ) : ℤ :=
  ∑ s ∈ Finset.range ((n + 1) * (r + 1) + 1),
    (Polynomial.taylor j (hilbertPoly n r)).coeff s * (s ! : ℤ)

private lemma succ_factorial_dvd_hilbertTerm {n r j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ((r + 1)! : ℤ) ∣ hilbertTerm n r (j : ℤ) := by
  refine Finset.dvd_sum fun s _ ↦ ?_
  by_cases hs : s < r + 1
  · rw [coeff_taylor_hilbertPoly_lt hj1 hjn hs, zero_mul]
    exact dvd_zero _
  · rw [not_lt] at hs
    exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial hs)) _

private lemma factorial_dvd_hilbertTerm_zero (n r : ℕ) :
    (r ! : ℤ) ∣ hilbertTerm n r 0 := by
  refine Finset.dvd_sum fun s _ ↦ ?_
  rw [Polynomial.taylor_zero]
  by_cases hs : s < r
  · rw [hilbertPoly_coeff_lt hs, zero_mul]
    exact dvd_zero _
  · rw [not_lt] at hs
    exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial hs)) _

private lemma hilbertTerm_zero_eq (n r : ℕ) :
    ∃ m : ℤ, hilbertTerm n r 0 =
      (-1 : ℤ) ^ (n * (r + 1)) * (n ! : ℤ) ^ (r + 1) * (r ! : ℤ) +
        ((r + 1)! : ℤ) * m := by
  have hr_mem : r ∈ Finset.range ((n + 1) * (r + 1) + 1) := by
    rw [Finset.mem_range]
    have hle : r + 1 ≤ (n + 1) * (r + 1) := Nat.le_mul_of_pos_left (r + 1) (Nat.succ_pos n)
    omega
  have hdvd : ((r + 1)! : ℤ) ∣
      ∑ s ∈ (Finset.range ((n + 1) * (r + 1) + 1)).erase r,
        (Polynomial.taylor (0 : ℤ) (hilbertPoly n r)).coeff s * (s ! : ℤ) := by
    refine Finset.dvd_sum fun s hs ↦ ?_
    rw [Polynomial.taylor_zero]
    have hne : s ≠ r := Finset.ne_of_mem_erase hs
    by_cases hslt : s < r
    · rw [hilbertPoly_coeff_lt hslt, zero_mul]
      exact dvd_zero _
    · have hsgt : r + 1 ≤ s := by omega
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial hsgt)) _
  obtain ⟨m, hm⟩ := hdvd
  refine ⟨m, ?_⟩
  rw [hilbertTerm, ← Finset.add_sum_erase _ _ hr_mem, hm, Polynomial.taylor_zero,
    hilbertPoly_coeff_self]

/-- For all $n, r \in \mathbb{N}$ and $a : \mathrm{Fin}\,(n+1) \to \mathbb{Z}$, $r!$ divides
`hilbertB n a r`. -/
theorem factorial_dvd_hilbertB (n : ℕ) (a : Fin (n + 1) → ℤ) (r : ℕ) :
    (r ! : ℤ) ∣ hilbertB n a r := by
  rw [hilbertB]
  refine Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right ?_ (a j)
  change (r ! : ℤ) ∣ hilbertTerm n r (j : ℤ)
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  · rw [hj0, Nat.cast_zero]
    exact factorial_dvd_hilbertTerm_zero n r
  · have hdvd1 : (r ! : ℤ) ∣ ((r + 1)! : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial (Nat.le_succ r))
    exact hdvd1.trans (succ_factorial_dvd_hilbertTerm hjpos (Nat.lt_succ_iff.mp j.isLt))

/-- If $a_0 \ne 0$, then for every $R_0 \in \mathbb{N}$ there exists $r \ge R_0$ with $r > 0$,
`hilbertB n a r ≠ 0`, and $r! \le |\mathrm{hilbertB}\ n\ a\ r|$. -/
theorem exists_hilbertB_ne_zero (n : ℕ) (a : Fin (n + 1) → ℤ) (ha0 : a 0 ≠ 0) (R₀ : ℕ) :
    ∃ r : ℕ, R₀ ≤ r ∧ 0 < r ∧ hilbertB n a r ≠ 0 ∧ (r ! : ℝ) ≤ |(hilbertB n a r : ℝ)| := by
  let K : ℕ := (a 0).natAbs * (n !)
  let r : ℕ := (R₀ + 1) * K
  have hK_pos : 0 < K := Nat.mul_pos (Int.natAbs_pos.mpr ha0) (Nat.factorial_pos n)
  have hr_pos : 0 < r := Nat.mul_pos (Nat.succ_pos R₀) hK_pos
  have hr_ge : R₀ ≤ r := by
    calc
      R₀ ≤ R₀ + 1 := Nat.le_succ R₀
      _ ≤ (R₀ + 1) * K := Nat.le_mul_of_pos_right (R₀ + 1) hK_pos
      _ = r := rfl
  have hb_form : ∃ m : ℤ, hilbertB n a r =
      a 0 * ((-1 : ℤ) ^ (n * (r + 1)) * (n ! : ℤ) ^ (r + 1) * (r ! : ℤ)) +
        ((r + 1)! : ℤ) * m := by
    obtain ⟨m₀, hm₀⟩ := hilbertTerm_zero_eq n r
    have hrest : ((r + 1)! : ℤ) ∣
        ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), a j * hilbertTerm n r (j : ℤ) := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      have hj_ne : j ≠ 0 := Finset.ne_of_mem_erase hj
      have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hj_ne (Fin.ext h))
      exact dvd_mul_of_dvd_right
        (succ_factorial_dvd_hilbertTerm hj_pos (Nat.lt_succ_iff.mp j.isLt)) _
    obtain ⟨m₁, hm₁⟩ := hrest
    refine ⟨a 0 * m₀ + m₁, ?_⟩
    rw [hilbertB, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    change a 0 * hilbertTerm n r ((0 : Fin (n + 1)) : ℕ) +
      (∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), a j * hilbertTerm n r (j : ℤ)) = _
    simp only [Fin.val_zero, Nat.cast_zero]
    rw [hm₀, hm₁]
    ring
  have hb_ne : hilbertB n a r ≠ 0 := by
    intro hb0
    obtain ⟨m, hm⟩ := hb_form
    have hm0 :
        a 0 * ((-1 : ℤ) ^ (n * (r + 1)) * (n ! : ℤ) ^ (r + 1) * (r ! : ℤ)) +
          ((r + 1)! : ℤ) * m = 0 :=
      hm.symm.trans hb0
    have hfact_succ : ((r + 1)! : ℤ) = (r ! : ℤ) * (r + 1 : ℤ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm]
    have hmul0 : (r ! : ℤ) *
        (a 0 * (-1 : ℤ) ^ (n * (r + 1)) * (n ! : ℤ) ^ (r + 1) + (r + 1 : ℤ) * m) = 0 := by
      calc
        (r ! : ℤ) *
            (a 0 * (-1 : ℤ) ^ (n * (r + 1)) * (n ! : ℤ) ^ (r + 1) + (r + 1 : ℤ) * m)
            = a 0 * ((-1 : ℤ) ^ (n * (r + 1)) * (n ! : ℤ) ^ (r + 1) * (r ! : ℤ)) +
                ((r ! : ℤ) * (r + 1 : ℤ)) * m := by ring
        _ = 0 := by rw [← hfact_succ, hm0]
    have hrf_ne : (r ! : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hinner :
        a 0 * (-1 : ℤ) ^ (n * (r + 1)) * (n ! : ℤ) ^ (r + 1) + (r + 1 : ℤ) * m = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left hrf_ne
    have hdvdZ : (r + 1 : ℤ) ∣ a 0 * (-1 : ℤ) ^ (n * (r + 1)) * (n ! : ℤ) ^ (r + 1) := by
      refine ⟨-m, ?_⟩
      linarith
    have hdvdN : r + 1 ∣ (a 0).natAbs * n ! ^ (r + 1) := by
      have hnat := Int.natAbs_dvd_natAbs.mpr hdvdZ
      have hlhs : (r + 1 : ℤ).natAbs = r + 1 := rfl
      have hrhs : (a 0 * (-1 : ℤ) ^ (n * (r + 1)) * (n ! : ℤ) ^ (r + 1)).natAbs =
          (a 0).natAbs * n ! ^ (r + 1) := by
        simp [Int.natAbs_mul]
      rwa [hlhs, hrhs] at hnat
    have hcopK : Nat.Coprime (r + 1) K := by
      have hcomm : r + 1 = 1 + (R₀ + 1) * K := by simp only [r]; ring
      rw [hcomm, Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left K
    have hcop_a0 : Nat.Coprime (r + 1) (a 0).natAbs := (Nat.coprime_mul_iff_right.mp hcopK).1
    have hcop_nf : Nat.Coprime (r + 1) (n !) := (Nat.coprime_mul_iff_right.mp hcopK).2
    have hcop : Nat.Coprime (r + 1) ((a 0).natAbs * n ! ^ (r + 1)) :=
      hcop_a0.mul_right (hcop_nf.pow_right (r + 1))
    have hr1 : r + 1 = 1 := (Nat.gcd_eq_left hdvdN).symm.trans hcop.gcd_eq_one
    omega
  obtain ⟨q, hq⟩ := factorial_dvd_hilbertB n a r
  have hq_ne : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hb_ne hq
  have hq_abs : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
  have hr_nonneg : (0 : ℤ) ≤ (r ! : ℤ) := Int.natCast_nonneg _
  have habs : (r ! : ℤ) ≤ |hilbertB n a r| := by
    rw [hq, abs_mul, abs_of_nonneg hr_nonneg]
    exact le_mul_of_one_le_right hr_nonneg hq_abs
  refine ⟨r, hr_ge, hr_pos, hb_ne, ?_⟩
  exact_mod_cast habs

/-! ### Transcendence Bridges -/

/-- If $\mathrm{e}$ is not transcendental over $\mathbb{Z}$, then there exist $n > 0$ and
$a : \mathrm{Fin}\,(n+1) \to \mathbb{Z}$ with $a_0 \ne 0$ and
$\sum_{j=0}^n a_j \mathrm{e}^j = 0$. -/
theorem exists_nonzero_const_exp_relation_of_not_transcendental
    (h : ¬ Transcendental ℤ (Real.exp 1)) :
    ∃ (n : ℕ) (a : Fin (n + 1) → ℤ),
      0 < n ∧ a 0 ≠ 0 ∧ ∑ j : Fin (n + 1), (a j : ℝ) * Real.exp (j : ℝ) = 0 := by
  rw [Transcendental, not_not] at h
  obtain ⟨p, hp0, hpa⟩ := h
  let k := p.rootMultiplicity 0
  have hdvd : (X - C (0 : ℤ)) ^ k ∣ p := Polynomial.pow_rootMultiplicity_dvd p 0
  rw [C_0, sub_zero] at hdvd
  obtain ⟨q, hq_eq⟩ := hdvd
  have hq0 : q ≠ 0 := by
    rw [hq_eq] at hp0
    exact right_ne_zero_of_mul hp0
  have hnot_dvd : ¬ X ∣ q := by
    rintro ⟨u, rfl⟩
    have hsucc : (X - C (0 : ℤ)) ^ (k + 1) ∣ p := by
      rw [hq_eq, C_0, sub_zero, pow_succ]
      exact ⟨u, by ring⟩
    have hle := (Polynomial.le_rootMultiplicity_iff hp0).mpr hsucc
    change k + 1 ≤ k at hle
    omega
  have hq_const : q.coeff 0 ≠ 0 := mt Polynomial.X_dvd_iff.mpr hnot_dvd
  have hqa : Polynomial.aeval (Real.exp 1) q = 0 := by
    rw [hq_eq, map_mul, map_pow, aeval_X] at hpa
    exact (mul_eq_zero.mp hpa).resolve_left (pow_ne_zero k (Real.exp_ne_zero 1))
  have hdeg_pos : 0 < q.natDegree := by
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    have hqC := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hqC, aeval_C, eq_intCast, Int.cast_eq_zero] at hqa
    exact hq_const hqa
  refine ⟨q.natDegree, fun j ↦ q.coeff j, hdeg_pos, hq_const, ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (q.coeff j : ℝ) * Real.exp (j : ℝ))]
  have hsum : (∑ j ∈ Finset.range (q.natDegree + 1), (q.coeff j : ℝ) * Real.exp (j : ℝ)) =
      Polynomial.aeval (Real.exp 1) q := by
    rw [Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zsmul_eq_mul, ← Real.exp_nat_mul, mul_one]
  exact hsum.trans hqa

/-- If no nontrivial integer relation $\sum_{j=0}^n a_j \mathrm{e}^j = 0$ with $n > 0$ and
$a_0 \ne 0$ exists, then $\mathrm{e}$ is transcendental over $\mathbb{Z}$ and $\mathbb{Q}$ in both
$\mathbb{R}$ and $\mathbb{C}$. -/
theorem transcendental_exp_one_of_forall_relation_ne_zero
    (h : ∀ (n : ℕ) (a : Fin (n + 1) → ℤ),
      0 < n → a 0 ≠ 0 → ∑ j : Fin (n + 1), (a j : ℝ) * Real.exp (j : ℝ) ≠ 0) :
    Transcendental ℤ (Real.exp 1) ∧ Transcendental ℚ (Real.exp 1) ∧
      Transcendental ℤ (Complex.exp 1) ∧ Transcendental ℚ (Complex.exp 1) := by
  have hZ : Transcendental ℤ (Real.exp 1) := by
    by_contra hnt
    obtain ⟨n, a, hn, ha0, hsum⟩ := exists_nonzero_const_exp_relation_of_not_transcendental hnt
    exact h n a hn ha0 hsum
  have hQ : Transcendental ℚ (Real.exp 1) := by
    intro halg
    exact hZ ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr halg)
  have hexp : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_one]
  have hZC : Transcendental ℤ (Complex.exp 1) := by
    rw [hexp]
    exact (transcendental_algebraMap_iff (R := ℤ) Complex.ofReal_injective).mpr hZ
  have hQC : Transcendental ℚ (Complex.exp 1) := by
    rw [hexp]
    exact (transcendental_algebraMap_iff (R := ℚ) Complex.ofReal_injective).mpr hQ
  exact ⟨hZ, hQ, hZC, hQC⟩

/-! ### Section 1: Hilbert's Classical Analytic Proof -/

/-- Euler's improper integral identity $\int_0^{+\infty} x^s \mathrm{e}^{-x} \,\mathrm{d}x = s!$
for $s \in \mathbb{N}$. -/
theorem integral_Ioi_pow_mul_exp_neg (s : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ s * Real.exp (-x) = (s ! : ℝ) := by
  have hpos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  rw [← Real.Gamma_nat_eq_factorial s, Real.Gamma_eq_integral hpos]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp only [add_sub_cancel_right, Real.rpow_natCast, mul_comm]

private lemma integrableOn_Ioi_pow_mul_exp_neg (s : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ s * Real.exp (-x)) (Set.Ioi (0 : ℝ)) := by
  have hpos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  refine (Real.GammaIntegral_convergent hpos).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [add_sub_cancel_right, Real.rpow_natCast, mul_comm]

private lemma integrableOn_Ioi_aeval_mul_exp_neg (q : ℤ[X]) :
    IntegrableOn (fun x : ℝ ↦ Polynomial.aeval x q * Real.exp (-x)) (Set.Ioi (0 : ℝ)) := by
  have hsum : (fun x : ℝ ↦ Polynomial.aeval x q * Real.exp (-x)) =
      fun x : ℝ ↦ ∑ s ∈ Finset.range (q.natDegree + 1),
        (q.coeff s : ℝ) * (x ^ s * Real.exp (-x)) := by
    ext x
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [zsmul_eq_mul, mul_assoc]
  rw [hsum]
  exact MeasureTheory.integrable_finsetSum _ fun s _ ↦
    (integrableOn_Ioi_pow_mul_exp_neg s).const_mul _

private lemma integral_Ioi_aeval_mul_exp_neg_eq (q : ℤ[X]) {M : ℕ} (hM : q.natDegree ≤ M) :
    ∫ x in Set.Ioi (0 : ℝ), Polynomial.aeval x q * Real.exp (-x) =
      ∑ s ∈ Finset.range (M + 1), (q.coeff s : ℝ) * (s ! : ℝ) := by
  have hsum : (fun x : ℝ ↦ Polynomial.aeval x q * Real.exp (-x)) =
      fun x : ℝ ↦ ∑ s ∈ Finset.range (M + 1),
        (q.coeff s : ℝ) * (x ^ s * Real.exp (-x)) := by
    ext x
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hM), Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [zsmul_eq_mul, mul_assoc]
  rw [hsum, MeasureTheory.integral_finsetSum _ fun s _ ↦
    (integrableOn_Ioi_pow_mul_exp_neg s).const_mul _]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, integral_Ioi_pow_mul_exp_neg]

/-- Generalized Euler integral identity for integer polynomials (`SFtwoP.tex:122`):
$\int_0^{+\infty} q(x) \mathrm{e}^{-x} \,\mathrm{d}x = \sum_{s=0}^{\deg q} q_s \cdot s!$. -/
theorem integral_Ioi_poly_mul_exp_neg (q : ℤ[X]) :
    ∫ x in Set.Ioi (0 : ℝ), Polynomial.aeval x q * Real.exp (-x) =
      ∑ s ∈ Finset.range (q.natDegree + 1), (q.coeff s : ℝ) * (s ! : ℝ) :=
  integral_Ioi_aeval_mul_exp_neg_eq q le_rfl

private lemma aeval_add_nat_hilbertPoly (n r j : ℕ) (y : ℝ) :
    Polynomial.aeval (y + (j : ℝ)) (hilbertPoly n r) =
      Polynomial.aeval y (Polynomial.taylor (j : ℤ) (hilbertPoly n r)) := by
  rw [← Polynomial.eval_map_algebraMap, ← Polynomial.eval_map_algebraMap, Polynomial.map_taylor,
    Polynomial.taylor_eval]
  simp

private lemma integral_Ioi_comp_add_right (c : ℝ) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Set.Ioi c))
    (hf_shift : IntegrableOn (fun y : ℝ ↦ f (y + c)) (Set.Ioi (0 : ℝ))) :
    ∫ x in Set.Ioi c, f x = ∫ y in Set.Ioi (0 : ℝ), f (y + c) := by
  have h1 : Filter.Tendsto (fun b : ℝ ↦ ∫ x in c..b, f x)
      Filter.atTop (nhds (∫ x in Set.Ioi c, f x)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi c hf Filter.tendsto_id
  have h2 : Filter.Tendsto (fun b : ℝ ↦ ∫ y in (0 : ℝ)..(b - c), f (y + c))
      Filter.atTop (nhds (∫ y in Set.Ioi (0 : ℝ), f (y + c))) := by
    refine MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hf_shift ?_
    simpa only [sub_eq_add_neg, id_eq] using
      Filter.tendsto_atTop_add_const_right Filter.atTop (-c) Filter.tendsto_id
  have heq : (fun b : ℝ ↦ ∫ x in c..b, f x) =
      fun b : ℝ ↦ ∫ y in (0 : ℝ)..(b - c), f (y + c) := by
    ext b
    rw [intervalIntegral.integral_comp_add_right f c]
    simp
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma integral_Ioi_nat_hilbertPoly (n r j : ℕ) :
    Real.exp (j : ℝ) *
      ∫ x in Set.Ioi (j : ℝ), Polynomial.aeval x (hilbertPoly n r) * Real.exp (-x) =
      ∑ s ∈ Finset.range ((n + 1) * (r + 1) + 1),
        ((Polynomial.taylor (j : ℤ) (hilbertPoly n r)).coeff s : ℝ) * (s ! : ℝ) := by
  let f : ℝ → ℝ := fun x ↦ Polynomial.aeval x (hilbertPoly n r) * Real.exp (-x)
  have hf : IntegrableOn f (Set.Ioi (j : ℝ)) :=
    (integrableOn_Ioi_aeval_mul_exp_neg (hilbertPoly n r)).mono_set
      (Set.Ioi_subset_Ioi (Nat.cast_nonneg j))
  have hshift_fn : (fun y : ℝ ↦ f (y + (j : ℝ))) = fun y : ℝ ↦
      Real.exp (-(j : ℝ)) *
        (Polynomial.aeval y (Polynomial.taylor (j : ℤ) (hilbertPoly n r)) * Real.exp (-y)) := by
    ext y
    simp only [f, aeval_add_nat_hilbertPoly]
    have hexp : Real.exp (-(y + (j : ℝ))) = Real.exp (-(j : ℝ)) * Real.exp (-y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have hf_shift : IntegrableOn (fun y : ℝ ↦ f (y + (j : ℝ))) (Set.Ioi (0 : ℝ)) := by
    rw [hshift_fn]
    exact (integrableOn_Ioi_aeval_mul_exp_neg _).const_mul _
  change Real.exp (j : ℝ) * ∫ x in Set.Ioi (j : ℝ), f x = _
  rw [integral_Ioi_comp_add_right (j : ℝ) f hf hf_shift, hshift_fn,
    MeasureTheory.integral_const_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul]
  exact integral_Ioi_aeval_mul_exp_neg_eq _ (natDegree_taylor_hilbertPoly_le n r j)

private lemma abs_integral_Ioc_hilbertPoly_le {n : ℕ} (hn : 0 < n) (r j : ℕ) (hjn : j ≤ n) :
    |∫ x in Set.Ioc (0 : ℝ) (j : ℝ),
        Polynomial.aeval x (hilbertPoly n r) * Real.exp (-x)| ≤
      ((n : ℝ) ^ (n + 1)) ^ (r + 1) * (n : ℝ) := by
  let f : ℝ → ℝ := fun x ↦ Polynomial.aeval x (hilbertPoly n r) * Real.exp (-x)
  let K : ℝ := (n : ℝ) ^ (n + 1)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hC : ∀ x ∈ Set.Ioc (0 : ℝ) (j : ℝ), ‖f x‖ ≤ K ^ (r + 1) := by
    intro x hx
    rcases hx with ⟨hx0, hxj⟩
    have hxn : x ≤ (n : ℝ) := hxj.trans (by exact_mod_cast hjn)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-x))]
    have hexp1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hp_abs : |Polynomial.aeval x (hilbertPoly n r)| ≤ K ^ (r + 1) := by
      rw [aeval_hilbertPoly, abs_mul, abs_pow, abs_pow, abs_of_pos hx0,
        Finset.abs_prod]
      have hprod_le : (∏ k ∈ Finset.Icc 1 n, |x - (k : ℝ)|) ≤ (n : ℝ) ^ n := by
        calc
          ∏ k ∈ Finset.Icc 1 n, |x - (k : ℝ)|
              ≤ ∏ _k ∈ Finset.Icc 1 n, (n : ℝ) := by
                refine Finset.prod_le_prod₀ (fun k _ ↦ abs_nonneg _) fun k hk ↦ ?_
                rw [Finset.mem_Icc] at hk
                have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
                have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
                rw [abs_le]
                constructor <;> linarith
          _ = (n : ℝ) ^ n := by simp
      calc
        x ^ r * (∏ k ∈ Finset.Icc 1 n, |x - (k : ℝ)|) ^ (r + 1)
            ≤ (n : ℝ) ^ r * ((n : ℝ) ^ n) ^ (r + 1) :=
          mul_le_mul (pow_le_pow_left₀ hx0.le hxn r)
            (pow_le_pow_left₀ (Finset.prod_nonneg fun k _ ↦ abs_nonneg _) hprod_le (r + 1))
            (by positivity) (by positivity)
        _ ≤ (n : ℝ) ^ (r + 1) * ((n : ℝ) ^ n) ^ (r + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1 (Nat.le_succ r)) (by positivity)
        _ = K ^ (r + 1) := by
          simp only [K]
          rw [← mul_pow, ← pow_succ']
    calc
      |Polynomial.aeval x (hilbertPoly n r)| * Real.exp (-x)
          ≤ K ^ (r + 1) * 1 :=
        mul_le_mul hp_abs hexp1 (Real.exp_pos _).le (by positivity)
      _ = K ^ (r + 1) := mul_one _
  have hnorm :=
    MeasureTheory.norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume)) hC
  rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le (Nat.cast_nonneg j), sub_zero] at hnorm
  have hjnR : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
  exact hnorm.trans (mul_le_mul_of_nonneg_left hjnR (by positivity))

/-- For any $n > 0$ and integers $a_0, \dots, a_n$ with $a_0 \ne 0$,
$\sum_{j=0}^n a_j \mathrm{e}^j \ne 0$. -/
theorem hilbert_exp_relation_ne_zero {n : ℕ} (hn : 0 < n) (a : Fin (n + 1) → ℤ)
    (ha0 : a 0 ≠ 0) :
    ∑ j : Fin (n + 1), (a j : ℝ) * Real.exp (j : ℝ) ≠ 0 := by
  intro hsum
  let K : ℝ := (n : ℝ) ^ (n + 1)
  let C : ℝ := (∑ j : Fin (n + 1), |(a j : ℝ)| * Real.exp (j : ℝ)) * K * (n : ℝ)
  have htend : Filter.Tendsto (fun r : ℕ ↦ C * (K ^ r / (r ! : ℝ))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (FloorSemiring.tendsto_pow_div_factorial_atTop K).const_mul C
  have hev : ∀ᶠ r : ℕ in Filter.atTop, C * (K ^ r / (r ! : ℝ)) < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  obtain ⟨r, hr_ge, _, _, hr_fact⟩ := exists_hilbertB_ne_zero n a ha0 R₀
  let f : ℝ → ℝ := fun x ↦ Polynomial.aeval x (hilbertPoly n r) * Real.exp (-x)
  have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_aeval_mul_exp_neg (hilbertPoly n r)
  let I : ℝ := ∫ x in Set.Ioi (0 : ℝ), f x
  have hsplit : ∀ j : Fin (n + 1),
      (a j : ℝ) * Real.exp (j : ℝ) * I =
        (a j : ℝ) * Real.exp (j : ℝ) * (∫ x in Set.Ioc (0 : ℝ) (j : ℝ), f x) +
          (a j : ℝ) * Real.exp (j : ℝ) * (∫ x in Set.Ioi (j : ℝ), f x) := by
    intro j
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hioc : IntegrableOn f (Set.Ioc (0 : ℝ) (j : ℝ)) :=
      hf_int.mono_set Set.Ioc_subset_Ioi_self
    have hioi : IntegrableOn f (Set.Ioi (j : ℝ)) :=
      hf_int.mono_set (Set.Ioi_subset_Ioi hj0)
    have hunion : I = (∫ x in Set.Ioc (0 : ℝ) (j : ℝ), f x) + ∫ x in Set.Ioi (j : ℝ), f x := by
      rw [← MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hioc hioi,
        Set.Ioc_union_Ioi_eq_Ioi hj0]
    rw [hunion, mul_add]
  let A : ℝ := ∑ j : Fin (n + 1),
    (a j : ℝ) * Real.exp (j : ℝ) * (∫ x in Set.Ioc (0 : ℝ) (j : ℝ), f x)
  have hB_eq : (∑ j : Fin (n + 1),
      (a j : ℝ) * Real.exp (j : ℝ) * (∫ x in Set.Ioi (j : ℝ), f x)) = (hilbertB n a r : ℝ) := by
    rw [hilbertB]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, integral_Ioi_nat_hilbertPoly n r j]
  have hAB : A + (hilbertB n a r : ℝ) = 0 := by
    calc
      A + (hilbertB n a r : ℝ)
          = ∑ j : Fin (n + 1),
              ((a j : ℝ) * Real.exp (j : ℝ) * (∫ x in Set.Ioc (0 : ℝ) (j : ℝ), f x) +
                (a j : ℝ) * Real.exp (j : ℝ) * (∫ x in Set.Ioi (j : ℝ), f x)) := by
            rw [← hB_eq, ← Finset.sum_add_distrib]
      _ = ∑ j : Fin (n + 1), (a j : ℝ) * Real.exp (j : ℝ) * I := by
            refine Finset.sum_congr rfl fun j _ ↦ (hsplit j).symm
      _ = (∑ j : Fin (n + 1), (a j : ℝ) * Real.exp (j : ℝ)) * I := (Finset.sum_mul _ _ _).symm
      _ = 0 := by rw [hsum, zero_mul]
  have hB_abs : |(hilbertB n a r : ℝ)| = |A| := by
    have hneg : (hilbertB n a r : ℝ) = -A := eq_neg_of_add_eq_zero_right hAB
    rw [hneg, abs_neg]
  have hA_le : |A| ≤ C * K ^ r := by
    calc
      |A| ≤ ∑ j : Fin (n + 1),
          |(a j : ℝ) * Real.exp (j : ℝ) * (∫ x in Set.Ioc (0 : ℝ) (j : ℝ), f x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (n + 1),
          |(a j : ℝ)| * Real.exp (j : ℝ) * (K ^ (r + 1) * (n : ℝ)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (abs_nonneg _)
        exact abs_integral_Ioc_hilbertPoly_le hn r j (Nat.lt_succ_iff.mp j.isLt)
      _ = C * K ^ r := by
        rw [← Finset.sum_mul]
        simp only [C, pow_succ']
        ring
  have hlt : C * K ^ r < (r ! : ℝ) := by
    have hrf_pos : (0 : ℝ) < (r ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    have h1 := hR₀ r hr_ge
    rw [← mul_div_assoc] at h1
    exact (div_lt_one hrf_pos).mp h1
  linarith

/-- Hilbert's theorem: $\mathrm{e}$ is transcendental over $\mathbb{Z}$ and over $\mathbb{Q}$. -/
theorem hilbert_transcendental_exp_one :
    Transcendental ℤ (Real.exp 1) ∧ Transcendental ℚ (Real.exp 1) := by
  have h := transcendental_exp_one_of_forall_relation_ne_zero
    (fun n a hn ha0 ↦ hilbert_exp_relation_ne_zero hn a ha0)
  exact ⟨h.1, h.2.1⟩

end Papers.arxiv_2601_01019
