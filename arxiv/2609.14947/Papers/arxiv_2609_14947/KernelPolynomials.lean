module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "The Heavy Chain PDE:
   Rapid Stabilization by Backstepping", arXiv:2609.14947 (v1),
   https://arxiv.org/abs/2609.14947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Backstepping Kernel Polynomials and Weighted Integration-by-Parts Identity

Constructs the polynomial coefficient sequences $a_n, b_n, c_n, d_n \in \mathbb{R}[X]$ for the
backstepping kernel series of the heavy chain PDE, establishes existence and uniqueness for the
order-$n$ two-point boundary-value problem \eqref{eq:Rn}--\eqref{eq:Rndiag}, verifies the
explicit low-order formulas \eqref{eq:Klead} and \eqref{eq:aseries}, and proves the exact
$\sigma$-weighted integration-by-parts cancellation \eqref{eq:sigcancel}.

## Main declarations

- `polyA`, `polyB`, `polyC`, `polyD`: polynomial coefficient sequences $a_n, b_n, c_n, d_n$.
- `polyA_degree_le`, `polyB_degree_le`, `polyC_degree_le`, `polyD_degree_le`: degree bounds
  $\deg \le n - 1$.
- `polyA_add_polyB_eval_zero`, `polyC_add_polyD_eval_zero`, `polyB_eval_one`, `polyC_eval_one`,
  `polyA_eval_one_eq_zero`, `polyD_eval_one_eq_zero`: boundary cancellation and diagonal data
  \eqref{eq:Rndiag}.
- `poly_system_a`, `poly_system_b`, `poly_system_c`, `poly_system_d`, `poly_system_unique`:
  existence and uniqueness for the polynomial two-point problem \eqref{eq:Rn}--\eqref{eq:Rndiag}.
- `polyA_one`, `polyB_one`, `polyC_one`, `polyD_one`, `polyA_two`, `polyB_two`, `polyC_two`,
  `polyD_two`, `polyA_three`: explicit low-order formulas \eqref{eq:Klead} and \eqref{eq:aseries}.
- `continuousOn_eq_zero_on_Ioo_of_integral_eq_zero`, `sigma_ibp_identity_interval`,
  `sigma_ibp_identity_zero_one`: exact $\sigma$-weighted integration-by-parts cancellation
  \eqref{eq:sigcancel}.

## Source correspondence

- `\label{eq:Rn}`, `\label{eq:Rna}`, `\label{eq:Rnb}`, `\label{eq:Rnc}`, `\label{eq:Rnd}`,
  `\label{eq:Rndiag}`: `poly_system_a`--`poly_system_d`, `poly_system_unique`,
  `polyB_eval_one`, `polyC_eval_one`.
- `\label{eq:Klead}`, `\label{eq:aseries}`: `polyA_one`--`polyD_two`, `polyA_three`.
- `\label{eq:sigcancel}`: `sigma_ibp_identity_interval`, `sigma_ibp_identity_zero_one`.
-/

public section

noncomputable section

open Polynomial Real MeasureTheory
open scoped Polynomial

namespace Papers.arxiv_2609_14947

/-! ### Section 1: Polynomial Sequence Construction (`eq:Rn`–`eq:Rndiag`) -/

private lemma coeff_comp_neg_X (p : ℝ[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : ℝ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, neg_pow,
      show (-1 : ℝ[X]) ^ n = C ((-1 : ℝ) ^ n) by simp, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

theorem divX_eval_of_eval_zero {p : ℝ[X]} (hp0 : p.eval 0 = 0) {σ : ℝ} (hσ : σ ≠ 0) :
    p.divX.eval σ = p.eval σ / σ := by
  have hx := Polynomial.X_mul_divX_add p
  have hc0 : p.coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using hp0
  rw [hc0, Polynomial.C_0, add_zero] at hx
  have he := congrArg (Polynomial.eval σ) hx
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at he
  exact eq_div_of_mul_eq hσ (by linarith)

private lemma poly_eq_of_eval_eq {p q : ℝ[X]} (h : ∀ x : ℝ, p.eval x = q.eval x) : p = q :=
  sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot (p - q)
    (Set.infinite_univ.mono fun x _ ↦ by simp [Polynomial.IsRoot, h x]))

private def coeffNext (m : ℕ) : ℝ := 2 * (m : ℝ) + 3 + (-1 : ℝ) ^ m
private def coeffCurr (n m : ℕ) : ℝ := 2 * (n : ℝ) - 3 - 2 * (m : ℝ) - (-1 : ℝ) ^ (n + m)

private lemma coeffNext_pos (m : ℕ) : 0 < coeffNext m := by
  have h1 : -1 ≤ (-1 : ℝ) ^ m := by rcases neg_one_pow_eq_or ℝ m with h | h <;> linarith
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; dsimp [coeffNext]; linarith

private lemma coeffCurr_pos {n m : ℕ} (hm : m + 3 ≤ n) : 0 < coeffCurr n m := by
  have h1 : (-1 : ℝ) ^ (n + m) ≤ 1 := by
    rcases neg_one_pow_eq_or ℝ (n + m) with h | h <;> linarith
  have hmn : (m : ℝ) + 3 ≤ n := by exact_mod_cast hm
  dsimp [coeffCurr]; linarith

private lemma coeffCurr_sub_two {n : ℕ} (hn : 2 ≤ n) : coeffCurr n (n - 2) = 0 := by
  have hpow : (-1 : ℝ) ^ (n + (n - 2)) = 1 := by
    rw [show n + (n - 2) = 2 * (n - 1) by omega, pow_mul]; norm_num
  dsimp [coeffCurr]; rw [Nat.cast_sub hn, hpow]; push_cast; ring

private lemma coeffCurr_sub_one {n : ℕ} (hn : 1 ≤ n) : coeffCurr n (n - 1) = 0 := by
  have hpow : (-1 : ℝ) ^ (n + (n - 1)) = -1 := by
    rw [show n + (n - 1) = 2 * (n - 1) + 1 by omega, pow_add, pow_mul]; norm_num
  dsimp [coeffCurr]; rw [Nat.cast_sub hn, hpow]; push_cast; ring

private def uSeq (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | d + 1 => if d + 1 ≤ n - 2 then
      -(coeffNext (n - 2 - (d + 1)) / coeffCurr n (n - 2 - (d + 1))) * uSeq n d else 0

private def vSeq (n : ℕ) (f : ℝ[X]) : ℕ → ℝ
  | 0 => 0
  | d + 1 => if d + 1 ≤ n - 2 then
      (2 * f.coeff (n - 2 - (d + 1)) - coeffNext (n - 2 - (d + 1)) * vSeq n f d) /
        coeffCurr n (n - 2 - (d + 1)) else 0

private lemma uSeq_succ {n d : ℕ} (hd : d + 1 ≤ n - 2) :
    uSeq n (d + 1) =
      -(coeffNext (n - 2 - (d + 1)) / coeffCurr n (n - 2 - (d + 1))) * uSeq n d := by
  simp [uSeq, hd]

private lemma vSeq_succ {n d : ℕ} (f : ℝ[X]) (hd : d + 1 ≤ n - 2) :
    vSeq n f (d + 1) = (2 * f.coeff (n - 2 - (d + 1)) -
      coeffNext (n - 2 - (d + 1)) * vSeq n f d) / coeffCurr n (n - 2 - (d + 1)) := by
  simp [vSeq, hd]

private lemma uSeq_sign {n d : ℕ} (hd : d ≤ n - 2) : 0 < (-1 : ℝ) ^ d * uSeq n d := by
  induction d with
  | zero => simp [uSeq]
  | succ d ih =>
    have ihm := ih (Nat.le_of_succ_le hd)
    have hA : 0 < coeffNext (n - 2 - (d + 1)) := coeffNext_pos _
    have hB : 0 < coeffCurr n (n - 2 - (d + 1)) := coeffCurr_pos (by omega)
    rw [uSeq_succ hd, show (-1 : ℝ) ^ (d + 1) *
        (-(coeffNext (n - 2 - (d + 1)) / coeffCurr n (n - 2 - (d + 1))) * uSeq n d) =
        (coeffNext (n - 2 - (d + 1)) / coeffCurr n (n - 2 - (d + 1))) *
          ((-1 : ℝ) ^ d * uSeq n d) by rw [pow_succ']; ring]
    positivity

private def uDenom (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n - 1), (-1 : ℝ) ^ k * uSeq n (n - 2 - k)

private lemma one_le_abs_uDenom {n : ℕ} (hn : 2 ≤ n) : 1 ≤ |uDenom n| := by
  have hsign : ∀ k ∈ Finset.range (n - 1),
      0 ≤ (-1 : ℝ) ^ (n - 2) * ((-1 : ℝ) ^ k * uSeq n (n - 2 - k)) := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    have hpow : (-1 : ℝ) ^ (n - 2) * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (n - 2 - k) := by
      rw [← pow_add, show n - 2 + k = (n - 2 - k) + 2 * k by omega, pow_add, pow_mul]; norm_num
    rw [← mul_assoc, hpow]; exact (uSeq_sign (Nat.sub_le (n - 2) k)).le
  have hsum_ge : 1 ≤ (-1 : ℝ) ^ (n - 2) * uDenom n := by
    rw [uDenom, Finset.mul_sum]
    have hle := Finset.single_le_sum hsign (Finset.mem_range.mpr (by omega : n - 2 < n - 1))
    have hval : (-1 : ℝ) ^ (n - 2) * ((-1 : ℝ) ^ (n - 2) * uSeq n (n - 2 - (n - 2))) = 1 := by
      rw [Nat.sub_self, uSeq, mul_one, ← mul_pow]; norm_num
    linarith
  rw [show |uDenom n| = |(-1 : ℝ) ^ (n - 2) * uDenom n| by rw [abs_mul, abs_neg_one_pow, one_mul],
    abs_of_nonneg (by linarith)]; exact hsum_ge

private lemma uDenom_ne_zero {n : ℕ} (hn : 2 ≤ n) : uDenom n ≠ 0 := by
  have h := one_le_abs_uDenom hn; intro h0; rw [h0, abs_zero] at h; linarith

private def solvePolyA (n : ℕ) (f : ℝ[X]) : ℝ[X] :=
  let αTop : ℝ := 2 * f.coeff (n - 2) / coeffNext (n - 2)
  let rhsRem : ℝ := -(-2 : ℝ) ^ n / (4 * (n.factorial : ℝ)) - (-1 : ℝ) ^ (n - 1) * αTop -
    ∑ k ∈ Finset.range (n - 1), (-1 : ℝ) ^ k * vSeq n f (n - 2 - k)
  C αTop * X ^ (n - 1) +
    ∑ k ∈ Finset.range (n - 1),
      C (uSeq n (n - 2 - k) * (rhsRem / uDenom n) + vSeq n f (n - 2 - k)) * X ^ k

private lemma solvePolyA_degree_le (n : ℕ) (f : ℝ[X]) :
    (solvePolyA n f).degree ≤ (n - 1 : ℕ) := by
  dsimp [solvePolyA]
  refine (Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_mul_X_pow_le _ _) ?_)
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  exact (Polynomial.degree_C_mul_X_pow_le _ _).trans
    (by exact_mod_cast (by rw [Finset.mem_range] at hk; omega : k ≤ n - 1))

private lemma solvePolyA_coeff_eq_zero_of_ge (n : ℕ) (f : ℝ[X]) {k : ℕ} (hk : n ≤ k)
    (hn : 2 ≤ n) : (solvePolyA n f).coeff k = 0 :=
  (Polynomial.degree_le_iff_coeff_zero _ _).mp (solvePolyA_degree_le n f) k
    (by exact_mod_cast (by omega : n - 1 < k))

private lemma solvePolyA_coeff_top (n : ℕ) (f : ℝ[X]) :
    (solvePolyA n f).coeff (n - 1) = 2 * f.coeff (n - 2) / coeffNext (n - 2) := by
  dsimp [solvePolyA]
  simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_zero, add_zero]
  intro k hk
  have hne : n - 1 ≠ k := by rw [Finset.mem_range] at hk; omega
  simp [hne]

private lemma solvePolyA_coeff_lt (n : ℕ) (f : ℝ[X]) {k : ℕ} (hk : k < n - 1) :
    (solvePolyA n f).coeff k =
      uSeq n (n - 2 - k) * ((-(-2 : ℝ) ^ n / (4 * (n.factorial : ℝ)) -
        (-1 : ℝ) ^ (n - 1) * (2 * f.coeff (n - 2) / coeffNext (n - 2)) -
        ∑ j ∈ Finset.range (n - 1), (-1 : ℝ) ^ j * vSeq n f (n - 2 - j)) / uDenom n) +
      vSeq n f (n - 2 - k) := by
  dsimp [solvePolyA]
  have hne : k ≠ n - 1 := by omega
  simp only [Polynomial.coeff_C_mul_X_pow, hne, ↓reduceIte, zero_add, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [hjk.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot

private lemma solvePolyA_eval_neg_one {n : ℕ} (hn : 2 ≤ n) (f : ℝ[X]) :
    (solvePolyA n f).eval (-1) = -(-2 : ℝ) ^ n / (4 * (n.factorial : ℝ)) := by
  have hnd : (solvePolyA n f).natDegree < n := lt_of_le_of_lt
    (Polynomial.natDegree_le_of_degree_le (solvePolyA_degree_le n f)) (by omega)
  rw [Polynomial.eval_eq_sum_range' hnd,
    show Finset.range n = insert (n - 1) (Finset.range (n - 1)) by
      ext j; simp only [Finset.mem_insert, Finset.mem_range]; omega,
    Finset.sum_insert (by simp), solvePolyA_coeff_top]
  set rhsRem := -(-2 : ℝ) ^ n / (4 * (n.factorial : ℝ)) -
    (-1 : ℝ) ^ (n - 1) * (2 * f.coeff (n - 2) / coeffNext (n - 2)) -
    ∑ k ∈ Finset.range (n - 1), (-1 : ℝ) ^ k * vSeq n f (n - 2 - k)
  have hsum : ∑ k ∈ Finset.range (n - 1), (solvePolyA n f).coeff k * (-1 : ℝ) ^ k =
      uDenom n * (rhsRem / uDenom n) +
        ∑ k ∈ Finset.range (n - 1), (-1 : ℝ) ^ k * vSeq n f (n - 2 - k) := by
    have hterm : ∀ k ∈ Finset.range (n - 1), (solvePolyA n f).coeff k * (-1 : ℝ) ^ k =
        ((-1 : ℝ) ^ k * uSeq n (n - 2 - k)) * (rhsRem / uDenom n) +
          (-1 : ℝ) ^ k * vSeq n f (n - 2 - k) :=
      fun k hk ↦ by rw [solvePolyA_coeff_lt n f (Finset.mem_range.mp hk)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← uDenom]
  rw [hsum, mul_div_cancel₀ _ (uDenom_ne_zero hn)]; dsimp [rhsRem]; ring

private lemma solvePolyA_rec {n : ℕ} (hn : 2 ≤ n) {f : ℝ[X]} (hf : ∀ k ≥ n - 1, f.coeff k = 0)
    (m : ℕ) :
    coeffNext m * (solvePolyA n f).coeff (m + 1) + coeffCurr n m * (solvePolyA n f).coeff m =
      2 * f.coeff m := by
  by_cases hm_lt : m < n - 2
  · rw [solvePolyA_coeff_lt n f (by omega), solvePolyA_coeff_lt n f (by omega)]
    rw [show n - 2 - m = (n - 3 - m) + 1 by omega, uSeq_succ (by omega), vSeq_succ f (by omega),
      show n - 2 - ((n - 3 - m) + 1) = m by omega, show n - 3 - m = n - 2 - (m + 1) by omega]
    have hB_ne : coeffCurr n m ≠ 0 := (coeffCurr_pos (by omega)).ne'
    field_simp [hB_ne]; ring
  · by_cases hm_top : m = n - 2
    · subst hm_top; rw [show n - 2 + 1 = n - 1 by omega, solvePolyA_coeff_top,
        coeffCurr_sub_two hn, zero_mul, add_zero, mul_div_cancel₀ _ (coeffNext_pos _).ne']
    · rw [hf m (by omega), mul_zero]
      by_cases hm_eq : m = n - 1
      · subst hm_eq
        rw [show n - 1 + 1 = n by omega, solvePolyA_coeff_eq_zero_of_ge n f le_rfl hn,
          coeffCurr_sub_one (by omega), zero_mul, mul_zero, add_zero]
      · rw [solvePolyA_coeff_eq_zero_of_ge n f (by omega) hn,
          solvePolyA_coeff_eq_zero_of_ge n f (by omega) hn]; ring

private lemma solvePolyA_poly_eq {n : ℕ} (hn : 2 ≤ n) {f : ℝ[X]}
    (hf : ∀ k ≥ n - 1, f.coeff k = 0) :
    let a := solvePolyA n f
    let b := -a.comp (-X)
    let c := (-1 : ℝ) ^ n • b
    (1 - X) * a.derivative + C ((n : ℝ) - 3 / 2) * a + C (1 / 2) * (a + b).divX +
      C (1 / 2) * c = f := by
  intro a b c
  have hab0 : (a + b).coeff 0 = 0 := by simp [b, Polynomial.coeff_zero_eq_eval_zero]
  have hdiv : X * (a + b).divX = a + b := by
    have hx := Polynomial.X_mul_divX_add (a + b); rwa [hab0, Polynomial.C_0, add_zero] at hx
  have h2a : (2 : ℝ[X]) * C ((n : ℝ) - 3 / 2) = C (2 * (n : ℝ) - 3) := by
    rw [← C_ofNat, ← Polynomial.C_mul]; congr 1; ring
  have h2b : (2 : ℝ[X]) * C (1 / 2 : ℝ) = 1 := by
    rw [← C_ofNat, ← Polynomial.C_mul, ← Polynomial.C_1]; congr 1; norm_num
  have hmul : 2 * X * ((1 - X) * a.derivative + C ((n : ℝ) - 3 / 2) * a +
      C (1 / 2) * (a + b).divX + C (1 / 2) * c) = 2 * X * f := by
    have hLHS : 2 * X * ((1 - X) * a.derivative + C ((n : ℝ) - 3 / 2) * a +
        C (1 / 2) * (a + b).divX + C (1 / 2) * c) =
        2 * (X * a.derivative) - 2 * (X ^ 2 * a.derivative) +
          C (2 * (n : ℝ) - 3) * (X * a) + (a + b) + X * c := by
      linear_combination (X * a) * h2a + (X * (a + b).divX + X * c) * h2b + hdiv
    rw [hLHS]; ext k
    rcases k with _ | m
    · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
        Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_pow_mul', ite_false,
        Nat.reduceLeDiff, Polynomial.coeff_C_mul, hab0, mul_zero, sub_zero, add_zero]
      rw [show (2 : ℝ[X]) * X * f = C 2 * (X * f) by rw [← C_ofNat]; ring,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero]
    · have hb_c : ∀ j : ℕ, b.coeff j = -((-1 : ℝ) ^ j * a.coeff j) := fun j ↦ by
        simp [b, coeff_comp_neg_X]
      have h1 : (2 * (X * a.derivative)).coeff (m + 1) =
          2 * ((m : ℝ) + 1) * a.coeff (m + 1) := by
        simp only [Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_mul,
          Polynomial.coeff_derivative]; ring
      have h2 : (2 * (X ^ 2 * a.derivative)).coeff (m + 1) = 2 * (m : ℝ) * a.coeff m := by
        rw [Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow_mul']
        rcases m with _ | m
        · simp
        · rw [ite_eq_left (by omega), show m + 1 + 1 - 2 = m by omega,
            Polynomial.coeff_derivative]
          push_cast; ring
      have h3 : (C (2 * (n : ℝ) - 3) * (X * a)).coeff (m + 1) =
          (2 * (n : ℝ) - 3) * a.coeff m := by rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      have h4 : (a + b).coeff (m + 1) = (1 + (-1 : ℝ) ^ m) * a.coeff (m + 1) := by
        rw [Polynomial.coeff_add, hb_c, pow_succ']; ring
      have h5 : (X * c).coeff (m + 1) = -((-1 : ℝ) ^ (n + m) * a.coeff m) := by
        rw [Polynomial.coeff_X_mul]; simp only [c, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          hb_c, pow_add]; ring
      have hr : (2 * X * f).coeff (m + 1) = 2 * f.coeff m := by
        rw [mul_assoc, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_mul]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, h1, h2, h3, h4, h5, hr]
      have hrec := solvePolyA_rec hn hf m; dsimp [coeffNext, coeffCurr] at hrec; linarith
  exact mul_left_cancel₀ (fun h ↦ by
    have := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h; simp at this) hmul

private def rhsPoly (prevC : ℕ → ℝ[X]) (n : ℕ) : ℝ[X] :=
  -C (1 / 2) * ∑ j ∈ Finset.Ico 1 n, C ((-2 : ℝ) ^ j / (j.factorial : ℝ)) * prevC (n - j)

/-- First backstepping kernel polynomial $a_n \in \mathbb{R}[X]$ ($a_0 = 0$, $a_1 = 1/2$, and
for $n \ge 2$ the unique degree $\le n - 1$ solution of \eqref{eq:Rn}--\eqref{eq:Rndiag}). -/
def polyA : ℕ → ℝ[X]
  | 0 => 0
  | 1 => C (1 / 2)
  | n + 2 =>
    let prevC : ℕ → ℝ[X] := fun m ↦
      if m < n + 2 then ((-1 : ℝ) ^ m) • (-(polyA m).comp (-X)) else 0
    solvePolyA (n + 2) (rhsPoly prevC (n + 2))

/-- Second backstepping kernel polynomial $b_n(\sigma) = -a_n(-\sigma)$. -/
@[expose] def polyB (n : ℕ) : ℝ[X] := -(polyA n).comp (-X)
/-- Third backstepping kernel polynomial $c_n(\sigma) = (-1)^n b_n(\sigma)$. -/
@[expose] def polyC (n : ℕ) : ℝ[X] := ((-1 : ℝ) ^ n) • polyB n
/-- Fourth backstepping kernel polynomial $d_n(\sigma) = (-1)^n a_n(\sigma)$. -/
@[expose] def polyD (n : ℕ) : ℝ[X] := ((-1 : ℝ) ^ n) • polyA n

@[simp] theorem polyA_zero : polyA 0 = 0 := by rw [polyA]
@[simp] theorem polyB_zero : polyB 0 = 0 := by simp [polyB]
@[simp] theorem polyC_zero : polyC 0 = 0 := by simp [polyC]
@[simp] theorem polyD_zero : polyD 0 = 0 := by simp [polyD]

theorem polyB_def (n : ℕ) : polyB n = -(polyA n).comp (-X) := rfl
theorem polyC_def (n : ℕ) : polyC n = ((-1 : ℝ) ^ n) • polyB n := rfl
theorem polyD_def (n : ℕ) : polyD n = ((-1 : ℝ) ^ n) • polyA n := rfl
theorem polyB_eval (n : ℕ) (σ : ℝ) : (polyB n).eval σ = -(polyA n).eval (-σ) := by simp [polyB]
theorem polyC_eval (n : ℕ) (σ : ℝ) : (polyC n).eval σ = (-1 : ℝ) ^ n * (polyB n).eval σ := by
  simp [polyC, Polynomial.eval_smul]
theorem polyD_eval (n : ℕ) (σ : ℝ) : (polyD n).eval σ = (-1 : ℝ) ^ n * (polyA n).eval σ := by
  simp [polyD, Polynomial.eval_smul]

theorem polyD_eq_neg_comp (n : ℕ) : polyD n = -(polyC n).comp (-X) :=
  poly_eq_of_eval_eq fun σ ↦ by simp [polyD_eval, polyC_eval, polyB_eval]

theorem polyA_one : polyA 1 = C (1 / 2) := by rw [polyA]
theorem polyB_one : polyB 1 = C (-1 / 2) :=
  poly_eq_of_eval_eq fun σ ↦ by simp [polyB_eval, polyA_one]; norm_num
theorem polyC_one : polyC 1 = C (1 / 2) :=
  poly_eq_of_eval_eq fun σ ↦ by simp [polyC_eval, polyB_one]; norm_num
theorem polyD_one : polyD 1 = C (-1 / 2) :=
  poly_eq_of_eval_eq fun σ ↦ by simp [polyD_eval, polyA_one]; norm_num

/-- Degree bound $\deg a_n \le n - 1$ for $n \ge 1$ (and $\deg a_0 = \bot \le 0$). -/
theorem polyA_degree_le (n : ℕ) : (polyA n).degree ≤ (n - 1 : ℕ) := by
  rcases n with _ | _ | m
  · simp
  · simp [polyA_one]
  · rw [polyA]; exact solvePolyA_degree_le (m + 2) _

theorem polyB_degree_le (n : ℕ) : (polyB n).degree ≤ (n - 1 : ℕ) := by
  rw [polyB, Polynomial.degree_neg]
  by_cases ha : polyA n = 0
  · simp [ha]
  · have hnd : ((polyA n).comp (-X)).natDegree ≤ n - 1 := by
      rw [Polynomial.natDegree_comp]
      simpa using Polynomial.natDegree_le_of_degree_le (polyA_degree_le n)
    exact Polynomial.degree_le_natDegree.trans (by exact_mod_cast hnd)

theorem polyC_degree_le (n : ℕ) : (polyC n).degree ≤ (n - 1 : ℕ) :=
  (Polynomial.degree_smul_le _ _).trans (polyB_degree_le n)
theorem polyD_degree_le (n : ℕ) : (polyD n).degree ≤ (n - 1 : ℕ) :=
  (Polynomial.degree_smul_le _ _).trans (polyA_degree_le n)

private lemma rhsPoly_coeff_eq_zero {n : ℕ} {prevC : ℕ → ℝ[X]}
    (hdeg : ∀ m, 1 ≤ m → m < n → (prevC m).degree ≤ (m - 1 : ℕ))
    {k : ℕ} (hk : n - 1 ≤ k) : (rhsPoly prevC n).coeff k = 0 := by
  rw [rhsPoly, ← Polynomial.C_neg, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j hj ↦ ?_)
  rw [Finset.mem_Ico] at hj; rw [Polynomial.coeff_C_mul]
  exact mul_eq_zero_of_right _ ((Polynomial.degree_le_iff_coeff_zero _ _).mp
    (hdeg (n - j) (by omega) (by omega)) k (by exact_mod_cast (by omega : n - j - 1 < k)))

/-- Boundary cancellation $a_n(0) + b_n(0) = 0$ from \eqref{eq:branchcond}. -/
@[simp] theorem polyA_add_polyB_eval_zero (n : ℕ) : (polyA n).eval 0 + (polyB n).eval 0 = 0 := by
  simp [polyB]

/-- Boundary cancellation $c_n(0) + d_n(0) = 0$ from \eqref{eq:branchcond}. -/
@[simp] theorem polyC_add_polyD_eval_zero (n : ℕ) : (polyC n).eval 0 + (polyD n).eval 0 = 0 := by
  simp only [polyC_eval, polyD_eval, polyB_eval, neg_zero]; ring

/-- Diagonal datum $b_n(1) = (-2)^n / (4 n!)$ of \eqref{eq:Rndiag} for $n \ge 1$. -/
theorem polyB_eval_one {n : ℕ} (hn : 1 ≤ n) :
    (polyB n).eval 1 = (-2 : ℝ) ^ n / (4 * (n.factorial : ℝ)) := by
  rcases n with _ | _ | m
  · omega
  · rw [polyB_one, Polynomial.eval_C]; norm_num
  · rw [polyB_eval, polyA, solvePolyA_eval_neg_one (by omega)]; ring

/-- Diagonal datum $c_n(1) = 2^n / (4 n!)$ of \eqref{eq:Rndiag} for $n \ge 1$. -/
theorem polyC_eval_one {n : ℕ} (hn : 1 ≤ n) :
    (polyC n).eval 1 = (2 : ℝ) ^ n / (4 * (n.factorial : ℝ)) := by
  rw [polyC_eval, polyB_eval_one hn, mul_div_assoc',
    show (-1 : ℝ) ^ n * (-2 : ℝ) ^ n = (2 : ℝ) ^ n by rw [← mul_pow]; norm_num]

/-- Order-$n$ polynomial equation \eqref{eq:Rna} in $\mathbb{R}[X]$ for $n \ge 1$. -/
theorem poly_system_a {n : ℕ} (hn : 1 ≤ n) :
    (1 - X) * (polyA n).derivative + C ((n : ℝ) - 3 / 2) * polyA n +
        C (1 / 2) * (polyA n + polyB n).divX + C (1 / 2) * polyC n =
      -C (1 / 2) * ∑ j ∈ Finset.Ico 1 n,
        C ((-2 : ℝ) ^ j / (j.factorial : ℝ)) * polyC (n - j) := by
  rcases n with _ | _ | m
  · omega
  · simp only [polyA_one, polyB_one, polyC_one, Polynomial.derivative_C, mul_zero, zero_add,
      Finset.Ico_self, Finset.sum_empty, Nat.cast_one]
    have hab : C (1 / 2 : ℝ) + C (-1 / 2 : ℝ) = 0 := by rw [← Polynomial.C_add]; norm_num
    rw [hab, Polynomial.divX_zero, mul_zero, add_zero, ← Polynomial.C_mul, ← Polynomial.C_mul,
      ← Polynomial.C_add]; norm_num
  · let prevC : ℕ → ℝ[X] := fun k ↦
      if k < m + 2 then ((-1 : ℝ) ^ k) • (-(polyA k).comp (-X)) else 0
    have hsum : rhsPoly prevC (m + 2) = -C (1 / 2) * ∑ j ∈ Finset.Ico 1 (m + 2),
        C ((-2 : ℝ) ^ j / (j.factorial : ℝ)) * polyC (m + 2 - j) := by
      rw [rhsPoly]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      simp only [prevC, show m + 2 - j < m + 2 by omega, ↓reduceIte, polyC, polyB]
    have hdeg_prev : ∀ k, 1 ≤ k → k < m + 2 → (prevC k).degree ≤ (k - 1 : ℕ) := fun k _ hk2 ↦ by
      change (if k < m + 2 then ((-1 : ℝ) ^ k) • (-(polyA k).comp (-X)) else 0).degree ≤ _
      rw [ite_eq_left hk2]; exact polyC_degree_le k
    have hsolve := solvePolyA_poly_eq (n := m + 2) (by omega)
      (fun k hk ↦ rhsPoly_coeff_eq_zero hdeg_prev hk)
    dsimp only at hsolve; rw [← hsum]
    have hA : polyA (m + 2) = solvePolyA (m + 2) (rhsPoly prevC (m + 2)) := by rw [polyA]
    change (1 - X) * (polyA (m + 2)).derivative + C (((m + 2 : ℕ) : ℝ) - 3 / 2) * polyA (m + 2) +
        C (1 / 2) * (polyA (m + 2) + polyB (m + 2)).divX + C (1 / 2) * polyC (m + 2) =
      rhsPoly prevC (m + 2)
    rw [polyC_def, polyB_def, hA]; exact hsolve

private lemma comp_neg_X_divX {p : ℝ[X]} (hp0 : p.coeff 0 = 0) :
    (p.comp (-X)).divX = -(p.divX.comp (-X)) := by
  have h1 : X * p.divX = p := by
    have := Polynomial.X_mul_divX_add p; rwa [hp0, Polynomial.C_0, add_zero] at this
  have h2 : (-X) * (p.divX.comp (-X)) = p.comp (-X) := by
    simpa using congrArg (fun q : ℝ[X] ↦ q.comp (-X)) h1
  have h4 : X * (p.comp (-X)).divX = p.comp (-X) := by
    have hp_neg0 : (p.comp (-X)).coeff 0 = 0 := by
      simpa [Polynomial.coeff_zero_eq_eval_zero] using hp0
    have hx := Polynomial.X_mul_divX_add (p.comp (-X))
    rwa [hp_neg0, Polynomial.C_0, add_zero] at hx
  exact mul_left_cancel₀ Polynomial.X_ne_zero (h4.trans (by linear_combination -h2))

/-- Order-$n$ polynomial equation \eqref{eq:Rnb} in $\mathbb{R}[X]$ for $n \ge 1$. -/
theorem poly_system_b {n : ℕ} (hn : 1 ≤ n) :
    -(1 + X) * (polyB n).derivative + C ((n : ℝ) - 3 / 2) * polyB n -
        C (1 / 2) * (polyA n + polyB n).divX + C (1 / 2) * polyD n =
      -C (1 / 2) * ∑ j ∈ Finset.Ico 1 n,
        C ((-2 : ℝ) ^ j / (j.factorial : ℝ)) * polyD (n - j) := by
  have ha := congrArg (fun q : ℝ[X] ↦ -(q.comp (-X))) (poly_system_a hn)
  have hB' : (polyB n).derivative = (polyA n).derivative.comp (-X) := by
    rw [polyB, Polynomial.derivative_neg, Polynomial.derivative_comp, Polynomial.derivative_neg,
      Polynomial.derivative_X]; ring
  have hab0 : (polyA n + polyB n).coeff 0 = 0 := by simp [Polynomial.coeff_zero_eq_eval_zero]
  have hab_comp : (polyA n + polyB n).comp (-X) = -(polyA n + polyB n) := by
    rw [Polynomial.add_comp, polyB, Polynomial.neg_comp, Polynomial.comp_assoc]; simp [add_comm]
  have hdiv_eq : (polyA n + polyB n).divX.comp (-X) = (polyA n + polyB n).divX := by
    have hdiv := comp_neg_X_divX hab0
    have hneg : ∀ q : ℝ[X], (-q).divX = -q.divX := fun q ↦ by ext k; simp [Polynomial.coeff_divX]
    rw [hab_comp, hneg] at hdiv; exact neg_inj.mp hdiv.symm
  have hLHS : -((1 - X) * (polyA n).derivative + C ((n : ℝ) - 3 / 2) * polyA n +
      C (1 / 2) * (polyA n + polyB n).divX + C (1 / 2) * polyC n).comp (-X) =
      -(1 + X) * (polyB n).derivative + C ((n : ℝ) - 3 / 2) * polyB n -
        C (1 / 2) * (polyA n + polyB n).divX + C (1 / 2) * polyD n := by
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp,
      Polynomial.X_comp, Polynomial.C_comp, hdiv_eq, ← hB']
    rw [show (polyA n).comp (-X) = -polyB n by rw [polyB, neg_neg],
      show (polyC n).comp (-X) = -polyD n by rw [polyD_eq_neg_comp, neg_neg]]; ring
  have hRHS : -(-C (1 / 2) * ∑ j ∈ Finset.Ico 1 n,
      C ((-2 : ℝ) ^ j / (j.factorial : ℝ)) * polyC (n - j)).comp (-X) =
      -C (1 / 2) * ∑ j ∈ Finset.Ico 1 n,
        C ((-2 : ℝ) ^ j / (j.factorial : ℝ)) * polyD (n - j) := by
    simp only [Polynomial.neg_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.sum_comp, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [polyD_eq_neg_comp]; ring
  rwa [hLHS, hRHS] at ha

private lemma neg_one_pow_mul_rhs_sum {n : ℕ} (f g : ℕ → ℝ[X])
    (hfg : ∀ j ∈ Finset.Ico 1 n, ((-1 : ℝ) ^ (n - j)) • f (n - j) = g (n - j)) :
    ((-1 : ℝ) ^ n) • (-C (1 / 2) * ∑ j ∈ Finset.Ico 1 n,
        C ((-2 : ℝ) ^ j / (j.factorial : ℝ)) * f (n - j)) =
      -C (1 / 2) * ∑ j ∈ Finset.Ico 1 n,
        C ((2 : ℝ) ^ j / (j.factorial : ℝ)) * g (n - j) := by
  refine poly_eq_of_eval_eq fun σ ↦ ?_
  simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_C, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_Ico.mp hj
  have hfg' : (-1 : ℝ) ^ (n - j) * (f (n - j)).eval σ = (g (n - j)).eval σ := by
    simpa [Polynomial.eval_smul] using congrArg (Polynomial.eval σ) (hfg j hj)
  have hnj : (-1 : ℝ) ^ n * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (n - j) := by
    rw [← pow_add, show n + j = 2 * j + (n - j) by omega, pow_add, pow_mul]; norm_num
  have h1 : (-1 : ℝ) ^ n * (-2 : ℝ) ^ j = (2 : ℝ) ^ j * (-1 : ℝ) ^ (n - j) := by
    rw [show (-2 : ℝ) ^ j = (-1 : ℝ) ^ j * (2 : ℝ) ^ j by rw [← mul_pow]; norm_num,
      ← mul_assoc, hnj, mul_comm]
  rw [← hfg']; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]
  rw [h1]; ring

private lemma coeff_divX_smul (r : ℝ) (p : ℝ[X]) : (r • p).divX = r • p.divX := by
  ext k; simp [Polynomial.coeff_divX]

/-- Order-$n$ polynomial equation \eqref{eq:Rnc} in $\mathbb{R}[X]$ for $n \ge 1$. -/
theorem poly_system_c {n : ℕ} (hn : 1 ≤ n) :
    -(1 + X) * (polyC n).derivative + C ((n : ℝ) - 3 / 2) * polyC n -
        C (1 / 2) * (polyC n + polyD n).divX + C (1 / 2) * polyA n =
      -C (1 / 2) * ∑ j ∈ Finset.Ico 1 n,
        C ((2 : ℝ) ^ j / (j.factorial : ℝ)) * polyA (n - j) := by
  have hb := congrArg (fun q : ℝ[X] ↦ ((-1 : ℝ) ^ n) • q) (poly_system_b hn)
  have hpow2 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hdiv : ((-1 : ℝ) ^ n) • (polyA n + polyB n).divX = (polyC n + polyD n).divX := by
    rw [← coeff_divX_smul, smul_add, add_comm, ← polyD_def, ← polyC_def, add_comm]
  rw [neg_one_pow_mul_rhs_sum polyD polyA fun j _ ↦ by
      rw [polyD, smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num] at hb
  simp only [smul_add, smul_sub, ← mul_smul_comm] at hb
  rwa [← Polynomial.derivative_smul, ← polyC_def, hdiv, polyD_def, smul_smul, hpow2,
    one_smul] at hb

/-- Order-$n$ polynomial equation \eqref{eq:Rnd} in $\mathbb{R}[X]$ for $n \ge 1$. -/
theorem poly_system_d {n : ℕ} (hn : 1 ≤ n) :
    (1 - X) * (polyD n).derivative + C ((n : ℝ) - 3 / 2) * polyD n +
        C (1 / 2) * (polyC n + polyD n).divX + C (1 / 2) * polyB n =
      -C (1 / 2) * ∑ j ∈ Finset.Ico 1 n,
        C ((2 : ℝ) ^ j / (j.factorial : ℝ)) * polyB (n - j) := by
  have ha := congrArg (fun q : ℝ[X] ↦ ((-1 : ℝ) ^ n) • q) (poly_system_a hn)
  have hpow2 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hdiv : ((-1 : ℝ) ^ n) • (polyA n + polyB n).divX = (polyC n + polyD n).divX := by
    rw [← coeff_divX_smul, smul_add, add_comm, ← polyD_def, ← polyC_def, add_comm]
  rw [neg_one_pow_mul_rhs_sum polyC polyB fun j _ ↦ by
      rw [polyC, smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num] at ha
  simp only [smul_add, ← mul_smul_comm] at ha
  rwa [← Polynomial.derivative_smul, ← polyD_def, hdiv, polyC_def, smul_smul, hpow2,
    one_smul] at ha

/-- At $\sigma = 1$, $a_n(1) = 0$ for all $n \ge 2$. -/
theorem polyA_eval_one_eq_zero {n : ℕ} (hn : 2 ≤ n) : (polyA n).eval 1 = 0 := by
  have ha := congrArg (Polynomial.eval 1) (poly_system_a (by omega : 1 ≤ n))
  have hdiv_eval : ((polyA n + polyB n).divX).eval 1 = (polyA n).eval 1 + (polyB n).eval 1 := by
    have h0 : (polyA n + polyB n).eval 0 = 0 := by
      rw [Polynomial.eval_add, polyA_add_polyB_eval_zero]
    simpa [Polynomial.eval_add] using divX_eval_of_eval_zero h0 one_ne_zero
  have hsum_eval : ∑ j ∈ Finset.Ico 1 n,
      ((-2 : ℝ) ^ j / (j.factorial : ℝ)) * (polyC (n - j)).eval 1 =
      (2 : ℝ) ^ n / (4 * (n.factorial : ℝ)) *
        ∑ j ∈ Finset.Ico 1 n, ((Nat.choose n j : ℕ) : ℝ) * (-1 : ℝ) ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj; rw [polyC_eval_one (by omega)]
    have hfac : (n.factorial : ℝ) = (j.factorial : ℝ) * ((n - j).factorial : ℝ) *
        ((Nat.choose n j : ℕ) : ℝ) := by
      exact_mod_cast (by linarith [Nat.choose_mul_factorial_mul_factorial hj.2.le] :
        n.factorial = j.factorial * (n - j).factorial * n.choose j)
    have hpow2 : (-2 : ℝ) ^ j * (2 : ℝ) ^ (n - j) = (2 : ℝ) ^ n * (-1 : ℝ) ^ j := by
      rw [show (-2 : ℝ) ^ j = (-1 : ℝ) ^ j * (2 : ℝ) ^ j by rw [← mul_pow]; norm_num,
        mul_assoc, mul_comm ((2 : ℝ) ^ j), ← pow_add, Nat.sub_add_cancel hj.2.le, mul_comm]
    have hne : (j.factorial : ℝ) ≠ 0 ∧ ((n - j).factorial : ℝ) ≠ 0 ∧ (n.factorial : ℝ) ≠ 0 :=
      ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)⟩
    field_simp [hne.1, hne.2.1, hne.2.2]
    rw [hfac] at *
    linear_combination (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) * hpow2
  have hbinom : ∑ j ∈ Finset.Ico 1 n, ((Nat.choose n j : ℕ) : ℝ) * (-1 : ℝ) ^ j =
      -1 - (-1 : ℝ) ^ n := by
    have hfull : ∑ j ∈ Finset.range (n + 1), ((Nat.choose n j : ℕ) : ℝ) * (-1 : ℝ) ^ j = 0 := by
      have h := add_pow (-1 : ℝ) (1 : ℝ) n
      simp only [neg_add_cancel, zero_pow (by omega : n ≠ 0), one_pow] at h
      simpa [mul_comm] using h.symm
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
      Finset.sum_range_eq_add_Ico _ (by omega)] at hfull
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at hfull; linarith
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_neg, Polynomial.eval_finsetSum,
    sub_self, zero_mul, zero_add, hdiv_eval] at ha
  rw [hsum_eval, hbinom, polyB_eval_one (by omega), polyC_eval_one (by omega)] at ha
  rw [← show (2 : ℝ) ^ n * (-1 : ℝ) ^ n = (-2 : ℝ) ^ n by rw [← mul_pow]; norm_num] at ha
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact (mul_eq_zero.mp
    (by linear_combination ha : ((n : ℝ) - 1) * (polyA n).eval 1 = 0)).resolve_left (by linarith)

/-- At $\sigma = 1$, $d_n(1) = 0$ for all $n \ge 2$. -/
theorem polyD_eval_one_eq_zero {n : ℕ} (hn : 2 ≤ n) : (polyD n).eval 1 = 0 := by
  rw [polyD_eval, polyA_eval_one_eq_zero hn, mul_zero]

/-! ### Section 2: Weighted $\sigma$-IBP Cancellation, Uniqueness, and Low Orders -/

/-- If a function is continuous and nonnegative on $[a, b]$ ($a \le b$) with zero integral on
$a..b$, then it vanishes identically on $(a, b)$. -/
theorem continuousOn_eq_zero_on_Ioo_of_integral_eq_zero {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hf_nn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hint : ∫ x in a..b, f x = 0) : ∀ x ∈ Set.Ioo a b, f x = 0 := by
  have hfi : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf_cont.integrableOn_Icc
  have hae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] f :=
    (ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun x hx ↦ hf_nn x (Set.Ioc_subset_Icc_self hx))
  have hae : f =ᵐ[volume.restrict (Set.Ioc a b)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab hae_nn hfi).mp hint
  exact Measure.eqOn_open_of_ae_eq (MeasureTheory.ae_mono (Measure.restrict_mono
    Set.Ioo_subset_Ioc_self le_rfl) hae) isOpen_Ioo (hf_cont.mono Set.Ioo_subset_Icc_self)
    continuousOn_const

/-- Exact $\sigma$-weighted integration-by-parts cancellation \eqref{eq:sigcancel} on any
subinterval $[s_0, s_1] \subseteq (0, \infty)$. -/
theorem sigma_ibp_identity_interval {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs : s₀ ≤ s₁)
    {a a' b b' c c' d d' : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc s₀ s₁)) (hb : ContinuousOn b (Set.Icc s₀ s₁))
    (hc : ContinuousOn c (Set.Icc s₀ s₁)) (hd : ContinuousOn d (Set.Icc s₀ s₁))
    (ha' : ∀ σ ∈ Set.Ioo s₀ s₁, HasDerivAt a (a' σ) σ)
    (hb' : ∀ σ ∈ Set.Ioo s₀ s₁, HasDerivAt b (b' σ) σ)
    (hc' : ∀ σ ∈ Set.Ioo s₀ s₁, HasDerivAt c (c' σ) σ)
    (hd' : ∀ σ ∈ Set.Ioo s₀ s₁, HasDerivAt d (d' σ) σ)
    (hca' : ContinuousOn a' (Set.Icc s₀ s₁)) (hcb' : ContinuousOn b' (Set.Icc s₀ s₁))
    (hcc' : ContinuousOn c' (Set.Icc s₀ s₁)) (hcd' : ContinuousOn d' (Set.Icc s₀ s₁)) :
    ∫ σ in s₀..s₁,
        (σ * a σ * ((1 - σ) * a' σ + (a σ + b σ) / (2 * σ)) +
          σ * b σ * (-(1 + σ) * b' σ - (a σ + b σ) / (2 * σ)) +
          σ * c σ * (-(1 + σ) * c' σ - (c σ + d σ) / (2 * σ)) +
          σ * d σ * ((1 - σ) * d' σ + (c σ + d σ) / (2 * σ))) =
      ((1 / 2 : ℝ) * s₁ * (1 - s₁) * (a s₁ ^ 2 + d s₁ ^ 2) -
        (1 / 2 : ℝ) * s₁ * (1 + s₁) * (b s₁ ^ 2 + c s₁ ^ 2)) -
      ((1 / 2 : ℝ) * s₀ * (1 - s₀) * (a s₀ ^ 2 + d s₀ ^ 2) -
        (1 / 2 : ℝ) * s₀ * (1 + s₀) * (b s₀ ^ 2 + c s₀ ^ 2)) +
      ∫ σ in s₀..s₁, σ * (a σ ^ 2 + b σ ^ 2 + c σ ^ 2 + d σ ^ 2) := by
  let F : ℝ → ℝ := fun σ ↦ (1 / 2 : ℝ) * σ * (1 - σ) * (a σ ^ 2 + d σ ^ 2) -
    (1 / 2 : ℝ) * σ * (1 + σ) * (b σ ^ 2 + c σ ^ 2)
  let G : ℝ → ℝ := fun σ ↦
    σ * a σ * ((1 - σ) * a' σ + (a σ + b σ) / (2 * σ)) +
      σ * b σ * (-(1 + σ) * b' σ - (a σ + b σ) / (2 * σ)) +
      σ * c σ * (-(1 + σ) * c' σ - (c σ + d σ) / (2 * σ)) +
      σ * d σ * ((1 - σ) * d' σ + (c σ + d σ) / (2 * σ)) -
      σ * (a σ ^ 2 + b σ ^ 2 + c σ ^ 2 + d σ ^ 2)
  have hF_deriv : ∀ σ ∈ Set.Ioo s₀ s₁, HasDerivAt F (G σ) σ := fun σ hσ ↦ by
    have hσ0 : σ ≠ 0 := (lt_trans hs₀ hσ.1).ne'
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 σ := hasDerivAt_id' σ
    have hw1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t * (1 - t)) (1 / 2 - σ) σ :=
      ((hid.const_mul (1 / 2 : ℝ)).fun_mul ((hasDerivAt_const σ (1 : ℝ)).fun_sub hid)).congr_deriv
        (by ring)
    have hw2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t * (1 + t)) (1 / 2 + σ) σ :=
      ((hid.const_mul (1 / 2 : ℝ)).fun_mul ((hasDerivAt_const σ (1 : ℝ)).fun_add hid)).congr_deriv
        (by ring)
    have h1 := hw1.fun_mul (((ha' σ hσ).fun_pow 2).fun_add ((hd' σ hσ).fun_pow 2))
    have h2 := hw2.fun_mul (((hb' σ hσ).fun_pow 2).fun_add ((hc' σ hσ).fun_pow 2))
    exact (h1.fun_sub h2).congr_deriv (by dsimp [G]; field_simp [hσ0]; ring)
  have hG_eq : Set.EqOn G (fun σ ↦
      (1 / 2 - σ) * (a σ ^ 2 + d σ ^ 2) +
        (1 / 2 * σ * (1 - σ)) * (2 * a σ * a' σ + 2 * d σ * d' σ) -
      ((1 / 2 + σ) * (b σ ^ 2 + c σ ^ 2) +
        (1 / 2 * σ * (1 + σ)) * (2 * b σ * b' σ + 2 * c σ * c' σ))) (Set.Icc s₀ s₁) :=
    fun σ hσ ↦ by dsimp [G]; field_simp [(lt_of_lt_of_le hs₀ hσ.1).ne']; ring
  have hG_cont : ContinuousOn G (Set.Icc s₀ s₁) := by
    refine ContinuousOn.congr ?_ hG_eq
    have h1 : ContinuousOn (fun σ : ℝ ↦ (1 / 2 - σ) * (a σ ^ 2 + d σ ^ 2)) (Set.Icc s₀ s₁) :=
      (continuousOn_const.sub continuousOn_id).mul ((ha.pow 2).add (hd.pow 2))
    have h2 : ContinuousOn (fun σ : ℝ ↦ (1 / 2 * σ * (1 - σ)) *
        (2 * a σ * a' σ + 2 * d σ * d' σ)) (Set.Icc s₀ s₁) :=
      ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id)).mul
        (((continuousOn_const.mul ha).mul hca').add ((continuousOn_const.mul hd).mul hcd'))
    have h3 : ContinuousOn (fun σ : ℝ ↦ (1 / 2 + σ) * (b σ ^ 2 + c σ ^ 2)) (Set.Icc s₀ s₁) :=
      (continuousOn_const.add continuousOn_id).mul ((hb.pow 2).add (hc.pow 2))
    have h4 : ContinuousOn (fun σ : ℝ ↦ (1 / 2 * σ * (1 + σ)) *
        (2 * b σ * b' σ + 2 * c σ * c' σ)) (Set.Icc s₀ s₁) :=
      ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.add continuousOn_id)).mul
        (((continuousOn_const.mul hb).mul hcb').add ((continuousOn_const.mul hc).mul hcc'))
    exact (h1.add h2).sub (h3.add h4)
  have hF_cont : ContinuousOn F (Set.Icc s₀ s₁) :=
    (((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id)).mul
      ((ha.pow 2).add (hd.pow 2))).sub
    (((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.add continuousOn_id)).mul
      ((hb.pow 2).add (hc.pow 2)))
  have hG_int : IntervalIntegrable G volume s₀ s₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr hG_cont.integrableOn_Icc
  have h2_int : IntervalIntegrable (fun σ ↦ σ * (a σ ^ 2 + b σ ^ 2 + c σ ^ 2 + d σ ^ 2))
      volume s₀ s₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr
      (continuousOn_id.mul ((((ha.pow 2).add (hb.pow 2)).add (hc.pow 2)).add
        (hd.pow 2))).integrableOn_Icc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hF_cont hF_deriv hG_int
  have hsub := intervalIntegral.integral_add hG_int h2_int
  rw [show (fun σ ↦ G σ + σ * (a σ ^ 2 + b σ ^ 2 + c σ ^ 2 + d σ ^ 2)) = fun σ ↦
      σ * a σ * ((1 - σ) * a' σ + (a σ + b σ) / (2 * σ)) +
        σ * b σ * (-(1 + σ) * b' σ - (a σ + b σ) / (2 * σ)) +
        σ * c σ * (-(1 + σ) * c' σ - (c σ + d σ) / (2 * σ)) +
        σ * d σ * ((1 - σ) * d' σ + (c σ + d σ) / (2 * σ)) from
    funext fun σ ↦ by dsimp [G]; ring] at hsub
  change ∫ σ in s₀..s₁, G σ = F s₁ - F s₀ at hftc; dsimp [F] at hftc; linarith

/-- Polynomial $\sigma$-weighted integration-by-parts cancellation \eqref{eq:sigcancel} on
$[0, 1]$ when $a(0) + b(0) = 0$ and $c(0) + d(0) = 0$. -/
theorem sigma_ibp_identity_zero_one {a b c d : ℝ[X]}
    (hab0 : a.eval 0 + b.eval 0 = 0) (hcd0 : c.eval 0 + d.eval 0 = 0) :
    ∫ σ in (0 : ℝ)..1,
        (σ * a.eval σ * ((1 - σ) * a.derivative.eval σ + 1 / 2 * (a + b).divX.eval σ) +
          σ * b.eval σ * (-(1 + σ) * b.derivative.eval σ - 1 / 2 * (a + b).divX.eval σ) +
          σ * c.eval σ * (-(1 + σ) * c.derivative.eval σ - 1 / 2 * (c + d).divX.eval σ) +
          σ * d.eval σ * ((1 - σ) * d.derivative.eval σ + 1 / 2 * (c + d).divX.eval σ)) =
      -(b.eval 1 ^ 2 + c.eval 1 ^ 2) +
        ∫ σ in (0 : ℝ)..1,
          σ * (a.eval σ ^ 2 + b.eval σ ^ 2 + c.eval σ ^ 2 + d.eval σ ^ 2) := by
  let F : ℝ[X] := C (1 / 2) * X * (1 - X) * (a ^ 2 + d ^ 2) -
    C (1 / 2) * X * (1 + X) * (b ^ 2 + c ^ 2)
  have heval : ∀ σ : ℝ,
      σ * a.eval σ * ((1 - σ) * a.derivative.eval σ + 1 / 2 * (a + b).divX.eval σ) +
        σ * b.eval σ * (-(1 + σ) * b.derivative.eval σ - 1 / 2 * (a + b).divX.eval σ) +
        σ * c.eval σ * (-(1 + σ) * c.derivative.eval σ - 1 / 2 * (c + d).divX.eval σ) +
        σ * d.eval σ * ((1 - σ) * d.derivative.eval σ + 1 / 2 * (c + d).divX.eval σ) =
      F.derivative.eval σ + σ * (a.eval σ ^ 2 + b.eval σ ^ 2 + c.eval σ ^ 2 + d.eval σ ^ 2) := by
    intro σ
    have hF' : F.derivative.eval σ =
        (1 / 2 - σ) * (a.eval σ ^ 2 + d.eval σ ^ 2) +
          σ * (1 - σ) * (a.eval σ * a.derivative.eval σ + d.eval σ * d.derivative.eval σ) -
        (1 / 2 + σ) * (b.eval σ ^ 2 + c.eval σ ^ 2) -
          σ * (1 + σ) * (b.eval σ * b.derivative.eval σ + c.eval σ * c.derivative.eval σ) := by
      simp only [F, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_add,
        Polynomial.derivative_pow, zero_mul, zero_add, mul_one, Polynomial.eval_zero,
        Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, Nat.cast_ofNat]; ring
    rw [hF']
    rcases eq_or_ne σ 0 with rfl | hσ
    · have h1 : a.eval 0 ^ 2 = b.eval 0 ^ 2 := by linear_combination (a.eval 0 - b.eval 0) * hab0
      have h2 : c.eval 0 ^ 2 = d.eval 0 ^ 2 := by linear_combination (c.eval 0 - d.eval 0) * hcd0
      simp; linarith
    · have hab_div : σ * (a + b).divX.eval σ = a.eval σ + b.eval σ := by
        rw [divX_eval_of_eval_zero (by simpa [Polynomial.eval_add] using hab0) hσ,
          mul_div_cancel₀ _ hσ, Polynomial.eval_add]
      have hcd_div : σ * (c + d).divX.eval σ = c.eval σ + d.eval σ := by
        rw [divX_eval_of_eval_zero (by simpa [Polynomial.eval_add] using hcd0) hσ,
          mul_div_cancel₀ _ hσ, Polynomial.eval_add]
      linear_combination (1 / 2 * a.eval σ - 1 / 2 * b.eval σ) * hab_div +
        (-(1 / 2) * c.eval σ + 1 / 2 * d.eval σ) * hcd_div
  simp_rw [heval]
  have h1 : IntervalIntegrable (fun σ ↦ F.derivative.eval σ) volume 0 1 :=
    F.derivative.continuous.intervalIntegrable 0 1
  have h2 : IntervalIntegrable
      (fun σ ↦ σ * (a.eval σ ^ 2 + b.eval σ ^ 2 + c.eval σ ^ 2 + d.eval σ ^ 2)) volume 0 1 :=
    (continuous_id.fun_mul ((((a.continuous.fun_pow 2).fun_add
      (b.continuous.fun_pow 2)).fun_add (c.continuous.fun_pow 2)).fun_add
      (d.continuous.fun_pow 2))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦ F.hasDerivAt σ) h1]
  have hF1 : F.eval 1 = -(b.eval 1 ^ 2 + c.eval 1 ^ 2) := by simp [F]; ring
  have hF0 : F.eval 0 = 0 := by simp [F]
  rw [hF1, hF0, sub_zero]

/-- Uniqueness for the polynomial two-point system \eqref{eq:Rn}--\eqref{eq:Rndiag} of degree
$\le n - 1$ for every $n \ge 1$. -/
theorem poly_system_unique {n : ℕ} (hn : 1 ≤ n) {a b c d : ℝ[X]}
    (ha_deg : a.degree ≤ (n - 1 : ℕ)) (hb_deg : b.degree ≤ (n - 1 : ℕ))
    (hc_deg : c.degree ≤ (n - 1 : ℕ)) (hd_deg : d.degree ≤ (n - 1 : ℕ))
    (hab0 : a.eval 0 + b.eval 0 = 0) (hcd0 : c.eval 0 + d.eval 0 = 0)
    (hb1 : b.eval 1 = (-2 : ℝ) ^ n / (4 * (n.factorial : ℝ)))
    (hc1 : c.eval 1 = (2 : ℝ) ^ n / (4 * (n.factorial : ℝ)))
    (heqA : (1 - X) * a.derivative + C ((n : ℝ) - 3 / 2) * a +
        C (1 / 2) * (a + b).divX + C (1 / 2) * c =
      -C (1 / 2) * ∑ j ∈ Finset.Ico 1 n,
        C ((-2 : ℝ) ^ j / (j.factorial : ℝ)) * polyC (n - j))
    (heqB : -(1 + X) * b.derivative + C ((n : ℝ) - 3 / 2) * b -
        C (1 / 2) * (a + b).divX + C (1 / 2) * d =
      -C (1 / 2) * ∑ j ∈ Finset.Ico 1 n,
        C ((-2 : ℝ) ^ j / (j.factorial : ℝ)) * polyD (n - j))
    (heqC : -(1 + X) * c.derivative + C ((n : ℝ) - 3 / 2) * c -
        C (1 / 2) * (c + d).divX + C (1 / 2) * a =
      -C (1 / 2) * ∑ j ∈ Finset.Ico 1 n,
        C ((2 : ℝ) ^ j / (j.factorial : ℝ)) * polyA (n - j))
    (heqD : (1 - X) * d.derivative + C ((n : ℝ) - 3 / 2) * d +
        C (1 / 2) * (c + d).divX + C (1 / 2) * b =
      -C (1 / 2) * ∑ j ∈ Finset.Ico 1 n,
        C ((2 : ℝ) ^ j / (j.factorial : ℝ)) * polyB (n - j)) :
    a = polyA n ∧ b = polyB n ∧ c = polyC n ∧ d = polyD n := by
  let da := a - polyA n; let db := b - polyB n
  let dc := c - polyC n; let dd := d - polyD n
  have hdab0 : da.eval 0 + db.eval 0 = 0 := by
    simp [da, db]; linarith [hab0, polyA_add_polyB_eval_zero n]
  have hdcd0 : dc.eval 0 + dd.eval 0 = 0 := by
    simp [dc, dd]; linarith [hcd0, polyC_add_polyD_eval_zero n]
  have hdb1 : db.eval 1 = 0 := by simp [db, hb1, polyB_eval_one hn]
  have hdc1 : dc.eval 1 = 0 := by simp [dc, hc1, polyC_eval_one hn]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hC0 : ∀ {p q : ℝ[X]} {x : ℝ}, p.degree ≤ (0 : ℕ) → q.degree ≤ (0 : ℕ) →
        (p - q).eval x = 0 → p - q = 0 := fun hp hq hx ↦ by
      have hc := Polynomial.eq_C_of_degree_le_zero ((Polynomial.degree_sub_le _ _).trans
        (max_le hp hq))
      rw [hc, Polynomial.eval_C] at hx; rw [hc, hx, Polynomial.C_0]
    have hdb0 : db = 0 := hC0 hb_deg (polyB_degree_le 1) hdb1
    have hdc0 : dc = 0 := hC0 hc_deg (polyC_degree_le 1) hdc1
    have hda0 : da = 0 := hC0 ha_deg (polyA_degree_le 1)
      (by rwa [hdb0, Polynomial.eval_zero, add_zero] at hdab0)
    have hdd0 : dd = 0 := hC0 hd_deg (polyD_degree_le 1)
      (by rwa [hdc0, Polynomial.eval_zero, zero_add] at hdcd0)
    exact ⟨sub_eq_zero.mp hda0, sub_eq_zero.mp hdb0, sub_eq_zero.mp hdc0, sub_eq_zero.mp hdd0⟩
  · have hdiv_ab : (da + db).divX = (a + b).divX - (polyA n + polyB n).divX := by
      ext k; simp [da, db, Polynomial.coeff_divX]; ring
    have hdiv_cd : (dc + dd).divX = (c + d).divX - (polyC n + polyD n).divX := by
      ext k; simp [dc, dd, Polynomial.coeff_divX]; ring
    have hda_eq : (1 - X) * da.derivative + C ((n : ℝ) - 3 / 2) * da +
        C (1 / 2) * (da + db).divX + C (1 / 2) * dc = 0 := by
      dsimp [da, db, dc]; rw [Polynomial.derivative_sub, hdiv_ab]
      linear_combination heqA - poly_system_a hn
    have hdb_eq : -(1 + X) * db.derivative + C ((n : ℝ) - 3 / 2) * db -
        C (1 / 2) * (da + db).divX + C (1 / 2) * dd = 0 := by
      dsimp [da, db, dd]; rw [Polynomial.derivative_sub, hdiv_ab]
      linear_combination heqB - poly_system_b hn
    have hdc_eq : -(1 + X) * dc.derivative + C ((n : ℝ) - 3 / 2) * dc -
        C (1 / 2) * (dc + dd).divX + C (1 / 2) * da = 0 := by
      dsimp [da, dc, dd]; rw [Polynomial.derivative_sub, hdiv_cd]
      linear_combination heqC - poly_system_c hn
    have hdd_eq : (1 - X) * dd.derivative + C ((n : ℝ) - 3 / 2) * dd +
        C (1 / 2) * (dc + dd).divX + C (1 / 2) * db = 0 := by
      dsimp [db, dc, dd]; rw [Polynomial.derivative_sub, hdiv_cd]
      linear_combination heqD - poly_system_d hn
    let q : ℝ → ℝ := fun σ ↦ σ * (da.eval σ ^ 2 + db.eval σ ^ 2 + dc.eval σ ^ 2 + dd.eval σ ^ 2)
    let r : ℝ → ℝ := fun σ ↦ σ * (da.eval σ * dc.eval σ + db.eval σ * dd.eval σ)
    have hq_cont : Continuous q := continuous_id.fun_mul ((((da.continuous.fun_pow 2).fun_add
      (db.continuous.fun_pow 2)).fun_add (dc.continuous.fun_pow 2)).fun_add
      (dd.continuous.fun_pow 2))
    have hr_cont : Continuous r := continuous_id.fun_mul
      ((da.continuous.fun_mul dc.continuous).fun_add (db.continuous.fun_mul dd.continuous))
    have hibp := sigma_ibp_identity_zero_one hdab0 hdcd0
    rw [hdb1, hdc1, zero_pow two_ne_zero, add_zero, neg_zero, zero_add] at hibp
    have hsum0 : ∀ σ : ℝ,
        σ * da.eval σ * ((1 - σ) * da.derivative.eval σ + 1 / 2 * (da + db).divX.eval σ) +
          σ * db.eval σ * (-(1 + σ) * db.derivative.eval σ - 1 / 2 * (da + db).divX.eval σ) +
          σ * dc.eval σ * (-(1 + σ) * dc.derivative.eval σ - 1 / 2 * (dc + dd).divX.eval σ) +
          σ * dd.eval σ * ((1 - σ) * dd.derivative.eval σ + 1 / 2 * (dc + dd).divX.eval σ) =
        -((n : ℝ) - 3 / 2) * q σ - r σ := fun σ ↦ by
      have ha1 := congrArg (Polynomial.eval σ) hda_eq
      have hb1' := congrArg (Polynomial.eval σ) hdb_eq
      have hc1' := congrArg (Polynomial.eval σ) hdc_eq
      have hd1 := congrArg (Polynomial.eval σ) hdd_eq
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_neg,
        Polynomial.eval_zero] at ha1 hb1' hc1' hd1
      dsimp [q, r]; linear_combination σ * da.eval σ * ha1 + σ * db.eval σ * hb1' +
        σ * dc.eval σ * hc1' + σ * dd.eval σ * hd1
    have hibp' : ∫ σ in (0 : ℝ)..1, (-((n : ℝ) - 3 / 2) * q σ - r σ) =
        ∫ σ in (0 : ℝ)..1, q σ := by simpa only [hsum0] using hibp
    rw [intervalIntegral.integral_sub ((hq_cont.const_mul _).intervalIntegrable 0 1)
      (hr_cont.intervalIntegrable 0 1), intervalIntegral.integral_const_mul] at hibp'
    have hcross : -(1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..1, q σ ≤ ∫ σ in (0 : ℝ)..1, r σ := by
      have hq_i : IntervalIntegrable (fun σ ↦ -(1 / 2 : ℝ) * q σ) volume 0 1 :=
        (hq_cont.const_mul (-(1 / 2 : ℝ))).intervalIntegrable 0 1
      have hm := intervalIntegral.integral_mono_on zero_le_one hq_i
        (hr_cont.intervalIntegrable 0 1) fun σ hσ ↦ by
          dsimp [q, r]; nlinarith [hσ.1, sq_nonneg (da.eval σ + dc.eval σ),
            sq_nonneg (db.eval σ + dd.eval σ)]
      rwa [intervalIntegral.integral_const_mul] at hm
    have hn_le : ((n : ℝ) - 1) * ∫ σ in (0 : ℝ)..1, q σ ≤ 0 := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hint_zero : ∫ σ in (0 : ℝ)..1, q σ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hn_le hn1_pos)
        (intervalIntegral.integral_nonneg zero_le_one fun _ hσ ↦ mul_nonneg hσ.1 (by positivity))
    have hzero_on := continuousOn_eq_zero_on_Ioo_of_integral_eq_zero zero_le_one
      hq_cont.continuousOn (fun _ hσ ↦ mul_nonneg hσ.1 (by positivity)) hint_zero
    have hpoly_zero : ∀ p : ℝ[X], (∀ σ ∈ Set.Ioo (0 : ℝ) 1, p.eval σ = 0) → p = 0 := fun p hp ↦
      Polynomial.eq_zero_of_infinite_isRoot p
        ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).mono fun σ hσ ↦ hp σ hσ)
    have hall : ∀ σ ∈ Set.Ioo (0 : ℝ) 1,
        da.eval σ = 0 ∧ db.eval σ = 0 ∧ dc.eval σ = 0 ∧ dd.eval σ = 0 := fun σ hσ ↦ by
      have hz : da.eval σ ^ 2 + db.eval σ ^ 2 + dc.eval σ ^ 2 + dd.eval σ ^ 2 = 0 :=
        (mul_eq_zero.mp (hzero_on σ hσ)).resolve_left hσ.1.ne'
      have h1 : da.eval σ ^ 2 = 0 := by
        linarith [sq_nonneg (da.eval σ), sq_nonneg (db.eval σ),
          sq_nonneg (dc.eval σ), sq_nonneg (dd.eval σ)]
      have h2 : db.eval σ ^ 2 = 0 := by
        linarith [sq_nonneg (da.eval σ), sq_nonneg (db.eval σ),
          sq_nonneg (dc.eval σ), sq_nonneg (dd.eval σ)]
      have h3 : dc.eval σ ^ 2 = 0 := by
        linarith [sq_nonneg (da.eval σ), sq_nonneg (db.eval σ),
          sq_nonneg (dc.eval σ), sq_nonneg (dd.eval σ)]
      have h4 : dd.eval σ ^ 2 = 0 := by
        linarith [sq_nonneg (da.eval σ), sq_nonneg (db.eval σ),
          sq_nonneg (dc.eval σ), sq_nonneg (dd.eval σ)]
      exact ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2,
        sq_eq_zero_iff.mp h3, sq_eq_zero_iff.mp h4⟩
    exact ⟨sub_eq_zero.mp (hpoly_zero da fun σ hσ ↦ (hall σ hσ).1),
      sub_eq_zero.mp (hpoly_zero db fun σ hσ ↦ (hall σ hσ).2.1),
      sub_eq_zero.mp (hpoly_zero dc fun σ hσ ↦ (hall σ hσ).2.2.1),
      sub_eq_zero.mp (hpoly_zero dd fun σ hσ ↦ (hall σ hσ).2.2.2)⟩

private lemma poly_deg2_le {x y z : ℝ} :
    (C x * X ^ 2 + C y * X + C z).degree ≤ ((2 : ℕ) : WithBot ℕ) :=
  (Polynomial.degree_add_le _ _).trans (max_le
    ((Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_mul_X_pow_le 2 x)
      ((Polynomial.degree_C_mul_X_le y).trans (by exact_mod_cast (by omega : 1 ≤ 2)))))
    (Polynomial.degree_C_le.trans (by exact_mod_cast (by omega : 0 ≤ 2))))

/-- Explicit second-order polynomials $a_2 = (\sigma - 1)/4$, $b_2 = (\sigma + 1)/4$,
$c_2 = (\sigma + 1)/4$, and $d_2 = (\sigma - 1)/4$ of \eqref{eq:Klead}. -/
theorem polyA_two : polyA 2 = C (1 / 4) * (X - 1) := by
  let a2 : ℝ[X] := C (1 / 4) * X + C (-1 / 4); let b2 : ℝ[X] := C (1 / 4) * X + C (1 / 4)
  rw [show C (1 / 4) * (X - 1) = a2 from poly_eq_of_eval_eq fun σ ↦ by simp [a2]; ring]
  have hdeg : ∀ u v : ℝ, (C u * X + C v).degree ≤ ((1 : ℕ) : WithBot ℕ) := fun u v ↦
    (Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_mul_X_le u)
      (Polynomial.degree_C_le.trans (by exact_mod_cast (by omega : 0 ≤ 1))))
  have hdiv : (a2 + b2).divX = C (1 / 2) := by
    ext k; rw [Polynomial.coeff_divX]; rcases k with _ | _ | k <;> simp [a2, b2]; norm_num
  have hda : a2.derivative = C (1 / 4) := by simp [a2]
  have hdb : b2.derivative = C (1 / 4) := by simp [b2]
  have hIco : Finset.Ico 1 2 = {1} := by decide
  have heval_ab : ∀ σ : ℝ, a2.eval σ = (1 / 4) * σ - 1 / 4 ∧
      b2.eval σ = (1 / 4) * σ + 1 / 4 := fun σ ↦ by simp [a2, b2]; ring
  refine (poly_system_unique (n := 2) (by omega) (a := a2) (b := b2) (c := b2) (d := a2)
    (hdeg _ _) (hdeg _ _) (hdeg _ _) (hdeg _ _) (by simp [a2, b2]; norm_num)
    (by simp [a2, b2]; norm_num) (by simp [b2]; norm_num) (by simp [b2]; norm_num)
    ?_ ?_ ?_ ?_).1.symm <;>
    · refine poly_eq_of_eval_eq fun σ ↦ ?_
      rw [hIco, Finset.sum_singleton]
      have ⟨ha, hb⟩ := heval_ab σ
      simp only [show 2 - 1 = 1 by omega, polyA_one, polyB_one, polyC_one, polyD_one,
        add_comm b2 a2, hdiv, hda, hdb, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_X,
        Polynomial.eval_C, Nat.cast_ofNat, Nat.factorial_one, Nat.cast_one, ha, hb]
      ring

theorem polyB_two : polyB 2 = C (1 / 4) * (X + 1) :=
  poly_eq_of_eval_eq fun σ ↦ by simp [polyB_eval, polyA_two]; ring
theorem polyC_two : polyC 2 = C (1 / 4) * (X + 1) :=
  poly_eq_of_eval_eq fun σ ↦ by simp [polyC_eval, polyB_two]
theorem polyD_two : polyD 2 = C (1 / 4) * (X - 1) :=
  poly_eq_of_eval_eq fun σ ↦ by simp [polyD_eval, polyA_two]

/-- Explicit third-order polynomial $a_3 = (\sigma - 1)(3\sigma - 1)/24$ matching
\eqref{eq:aseries}. -/
theorem polyA_three : polyA 3 = C (1 / 24) * (X - 1) * (3 * X - 1) := by
  let a3 : ℝ[X] := C (1 / 8) * X ^ 2 + C (-1 / 6) * X + C (1 / 24)
  let b3 : ℝ[X] := C (-1 / 8) * X ^ 2 + C (-1 / 6) * X + C (-1 / 24)
  let c3 : ℝ[X] := C (1 / 8) * X ^ 2 + C (1 / 6) * X + C (1 / 24)
  let d3 : ℝ[X] := C (-1 / 8) * X ^ 2 + C (1 / 6) * X + C (-1 / 24)
  rw [show C (1 / 24) * (X - 1) * (3 * X - 1) = a3 from
    poly_eq_of_eval_eq fun σ ↦ by simp [a3]; ring]
  have hdiv_ab : (a3 + b3).divX = C (-1 / 3) := by
    ext k; rw [Polynomial.coeff_divX]; rcases k with _ | _ | k <;> simp [a3, b3] <;> norm_num
  have hdiv_cd : (c3 + d3).divX = C (1 / 3) := by
    ext k; rw [Polynomial.coeff_divX]; rcases k with _ | _ | k <;> simp [c3, d3] <;> norm_num
  have hderiv : ∀ x y z : ℝ, (C x * X ^ 2 + C y * X + C z).derivative =
      C (2 * x) * X + C y := fun x y z ↦ poly_eq_of_eval_eq fun σ ↦ by
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_pow, zero_mul, zero_add, add_zero, mul_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Nat.cast_ofNat]; ring
  have hda : a3.derivative = C (1 / 4) * X + C (-1 / 6) := by
    dsimp [a3]; rw [hderiv]; congr 2; norm_num
  have hdb : b3.derivative = C (-1 / 4) * X + C (-1 / 6) := by
    dsimp [b3]; rw [hderiv]; congr 2; norm_num
  have hdc : c3.derivative = C (1 / 4) * X + C (1 / 6) := by
    dsimp [c3]; rw [hderiv]; congr 2; norm_num
  have hdd : d3.derivative = C (-1 / 4) * X + C (1 / 6) := by
    dsimp [d3]; rw [hderiv]; congr 2; norm_num
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  refine (poly_system_unique (n := 3) (by omega) (a := a3) (b := b3) (c := c3) (d := d3)
    poly_deg2_le poly_deg2_le poly_deg2_le poly_deg2_le (by simp [a3, b3]; norm_num)
    (by simp [c3, d3]; norm_num) (by simp [b3]; norm_num) (by simp [c3]; norm_num)
    ?_ ?_ ?_ ?_).1.symm <;>
    · refine poly_eq_of_eval_eq fun σ ↦ ?_
      rw [hIco, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      simp only [show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega, polyA_one, polyB_one,
        polyC_one, polyD_one, polyA_two, polyB_two, polyC_two, polyD_two, hdiv_ab, hdiv_cd,
        hda, hdb, hdc, hdd, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
        Nat.cast_ofNat, Nat.factorial_one, Nat.factorial_two, Nat.cast_one]
      simp only [a3, b3, c3, d3, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      ring

end Papers.arxiv_2609_14947
