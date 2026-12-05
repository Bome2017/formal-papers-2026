module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Evgeniy Lokharu, "On a class
   of sharp Sobolev type estimates with weights", arXiv:2605.25637,
   https://arxiv.org/abs/2605.25637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25637.Example3Pointwise

import Mathlib.Data.Nat.Choose.Basic

/-!
# Exact Boggio Polynomial Formula (`H_corr`) and Discontinuity Counterexample

This module establishes the closed-form polynomial representation of the 1D Boggio Green kernel
and proves the discontinuity counterexample for the unsigned polynomial formula.

## Main declarations

* `Papers.arxiv_2605_25637.H_corr`: the corrected Boggio polynomial factor
  `H_corr(k, x, a) = ∑_{n=0}^{k-1} x^n ∑_{m=0}^n C(2k-1, m) C(k-1+n-m, n-m) (-a)^{k-1-m}`.
* `Papers.arxiv_2605_25637.ex3Minimizer`, `boggioLeft_eq_H_corr`, and
  `Papers.arxiv_2605_25637.boggioGreenKernel_eq_H_corr`: exact equality
  `(2k - 1)! * G_k(x, a) = ex3Minimizer k a x` for all `k ≥ 1` and `x, a ∈ ℝ`.
* `Papers.arxiv_2605_25637.H_paper` and
  `Papers.arxiv_2605_25637.example3_paper_H_not_continuous_at_k2`: counterexample at
  `k = 2, a = 1/3` showing unequal one-sided branch values `128/729 ≠ 56/729` without
  `(-1)^{k-1-m}`, whereas `H_corr` matches on both sides at `16/729 = 6 * G_2(1/3, 1/3)`.

## Source correspondence

* `Final_arxiv_valid.tex` (`arXiv:2605.25637`):
  - Section 1, Example 3 (lines 232–242), piecewise polynomial formula for the pointwise
    extremizer.

## Formalization Notes

* On line 242 of `Final_arxiv_valid.tex`, `H(x, a)` prints `a^{k - 1 - m}` without the alternating
  sign `(-1)^{k - 1 - m}`. For `k = 2, a = 1/3`, the resulting piecewise function jumps from
  `128/729` to `56/729` at `x = a` (`example3_paper_H_not_continuous_at_k2`). Replacing
  `a^{k - 1 - m}` by `(-a)^{k - 1 - m}` (`H_corr`) repairs the identity globally
  (`boggioGreenKernel_eq_H_corr`).
-/

@[expose] public section

namespace Papers.arxiv_2605_25637

open MeasureTheory Set Filter
open scoped BigOperators Polynomial

/-- Corrected Boggio polynomial factor `H_corr(k, x, a)` with alternating `(-a)^{k - 1 - m}`:
`∑_{n=0}^{k-1} x^n ∑_{m=0}^n C(2k-1, m) C(k-1+n-m, n-m) (-a)^{k-1-m}`. -/
noncomputable def H_corr (k : ℕ) (x a : ℝ) : ℝ :=
  ∑ n ∈ Finset.range k, x ^ n *
    ∑ m ∈ Finset.range (n + 1),
      ((2 * k - 1).choose m : ℝ) * ((k - 1 + n - m).choose (n - m) : ℝ) * (-a) ^ (k - 1 - m)

/-- Unsigned Boggio polynomial factor `H_paper(k, x, a)` with `a^{k - 1 - m}` in place of
`(-a)^{k - 1 - m}`. -/
noncomputable def H_paper (k : ℕ) (x a : ℝ) : ℝ :=
  ∑ n ∈ Finset.range k, x ^ n *
    ∑ m ∈ Finset.range (n + 1),
      ((2 * k - 1).choose m : ℝ) * ((k - 1 + n - m).choose (n - m) : ℝ) * a ^ (k - 1 - m)

/-- Explicit piecewise Boggio minimizer `(2k - 1)! * G_k(x, a)` expressed via `H_corr`. -/
noncomputable def ex3Minimizer (k : ℕ) (a x : ℝ) : ℝ :=
  if x ≤ a then (1 - a) ^ k * x ^ k * H_corr k (1 - x) (1 - a)
  else a ^ k * (1 - x) ^ k * H_corr k x a

private noncomputable def invOneSubPolyN (r N : ℕ) : ℝ[X] :=
  ∑ s ∈ Finset.range N, Polynomial.C (((r - 1 + s).choose s : ℝ)) * Polynomial.X ^ s

private noncomputable def truncBinomPoly (k : ℕ) (a : ℝ) : ℝ[X] :=
  ∑ m ∈ Finset.range k,
    Polynomial.C (((2 * k - 1).choose m : ℝ) * (-a) ^ (k - 1 - m)) * Polynomial.X ^ m

private noncomputable def H_corrPoly (k : ℕ) (a : ℝ) : ℝ[X] :=
  ∑ n ∈ Finset.range k, Polynomial.C
    (∑ m ∈ Finset.range (n + 1),
      ((2 * k - 1).choose m : ℝ) * ((k - 1 + n - m).choose (n - m) : ℝ) * (-a) ^ (k - 1 - m)) *
    Polynomial.X ^ n

private lemma H_corrPoly_eval (k : ℕ) (a x : ℝ) : (H_corrPoly k a).eval x = H_corr k x a := by
  simp only [H_corrPoly, H_corr, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

private lemma H_corrPoly_natDegree_le (k : ℕ) (a : ℝ) :
    (H_corrPoly k a).natDegree ≤ k - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
  rw [Finset.mem_range] at hn
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (Polynomial.natDegree_X_pow_le n).trans (by omega)

private lemma X_pow_dvd_of_coeff_zero (k : ℕ) (P : ℝ[X]) (h : ∀ n < k, P.coeff n = 0) :
    Polynomial.X ^ k ∣ P := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    have hX : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr (h 0 (Nat.zero_lt_succ k))
    obtain ⟨Q, rfl⟩ := hX
    have hQ : Polynomial.X ^ k ∣ Q := ih Q fun n hn => by
      have hn1 := h (n + 1) (Nat.succ_lt_succ hn)
      rwa [Polynomial.coeff_X_mul] at hn1
    rw [pow_succ']
    exact mul_dvd_mul_left Polynomial.X hQ

private lemma poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi]

private lemma X_pow_dvd_one_sub_mul_invOneSubPolyN (N : ℕ) (hN : 1 ≤ N) :
    ∀ r : ℕ, Polynomial.X ^ N ∣
      (1 - Polynomial.X : ℝ[X]) ^ (r + 1) * invOneSubPolyN (r + 1) N - 1 := by
  intro r
  induction r with
  | zero =>
    have h1 : invOneSubPolyN 1 N = ∑ s ∈ Finset.range N, Polynomial.X ^ s := by
      simp [invOneSubPolyN]
    rw [zero_add, pow_one, h1, mul_comm, geom_sum_mul_neg]
    refine ⟨-1, by ring⟩
  | succ r ih =>
    have hstep : Polynomial.X ^ N ∣
        (1 - Polynomial.X : ℝ[X]) * invOneSubPolyN (r + 2) N - invOneSubPolyN (r + 1) N := by
      have hexp : (1 - Polynomial.X : ℝ[X]) * invOneSubPolyN (r + 2) N =
          invOneSubPolyN (r + 1) N -
            Polynomial.C (((r + N).choose (N - 1) : ℝ)) * Polynomial.X ^ N := by
        obtain ⟨M, hN_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
        subst hN_eq
        simp only [invOneSubPolyN, show M + 1 - 1 = M by omega, show r + 2 - 1 = r + 1 by omega,
          show r + 1 - 1 = r by omega]
        rw [sub_mul, one_mul, Finset.mul_sum]
        have hshift :
            (∑ s ∈ Finset.range (M + 1), Polynomial.X *
              (Polynomial.C (((r + 1 + s).choose s : ℝ)) * Polynomial.X ^ s)) =
              ∑ s ∈ Finset.range (M + 1),
                Polynomial.C (((r + 1 + s).choose s : ℝ)) * Polynomial.X ^ (s + 1) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [pow_succ']
          ring
        rw [hshift, Finset.sum_range_succ' _ M, Finset.sum_range_succ _ M]
        simp only [Nat.choose_zero_right, Nat.cast_one, map_one, pow_zero, one_mul,
          add_zero, show r + 1 + M = r + (M + 1) by omega]
        have hdiff_sum :
            (∑ s ∈ Finset.range M,
                Polynomial.C (((r + 1 + (s + 1)).choose (s + 1) : ℝ)) * Polynomial.X ^ (s + 1)) -
              ∑ s ∈ Finset.range M,
                Polynomial.C (((r + 1 + s).choose s : ℝ)) * Polynomial.X ^ (s + 1) =
              ∑ s ∈ Finset.range M,
                Polynomial.C (((r + (s + 1)).choose (s + 1) : ℝ)) * Polynomial.X ^ (s + 1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hch' : ((r + (s + 1) + 1).choose (s + 1) : ℝ) =
              ((r + (s + 1)).choose s : ℝ) + ((r + (s + 1)).choose (s + 1) : ℝ) := by
            exact_mod_cast Nat.choose_succ_succ (r + (s + 1)) s
          have hr1 : r + 1 + (s + 1) = r + (s + 1) + 1 := by omega
          have hr2 : r + 1 + s = r + (s + 1) := by omega
          rw [hr1, hr2, ← sub_mul, ← map_sub]
          have hcast : ((r + (s + 1) + 1).choose (s + 1) : ℝ) -
              ((r + (s + 1)).choose s : ℝ) = ((r + (s + 1)).choose (s + 1) : ℝ) := by
            linarith
          rw [hcast]
        calc
          (∑ s ∈ Finset.range M,
              Polynomial.C (((r + 1 + (s + 1)).choose (s + 1) : ℝ)) * Polynomial.X ^ (s + 1)) +
              1 -
            ((∑ s ∈ Finset.range M,
                Polynomial.C (((r + 1 + s).choose s : ℝ)) * Polynomial.X ^ (s + 1)) +
              Polynomial.C (((r + (M + 1)).choose M : ℝ)) * Polynomial.X ^ (M + 1))
            = ((∑ s ∈ Finset.range M,
                  Polynomial.C (((r + 1 + (s + 1)).choose (s + 1) : ℝ)) * Polynomial.X ^ (s + 1)) -
                ∑ s ∈ Finset.range M,
                  Polynomial.C (((r + 1 + s).choose s : ℝ)) * Polynomial.X ^ (s + 1)) + 1 -
                Polynomial.C (((r + (M + 1)).choose M : ℝ)) * Polynomial.X ^ (M + 1) := by ring
          _ = (∑ s ∈ Finset.range M,
                  Polynomial.C (((r + (s + 1)).choose (s + 1) : ℝ)) * Polynomial.X ^ (s + 1)) + 1 -
                Polynomial.C (((r + (M + 1)).choose M : ℝ)) * Polynomial.X ^ (M + 1) := by
              rw [hdiff_sum]
          _ = (∑ s ∈ Finset.range (M + 1),
                  Polynomial.C (((r + s).choose s : ℝ)) * Polynomial.X ^ s) -
                Polynomial.C (((r + (M + 1)).choose M : ℝ)) * Polynomial.X ^ (M + 1) := by
              rw [Finset.sum_range_succ' _ M]
              simp
      rw [hexp]
      refine ⟨-Polynomial.C (((r + N).choose (N - 1) : ℝ)), by ring⟩
    have hmul : (1 - Polynomial.X : ℝ[X]) ^ (r + 2) * invOneSubPolyN (r + 2) N - 1 =
        (1 - Polynomial.X : ℝ[X]) ^ (r + 1) *
          ((1 - Polynomial.X : ℝ[X]) * invOneSubPolyN (r + 2) N - invOneSubPolyN (r + 1) N) +
        ((1 - Polynomial.X : ℝ[X]) ^ (r + 1) * invOneSubPolyN (r + 1) N - 1) := by
      rw [pow_succ]
      ring
    rw [hmul]
    exact dvd_add (dvd_mul_of_dvd_right hstep _) ih

private lemma X_pow_dvd_invOneSubPoly_mul_truncBinom (k : ℕ) (a : ℝ) :
    Polynomial.X ^ k ∣ invOneSubPolyN k k * truncBinomPoly k a - H_corrPoly k a := by
  refine X_pow_dvd_of_coeff_zero k _ fun n hn => ?_
  rw [Polynomial.coeff_sub, sub_eq_zero]
  let c : ℕ → ℝ := fun m => ((2 * k - 1).choose m : ℝ) * (-a) ^ (k - 1 - m)
  let b : ℕ → ℝ := fun s => ((k - 1 + s).choose s : ℝ)
  have hprod : invOneSubPolyN k k * truncBinomPoly k a =
      ∑ s ∈ Finset.range k, ∑ m ∈ Finset.range k,
        Polynomial.C (b s * c m) * Polynomial.X ^ (s + m) := by
    rw [invOneSubPolyN, truncBinomPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    change Polynomial.C (b s) * Polynomial.X ^ s * (Polynomial.C (c m) * Polynomial.X ^ m) =
      Polynomial.C (b s * c m) * Polynomial.X ^ (s + m)
    rw [mul_mul_mul_comm, ← Polynomial.C_mul, ← pow_add]
  have hL : (invOneSubPolyN k k * truncBinomPoly k a).coeff n =
      ∑ m ∈ Finset.range (n + 1), b (n - m) * c m := by
    rw [hprod, poly_finset_sum_coeff]
    simp_rw [poly_finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_comm]
    have hinner : ∀ m ∈ Finset.range k,
        (∑ s ∈ Finset.range k, if n = s + m then b s * c m else 0) =
          if m ∈ Finset.range (n + 1) then b (n - m) * c m else 0 := fun m _ => by
      by_cases hmn : m ≤ n
      · have hm_mem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)
        have hnm_mem : n - m ∈ Finset.range k := Finset.mem_range.mpr (by omega)
        have h_ite : (fun s : ℕ => if n = s + m then b s * c m else 0) =
            fun s : ℕ => if n - m = s then b (n - m) * c m else 0 := by
          ext s
          by_cases hsm : n = s + m
          · simp [hsm]
          · have hs : n - m ≠ s := by omega
            simp [hsm, hs]
        simp only [h_ite, Finset.sum_ite_eq, hnm_mem, hm_mem, ↓reduceIte]
      · have hm_not : m ∉ Finset.range (n + 1) := by
          rw [Finset.mem_range]
          omega
        simp only [hm_not, ↓reduceIte]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hne : n ≠ s + m := by omega
        simp [hne]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hsub : Finset.filter (fun m => m ∈ Finset.range (n + 1)) (Finset.range k) =
        Finset.range (n + 1) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    rw [hsub]
  have hR : (H_corrPoly k a).coeff n =
      ∑ m ∈ Finset.range (n + 1), b (n - m) * c m := by
    rw [H_corrPoly, poly_finset_sum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    have hn_mem : n ∈ Finset.range k := Finset.mem_range.mpr hn
    rw [Finset.sum_ite_eq]
    simp only [hn_mem, ↓reduceIte]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hm
    dsimp only [b, c]
    rw [show k - 1 + (n - m) = k - 1 + n - m by omega]
    ring
  rw [hL, hR]

private lemma X_pow_dvd_truncBinom_sub_pow {k : ℕ} (hk : 1 ≤ k) (a : ℝ) :
    Polynomial.X ^ k ∣
      Polynomial.C ((-1 : ℝ) ^ (k - 1)) * (Polynomial.C a - Polynomial.X) ^ (2 * k - 1) -
        Polynomial.C (a ^ k) * truncBinomPoly k a := by
  refine X_pow_dvd_of_coeff_zero k _ fun n hn => ?_
  rw [Polynomial.coeff_sub, sub_eq_zero]
  have hbin : (Polynomial.C a - Polynomial.X : ℝ[X]) ^ (2 * k - 1) =
      ∑ m ∈ Finset.range (2 * k),
        Polynomial.C (((2 * k - 1).choose m : ℝ) * (-1 : ℝ) ^ m * a ^ (2 * k - 1 - m)) *
          Polynomial.X ^ m := by
    have hsub : (Polynomial.C a - Polynomial.X : ℝ[X]) = Polynomial.C a + (-Polynomial.X) :=
      sub_eq_add_neg _ _
    rw [hsub, add_comm, add_pow, show 2 * k - 1 + 1 = 2 * k by omega]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [show (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X by simp, mul_pow,
      ← map_pow, ← map_pow, ← map_natCast Polynomial.C]
    calc
      Polynomial.C ((-1 : ℝ) ^ m) * Polynomial.X ^ m * Polynomial.C (a ^ (2 * k - 1 - m)) *
          Polynomial.C (((2 * k - 1).choose m : ℝ))
        = (Polynomial.C (((2 * k - 1).choose m : ℝ)) * Polynomial.C ((-1 : ℝ) ^ m) *
            Polynomial.C (a ^ (2 * k - 1 - m))) * Polynomial.X ^ m := by ring
      _ = Polynomial.C (((2 * k - 1).choose m : ℝ) * (-1 : ℝ) ^ m * a ^ (2 * k - 1 - m)) *
            Polynomial.X ^ m := by rw [← map_mul, ← map_mul]
  rw [hbin, Finset.mul_sum, poly_finset_sum_coeff]
  have hL : (∑ m ∈ Finset.range (2 * k),
      (Polynomial.C ((-1 : ℝ) ^ (k - 1)) *
        (Polynomial.C (((2 * k - 1).choose m : ℝ) * (-1 : ℝ) ^ m * a ^ (2 * k - 1 - m)) *
          Polynomial.X ^ m)).coeff n) =
      (-1 : ℝ) ^ (k - 1) * (((2 * k - 1).choose n : ℝ) * (-1 : ℝ) ^ n * a ^ (2 * k - 1 - n)) := by
    have hmul : ∀ m ∈ Finset.range (2 * k),
        (Polynomial.C ((-1 : ℝ) ^ (k - 1)) *
          (Polynomial.C (((2 * k - 1).choose m : ℝ) * (-1 : ℝ) ^ m * a ^ (2 * k - 1 - m)) *
            Polynomial.X ^ m)).coeff n =
          if n = m then
            (-1 : ℝ) ^ (k - 1) * (((2 * k - 1).choose m : ℝ) * (-1 : ℝ) ^ m * a ^ (2 * k - 1 - m))
          else 0 := fun m _ => by
      rw [← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_congr rfl hmul, Finset.sum_ite_eq]
    simp only [Finset.mem_range.mpr (by omega : n < 2 * k), ↓reduceIte]
  have hR : (Polynomial.C (a ^ k) * truncBinomPoly k a).coeff n =
      a ^ k * (((2 * k - 1).choose n : ℝ) * (-a) ^ (k - 1 - n)) := by
    dsimp only [truncBinomPoly]
    rw [Finset.mul_sum, poly_finset_sum_coeff]
    have hmul : ∀ m ∈ Finset.range k,
        (Polynomial.C (a ^ k) *
          (Polynomial.C (((2 * k - 1).choose m : ℝ) * (-a) ^ (k - 1 - m)) *
            Polynomial.X ^ m)).coeff n =
          if n = m then a ^ k * (((2 * k - 1).choose m : ℝ) * (-a) ^ (k - 1 - m)) else 0 :=
      fun m _ => by
        rw [← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_congr rfl hmul, Finset.sum_ite_eq]
    simp only [Finset.mem_range.mpr hn, ↓reduceIte]
  rw [hL, hR, neg_eq_neg_one_mul a, mul_pow]
  have hsign : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (k - 1 - n) := by
    have hsplit : (-1 : ℝ) ^ (k - 1) = (-1 : ℝ) ^ (k - 1 - n) * (-1 : ℝ) ^ n := by
      rw [← pow_add, show k - 1 - n + n = k - 1 by omega]
    rw [hsplit, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have ha_pow : a ^ k * a ^ (k - 1 - n) = a ^ (2 * k - 1 - n) := by
    rw [← pow_add, show k + (k - 1 - n) = 2 * k - 1 - n by omega]
  calc
    (-1 : ℝ) ^ (k - 1) * (((2 * k - 1).choose n : ℝ) * (-1 : ℝ) ^ n * a ^ (2 * k - 1 - n))
      = ((-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ n) * ((2 * k - 1).choose n : ℝ) * a ^ (2 * k - 1 - n) := by
          ring
    _ = (-1 : ℝ) ^ (k - 1 - n) * ((2 * k - 1).choose n : ℝ) * (a ^ k * a ^ (k - 1 - n)) := by
          rw [hsign, ha_pow]
    _ = a ^ k * (((2 * k - 1).choose n : ℝ) * ((-1 : ℝ) ^ (k - 1 - n) * a ^ (k - 1 - n))) := by
          ring

/-- Exact Boggio polynomial representation of `boggioLeft k a x` for all `k ≥ 1`:
`(2k - 1)! * boggioLeft k a x = a^k * (1 - x)^k * H_corr k x a`. -/
theorem boggioLeft_eq_H_corr {k : ℕ} (hk : 1 ≤ k) (a x : ℝ) :
    ((2 * k - 1).factorial : ℝ) * boggioLeft k a x =
      a ^ k * (1 - x) ^ k * H_corr k x a := by
  let L : ℝ[X] := Polynomial.C (((2 * k - 1).factorial : ℝ)) * boggioRightPoly k a
  let R : ℝ[X] := Polynomial.C (a ^ k) * (1 - Polynomial.X) ^ k * H_corrPoly k a
  let D : ℝ[X] := L - R
  have hD_eval : L = Polynomial.C (((2 * k - 1).factorial : ℝ)) * boggioLeftPoly k a +
      Polynomial.C ((-1 : ℝ) ^ (k - 1)) * (Polynomial.C a - Polynomial.X) ^ (2 * k - 1) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun t _ => ?_)
    simp only [Set.mem_ofPred_eq, L, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      boggioRightPoly_eval hk, boggioLeftPoly_eval hk]
    have hswap := boggioLeft_sub_swap hk t a
    have hmul : ((2 * k - 1).factorial : ℝ) * (boggioLeft k t a - boggioLeft k a t) =
        (-1 : ℝ) ^ k * (a - t) ^ (2 * k - 1) := by
      rw [hswap]
      have hfac_ne : ((2 * k - 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hfac_ne]
    have hsign_pow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
      nth_rw 1 [show k = (k - 1) + 1 by omega]
      rw [pow_succ]
      ring
    have hsign_swap : (-1 : ℝ) ^ k * (a - t) ^ (2 * k - 1) =
        -((-1 : ℝ) ^ (k - 1) * (a - t) ^ (2 * k - 1)) := by
      rw [hsign_pow]
      ring
    linarith
  have hX_dvd_D : Polynomial.X ^ k ∣ D := by
    have h1 : D = Polynomial.C (((2 * k - 1).factorial : ℝ)) * boggioLeftPoly k a +
        (Polynomial.C ((-1 : ℝ) ^ (k - 1)) * (Polynomial.C a - Polynomial.X) ^ (2 * k - 1) -
          Polynomial.C (a ^ k) * truncBinomPoly k a) +
        Polynomial.C (a ^ k) *
          (truncBinomPoly k a - (1 - Polynomial.X) ^ k * H_corrPoly k a) := by
      dsimp only [D]
      rw [hD_eval]
      dsimp only [R]
      ring
    have hA : Polynomial.X ^ k ∣
        truncBinomPoly k a - (1 - Polynomial.X) ^ k * H_corrPoly k a := by
      have hA1 := dvd_mul_of_dvd_right
        (X_pow_dvd_one_sub_mul_invOneSubPolyN k hk (k - 1)) (truncBinomPoly k a)
      have hA2 := dvd_mul_of_dvd_right
        (X_pow_dvd_invOneSubPoly_mul_truncBinom k a) ((1 - Polynomial.X : ℝ[X]) ^ k)
      rw [show k - 1 + 1 = k by omega] at hA1
      have hid : truncBinomPoly k a - (1 - Polynomial.X) ^ k * H_corrPoly k a =
          (1 - Polynomial.X) ^ k * (invOneSubPolyN k k * truncBinomPoly k a - H_corrPoly k a) -
            truncBinomPoly k a * ((1 - Polynomial.X) ^ k * invOneSubPolyN k k - 1) := by ring
      rw [hid]
      exact dvd_sub hA2 hA1
    rw [h1]
    exact dvd_add
      (dvd_add (dvd_mul_of_dvd_right (X_pow_dvd_boggioLeftPoly k a) _)
        (X_pow_dvd_truncBinom_sub_pow hk a))
      (dvd_mul_of_dvd_right hA _)
  have hXsub1_dvd_D : (Polynomial.X - 1 : ℝ[X]) ^ k ∣ D := by
    have h1sub : (1 - Polynomial.X : ℝ[X]) ^ k ∣ L := by
      obtain ⟨Q, hQ⟩ := X_pow_dvd_boggioLeftPoly k (1 - a)
      refine ⟨Polynomial.C (((2 * k - 1).factorial : ℝ)) * Q.comp (1 - Polynomial.X), ?_⟩
      have hbr_eq : boggioRightPoly k a = (boggioLeftPoly k (1 - a)).comp (1 - Polynomial.X) := by
        refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun t _ => ?_)
        simp only [Set.mem_ofPred_eq, Polynomial.eval_comp, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_X, boggioRightPoly_eval hk,
          boggioLeftPoly_eval hk, boggioLeft_refl_endpoints]
      have hcomp : boggioRightPoly k a =
          (1 - Polynomial.X : ℝ[X]) ^ k * Q.comp (1 - Polynomial.X) := by
        rw [hbr_eq, hQ, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
      dsimp only [L]
      rw [hcomp]
      ring
    have h1sub_R : (1 - Polynomial.X : ℝ[X]) ^ k ∣ R := by
      dsimp only [R]
      exact ⟨Polynomial.C (a ^ k) * H_corrPoly k a, by ring⟩
    have h1sub_D : (1 - Polynomial.X : ℝ[X]) ^ k ∣ D := dvd_sub h1sub h1sub_R
    have hswap : (Polynomial.X - 1 : ℝ[X]) ^ k =
        (-1 : ℝ[X]) ^ k * (1 - Polynomial.X : ℝ[X]) ^ k := by
      rw [← mul_pow]
      congr 1
      ring
    obtain ⟨Q, hQ⟩ := h1sub_D
    refine ⟨(-1 : ℝ[X]) ^ k * Q, ?_⟩
    rw [hQ, hswap]
    have hneg_sq : (-1 : ℝ[X]) ^ k * (-1 : ℝ[X]) ^ k = 1 := by
      rw [← mul_pow]
      simp
    calc
      (1 - Polynomial.X : ℝ[X]) ^ k * Q
        = ((-1 : ℝ[X]) ^ k * (-1 : ℝ[X]) ^ k) * ((1 - Polynomial.X : ℝ[X]) ^ k * Q) := by
            rw [hneg_sq, one_mul]
      _ = (-1 : ℝ[X]) ^ k * (1 - Polynomial.X : ℝ[X]) ^ k * ((-1 : ℝ[X]) ^ k * Q) := by ring
  have hcop1 : IsCoprime (Polynomial.X : ℝ[X]) (Polynomial.X - 1) :=
    ⟨Polynomial.C 1, Polynomial.C (-1), by simp⟩
  have hcop : IsCoprime (Polynomial.X ^ k : ℝ[X]) ((Polynomial.X - 1 : ℝ[X]) ^ k) := hcop1.pow
  have hdvd_mul : Polynomial.X ^ k * (Polynomial.X - 1 : ℝ[X]) ^ k ∣ D :=
    hcop.mul_dvd hX_dvd_D hXsub1_dvd_D
  have hD_deg : D.natDegree ≤ 2 * k - 1 := by
    have hL_deg : L.natDegree ≤ 2 * k - 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (boggioRightPoly_natDegree_le k a)
    have hR_deg : R.natDegree ≤ 2 * k - 1 := by
      dsimp only [R]
      refine Polynomial.natDegree_mul_le.trans ?_
      have h1 : (Polynomial.C (a ^ k) * (1 - Polynomial.X : ℝ[X]) ^ k).natDegree ≤ k := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine Polynomial.natDegree_pow_le.trans ?_
        have hsub : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        exact (Nat.mul_le_mul_left k hsub).trans (by omega)
      exact (add_le_add h1 (H_corrPoly_natDegree_le k a)).trans (by omega)
    exact (Polynomial.natDegree_sub_le L R).trans (max_le hL_deg hR_deg)
  have hprod_monic : (Polynomial.X ^ k * (Polynomial.X - 1 : ℝ[X]) ^ k).Monic :=
    (Polynomial.monic_X.pow k).mul ((Polynomial.monic_X_sub_C 1).pow k)
  have hprod_deg : (Polynomial.X ^ k * (Polynomial.X - 1 : ℝ[X]) ^ k).natDegree = 2 * k := by
    have hxc : (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 := by simp
    rw [hxc,
      Polynomial.natDegree_mul (Polynomial.monic_X.pow k).ne_zero
        ((Polynomial.monic_X_sub_C (1 : ℝ)).pow k).ne_zero,
      Polynomial.natDegree_X_pow,
      (Polynomial.monic_X_sub_C (1 : ℝ)).natDegree_pow k,
      Polynomial.natDegree_X_sub_C, mul_one]
    omega
  have hD_zero : D = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd_mul hne
    omega
  have hLR : L = R := sub_eq_zero.mp hD_zero
  have heval := congrArg (fun P : ℝ[X] => P.eval x) hLR
  simpa only [L, R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    boggioRightPoly_eval hk, H_corrPoly_eval] using heval

/-- Exact correspondence between `(2k - 1)! * G_k(x, a)` and `ex3Minimizer k a x` on all of
`ℝ × ℝ`. -/
theorem boggioGreenKernel_eq_H_corr {k : ℕ} (hk : 1 ≤ k) (a x : ℝ) :
    ((2 * k - 1).factorial : ℝ) * boggioGreenKernel k x a = ex3Minimizer k a x := by
  rw [boggioGreenKernel_def, ex3Minimizer]
  split_ifs with hxa
  · rw [← boggioLeft_refl_endpoints k x a, boggioLeft_eq_H_corr hk (1 - a) (1 - x)]
    have hx1 : 1 - (1 - x) = x := by ring
    rw [hx1]
  · exact boggioLeft_eq_H_corr hk a x

/-- Discontinuity counterexample for the unsigned Boggio polynomial factor `H_paper` at
`k = 2, a = 1/3`: the left piecewise value `(1 - a)^2 a^2 H_paper 2 (1 - a) (1 - a) = 128/729`
differs from the right value `a^2 (1 - a)^2 H_paper 2 a a = 56/729`, whereas the alternating
factor `H_corr` gives `16/729 = 6 * boggioGreenKernel 2 (1/3) (1/3)` on both sides. -/
theorem example3_paper_H_not_continuous_at_k2 :
    let a : ℝ := 1 / 3
    (1 - a) ^ 2 * a ^ 2 * H_paper 2 (1 - a) (1 - a) = 128 / 729 ∧
      a ^ 2 * (1 - a) ^ 2 * H_paper 2 a a = 56 / 729 ∧
      (1 - a) ^ 2 * a ^ 2 * H_paper 2 (1 - a) (1 - a) ≠
        a ^ 2 * (1 - a) ^ 2 * H_paper 2 a a ∧
      (1 - a) ^ 2 * a ^ 2 * H_corr 2 (1 - a) (1 - a) = 16 / 729 ∧
      a ^ 2 * (1 - a) ^ 2 * H_corr 2 a a = 16 / 729 ∧
      ((3 : ℕ).factorial : ℝ) * boggioGreenKernel 2 a a = 16 / 729 := by
  dsimp only
  have hp1 : (1 - (1 / 3 : ℝ)) ^ 2 * (1 / 3 : ℝ) ^ 2 * H_paper 2 (1 - 1 / 3) (1 - 1 / 3) =
      128 / 729 := by
    simp only [H_paper]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have hp2 : (1 / 3 : ℝ) ^ 2 * (1 - 1 / 3 : ℝ) ^ 2 * H_paper 2 (1 / 3) (1 / 3) = 56 / 729 := by
    simp only [H_paper]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have hne : (1 - (1 / 3 : ℝ)) ^ 2 * (1 / 3 : ℝ) ^ 2 * H_paper 2 (1 - 1 / 3) (1 - 1 / 3) ≠
      (1 / 3 : ℝ) ^ 2 * (1 - 1 / 3 : ℝ) ^ 2 * H_paper 2 (1 / 3) (1 / 3) := by
    rw [hp1, hp2]
    norm_num
  have hc1 : (1 - (1 / 3 : ℝ)) ^ 2 * (1 / 3 : ℝ) ^ 2 * H_corr 2 (1 - 1 / 3) (1 - 1 / 3) =
      16 / 729 := by
    simp only [H_corr]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have hc2 : (1 / 3 : ℝ) ^ 2 * (1 - 1 / 3 : ℝ) ^ 2 * H_corr 2 (1 / 3) (1 / 3) = 16 / 729 := by
    simp only [H_corr]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have hbg : ((3 : ℕ).factorial : ℝ) * boggioGreenKernel 2 (1 / 3) (1 / 3) = 16 / 729 := by
    rw [show (3 : ℕ) = 2 * 2 - 1 by decide, boggioGreenKernel_eq_H_corr (by decide : 1 ≤ 2)]
    simp only [ex3Minimizer, le_rfl, ↓reduceIte]
    exact hc1
  exact ⟨hp1, hp2, hne, hc1, hc2, hbg⟩

end Papers.arxiv_2605_25637
