module

/-
Source paper attribution (adapted work):
Title: Recurrences for permutations with long increasing subsequences
Authors / Creators: Manuel Kauers, Chen Wang
Source: arXiv:2609.02220v1 (submitted 2026-09-02, updated 2026-09-03),
https://arxiv.org/abs/2609.02220v1
Copyright © 2026 Manuel Kauers, Chen Wang (retained under CC BY 4.0).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
This work is provided without warranties (disclaimer of warranties, Section 5 of CC BY 4.0).
Adapted work: AI-generated Lean 4 formalization modified and adapted from the source preprint.
No endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2609_02220.RimHookOperators

import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Combinatorics.Young.StandardTableau.Reading

/-!
# Bivariate Recurrences for `a_{n,k}` (Theorem 1 and Experimental Recurrence)

This module formalizes Theorem 1 (Eq. (1) and Eq. (2)) and the
experimental recurrence from Sections 1–3 of Kauers and Wang, *Recurrences for permutations with
long increasing subsequences* (`arXiv:2609.02220v1`, submitted 2026-09-02, updated 2026-09-03),
together with sharp
boundary analyses and concrete counterexamples documenting where the boundary conditions fail:

1. **First recurrence (Eq. (1))**:
   - `PermLIS.rec1Residual`: residual of $a_{n+1,k} + n^2 a_{n-1,k} - a_{n,k+1} - (2n-1) a_{n,k} -
     a_{n,k-1}$.
   - `PermLIS.lisCount_rec1_eq`: holds for all $n \ge 1$ and $(n : \mathbb{Z}) < 2k$.
   - `PermLIS.lisCount_rec1_counterexample_two_one`,
     `PermLIS.lisCount_rec1_counterexample_four_two`: Eq. (1) fails along the boundary ray
     $n = 2k$ ($k \ge 1$), so the sharp hypothesis is $n < 2k$ (with $n \ge 1$ indexing
     $a_{n-1,k}$).
2. **Second recurrence (Eq. (2))**:
   - `PermLIS.rec2Residual`: residual of $(n+1)^2 (a_{n,k} + a_{n,k+1}) - (n-k+1) a_{n+1,k} -
     (n+k+1) a_{n+1,k+1}$.
   - `PermLIS.lisCount_rec2_eq`: holds for all $n \ge 1$ and $(n : \mathbb{Z}) \le 2k$ (and also
     for $n = 0, k \ge 1$ via `PermLIS.lisCount_rec2_zero_of_pos`).
   - `PermLIS.lisCount_rec2_counterexample_zero_zero`: fails at $(0, 0)$ under $a_{0,0} = 0$.
3. **Experimental higher-order recurrence (`main.tex:159-170`)**:
   - `PermLIS.expRecResidual`: residual of the guessed recurrence from Section 2.
   - `PermLIS.lisCount_expRec_eq`: holds for all $n$ with $(n : \mathbb{Z}) + 3 \le 2k$ by an
     explicit 10-term reduction to `rec1Residual` and `rec2Residual`.
   - `PermLIS.lisCount_expRec_counterexample_zero_one`: fails at $(0, 1)$ ($-12 \ne 0$).
4. **Explicit small-value checks**: `PermLIS.lisCount_col_one` ($a_{n,1} = 1$ for $n \ge 1$),
   `PermLIS.lisCount_four_two` ($a_{4,2} = 13$), `PermLIS.lisCount_five_two` ($a_{5,2} = 41$),
   and `PermLIS.lisCount_five_three` ($a_{5,3} = 61$).

## Main declarations

* `PermLIS.rec1Residual`, `PermLIS.lisCount_rec1_eq`
* `PermLIS.rec2Residual`, `PermLIS.lisCount_rec2_eq`, `PermLIS.lisCount_rec2_zero_of_pos`
* `PermLIS.expRecResidual`, `PermLIS.expRecResidual_eq_linear_comb`, `PermLIS.lisCount_expRec_eq`
* `PermLIS.lisCount_rec1_counterexample_two_one`,
  `PermLIS.lisCount_rec1_counterexample_four_two`,
  `PermLIS.lisCount_rec2_counterexample_zero_zero`,
  `PermLIS.lisCount_expRec_counterexample_zero_one`
* `PermLIS.lisCount_col_one`, `PermLIS.lisCount_four_two`, `PermLIS.lisCount_five_two`,
  `PermLIS.lisCount_five_three`

## Source correspondence

* Theorem 1 (Eq. (1), Eq. (2), `main.tex:78-88, 425-513`):
  `PermLIS.rec1Residual`, `PermLIS.lisCount_rec1_eq`, `PermLIS.rec2Residual`,
  `PermLIS.lisCount_rec2_eq`, `PermLIS.lisCount_rec2_zero_of_pos`.
* Section 2 experimental recurrence (`main.tex:159-170, 196-198`):
  `PermLIS.expRecResidual`, `PermLIS.expRecResidual_eq_linear_comb`, `PermLIS.lisCount_expRec_eq`.

-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_02220.PermLIS

open YoungDiagram

/-! ### Residuals for the Five-Term, Four-Term, and Higher-Order Recurrences -/

/-- Integer residual of the second-order five-term recurrence
$f(n+1, k) + n^2 f(n-1, k) - f(n, k+1) - (2n - 1) f(n, k) - f(n, k-1)$. -/
def rec1Residual (f : ℕ → ℤ → ℤ) (n : ℕ) (k : ℤ) : ℤ :=
  f (n + 1) k + (n : ℤ) ^ 2 * f (n - 1) k - f n (k + 1) - (2 * (n : ℤ) - 1) * f n k -
    f n (k - 1)

/-- Defining equation for `PermLIS.rec1Residual`. -/
theorem rec1Residual_def (f : ℕ → ℤ → ℤ) (n : ℕ) (k : ℤ) :
    rec1Residual f n k =
      f (n + 1) k + (n : ℤ) ^ 2 * f (n - 1) k - f n (k + 1) - (2 * (n : ℤ) - 1) * f n k -
        f n (k - 1) := (rfl)

/-- Integer residual of the first-order four-term recurrence
$(n+1)^2 (f(n, k) + f(n, k+1)) - (n - k + 1) f(n+1, k) - (n + k + 1) f(n+1, k+1)$. -/
def rec2Residual (f : ℕ → ℤ → ℤ) (n : ℕ) (k : ℤ) : ℤ :=
  ((n : ℤ) + 1) ^ 2 * (f n k + f n (k + 1)) - ((n : ℤ) - k + 1) * f (n + 1) k -
    ((n : ℤ) + k + 1) * f (n + 1) (k + 1)

/-- Defining equation for `PermLIS.rec2Residual`. -/
theorem rec2Residual_def (f : ℕ → ℤ → ℤ) (n : ℕ) (k : ℤ) :
    rec2Residual f n k =
      ((n : ℤ) + 1) ^ 2 * (f n k + f n (k + 1)) - ((n : ℤ) - k + 1) * f (n + 1) k -
        ((n : ℤ) + k + 1) * f (n + 1) (k + 1) := (rfl)

/-- Integer residual of the third-order polynomial recurrence in `n` and `k` shifting `n` up to
`n + 3` and `k` from `k - 1` to `k + 2`. -/
def expRecResidual (f : ℕ → ℤ → ℤ) (n : ℕ) (k : ℤ) : ℤ :=
  let N : ℤ := n
  (N + 1) ^ 2 * (N + 2) ^ 2 *
      ((-2 * k ^ 2 + k + 3) * f n k - (2 * k ^ 2 + k - 3) * f n (k + 1) +
        (2 * k + 1) * f n (k - 1) + (1 - 2 * k) * f n (k + 2)) +
    (N + 2) ^ 2 *
      ((-6 + k + 5 * k ^ 2 - 2 * k ^ 3 - 6 * N - k * N + 6 * k ^ 2 * N) * f (n + 1) k +
        (-6 - k + 5 * k ^ 2 + 2 * k ^ 3 - 6 * N + k * N + 6 * k ^ 2 * N) * f (n + 1) (k + 1) -
        (1 + 2 * k) * (4 - 3 * k + 2 * N) * f (n + 1) (k - 1) -
        (1 - 2 * k) * (4 + 3 * k + 2 * N) * f (n + 1) (k + 2)) +
    ((4 * N - 2) * k ^ 3 - (N ^ 2 + 8 * N + 7) * k) * (f (n + 2) k - f (n + 2) (k + 1)) +
    (-(6 * N ^ 2 + 22 * N + 19) * k ^ 2 + (3 * N ^ 2 + 9 * N + 6)) *
      (f (n + 2) k + f (n + 2) (k + 1)) +
    (2 * k + 1) * (k - N - 3) * (2 * k - N - 2) * f (n + 2) (k - 1) -
    (2 * k - 1) * (k + N + 3) * (2 * k + N + 2) * f (n + 2) (k + 2) +
    k * (2 * k - 1) * (k + N + 3) * f (n + 3) (k + 1) -
    k * (2 * k + 1) * (k - N - 3) * f (n + 3) k

/-- Defining equation for `PermLIS.expRecResidual`. -/
theorem expRecResidual_def (f : ℕ → ℤ → ℤ) (n : ℕ) (k : ℤ) :
    expRecResidual f n k =
      let N : ℤ := n
      (N + 1) ^ 2 * (N + 2) ^ 2 *
          ((-2 * k ^ 2 + k + 3) * f n k - (2 * k ^ 2 + k - 3) * f n (k + 1) +
            (2 * k + 1) * f n (k - 1) + (1 - 2 * k) * f n (k + 2)) +
        (N + 2) ^ 2 *
          ((-6 + k + 5 * k ^ 2 - 2 * k ^ 3 - 6 * N - k * N + 6 * k ^ 2 * N) * f (n + 1) k +
            (-6 - k + 5 * k ^ 2 + 2 * k ^ 3 - 6 * N + k * N + 6 * k ^ 2 * N) *
              f (n + 1) (k + 1) -
            (1 + 2 * k) * (4 - 3 * k + 2 * N) * f (n + 1) (k - 1) -
            (1 - 2 * k) * (4 + 3 * k + 2 * N) * f (n + 1) (k + 2)) +
        ((4 * N - 2) * k ^ 3 - (N ^ 2 + 8 * N + 7) * k) * (f (n + 2) k - f (n + 2) (k + 1)) +
        (-(6 * N ^ 2 + 22 * N + 19) * k ^ 2 + (3 * N ^ 2 + 9 * N + 6)) *
          (f (n + 2) k + f (n + 2) (k + 1)) +
        (2 * k + 1) * (k - N - 3) * (2 * k - N - 2) * f (n + 2) (k - 1) -
        (2 * k - 1) * (k + N + 3) * (2 * k + N + 2) * f (n + 2) (k + 2) +
        k * (2 * k - 1) * (k + N + 3) * f (n + 3) (k + 1) -
        k * (2 * k + 1) * (k - N - 3) * f (n + 3) k := (rfl)

/-! ### Proof of `\eqref{eq:rec}` and `\eqref{eq:rec2}` (Theorem 1) -/

private theorem lisCount_rec1_interior {n k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) (hnk : n = k + m) :
    (lisCount (n + 1) k : ℝ) + (n : ℝ) ^ 2 * (lisCount (n - 1) k : ℝ) =
      (lisCount n (k + 1) : ℝ) + (2 * (n : ℝ) - 1) * (lisCount n k : ℝ) +
        (lisCount n (k - 1) : ℝ) := by
  subst hnk
  have hk : 1 ≤ k := by omega
  have hk1 : 1 ≤ k - 1 := by omega
  have ha1 : (lisCount (k + m + 1) k : ℝ) = ‖longRowElem k (m + 1)‖ ^ 2 := by
    rw [lisCount_eq_norm_sq_longRowElem hk (by omega), show k + m + 1 - k = m + 1 by omega]
  have ha2 : (lisCount (k + m - 1) k : ℝ) = ‖longRowElem k (m - 1)‖ ^ 2 := by
    rw [lisCount_eq_norm_sq_longRowElem hk (by omega), show k + m - 1 - k = m - 1 by omega]
  have ha3 : (lisCount (k + m) ((k : ℤ) + 1) : ℝ) = ‖longRowElem (k + 1) (m - 1)‖ ^ 2 := by
    rw [← Nat.cast_succ k, lisCount_eq_norm_sq_longRowElem (by omega : 1 ≤ k + 1) (by omega),
      show k + m - (k + 1) = m - 1 by omega]
  have ha4 : (lisCount (k + m) k : ℝ) = ‖longRowElem k m‖ ^ 2 := by
    rw [lisCount_eq_norm_sq_longRowElem hk (by omega), Nat.add_sub_cancel_left]
  have ha5 : (lisCount (k + m) ((k : ℤ) - 1) : ℝ) = ‖longRowElem (k - 1) (m + 1)‖ ^ 2 := by
    rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
      lisCount_eq_norm_sq_longRowElem hk1 (by omega), show k + m - (k - 1) = m + 1 by omega]
  rw [ha1, ha2, ha3, ha4, ha5]
  have h1 : ‖longRowElem k (m + 1)‖ ^ 2 - ‖longRowElem (k - 1) (m + 1)‖ ^ 2 =
      ⟪longRowElem k m,
        ((k + m : ℕ) : ℝ) • longRowElem k m + ((k + m : ℕ) : ℝ) • longRowElem (k - 1) m -
          longRowElem (k + 1) m⟫ := by
    have hdiff : ‖longRowElem k (m + 1)‖ ^ 2 - ‖longRowElem (k - 1) (m + 1)‖ ^ 2 =
        ⟪longRowElem k (m + 1) - longRowElem (k - 1) (m + 1),
          longRowElem k (m + 1) + longRowElem (k - 1) (m + 1)⟫ := by
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm (longRowElem (k - 1) (m + 1))]
      ring
    rw [hdiff, ← rimAddOp_one_longRowElem hk hmk]
    conv_lhs => rw [real_inner_comm]
    rw [← inner_rimRemOp_eq_inner_rimAddOp, real_inner_comm _ (longRowElem k m), map_add,
      rimRemOp_one_longRowElem hk (by omega : m + 1 ≤ k + 1),
      rimRemOp_one_longRowElem hk1 (by omega : m + 1 ≤ k - 1 + 1)]
    congr 1
    have hkm : k - 1 + m + 1 = k + m := by omega
    rw [hkm, show k - 1 + 1 = k by omega, show k + m + 1 = (k + m) + 1 by omega, Nat.cast_add,
      Nat.cast_one, add_smul, one_smul]
    abel
  have h2 : ((k + m : ℕ) : ℝ) ^ 2 * ‖longRowElem k (m - 1)‖ ^ 2 -
        ‖longRowElem (k + 1) (m - 1)‖ ^ 2 =
      ⟪longRowElem k m,
        (((k + m : ℕ) : ℝ) - 1) • longRowElem k m -
          ((k + m : ℕ) : ℝ) • longRowElem (k - 1) m + longRowElem (k + 1) m⟫ := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hdiff : ((k + (m' + 1) : ℕ) : ℝ) ^ 2 * ‖longRowElem k m'‖ ^ 2 -
          ‖longRowElem (k + 1) m'‖ ^ 2 =
        ⟪((k + (m' + 1) : ℕ) : ℝ) • longRowElem k m' - longRowElem (k + 1) m',
          ((k + (m' + 1) : ℕ) : ℝ) • longRowElem k m' + longRowElem (k + 1) m'⟫ := by
      simp only [inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      rw [real_inner_comm (longRowElem (k + 1) m') (longRowElem k m')]
      push_cast
      ring
    rw [show k + (m' + 1) = k + m' + 1 by omega] at hdiff ⊢
    rw [hdiff, ← rimRemOp_one_longRowElem hk (by omega : m' + 1 ≤ k + 1),
      inner_rimRemOp_eq_inner_rimAddOp, map_add, map_smul,
      rimAddOp_one_longRowElem hk (by omega : m' < k),
      rimAddOp_one_longRowElem (by omega : 1 ≤ k + 1) (by omega : m' < k + 1), Nat.add_sub_cancel]
    congr 1
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hadd := congrArg₂ (· + ·) h1 h2
  rw [← inner_add_right] at hadd
  have hrhs : ((k + m : ℕ) : ℝ) • longRowElem k m + ((k + m : ℕ) : ℝ) • longRowElem (k - 1) m -
        longRowElem (k + 1) m +
      ((((k + m : ℕ) : ℝ) - 1) • longRowElem k m - ((k + m : ℕ) : ℝ) • longRowElem (k - 1) m +
        longRowElem (k + 1) m) =
      (2 * ((k + m : ℕ) : ℝ) - 1) • longRowElem k m := by
    rw [show (2 * ((k + m : ℕ) : ℝ) - 1) = ((k + m : ℕ) : ℝ) + (((k + m : ℕ) : ℝ) - 1) by ring,
      add_smul]
    abel
  rw [hrhs, inner_smul_right, real_inner_self_eq_norm_sq] at hadd
  push_cast at hadd ⊢
  linarith

/-- **Second-order five-term recurrence for `lisCount`**:
for all $n \ge 1$ and $k \in \mathbb{Z}$ with $n < 2k$,
$$a_{n+1, k} + n^2 a_{n-1, k} = a_{n, k+1} + (2n - 1) a_{n, k} + a_{n, k-1}.$$ -/
theorem lisCount_rec1_eq {n : ℕ} {k : ℤ} (hn : 1 ≤ n) (hnk : (n : ℤ) < 2 * k) :
    (lisCount (n + 1) k : ℤ) + (n : ℤ) ^ 2 * (lisCount (n - 1) k : ℤ) =
      (lisCount n (k + 1) : ℤ) + (2 * (n : ℤ) - 1) * (lisCount n k : ℤ) +
        (lisCount n (k - 1) : ℤ) := by
  have hk_pos : 1 ≤ k := by omega
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' := ⟨k.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hk' : 1 ≤ k' := by omega
  rcases lt_trichotomy n k' with hlt | rfl | hgt
  · rcases eq_or_lt_of_le (show n + 1 ≤ k' by omega) with rfl | hlt2
    · have h1 : lisCount (n + 1) ((n + 1 : ℕ) : ℤ) = 1 := lisCount_diag (by omega)
      have h2 : lisCount (n - 1) ((n + 1 : ℕ) : ℤ) = 0 := lisCount_eq_zero_of_lt (by omega)
      have h3 : lisCount n (((n + 1 : ℕ) : ℤ) + 1) = 0 := lisCount_eq_zero_of_lt (by omega)
      have h4 : lisCount n ((n + 1 : ℕ) : ℤ) = 0 := lisCount_eq_zero_of_lt (by omega)
      have h5 : lisCount n (((n + 1 : ℕ) : ℤ) - 1) = 1 := by
        simpa [show ((n + 1 : ℕ) : ℤ) - 1 = n by omega] using lisCount_diag hn
      rw [h1, h2, h3, h4, h5]
      ring
    · have h1 : lisCount (n + 1) k' = 0 := lisCount_eq_zero_of_lt (by omega)
      have h2 : lisCount (n - 1) k' = 0 := lisCount_eq_zero_of_lt (by omega)
      have h3 : lisCount n (k' + 1) = 0 := lisCount_eq_zero_of_lt (by omega)
      have h4 : lisCount n k' = 0 := lisCount_eq_zero_of_lt (by omega)
      have h5 : lisCount n (k' - 1) = 0 := lisCount_eq_zero_of_lt (by omega)
      rw [h1, h2, h3, h4, h5]
      ring
  · have h1 : lisCount (n + 1) n = n ^ 2 := lisCount_subdiag hn
    have h2 : lisCount (n - 1) n = 0 := lisCount_eq_zero_of_lt (by omega)
    have h3 : lisCount n (n + 1) = 0 := lisCount_eq_zero_of_lt (by omega)
    have h4 : lisCount n n = 1 := lisCount_diag hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have h5 : lisCount 1 ((1 : ℕ) - 1) = 0 := lisCount_eq_zero_of_lt_one 1 (by omega)
      rw [h1, h2, h3, h4, h5]
      norm_num
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have h5 : lisCount (n' + 1) ((n' + 1 : ℕ) - 1) = n' ^ 2 := by
        simpa [show ((n' + 1 : ℕ) : ℤ) - 1 = n' by omega] using
          lisCount_subdiag (by omega : 1 ≤ n')
      rw [h1, h2, h3, h4, h5]
      push_cast
      ring
  · have hreal := lisCount_rec1_interior (n := n) (k := k') (m := n - k')
      (by omega) (by omega) (by omega)
    have hkm1 : ((k' : ℤ) - 1) = ((k' - 1 : ℕ) : ℤ) := by omega
    rw [hkm1]
    exact_mod_cast hreal

private theorem sum_Icc_norm_sq_rimRemoval_longRowElem {l m : ℕ} (hl : 1 ≤ l) (hm1 : 1 ≤ m)
    (hm2 : m ≤ l + 1) :
    ((m : ℝ) * ‖longRowElem l m‖ ^ 2) =
      ‖((l + m : ℕ) : ℝ) • longRowElem l (m - 1) - longRowElem (l + 1) (m - 1)‖ ^ 2 +
        ∑ s ∈ Finset.Icc 2 m, ‖longRowElem (l + s) (m - s)‖ ^ 2 := by
  have hparse := sum_norm_sq_rimRemoval_eq (longRowElem l m)
  have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext s; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert (by simp), rimRemoval_one_longRowElem hl hm1 hm2] at hparse
  rw [← hparse, add_right_inj]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' := Finset.mem_Icc.mp hs
  rw [rimRemoval_longRowElem_eq_neg hm2 hs'.1 hs'.2, norm_neg]

private theorem lisCount_rec2_interior {n k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) (hnk : n = k + m) :
    ((n : ℝ) + 1) ^ 2 * ((lisCount n k : ℝ) + (lisCount n (k + 1) : ℝ)) =
      ((n : ℝ) - k + 1) * (lisCount (n + 1) k : ℝ) +
        ((n : ℝ) + k + 1) * (lisCount (n + 1) (k + 1) : ℝ) := by
  subst hnk
  have hk : 1 ≤ k := by omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hparse1 := sum_Icc_norm_sq_rimRemoval_longRowElem (l := k) (m := m' + 2) hk
    (by omega) (by omega)
  have hparse2 := sum_Icc_norm_sq_rimRemoval_longRowElem (l := k + 1) (m := m' + 1) (by omega)
    (by omega) (by omega)
  have hsum_shift : (∑ s ∈ Finset.Icc 2 (m' + 1), ‖longRowElem (k + 1 + s) (m' + 1 - s)‖ ^ 2) =
      ∑ s ∈ Finset.Icc 3 (m' + 2), ‖longRowElem (k + s) (m' + 2 - s)‖ ^ 2 := by
    refine Finset.sum_bij (fun s _ ↦ s + 1)
      (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
      (fun s₁ _ s₂ _ h ↦ by omega)
      (fun t ht ↦ let ht' := Finset.mem_Icc.mp ht
        ⟨t - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun s _ ↦ by
        rw [show k + 1 + s = k + (s + 1) by omega, show m' + 1 - s = m' + 2 - (s + 1) by omega])
  have hsplit_icc : Finset.Icc 2 (m' + 2) = insert 2 (Finset.Icc 3 (m' + 2)) := by
    ext s; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit_icc, Finset.sum_insert (by simp), show m' + 2 - 1 = m' + 1 by omega,
    show m' + 2 - 2 = m' by omega, show k + (m' + 2) = k + (m' + 1) + 1 by omega] at hparse1
  rw [hsum_shift, Nat.add_sub_cancel, show k + 1 + (m' + 1) = k + 1 + m' + 1 by omega] at hparse2
  have hpdiff : ((m' + 2 : ℕ) : ℝ) * ‖longRowElem k (m' + 2)‖ ^ 2 -
        ((m' + 1 : ℕ) : ℝ) * ‖longRowElem (k + 1) (m' + 1)‖ ^ 2 =
      ‖((k + (m' + 1) + 1 : ℕ) : ℝ) • longRowElem k (m' + 1) -
          longRowElem (k + 1) (m' + 1)‖ ^ 2 -
        ‖((k + 1 + m' + 1 : ℕ) : ℝ) • longRowElem (k + 1) m' -
          longRowElem (k + 2) m'‖ ^ 2 +
        ‖longRowElem (k + 2) m'‖ ^ 2 := by
    rw [hparse1, hparse2]
    ring
  have hexpand : ‖((k + (m' + 1) + 1 : ℕ) : ℝ) • longRowElem k (m' + 1) -
          longRowElem (k + 1) (m' + 1)‖ ^ 2 -
        ‖((k + 1 + m' + 1 : ℕ) : ℝ) • longRowElem (k + 1) m' -
          longRowElem (k + 2) m'‖ ^ 2 +
        ‖longRowElem (k + 2) m'‖ ^ 2 =
      ((k + (m' + 1) : ℕ) + 1 : ℝ) ^ 2 *
          (‖longRowElem k (m' + 1)‖ ^ 2 - ‖longRowElem (k + 1) m'‖ ^ 2) +
        ‖longRowElem (k + 1) (m' + 1)‖ ^ 2 +
        2 * ((k + (m' + 1) : ℕ) + 1 : ℝ) *
          (⟪longRowElem (k + 1) m', longRowElem (k + 2) m'⟫ -
            ⟪longRowElem k (m' + 1), longRowElem (k + 1) (m' + 1)⟫) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_natCast,
      Real.norm_natCast, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, mul_pow, mul_pow]
    push_cast
    ring
  have hadj : ((k + (m' + 1) : ℕ) + 1 : ℝ) * ‖longRowElem (k + 1) m'‖ ^ 2 -
        ⟪longRowElem (k + 1) m', longRowElem (k + 2) m'⟫ =
      ‖longRowElem (k + 1) (m' + 1)‖ ^ 2 -
        ⟪longRowElem k (m' + 1), longRowElem (k + 1) (m' + 1)⟫ := by
    have hD1 := rimRemOp_one_longRowElem (l := k + 1) (m := m') (by omega) (by omega)
    have hU1 := rimAddOp_one_longRowElem (l := k + 1) (m := m') (by omega) (by omega)
    have hid := inner_rimRemOp_eq_inner_rimAddOp m' 1
      (longRowElem (k + 1) (m' + 1)) (longRowElem (k + 1) m')
    rw [hD1, hU1, inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Nat.add_sub_cancel] at hid
    have hc1 : ⟪longRowElem (k + 2) m', longRowElem (k + 1) m'⟫ =
        ⟪longRowElem (k + 1) m', longRowElem (k + 2) m'⟫ := real_inner_comm _ _
    have hc2 : ⟪longRowElem (k + 1) (m' + 1), longRowElem k (m' + 1)⟫ =
        ⟪longRowElem k (m' + 1), longRowElem (k + 1) (m' + 1)⟫ := real_inner_comm _ _
    rw [hc1, hc2] at hid
    push_cast at hid ⊢
    linarith
  have hadj2 : 2 * ((k + (m' + 1) : ℕ) + 1 : ℝ) *
        (⟪longRowElem (k + 1) m', longRowElem (k + 2) m'⟫ -
          ⟪longRowElem k (m' + 1), longRowElem (k + 1) (m' + 1)⟫) =
      2 * ((k + (m' + 1) : ℕ) + 1 : ℝ) ^ 2 * ‖longRowElem (k + 1) m'‖ ^ 2 -
        2 * ((k + (m' + 1) : ℕ) + 1 : ℝ) * ‖longRowElem (k + 1) (m' + 1)‖ ^ 2 := by
    linear_combination -2 * ((k + (m' + 1) : ℕ) + 1 : ℝ) * hadj
  have ha1 : (lisCount (k + (m' + 1)) k : ℝ) = ‖longRowElem k (m' + 1)‖ ^ 2 := by
    rw [lisCount_eq_norm_sq_longRowElem hk (by omega), Nat.add_sub_cancel_left]
  have ha2 : (lisCount (k + (m' + 1)) ((k : ℤ) + 1) : ℝ) = ‖longRowElem (k + 1) m'‖ ^ 2 := by
    rw [← Nat.cast_succ k, lisCount_eq_norm_sq_longRowElem (by omega : 1 ≤ k + 1) (by omega),
      show k + (m' + 1) - (k + 1) = m' by omega]
  have ha3 : (lisCount (k + (m' + 1) + 1) k : ℝ) = ‖longRowElem k (m' + 2)‖ ^ 2 := by
    rw [lisCount_eq_norm_sq_longRowElem hk (by omega), show k + (m' + 1) + 1 - k = m' + 2 by omega]
  have ha4 : (lisCount (k + (m' + 1) + 1) ((k : ℤ) + 1) : ℝ) =
      ‖longRowElem (k + 1) (m' + 1)‖ ^ 2 := by
    rw [← Nat.cast_succ k, lisCount_eq_norm_sq_longRowElem (by omega : 1 ≤ k + 1) (by omega),
      show k + (m' + 1) + 1 - (k + 1) = m' + 1 by omega]
  rw [ha1, ha2, ha3, ha4]
  rw [hadj2] at hexpand
  rw [hexpand] at hpdiff
  push_cast at hpdiff ⊢
  linarith

/-- **First-order four-term recurrence for `lisCount`**:
for all $n \ge 1$ and $k \in \mathbb{Z}$ with $n \le 2k$,
$$(n + 1)^2 (a_{n,k} + a_{n,k+1}) = (n - k + 1) a_{n+1, k} + (n + k + 1) a_{n+1, k+1}.$$ -/
theorem lisCount_rec2_eq {n : ℕ} {k : ℤ} (hn : 1 ≤ n) (hnk : (n : ℤ) ≤ 2 * k) :
    ((n : ℤ) + 1) ^ 2 * ((lisCount n k : ℤ) + (lisCount n (k + 1) : ℤ)) =
      ((n : ℤ) - k + 1) * (lisCount (n + 1) k : ℤ) +
        ((n : ℤ) + k + 1) * (lisCount (n + 1) (k + 1) : ℤ) := by
  have hk_pos : 1 ≤ k := by omega
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' := ⟨k.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hk' : 1 ≤ k' := by omega
  rcases lt_trichotomy n k' with hlt | rfl | hgt
  · have h1 : lisCount n k' = 0 := lisCount_eq_zero_of_lt (by omega)
    have h2 : lisCount n (k' + 1) = 0 := lisCount_eq_zero_of_lt (by omega)
    have h4 : lisCount (n + 1) (k' + 1) = 0 := lisCount_eq_zero_of_lt (by omega)
    rcases eq_or_lt_of_le (show n + 1 ≤ k' by omega) with rfl | hlt2
    · have h3 : lisCount (n + 1) ((n + 1 : ℕ) : ℤ) = 1 := lisCount_diag (by omega)
      rw [h1, h2, h3, h4]
      push_cast
      ring
    · have h3 : lisCount (n + 1) k' = 0 := lisCount_eq_zero_of_lt (by omega)
      rw [h1, h2, h3, h4]
      ring
  · have h1 : lisCount n n = 1 := lisCount_diag hn
    have h2 : lisCount n (n + 1) = 0 := lisCount_eq_zero_of_lt (by omega)
    have h3 : lisCount (n + 1) n = n ^ 2 := lisCount_subdiag hn
    have h4 : lisCount (n + 1) (n + 1) = 1 := lisCount_diag (by omega)
    rw [h1, h2, h3, h4]
    push_cast
    ring
  · have hreal := lisCount_rec2_interior (n := n) (k := k') (m := n - k')
      (by omega) (by omega) (by omega)
    exact_mod_cast hreal

/-- The four-term recurrence residual `rec2Residual` on `lisCount` also vanishes at $n = 0$ for
every $k \ge 1$. -/
theorem lisCount_rec2_zero_of_pos {k : ℤ} (hk : 1 ≤ k) :
    rec2Residual (fun m j ↦ (lisCount m j : ℤ)) 0 k = 0 := by
  rw [rec2Residual_def]
  have h1 : lisCount 0 k = 0 := lisCount_eq_zero_of_lt (by omega)
  have h2 : lisCount 0 (k + 1) = 0 := lisCount_eq_zero_of_lt (by omega)
  have h4 : lisCount 1 (k + 1) = 0 := lisCount_eq_zero_of_lt (by omega)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have h3 : lisCount 1 1 = 1 := lisCount_diag le_rfl
    rw [h1, h2, h3, h4]
    norm_num
  · have h3 : lisCount 1 k = 0 := lisCount_eq_zero_of_lt (by omega)
    rw [h1, h2, h3, h4]
    ring

/-! ### Higher-Order Recurrence via Left-Ideal Reduction -/

/-- The 10-term Ore left-ideal identity reducing `expRecResidual f n k` to shifts of
`rec1Residual` and `rec2Residual` for any integer array `f : ℕ → ℤ → ℤ`. -/
theorem expRecResidual_eq_linear_comb (f : ℕ → ℤ → ℤ) (n : ℕ) (k : ℤ) :
    expRecResidual f n k =
      -k * (2 * k + 1) * ((n : ℤ) + 2) ^ 2 * rec1Residual f (n + 1) k +
        (-k * (2 * k - 1) * ((n : ℤ) + 2) ^ 2) * rec1Residual f (n + 1) (k + 1) +
        k * (2 * k + 1) * ((n : ℤ) - k + 3) * rec1Residual f (n + 2) k +
        k * (2 * k - 1) * ((n : ℤ) + k + 3) * rec1Residual f (n + 2) (k + 1) +
        (2 * k + 1) * ((n : ℤ) + 2) ^ 2 * rec2Residual f n (k - 1) +
        2 * ((n : ℤ) + 2) ^ 2 * rec2Residual f n k +
        (1 - 2 * k) * ((n : ℤ) + 2) ^ 2 * rec2Residual f n (k + 1) +
        (-(2 * k + 1) * ((n : ℤ) - k + 2)) * rec2Residual f (n + 1) (k - 1) +
        (-(2 * (n : ℤ) + 4 * k ^ 2 + 2)) * rec2Residual f (n + 1) k +
        (2 * k - 1) * ((n : ℤ) + k + 2) * rec2Residual f (n + 1) (k + 1) := by
  have hk1 : k - 1 + 1 = k := by omega
  have hk2 : k + 1 - 1 = k := by omega
  have hk3 : k + 1 + 1 = k + 2 := by omega
  rw [expRecResidual_def]
  simp_rw [rec1Residual_def, rec2Residual_def, Nat.add_sub_cancel]
  dsimp
  simp_rw [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl, show (2 : ℕ) + 1 = 3 from rfl,
    hk1, hk2, hk3]
  ring

private lemma rec1Residual_lisCount_eq_zero {n : ℕ} {k : ℤ} (hn : 1 ≤ n) (hnk : (n : ℤ) < 2 * k) :
    rec1Residual (fun m j ↦ (lisCount m j : ℤ)) n k = 0 := by
  rw [rec1Residual_def]
  have h := lisCount_rec1_eq hn hnk
  linarith

private lemma rec2Residual_lisCount_eq_zero {n : ℕ} {k : ℤ} (hk : 1 ≤ k) (hnk : (n : ℤ) ≤ 2 * k) :
    rec2Residual (fun m j ↦ (lisCount m j : ℤ)) n k = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact lisCount_rec2_zero_of_pos hk
  · rw [rec2Residual_def]
    have h := lisCount_rec2_eq hn hnk
    linarith

/-- The third-order polynomial recurrence residual `expRecResidual` vanishes on `lisCount`
whenever $(n : \mathbb{Z}) + 3 \le 2k$. -/
theorem lisCount_expRec_eq {n : ℕ} {k : ℤ} (hnk : (n : ℤ) + 3 ≤ 2 * k) :
    expRecResidual (fun m j ↦ (lisCount m j : ℤ)) n k = 0 := by
  rw [expRecResidual_eq_linear_comb]
  have hr1a := rec1Residual_lisCount_eq_zero (n := n + 1) (k := k) (by omega) (by omega)
  have hr1b := rec1Residual_lisCount_eq_zero (n := n + 1) (k := k + 1) (by omega) (by omega)
  have hr1c := rec1Residual_lisCount_eq_zero (n := n + 2) (k := k) (by omega) (by omega)
  have hr1d := rec1Residual_lisCount_eq_zero (n := n + 2) (k := k + 1) (by omega) (by omega)
  have hr2a := rec2Residual_lisCount_eq_zero (n := n) (k := k - 1) (by omega) (by omega)
  have hr2b := rec2Residual_lisCount_eq_zero (n := n) (k := k) (by omega) (by omega)
  have hr2c := rec2Residual_lisCount_eq_zero (n := n) (k := k + 1) (by omega) (by omega)
  have hr2d := rec2Residual_lisCount_eq_zero (n := n + 1) (k := k - 1) (by omega) (by omega)
  have hr2e := rec2Residual_lisCount_eq_zero (n := n + 1) (k := k) (by omega) (by omega)
  have hr2f := rec2Residual_lisCount_eq_zero (n := n + 1) (k := k + 1) (by omega) (by omega)
  simp only [hr1a, hr1b, hr1c, hr1d, hr2a, hr2b, hr2c, hr2d, hr2e, hr2f, mul_zero, add_zero]

/-! ### Small-Value Checks and Sharp Boundary Counterexamples -/

/-- For every `n ≥ 1`, `a_{n, 1} = 1` (the decreasing permutation is unique with `LIS = 1`). -/
theorem lisCount_col_one {n : ℕ} (hn : 1 ≤ n) : lisCount n 1 = 1 := by
  classical
  rw [← Nat.cast_one (R := ℤ), lisCount_eq_sum_standardCount_sq n le_rfl]
  let onesP := TauCeti.Nat.Partition.ones n
  have hrow1 : (ofPartition onesP).rowLen 0 = 1 := by
    have hle := rowLen_ofPartition_ones_le_one n 0
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hpos : 1 ≤ (ofPartition (TauCeti.Nat.Partition.ones (n' + 1))).rowLen 0 := by
      rw [YoungDiagram.rowLen_ofPartition]
      cases hs : (TauCeti.Nat.Partition.ones (n' + 1)).parts.sort (· ≥ ·) with
      | nil =>
        have hsum := (TauCeti.Nat.Partition.ones (n' + 1)).sum_sort_parts
        rw [hs, List.sum_nil] at hsum
        omega
      | cons a t =>
        exact (TauCeti.Nat.Partition.ones (n' + 1)).parts_pos
          ((Multiset.mem_sort (· ≥ ·)).mp (by rw [hs]; exact List.mem_cons_self))
    dsimp only [onesP]
    omega
  rw [Finset.sum_eq_single onesP]
  · rw [TauCeti.standardCount_eq_one_of_rowLen_le_one hrow1.le, one_pow]
  · intro lam hlam hne
    exfalso
    apply hne
    apply Nat.Partition.ext
    have hlam_row : (ofPartition lam).rowLen 0 = 1 := (Finset.mem_filter.mp hlam).2
    have hmem : ∀ a ∈ lam.parts, a = 1 := fun a ha ↦ by
      have ha1 := lam.parts_pos ha
      have ha_row : a ≤ (ofPartition lam).rowLen 0 := by
        have hsort := (Multiset.mem_sort (· ≥ ·)).mpr ha
        rw [YoungDiagram.rowLen_ofPartition]
        cases hs : lam.parts.sort (· ≥ ·) with
        | nil => simp [hs] at hsort
        | cons b t =>
          rw [hs] at hsort
          rcases List.mem_cons.mp hsort with rfl | ht
          · exact le_rfl
          · exact (List.pairwise_cons.mp (hs ▸ lam.parts.pairwise_sort (· ≥ ·))).1 a ht
      omega
    have hrep : lam.parts = Multiset.replicate lam.parts.card 1 :=
      Multiset.eq_replicate.mpr ⟨rfl, hmem⟩
    have hs := lam.parts_sum
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
    rw [hrep, hs, TauCeti.Nat.Partition.ones_parts]
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ onesP, hrow1⟩) h

/-- Exact table value $a_{4, 2} = 13$. -/
theorem lisCount_four_two : lisCount 4 2 = 13 := by
  have h2 := lisCount_rec2_eq (n := 3) (k := 2) (by omega) (by omega)
  simp only [Nat.reduceAdd, Int.reduceAdd] at h2
  have h32 : lisCount 3 2 = 4 := by simpa using lisCount_subdiag (n := 2) (by omega)
  have h33 : lisCount 3 3 = 1 := lisCount_diag (by omega)
  have h43 : lisCount 4 3 = 9 := by simpa using lisCount_subdiag (n := 3) (by omega)
  rw [h32, h33, h43] at h2
  omega

/-- Exact table value $a_{5, 3} = 61$. -/
theorem lisCount_five_three : lisCount 5 3 = 61 := by
  have h1 := lisCount_rec1_eq (n := 4) (k := 3) (by omega) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub, Int.reduceAdd, Int.reduceSub] at h1
  have h33 : lisCount 3 3 = 1 := lisCount_diag (by omega)
  have h44 : lisCount 4 4 = 1 := lisCount_diag (by omega)
  have h43 : lisCount 4 3 = 9 := by simpa using lisCount_subdiag (n := 3) (by omega)
  have h42 : lisCount 4 2 = 13 := lisCount_four_two
  rw [h33, h44, h43, h42] at h1
  omega

/-- Exact table value $a_{5, 2} = 41$. -/
theorem lisCount_five_two : lisCount 5 2 = 41 := by
  have h2 := lisCount_rec2_eq (n := 4) (k := 2) (by omega) (by omega)
  simp only [Nat.reduceAdd, Int.reduceAdd] at h2
  have h42 : lisCount 4 2 = 13 := lisCount_four_two
  have h43 : lisCount 4 3 = 9 := by simpa using lisCount_subdiag (n := 3) (by omega)
  have h53 : lisCount 5 3 = 61 := lisCount_five_three
  rw [h42, h43, h53] at h2
  omega

/-- Boundary counterexample for `rec1Residual` on `lisCount` at $(n, k) = (2, 1)$ ($n = 2k$):
$a_{3,1} + 2^2 a_{1,1} = 5 \ne 4 = a_{2,2} + 3 a_{2,1} + a_{2,0}$. -/
theorem lisCount_rec1_counterexample_two_one :
    rec1Residual (fun m j ↦ (lisCount m j : ℤ)) 2 1 ≠ 0 := by
  rw [rec1Residual_def]
  simp only [Nat.reduceAdd, Nat.reduceSub, Int.reduceAdd, Int.reduceSub]
  have h31 : lisCount 3 1 = 1 := lisCount_col_one (by omega)
  have h11 : lisCount 1 1 = 1 := lisCount_diag (by omega)
  have h22 : lisCount 2 2 = 1 := lisCount_diag (by omega)
  have h21 : lisCount 2 1 = 1 := lisCount_col_one (by omega)
  have h20 : lisCount 2 0 = 0 := lisCount_eq_zero_of_lt_one 2 (by omega)
  rw [h31, h11, h22, h21, h20]
  omega

/-- Boundary counterexample for `rec1Residual` on `lisCount` at $(n, k) = (4, 2)$ ($n = 2k$):
$a_{5,2} + 4^2 a_{3,2} = 105 \ne 101 = a_{4,3} + 7 a_{4,2} + a_{4,1}$. -/
theorem lisCount_rec1_counterexample_four_two :
    rec1Residual (fun m j ↦ (lisCount m j : ℤ)) 4 2 ≠ 0 := by
  rw [rec1Residual_def]
  simp only [Nat.reduceAdd, Nat.reduceSub, Int.reduceAdd, Int.reduceSub]
  have h52 : lisCount 5 2 = 41 := lisCount_five_two
  have h32 : lisCount 3 2 = 4 := by simpa using lisCount_subdiag (n := 2) (by omega)
  have h43 : lisCount 4 3 = 9 := by simpa using lisCount_subdiag (n := 3) (by omega)
  have h42 : lisCount 4 2 = 13 := lisCount_four_two
  have h41 : lisCount 4 1 = 1 := lisCount_col_one (by omega)
  rw [h52, h32, h43, h42, h41]
  omega

/-- Origin counterexample for `rec2Residual` on `lisCount` at $(n, k) = (0, 0)$ under $a_{0,0} = 0$:
the residual is $-1 \ne 0$. -/
theorem lisCount_rec2_counterexample_zero_zero :
    rec2Residual (fun m j ↦ (lisCount m j : ℤ)) 0 0 ≠ 0 := by
  rw [rec2Residual_def]
  simp only [Nat.reduceAdd, Int.reduceAdd]
  have h00 : lisCount 0 0 = 0 := lisCount_eq_zero_of_lt_one 0 (by omega)
  have h01 : lisCount 0 1 = 0 := lisCount_eq_zero_of_lt (by omega)
  have h10 : lisCount 1 0 = 0 := lisCount_eq_zero_of_lt_one 1 (by omega)
  have h11 : lisCount 1 1 = 1 := lisCount_diag (by omega)
  rw [h00, h01, h10, h11]
  omega

/-- Boundary counterexample for `expRecResidual` on `lisCount` at $(n, k) = (0, 1)$:
the residual is $-12 \ne 0$. -/
theorem lisCount_expRec_counterexample_zero_one :
    expRecResidual (fun m j ↦ (lisCount m j : ℤ)) 0 1 ≠ 0 := by
  rw [expRecResidual_def]
  simp only [Nat.reduceAdd, Int.reduceAdd, Int.reduceSub]
  have h00 : lisCount 0 0 = 0 := lisCount_eq_zero_of_lt_one 0 (by omega)
  have h01 : lisCount 0 1 = 0 := lisCount_eq_zero_of_lt (by omega)
  have h02 : lisCount 0 2 = 0 := lisCount_eq_zero_of_lt (by omega)
  have h03 : lisCount 0 3 = 0 := lisCount_eq_zero_of_lt (by omega)
  have h10 : lisCount 1 0 = 0 := lisCount_eq_zero_of_lt_one 1 (by omega)
  have h11 : lisCount 1 1 = 1 := lisCount_diag (by omega)
  have h12 : lisCount 1 2 = 0 := lisCount_eq_zero_of_lt (by omega)
  have h13 : lisCount 1 3 = 0 := lisCount_eq_zero_of_lt (by omega)
  have h20 : lisCount 2 0 = 0 := lisCount_eq_zero_of_lt_one 2 (by omega)
  have h21 : lisCount 2 1 = 1 := lisCount_col_one (by omega)
  have h22 : lisCount 2 2 = 1 := lisCount_diag (by omega)
  have h23 : lisCount 2 3 = 0 := lisCount_eq_zero_of_lt (by omega)
  have h31 : lisCount 3 1 = 1 := lisCount_col_one (by omega)
  have h32 : lisCount 3 2 = 4 := by simpa using lisCount_subdiag (n := 2) (by omega)
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h31, h32]
  norm_num

end Papers.arxiv_2609_02220.PermLIS
