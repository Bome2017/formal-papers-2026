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

public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2609_02220.Recurrences
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic

import Mathlib.Tactic.FieldSimp

/-!
# Holonomic Extension `aTilde` and Bivariate D-Finiteness of `a_{n,k}` in `n ≤ 2k`

This module formalizes the bivariate D-finiteness theorem from Section 1 of Kauers and Wang,
*Recurrences for permutations with long increasing subsequences* (`arXiv:2609.02220v1`, submitted
2026-09-02, updated 2026-09-03):

1. **Holonomic extension $\tilde{a}_{n,k}$ (`PermLIS.aTilde`)**:
   - Extends $a_{n,k}$ from the half-plane $n \le 2k$ to all $(n, k) \in \mathbb{N} \times
     \mathbb{N}$ using Eq. (1) and Eq. (2), with $\tilde{a}_{0, k} = 0$ and
     $\tilde{a}_{1, k} = \delta_{k, 1}$.
   - `PermLIS.rec1Q_aTilde` and `PermLIS.rec2Q_aTilde_pos` / `PermLIS.rec2Q_aTilde_zero` prove
     that $\tilde{a}$ satisfies Eq. (1) for all $n \ge 1, k \ge 1$ and Eq. (2)
     for all $n \ge 0, k \ge 1$ as well as $n \ge 1, k = 0$.
   - `PermLIS.aTilde_eq_lisCount` proves $\tilde{a}_{n,k} = a_{n,k}$ for all $n \le 2k$.
2. **Bivariate D-finiteness (`PermLIS.IsBivariateDFinite`, `PermLIS.IsBivariateDFiniteOn`)**:
   - Strengthens `PermLIS.IsBivariateDFinite` so that every column specialization (`mvColPoly`) and
     every row specialization (`mvRowPoly`) of the leading coefficient is a nonzero univariate
     polynomial in `Polynomial ℚ`, entailing that every column and every row generating series is
     univariate `PowerSeries.IsDFinite ℚ` (`PermLIS.IsBivariateDFinite.isDFinite_col`,
     `PermLIS.IsBivariateDFinite.isDFinite_row`).
   - `PermLIS.aTilde_pureN_rec` and `PermLIS.aTilde_pureK_rec` construct explicit order-4 pure-$n$
     and pure-$k$ recurrences with `MvPolynomial (Fin 2) ℚ` coefficients holding on all of
     $\mathbb{N} \times \mathbb{N}$.
   - `PermLIS.lisCount_isBivariateDFiniteOn_sector` (and `_halfPlane`) establishes that $a_{n,k}$
     is D-finite inside the sector $n / 2 \le k \le n$ (and on $n \le 2k$).

## Main declarations

* `PermLIS.rec1Q`, `PermLIS.rec2Q`, `PermLIS.aTilde`, `PermLIS.aTilde_eq_lisCount`
* `PermLIS.mvEval2`, `PermLIS.mvColPoly`, `PermLIS.mvRowPoly`
* `PermLIS.IsBivariateDFinite`, `PermLIS.isBivariateDFinite_iff`,
  `PermLIS.IsBivariateDFinite.isDFinite_col`, `PermLIS.IsBivariateDFinite.isDFinite_row`
* `PermLIS.IsBivariateDFiniteOn`, `PermLIS.isBivariateDFiniteOn_iff`
* `PermLIS.aTilde_pureN_rec`, `PermLIS.aTilde_pureK_rec`, `PermLIS.aTilde_isBivariateDFinite`
* `PermLIS.lisCount_isBivariateDFiniteOn_halfPlane`, `PermLIS.lisCount_isBivariateDFiniteOn_sector`

## Source correspondence

* Section 1 (`main.tex:56-77, 90-103`, consequence of Theorem 1, Eq. (1),
  Eq. (2)): `PermLIS.aTilde`, `PermLIS.aTilde_eq_lisCount`,
  `PermLIS.IsBivariateDFinite`, `PermLIS.IsBivariateDFiniteOn`,
  `PermLIS.aTilde_isBivariateDFinite`, `PermLIS.lisCount_isBivariateDFiniteOn_sector`,
  `PermLIS.lisCount_isBivariateDFiniteOn_halfPlane`.

-/

public section

namespace Papers.arxiv_2609_02220.PermLIS

/-! ### Rational Residuals and the Extended Array `aTilde` -/

/-- Rational residual for the second-order five-term recurrence
$f(n+1, k) + n^2 f(n-1, k) - f(n, k+1) - (2n - 1) f(n, k) - f(n, k-1)$. -/
def rec1Q (f : ℕ → ℕ → ℚ) (n k : ℕ) : ℚ :=
  f (n + 1) k + (n : ℚ) ^ 2 * f (n - 1) k - f n (k + 1) - (2 * (n : ℚ) - 1) * f n k -
    f n (k - 1)

/-- Defining equation for `PermLIS.rec1Q`. -/
theorem rec1Q_def (f : ℕ → ℕ → ℚ) (n k : ℕ) :
    rec1Q f n k =
      f (n + 1) k + (n : ℚ) ^ 2 * f (n - 1) k - f n (k + 1) - (2 * (n : ℚ) - 1) * f n k -
        f n (k - 1) := (rfl)

/-- Rational residual for the first-order four-term recurrence
$(n + 1)^2 (f(n, k) + f(n, k+1)) - (n - k + 1) f(n+1, k) - (n + k + 1) f(n+1, k+1)$. -/
def rec2Q (f : ℕ → ℕ → ℚ) (n k : ℕ) : ℚ :=
  ((n : ℚ) + 1) ^ 2 * (f n k + f n (k + 1)) - ((n : ℚ) - (k : ℚ) + 1) * f (n + 1) k -
    ((n : ℚ) + (k : ℚ) + 1) * f (n + 1) (k + 1)

/-- Defining equation for `PermLIS.rec2Q`. -/
theorem rec2Q_def (f : ℕ → ℕ → ℚ) (n k : ℕ) :
    rec2Q f n k =
      ((n : ℚ) + 1) ^ 2 * (f n k + f n (k + 1)) - ((n : ℚ) - (k : ℚ) + 1) * f (n + 1) k -
        ((n : ℚ) + (k : ℚ) + 1) * f (n + 1) (k + 1) := (rfl)

private def rowPairStep (n : ℕ) (p : (ℕ → ℚ) × (ℕ → ℚ)) : (ℕ → ℚ) × (ℕ → ℚ) :=
  let nextK : ℕ → ℚ := fun k ↦
    if k < 2 then 0
    else -(((n + 1 : ℕ) : ℚ) ^ 2) * p.1 k + p.2 (k + 1) +
      (2 * ((n + 1 : ℕ) : ℚ) - 1) * p.2 k + p.2 (k - 1)
  let next1 : ℚ :=
    (((n + 2 : ℕ) : ℚ) ^ 2 * (p.2 1 + p.2 2) - ((n + 3 : ℕ) : ℚ) * nextK 2) /
      ((n + 1 : ℕ) : ℚ)
  (p.2, fun k ↦ if k = 1 then next1 else nextK k)

private def aTildeRowPair : ℕ → (ℕ → ℚ) × (ℕ → ℚ)
  | 0 => (fun _ ↦ 0, fun k ↦ if k = 1 then 1 else 0)
  | n + 1 => rowPairStep n (aTildeRowPair n)

/-- The rational bivariate holonomic extension $\tilde{a}_{n, k}$ agreeing with $a_{n, k}$ on
$n \le 2k$ and extended to all $(n, k) \in \mathbb{N} \times \mathbb{N}$ via the five-term and
four-term recurrences (`rec1Q` and `rec2Q`). -/
def aTilde (n k : ℕ) : ℚ :=
  match n, k with
  | 0, _ => 0
  | n' + 1, 0 =>
    let cur := (aTildeRowPair (n' + 1)).1
    let nxt := (aTildeRowPair (n' + 1)).2
    let prv := (aTildeRowPair n').1
    nxt 1 + ((n' + 1 : ℕ) : ℚ) ^ 2 * prv 1 - cur 2 - (2 * ((n' + 1 : ℕ) : ℚ) - 1) * cur 1
  | n' + 1, k' + 1 => (aTildeRowPair (n' + 1)).1 (k' + 1)

/-- At `n = 0`, `aTilde 0 k = 0`. -/
@[simp]
theorem aTilde_zero (k : ℕ) : aTilde 0 k = 0 := by
  simp [aTilde]

/-- At `n = 1`, `aTilde 1 k = if k = 1 then 1 else 0`. -/
theorem aTilde_one (k : ℕ) : aTilde 1 k = if k = 1 then 1 else 0 := by
  rcases k with _ | k'
  · simp [aTilde, aTildeRowPair, rowPairStep]; norm_num
  · simp [aTilde, aTildeRowPair, rowPairStep]

private lemma aTilde_succ_pos (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    aTilde (n + 1) k = (aTildeRowPair n).2 k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  dsimp [aTilde, aTildeRowPair]
  rfl

private lemma aTildeRowPair_fst_pos (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (aTildeRowPair n).1 k = aTilde n k := by
  cases n with
  | zero => simp [aTildeRowPair]
  | succ n' => exact (aTilde_succ_pos n' hk).symm

private lemma aTilde_zero_col (n : ℕ) :
    aTilde (n + 1) 0 =
      aTilde (n + 2) 1 + ((n + 1 : ℕ) : ℚ) ^ 2 * aTilde n 1 - aTilde (n + 1) 2 -
        (2 * ((n + 1 : ℕ) : ℚ) - 1) * aTilde (n + 1) 1 := by
  change (aTildeRowPair (n + 1)).2 1 + ((n + 1 : ℕ) : ℚ) ^ 2 * (aTildeRowPair n).1 1 -
      (aTildeRowPair (n + 1)).1 2 - (2 * ((n + 1 : ℕ) : ℚ) - 1) * (aTildeRowPair (n + 1)).1 1 = _
  rw [← aTilde_succ_pos (n + 1) (by omega), aTildeRowPair_fst_pos n (by omega),
    aTildeRowPair_fst_pos (n + 1) (by omega), aTildeRowPair_fst_pos (n + 1) (by omega)]

/-- `aTilde` vanishes strictly above the diagonal (`n < k`). -/
theorem aTilde_eq_zero_of_lt {n k : ℕ} (h : n < k) : aTilde n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases n with _ | _ | n'
    · simp
    · rw [aTilde_one, ite_eq_right (by omega : k ≠ 1)]
    · have hge2 : ¬ k < 2 := by omega
      rw [show n' + 1 + 1 = (n' + 1) + 1 from rfl, aTilde_succ_pos (n' + 1) (by omega),
        aTildeRowPair, rowPairStep]
      dsimp only
      rw [ite_eq_right (by omega : k ≠ 1), ite_eq_right hge2, aTildeRowPair_fst_pos _ (by omega),
        ← aTilde_succ_pos n' (by omega : 1 ≤ k + 1), ← aTilde_succ_pos n' (by omega : 1 ≤ k),
        ← aTilde_succ_pos n' (by omega : 1 ≤ k - 1)]
      rw [ih n' (by omega) (by omega), ih (n' + 1) (by omega) (by omega),
        ih (n' + 1) (by omega) (by omega), ih (n' + 1) (by omega) (by omega)]
      ring

/-- The five-term recurrence residual `rec1Q aTilde n k` vanishes whenever `n ≥ 1` and `k ≥ 1`. -/
theorem rec1Q_aTilde {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : rec1Q aTilde n k = 0 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [rec1Q, Nat.add_sub_cancel]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [Nat.sub_self, aTilde_zero_col]
    ring
  · have hge2 : ¬ k < 2 := by omega
    rw [aTilde_succ_pos (n' + 1) (by omega), aTildeRowPair, rowPairStep]
    dsimp only
    rw [ite_eq_right (by omega : k ≠ 1), ite_eq_right hge2, aTildeRowPair_fst_pos n' hk,
      ← aTilde_succ_pos n' (by omega : 1 ≤ k + 1), ← aTilde_succ_pos n' hk,
      ← aTilde_succ_pos n' (by omega : 1 ≤ k - 1)]
    ring

/-- The four-term recurrence residual `rec2Q aTilde n 1` vanishes for every `n ≥ 1`. -/
private lemma rec2Q_aTilde_one {n : ℕ} (hn : 1 ≤ n) : rec2Q aTilde n 1 = 0 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h2 : (aTildeRowPair (n' + 1)).2 2 =
      -(((n' + 1 : ℕ) : ℚ) ^ 2) * (aTildeRowPair n').1 2 + (aTildeRowPair n').2 3 +
        (2 * ((n' + 1 : ℕ) : ℚ) - 1) * (aTildeRowPair n').2 2 + (aTildeRowPair n').2 1 := by
    rw [aTildeRowPair, rowPairStep]
    dsimp only
    rw [ite_eq_right (by omega : (2 : ℕ) ≠ 1), ite_eq_right (by omega : ¬ (2 : ℕ) < 2)]
  rw [rec2Q, aTilde_succ_pos (n' + 1) (by omega : 1 ≤ 1), aTildeRowPair, rowPairStep]
  dsimp only
  rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ (2 : ℕ) < 2),
    aTilde_succ_pos n' (by omega : 1 ≤ 1), aTilde_succ_pos n' (by omega : 1 ≤ 2),
    aTilde_succ_pos (n' + 1) (by omega : 1 ≤ 2), h2]
  have hn1 : ((n' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [hn1]
  ring

/-- The four-term recurrence residual `rec2Q aTilde n k` vanishes for all `n ≥ 0` and `k ≥ 1`. -/
theorem rec2Q_aTilde_pos (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : rec2Q aTilde n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases n with _ | _ | m
    · rw [rec2Q]
      rcases eq_or_lt_of_le hk with rfl | hk2
      · rw [aTilde_zero, aTilde_zero, aTilde_one, aTilde_one]
        norm_num
      · rw [aTilde_zero, aTilde_zero, aTilde_one, aTilde_one,
          ite_eq_right (by omega : k ≠ 1), ite_eq_right (by omega : k + 1 ≠ 1)]
        ring
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · exact rec2Q_aTilde_one le_rfl
      · rw [rec2Q, aTilde_one, aTilde_one, ite_eq_right (by omega : k ≠ 1),
          ite_eq_right (by omega : k + 1 ≠ 1)]
        rcases eq_or_lt_of_le (by omega : 2 ≤ k) with rfl | hk3
        · have ha22 : aTilde 2 2 = 1 := by
            have h := rec1Q_aTilde (n := 1) (k := 2) le_rfl (by omega)
            rw [rec1Q, aTilde_one, aTilde_one, aTilde_one, aTilde_zero] at h
            norm_num at h
            linarith
          have ha23 : aTilde 2 3 = 0 := aTilde_eq_zero_of_lt (by omega)
          rw [ha22, ha23]
          norm_num
        · rw [aTilde_eq_zero_of_lt (by omega : 2 < k),
            aTilde_eq_zero_of_lt (by omega : 2 < k + 1)]
          ring
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · exact rec2Q_aTilde_one (by omega)
      · have hcomm :
            rec2Q aTilde (m + 2) k =
              ((k : ℚ) - (m + 1 : ℕ) - 2) * rec1Q aTilde (m + 2) k +
                (-(k : ℚ) - (m + 1 : ℕ) - 2) * rec1Q aTilde (m + 2) (k + 1) +
                ((m + 2 : ℕ) : ℚ) ^ 2 * rec1Q aTilde (m + 1) k +
                ((m + 2 : ℕ) : ℚ) ^ 2 * rec1Q aTilde (m + 1) (k + 1) +
                rec2Q aTilde (m + 1) (k - 1) +
                (2 * ((m + 1 : ℕ) : ℚ) + 1) * rec2Q aTilde (m + 1) k +
                rec2Q aTilde (m + 1) (k + 1) -
                ((m + 2 : ℕ) : ℚ) ^ 2 * rec2Q aTilde m k := by
          have hksub : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
            rw [Nat.cast_sub hk, Nat.cast_one]
          simp only [rec2Q, rec1Q, Nat.add_sub_cancel, show k - 1 + 1 = k by omega, hksub]
          push_cast
          ring
        rw [hcomm, rec1Q_aTilde (by omega) (by omega), rec1Q_aTilde (by omega) (by omega),
          rec1Q_aTilde (by omega) (by omega), rec1Q_aTilde (by omega) (by omega),
          ih (m + 1) (by omega) (by omega), ih (m + 1) (by omega) hk,
          ih (m + 1) (by omega) (by omega), ih m (by omega) hk]
        ring

/-- The four-term recurrence residual `rec2Q aTilde n 0` vanishes for every `n ≥ 1`. -/
theorem rec2Q_aTilde_zero {n : ℕ} (hn : 1 ≤ n) : rec2Q aTilde n 0 = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have ha10 : aTilde 1 0 = 0 := by rw [aTilde_one]; simp
      have ha11 : aTilde 1 1 = 1 := by rw [aTilde_one]; simp
      have ha22 : aTilde 2 2 = 1 := by
        have h := rec1Q_aTilde (n := 1) (k := 2) le_rfl (by omega)
        rw [rec1Q, aTilde_one, aTilde_one, aTilde_one, aTilde_zero] at h
        norm_num at h; linarith
      have ha21 : aTilde 2 1 = 1 := by
        have h := rec2Q_aTilde_pos 1 le_rfl
        rw [rec2Q, aTilde_one, aTilde_one, ha22] at h
        norm_num at h; linarith
      have ha32 : aTilde 3 2 = 4 := by
        have h := rec1Q_aTilde (n := 2) (k := 2) (by omega) (by omega)
        rw [rec1Q, aTilde_one, aTilde_eq_zero_of_lt (by omega : 2 < 3), ha22, ha21] at h
        norm_num at h; linarith
      have ha31 : aTilde 3 1 = 1 := by
        have h := rec2Q_aTilde_pos 2 le_rfl
        rw [rec2Q, ha21, ha22, ha32] at h
        norm_num at h; linarith
      have ha20 : aTilde 2 0 = 1 := by
        have h := rec1Q_aTilde (n := 2) (k := 1) (by omega) le_rfl
        rw [rec1Q, ha31, ha11, ha22, ha21] at h
        norm_num at h; linarith
      rw [rec2Q, ha10, ha11, ha20, ha21]
      norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : 1 ≤ m := by omega
      have hcomm :
          rec2Q aTilde (m + 1) 0 =
            (-2 * (m : ℚ) ^ 3 - 7 * (m : ℚ) ^ 2 - 8 * (m : ℚ) - 3) *
                (rec1Q aTilde m 1 + rec1Q aTilde m 2) +
              ((m : ℚ) ^ 2 + (m : ℚ) - 1) * rec1Q aTilde (m + 1) 1 +
              ((m : ℚ) ^ 2 + 5 * (m : ℚ) + 5) * rec1Q aTilde (m + 1) 2 +
              ((m : ℚ) + 2) * rec1Q aTilde (m + 2) 1 +
              ((m : ℚ) + 4) * rec1Q aTilde (m + 2) 2 +
              (2 * (m : ℚ) ^ 3 + 7 * (m : ℚ) ^ 2 + 8 * (m : ℚ) + 3) * rec2Q aTilde (m - 1) 1 +
              (-2 * (m : ℚ) - 3) * rec2Q aTilde m 0 +
              (-3 * (m : ℚ) ^ 2 - 4 * (m : ℚ) + 1) * rec2Q aTilde m 1 +
              (-2 * (m : ℚ) - 3) * rec2Q aTilde m 2 -
              rec2Q aTilde (m + 1) 2 +
              rec2Q aTilde (m + 2) 1 := by
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp only [rec2Q, rec1Q, Nat.add_sub_cancel]
        push_cast
        ring
      rw [hcomm, rec1Q_aTilde hm (by omega), rec1Q_aTilde hm (by omega),
        rec1Q_aTilde (by omega) (by omega), rec1Q_aTilde (by omega) (by omega),
        rec1Q_aTilde (by omega) (by omega), rec1Q_aTilde (by omega) (by omega),
        rec2Q_aTilde_pos (m - 1) (by omega), ih m (by omega) hm,
        rec2Q_aTilde_pos m (by omega), rec2Q_aTilde_pos m (by omega),
        rec2Q_aTilde_pos (m + 1) (by omega), rec2Q_aTilde_pos (m + 2) (by omega)]
      ring

private lemma rec1Q_lisCount {n k : ℕ} (hn : 1 ≤ n) (hnk : n < 2 * k) :
    rec1Q (fun m j ↦ (lisCount m j : ℚ)) n k = 0 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (lisCount_rec1_eq (n := n) (k := k) hn (by omega))
  have hk1 : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
  rw [hk1] at h
  rw [rec1Q]
  push_cast at h ⊢
  linarith

private lemma rec2Q_lisCount {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ 2 * k) :
    rec2Q (fun m j ↦ (lisCount m j : ℚ)) n k = 0 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (lisCount_rec2_eq (n := n) (k := k) hn (by omega))
  rw [rec2Q]
  push_cast at h ⊢
  linarith

/-- **Sector coincidence**: `aTilde n k = a_{n,k}` for all `n, k : ℕ` with `n ≤ 2 * k`. -/
theorem aTilde_eq_lisCount {n k : ℕ} (hnk : n ≤ 2 * k) :
    aTilde n k = (lisCount n k : ℚ) := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases n with _ | _ | n'
    · rw [aTilde_zero]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [Nat.cast_zero, lisCount_eq_zero_of_lt_one 0 (by omega)]; rfl
      · rw [lisCount_eq_zero_of_lt (by omega : (0 : ℤ) < k)]; rfl
    · rw [aTilde_one]
      rcases eq_or_lt_of_le (by omega : 1 ≤ k) with rfl | hk2
      · rw [ite_eq_left rfl, show (lisCount (0 + 1) ((1 : ℕ) : ℤ) : ℚ) = 1 by
          exact_mod_cast lisCount_diag (n := 1) le_rfl]
      · rw [ite_eq_right (by omega : k ≠ 1),
          lisCount_eq_zero_of_lt (by omega : ((0 + 1 : ℕ) : ℤ) < k)]; rfl
    · have hk : 1 ≤ k := by omega
      rcases lt_trichotomy (n' + 2) k with hlt | heq | hgt
      · rw [aTilde_eq_zero_of_lt hlt,
          lisCount_eq_zero_of_lt (by omega : ((n' + 1 + 1 : ℕ) : ℤ) < k)]
        rfl
      · subst heq
        have hdiag : (lisCount (n' + 2) ((n' + 2 : ℕ) : ℤ) : ℚ) = 1 := by
          exact_mod_cast lisCount_diag (by omega : 1 ≤ n' + 2)
        have hdiag' : (lisCount (n' + 2) ((n' : ℤ) + 2) : ℚ) = 1 := by
          simpa only [Nat.cast_add, Nat.cast_ofNat] using hdiag
        rw [show n' + 1 + 1 = n' + 2 from rfl,
          show ((n' + 1 + 1 : ℕ) : ℤ) = (n' + 2 : ℕ) from rfl, hdiag]
        have hr2 := rec2Q_aTilde_pos (n' + 1) (by omega : 1 ≤ n' + 1)
        have ha1 : aTilde (n' + 1) (n' + 1) = (lisCount (n' + 1) (n' + 1) : ℚ) :=
          ih (n' + 1) (by omega) (k := n' + 1) (by omega)
        have ha2 : aTilde (n' + 1) (n' + 2) = (lisCount (n' + 1) (n' + 2) : ℚ) :=
          ih (n' + 1) (by omega) (k := n' + 2) (by omega)
        have hr2l := rec2Q_lisCount (n := n' + 1) (k := n' + 1) (by omega) (by omega)
        rw [rec2Q, ha1, ha2] at hr2
        rw [rec2Q] at hr2l
        have ha21_zero : aTilde (n' + 2) (n' + 1) = (lisCount (n' + 2) (n' + 1) : ℚ) := by
          have hsub : n' + 2 ≤ 2 * (n' + 1) := by omega
          rcases eq_or_lt_of_le hsub with heq' | hlt'
          · have : n' = 0 := by omega
            subst this
            have h1 := rec2Q_aTilde_pos 1 (by omega : 1 ≤ 1)
            have hr1_12 := rec1Q_aTilde (n := 1) (k := 2) le_rfl (by omega)
            rw [rec1Q, aTilde_one, aTilde_one, aTilde_one, aTilde_zero] at hr1_12
            norm_num at hr1_12
            have ha22'' : aTilde 2 2 = 1 := by linarith
            rw [rec2Q, ha22'', aTilde_one, aTilde_one] at h1
            norm_num at h1
            have ha21'' : aTilde 2 1 = 1 := by linarith
            have hl21 : (lisCount 2 1 : ℚ) = 1 := by
              exact_mod_cast lisCount_col_one (n := 2) (by omega)
            rw [ha21'', zero_add, Nat.cast_zero, zero_add, hl21]
          · have hr1' := rec1Q_aTilde (n := n' + 1) (k := n' + 1) (by omega) (by omega)
            have hr1l' := rec1Q_lisCount (n := n' + 1) (k := n' + 1) (by omega) (by omega)
            have hb1 := ih n' (by omega) (k := n' + 1) (by omega)
            have hb2 := ih (n' + 1) (by omega) (k := n' + 2) (by omega)
            have hb3 := ih (n' + 1) (by omega) (k := n' + 1) (by omega)
            have hb4 := ih (n' + 1) (by omega) (k := n') (by omega)
            simp only [rec1Q, Nat.add_sub_cancel] at hr1' hr1l'
            rw [hb1, hb2, hb3, hb4] at hr1'
            simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl, Nat.cast_add, Nat.cast_one,
              Nat.cast_ofNat] at hr1' hr1l' ⊢
            linarith
        rw [ha21_zero] at hr2
        have heq_mul : ((n' + 1 : ℚ) + (n' + 1 : ℚ) + 1) * aTilde (n' + 2) (n' + 2) =
            ((n' + 1 : ℚ) + (n' + 1 : ℚ) + 1) * 1 := by
          simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl, Nat.cast_add, Nat.cast_one,
            Nat.cast_ofNat] at hr2 hr2l ⊢
          rw [hdiag'] at hr2l
          linarith
        have hc0 : ((n' + 1 : ℚ) + (n' + 1 : ℚ) + 1) ≠ 0 := by positivity
        simpa using mul_left_cancel₀ hc0 heq_mul
      · rcases eq_or_lt_of_le hnk with heq2 | hlt2
        · rcases eq_or_lt_of_le hk with rfl | hk2
          · have : n' = 0 := by omega
            subst this
            have hr2 := rec2Q_aTilde_pos 1 le_rfl
            have hr1_12 := rec1Q_aTilde (n := 1) (k := 2) le_rfl (by omega)
            rw [rec1Q, aTilde_one, aTilde_one, aTilde_one, aTilde_zero] at hr1_12
            norm_num at hr1_12
            have ha22'' : aTilde 2 2 = 1 := by linarith
            rw [rec2Q, ha22'', aTilde_one, aTilde_one] at hr2
            norm_num at hr2
            have hl21 : (lisCount (0 + 1 + 1) ((1 : ℕ) : ℤ) : ℚ) = 1 := by
              exact_mod_cast lisCount_col_one (n := 2) (by omega)
            rw [show aTilde (0 + 1 + 1) 1 = 1 by linarith, hl21]
          · have ha_kp1 : aTilde (n' + 2) (k + 1) = (lisCount (n' + 2) ((k : ℤ) + 1) : ℚ) := by
              have hr1 := rec1Q_aTilde (n := n' + 1) (k := k + 1) (by omega) (by omega)
              have hr1l := rec1Q_lisCount (n := n' + 1) (k := k + 1) (by omega) (by omega)
              simp only [rec1Q, Nat.add_sub_cancel] at hr1 hr1l
              rw [ih n' (by omega) (k := k + 1) (by omega),
                ih (n' + 1) (by omega) (k := k + 2) (by omega),
                ih (n' + 1) (by omega) (k := k + 1) (by omega),
                ih (n' + 1) (by omega) (k := k) (by omega)] at hr1
              simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl, Nat.cast_add, Nat.cast_one,
                Nat.cast_ofNat] at hr1 hr1l ⊢
              linarith
            have hr2 := rec2Q_aTilde_pos (n' + 1) hk
            have hr2l := rec2Q_lisCount (n := n' + 1) (k := k) (by omega) (by omega)
            rw [rec2Q, ih (n' + 1) (by omega) (k := k) (by omega),
              ih (n' + 1) (by omega) (k := k + 1) (by omega)] at hr2
            rw [show aTilde (n' + 1 + 1) (k + 1) = aTilde (n' + 2) (k + 1) from rfl,
              ha_kp1] at hr2
            rw [rec2Q] at hr2l
            have hc0 : (((n' + 1 : ℕ) : ℚ) - (k : ℚ) + 1) ≠ 0 := by
              have : (k : ℚ) < ((n' + 1 : ℕ) : ℚ) + 1 := by exact_mod_cast (by omega : k < n' + 2)
              linarith
            have heq_mul : (((n' + 1 : ℕ) : ℚ) - (k : ℚ) + 1) * aTilde (n' + 2) k =
                (((n' + 1 : ℕ) : ℚ) - (k : ℚ) + 1) * (lisCount (n' + 2) k : ℚ) := by
              simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl, Nat.cast_add,
                Nat.cast_one] at hr2 hr2l ⊢
              linarith
            exact mul_left_cancel₀ hc0 heq_mul
        · have hr1 := rec1Q_aTilde (n := n' + 1) (k := k) (by omega) hk
          have hr1l := rec1Q_lisCount (n := n' + 1) (k := k) (by omega) (by omega)
          simp only [rec1Q, Nat.add_sub_cancel] at hr1 hr1l
          rw [ih n' (by omega) (k := k) (by omega),
            ih (n' + 1) (by omega) (k := k + 1) (by omega),
            ih (n' + 1) (by omega) (k := k) (by omega),
            ih (n' + 1) (by omega) (k := k - 1) (by omega)] at hr1
          simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl, Nat.cast_add,
            Nat.cast_one] at hr1 hr1l ⊢
          linarith

/-! ### Bivariate D-Finiteness of `aTilde` and `lisCount` (`n ≤ 2k`) -/

/-- Canonical evaluation of `p : MvPolynomial (Fin 2) ℚ` at `(n, k) : ℕ × ℕ`. -/
@[expose] noncomputable def mvEval2 (n k : ℕ) (p : MvPolynomial (Fin 2) ℚ) : ℚ :=
  MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (n : ℚ) else (k : ℚ)) p

/-- Defining equation for `PermLIS.mvEval2`. -/
theorem mvEval2_def (n k : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    mvEval2 n k p =
      MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (n : ℚ) else (k : ℚ)) p := rfl

@[simp]
theorem mvEval2_X_zero (n k : ℕ) : mvEval2 n k (MvPolynomial.X 0) = (n : ℚ) := by
  simp [mvEval2_def]

@[simp]
theorem mvEval2_X_one (n k : ℕ) : mvEval2 n k (MvPolynomial.X 1) = (k : ℚ) := by
  simp [mvEval2_def]

@[simp]
theorem mvEval2_C (n k : ℕ) (c : ℚ) : mvEval2 n k (MvPolynomial.C c) = c := by
  simp [mvEval2_def]

/-- Univariate specialization of `p : MvPolynomial (Fin 2) ℚ` to column `k : ℕ`, sending
`X₀ ↦ Polynomial.X` and `X₁ ↦ Polynomial.C (k : ℚ)`. -/
@[expose] noncomputable def mvColPoly (k : ℕ) (p : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else Polynomial.C (k : ℚ)) p

/-- Defining equation for `PermLIS.mvColPoly`. -/
theorem mvColPoly_def (k : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    mvColPoly k p =
      MvPolynomial.eval₂Hom Polynomial.C
        (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else Polynomial.C (k : ℚ)) p := rfl

/-- Evaluating `mvColPoly k p` at `(n : ℚ)` recovers `mvEval2 n k p`. -/
@[simp]
theorem eval_mvColPoly (n k : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    (mvColPoly k p).eval (n : ℚ) = mvEval2 n k p := by
  rw [mvColPoly_def, mvEval2_def]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
  | mul_X p₁ i ih =>
    rw [map_mul, Polynomial.eval_mul, map_mul, ih]
    fin_cases i <;> simp

/-- Univariate specialization of `q : MvPolynomial (Fin 2) ℚ` to row `n : ℕ`, sending
`X₀ ↦ Polynomial.C (n : ℚ)` and `X₁ ↦ Polynomial.X`. -/
@[expose] noncomputable def mvRowPoly (n : ℕ) (q : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 ↦ if i = 0 then Polynomial.C (n : ℚ) else Polynomial.X) q

/-- Defining equation for `PermLIS.mvRowPoly`. -/
theorem mvRowPoly_def (n : ℕ) (q : MvPolynomial (Fin 2) ℚ) :
    mvRowPoly n q =
      MvPolynomial.eval₂Hom Polynomial.C
        (fun i : Fin 2 ↦ if i = 0 then Polynomial.C (n : ℚ) else Polynomial.X) q := rfl

/-- Evaluating `mvRowPoly n q` at `(k : ℚ)` recovers `mvEval2 n k q`. -/
@[simp]
theorem eval_mvRowPoly (n k : ℕ) (q : MvPolynomial (Fin 2) ℚ) :
    (mvRowPoly n q).eval (k : ℚ) = mvEval2 n k q := by
  rw [mvRowPoly_def, mvEval2_def]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add q₁ q₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
  | mul_X q₁ i ih =>
    rw [map_mul, Polynomial.eval_mul, map_mul, ih]
    fin_cases i <;> simp

/-- A rational bivariate array `f : ℕ → ℕ → ℚ` is *D-finite* (P-recursive) if it satisfies a
uniform pure-$n$ polynomial recurrence $\sum_{i=0}^r p_i(n, k) f(n + i, k) = 0$ whose leading
polynomial $p_r(X, k) \in \mathbb{Q}[X]$ is nonzero on every column $k \in \mathbb{N}$, together
with a uniform pure-$k$ polynomial recurrence $\sum_{j=0}^s q_j(n, k) f(n, k + j) = 0$ whose
leading polynomial $q_s(n, Y) \in \mathbb{Q}[Y]$ is nonzero on every row $n \in \mathbb{N}$. -/
def IsBivariateDFinite (f : ℕ → ℕ → ℚ) : Prop :=
  (∃ (r : ℕ) (p : Fin (r + 1) → MvPolynomial (Fin 2) ℚ),
    (∀ k : ℕ, mvColPoly k (p (Fin.last r)) ≠ 0) ∧
    ∀ n k : ℕ, ∑ i : Fin (r + 1), mvEval2 n k (p i) * f (n + i) k = 0) ∧
  (∃ (s : ℕ) (q : Fin (s + 1) → MvPolynomial (Fin 2) ℚ),
    (∀ n : ℕ, mvRowPoly n (q (Fin.last s)) ≠ 0) ∧
    ∀ n k : ℕ, ∑ j : Fin (s + 1), mvEval2 n k (q j) * f n (k + j) = 0)

/-- Characterization of `PermLIS.IsBivariateDFinite`. -/
@[simp, grind =]
theorem isBivariateDFinite_iff {f : ℕ → ℕ → ℚ} :
    IsBivariateDFinite f ↔
      (∃ (r : ℕ) (p : Fin (r + 1) → MvPolynomial (Fin 2) ℚ),
        (∀ k : ℕ, mvColPoly k (p (Fin.last r)) ≠ 0) ∧
        ∀ n k : ℕ, ∑ i : Fin (r + 1), mvEval2 n k (p i) * f (n + i) k = 0) ∧
      (∃ (s : ℕ) (q : Fin (s + 1) → MvPolynomial (Fin 2) ℚ),
        (∀ n : ℕ, mvRowPoly n (q (Fin.last s)) ≠ 0) ∧
        ∀ n k : ℕ, ∑ j : Fin (s + 1), mvEval2 n k (q j) * f n (k + j) = 0) :=
  Iff.rfl

/-- Every column generating series $\sum_{n \ge 0} f(n, k) X^n$ of a bivariate D-finite array `f`
is univariate D-finite (`PowerSeries.IsDFinite ℚ`). -/
theorem IsBivariateDFinite.isDFinite_col {f : ℕ → ℕ → ℚ} (hf : IsBivariateDFinite f) (k : ℕ) :
    PowerSeries.IsDFinite ℚ (PowerSeries.mk fun n ↦ f n k) := by
  obtain ⟨⟨r, p, hp, hrec⟩, _⟩ := hf
  refine PowerSeries.isDFinite_iff_pRecursive.mpr
    ⟨r, fun i ↦ mvColPoly k (p i), hp k, fun n ↦ ?_⟩
  simpa only [eval_mvColPoly, PowerSeries.coeff_mk, smul_eq_mul] using hrec n k

/-- Every row generating series $\sum_{k \ge 0} f(n, k) X^k$ of a bivariate D-finite array `f`
is univariate D-finite (`PowerSeries.IsDFinite ℚ`). -/
theorem IsBivariateDFinite.isDFinite_row {f : ℕ → ℕ → ℚ} (hf : IsBivariateDFinite f) (n : ℕ) :
    PowerSeries.IsDFinite ℚ (PowerSeries.mk fun k ↦ f n k) := by
  obtain ⟨_, ⟨s, q, hq, hrec⟩⟩ := hf
  refine PowerSeries.isDFinite_iff_pRecursive.mpr
    ⟨s, fun j ↦ mvRowPoly n (q j), hq n, fun k ↦ ?_⟩
  simpa only [eval_mvRowPoly, PowerSeries.coeff_mk, smul_eq_mul] using hrec n k

/-- An array `f : ℕ → ℕ → ℚ` is *D-finite inside a region `R`* if there exists a bivariate D-finite
array `g : ℕ → ℕ → ℚ` coinciding with `f` on `R`. -/
def IsBivariateDFiniteOn (R : Set (ℕ × ℕ)) (f : ℕ → ℕ → ℚ) : Prop :=
  ∃ g : ℕ → ℕ → ℚ, IsBivariateDFinite g ∧ ∀ n k : ℕ, (n, k) ∈ R → g n k = f n k

/-- Characterization of `PermLIS.IsBivariateDFiniteOn`. -/
@[simp, grind =]
theorem isBivariateDFiniteOn_iff {R : Set (ℕ × ℕ)} {f : ℕ → ℕ → ℚ} :
    IsBivariateDFiniteOn R f ↔
      ∃ g : ℕ → ℕ → ℚ, IsBivariateDFinite g ∧ ∀ n k : ℕ, (n, k) ∈ R → g n k = f n k :=
  Iff.rfl

/-- Polynomial coefficients for the uniform order-4 pure-$n$ recurrence of `aTilde`. -/
@[expose] noncomputable def pureNCoeff (i : Fin 5) : MvPolynomial (Fin 2) ℚ :=
  let N := MvPolynomial.X (R := ℚ) 0
  let K := MvPolynomial.X (R := ℚ) 1
  match i with
  | 0 => (N + K) * (36 + 132 * N + 193 * N ^ 2 + 144 * N ^ 3 + 58 * N ^ 4 + 12 * N ^ 5 + N ^ 6)
  | 1 => (N + K) * (-180 - 444 * N - 425 * N ^ 2 - 198 * N ^ 3 - 45 * N ^ 4 - 4 * N ^ 5)
  | 2 => (N + K) * (216 + 9 * K - 9 * K ^ 2 + 369 * N + 6 * N * K - 6 * N * K ^ 2 +
      228 * N ^ 2 + N ^ 2 * K - N ^ 2 * K ^ 2 + 61 * N ^ 3 + 6 * N ^ 4)
  | 3 => (N + K) * (-96 - 7 * K + 7 * K ^ 2 - 101 * N - 2 * N * K + 2 * N * K ^ 2 -
      35 * N ^ 2 - 4 * N ^ 3)
  | 4 => (N + K) * (12 + K - K ^ 2 + 7 * N + N ^ 2)

/-- Polynomial coefficients for the uniform order-4 pure-$k$ recurrence of `aTilde`. -/
@[expose] noncomputable def pureKCoeff (j : Fin 5) : MvPolynomial (Fin 2) ℚ :=
  let N := MvPolynomial.X (R := ℚ) 0
  let K := MvPolynomial.X (R := ℚ) 1
  match j with
  | 0 => 2 * K + K ^ 2 - 2 * N + N * K + N * K ^ 2 - 2 * N ^ 2 - N ^ 2 * K
  | 1 => -1 - K + 2 * K ^ 2 + K ^ 3 - N * K + 2 * N * K ^ 2 + N * K ^ 3 + N ^ 2
  | 2 => -3 - 11 * K - 9 * K ^ 2 - 2 * K ^ 3 - 9 * N * K - 9 * N * K ^ 2 - 2 * N * K ^ 3 +
      3 * N ^ 2 + 2 * N ^ 2 * K
  | 3 => 7 + 14 * K + 7 * K ^ 2 + K ^ 3 + 6 * N + 14 * N * K + 7 * N * K ^ 2 + N * K ^ 3 -
      N ^ 2
  | 4 => -3 - 4 * K - K ^ 2 - 4 * N - 5 * N * K - N * K ^ 2 - N ^ 2 - N ^ 2 * K

private lemma mvColPoly_pureNCoeff_last_ne_zero (k : ℕ) :
    mvColPoly k (pureNCoeff (Fin.last 4)) ≠ 0 := by
  intro h
  have he : ∀ n : ℕ, mvEval2 n k (pureNCoeff (Fin.last 4)) = 0 := fun n ↦ by
    rw [← eval_mvColPoly, h, Polynomial.eval_zero]
  have h1 := he (k + 1)
  dsimp only [pureNCoeff, Fin.last] at h1
  simp only [mvEval2_def, map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
    ↓reduceIte, Fin.isValue, Fin.reduceEq] at h1
  push_cast at h1
  have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
  nlinarith

private lemma mvRowPoly_pureKCoeff_last_ne_zero (n : ℕ) :
    mvRowPoly n (pureKCoeff (Fin.last 4)) ≠ 0 := by
  intro h
  have h0 : mvEval2 n 0 (pureKCoeff (Fin.last 4)) = 0 := by
    rw [← eval_mvRowPoly, h, Polynomial.eval_zero]
  dsimp only [pureKCoeff, Fin.last] at h0
  simp only [mvEval2_def, map_sub, map_mul, map_neg, map_pow, map_ofNat,
    MvPolynomial.eval_X, ↓reduceIte, Fin.isValue, Fin.reduceEq] at h0
  have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
  nlinarith

private lemma rec2Q_aTilde_of_add_pos {n k : ℕ} (h : 0 < n + k) : rec2Q aTilde n k = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact rec2Q_aTilde_zero (by omega)
  · exact rec2Q_aTilde_pos n hk

/-- Order-4 pure-$n$ recurrence for `aTilde`, valid for all `(n, k) : ℕ × ℕ`. -/
theorem aTilde_pureN_rec (n k : ℕ) :
    ∑ i : Fin 5, mvEval2 n k (pureNCoeff i) * aTilde (n + i) k = 0 := by
  rw [Fin.sum_univ_five]
  dsimp only [pureNCoeff]
  simp only [mvEval2_def, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat,
    MvPolynomial.eval_X, Fin.isValue, ↓reduceIte, Fin.reduceEq, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    add_zero, Nat.one_mod, Nat.reduceMod, Nat.mod_succ]
  rcases Nat.eq_zero_or_pos (n + k) with h0 | hpos
  · have hn0 : n = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hn0 hk0
    simp
  · have hcomb :
        ((n : ℚ) + k) * (36 + 132 * n + 193 * n ^ 2 + 144 * n ^ 3 + 58 * n ^ 4 + 12 * n ^ 5 +
            n ^ 6) * aTilde n k +
          ((n : ℚ) + k) * (-180 - 444 * n - 425 * n ^ 2 - 198 * n ^ 3 - 45 * n ^ 4 - 4 * n ^ 5) *
            aTilde (n + 1) k +
          ((n : ℚ) + k) * (216 + 9 * k - 9 * k ^ 2 + 369 * n + 6 * n * k - 6 * n * k ^ 2 +
            228 * n ^ 2 + n ^ 2 * k - n ^ 2 * k ^ 2 + 61 * n ^ 3 + 6 * n ^ 4) *
            aTilde (n + 2) k +
          ((n : ℚ) + k) * (-96 - 7 * k + 7 * k ^ 2 - 101 * n - 2 * n * k + 2 * n * k ^ 2 -
            35 * n ^ 2 - 4 * n ^ 3) * aTilde (n + 3) k +
          ((n : ℚ) + k) * (12 + k - k ^ 2 + 7 * n + n ^ 2) * aTilde (n + 4) k =
          ((n : ℚ) + k) * ((-24 + 4 * (k : ℚ) - 44 * n + 4 * n * k - 30 * n ^ 2 + n ^ 2 * k -
              9 * n ^ 3 - n ^ 4) * rec1Q aTilde (n + 1) (k + 1) +
            (12 + 4 * (k : ℚ) + 16 * n + 4 * n * k + 7 * n ^ 2 + n ^ 2 * k + n ^ 3) *
              rec1Q aTilde (n + 1) (k + 2) +
            (48 + 19 * (k : ℚ) + k ^ 2 + 49 * n + 12 * n * k + 17 * n ^ 2 + 2 * n ^ 2 * k +
              2 * n ^ 3) * rec1Q aTilde (n + 2) (k + 1) +
            (-12 - 7 * (k : ℚ) - k ^ 2 - 7 * n - 2 * n * k - n ^ 2) *
              rec1Q aTilde (n + 2) (k + 2) +
            (-12 - 7 * (k : ℚ) - k ^ 2 - 7 * n - 2 * n * k - n ^ 2) *
              rec1Q aTilde (n + 3) (k + 1) +
            (36 + 60 * (n : ℚ) + 37 * n ^ 2 + 10 * n ^ 3 + n ^ 4) * rec2Q aTilde n k +
            (-12 - 4 * (k : ℚ) - 16 * n - 4 * n * k - 7 * n ^ 2 - n ^ 2 * k - n ^ 3) *
              rec2Q aTilde n (k + 1) +
            (-42 - 8 * (k : ℚ) - 56 * n - 6 * n * k - 23 * n ^ 2 - n ^ 2 * k - 3 * n ^ 3) *
              rec2Q aTilde (n + 1) k +
            (3 * (k : ℚ) + 3 * n + 2 * n * k + n ^ 2) * rec2Q aTilde (n + 1) (k + 1) +
            (3 + (k : ℚ) + n) * rec2Q aTilde (n + 1) (k + 2) +
            (20 + 6 * (k : ℚ) + 16 * n + 2 * n * k + 3 * n ^ 2) * rec2Q aTilde (n + 2) k +
            (-3 - (k : ℚ) - n) * rec2Q aTilde (n + 3) k) := by
      simp only [rec1Q, rec2Q, Nat.add_sub_cancel]
      push_cast
      ring
    rw [hcomb, rec1Q_aTilde (by omega) (by omega), rec1Q_aTilde (by omega) (by omega),
      rec1Q_aTilde (by omega) (by omega), rec1Q_aTilde (by omega) (by omega),
      rec1Q_aTilde (by omega) (by omega), rec2Q_aTilde_of_add_pos hpos,
      rec2Q_aTilde_pos n (by omega), rec2Q_aTilde_of_add_pos (by omega),
      rec2Q_aTilde_pos (n + 1) (by omega), rec2Q_aTilde_pos (n + 1) (by omega),
      rec2Q_aTilde_of_add_pos (by omega), rec2Q_aTilde_of_add_pos (by omega)]
    ring

/-- Order-4 pure-$k$ recurrence for `aTilde`, valid for all `(n, k) : ℕ × ℕ`. -/
theorem aTilde_pureK_rec (n k : ℕ) :
    ∑ j : Fin 5, mvEval2 n k (pureKCoeff j) * aTilde n (k + j) = 0 := by
  rw [Fin.sum_univ_five]
  dsimp only [pureKCoeff]
  simp only [mvEval2_def, map_add, map_sub, map_mul, map_neg, map_pow, map_one,
    map_ofNat, MvPolynomial.eval_X, Fin.isValue, ↓reduceIte, Fin.reduceEq, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, add_zero, Nat.one_mod, Nat.reduceMod, Nat.mod_succ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hcomb :
        (2 * (k : ℚ) + k ^ 2 - 2 * n + n * k + n * k ^ 2 - 2 * n ^ 2 - n ^ 2 * k) *
            aTilde n k +
          (-1 - k + 2 * k ^ 2 + k ^ 3 - n * k + 2 * n * k ^ 2 + n * k ^ 3 + n ^ 2) *
            aTilde n (k + 1) +
          (-3 - 11 * k - 9 * k ^ 2 - 2 * k ^ 3 - 9 * n * k - 9 * n * k ^ 2 - 2 * n * k ^ 3 +
            3 * n ^ 2 + 2 * n ^ 2 * k) * aTilde n (k + 2) +
          (7 + 14 * k + 7 * k ^ 2 + k ^ 3 + 6 * n + 14 * n * k + 7 * n * k ^ 2 + n * k ^ 3 -
            n ^ 2) * aTilde n (k + 3) +
          (-3 - 4 * k - k ^ 2 - 4 * n - 5 * n * k - n * k ^ 2 - n ^ 2 - n ^ 2 * k) *
            aTilde n (k + 4) =
          (-2 * (k : ℚ) - k ^ 2 + 2 * n - n * k - n * k ^ 2 + 2 * n ^ 2 + n ^ 2 * k) *
              rec1Q aTilde n (k + 1) +
            (3 + 2 * (k : ℚ) + 6 * n + 4 * n * k + 3 * n ^ 2 + 2 * n ^ 2 * k) *
              rec1Q aTilde n (k + 2) +
            (3 + 4 * (k : ℚ) + k ^ 2 + 4 * n + 5 * n * k + n * k ^ 2 + n ^ 2 + n ^ 2 * k) *
              rec1Q aTilde n (k + 3) +
            (2 + (k : ℚ) + 2 * n + n * k) * rec2Q aTilde n (k + 1) +
            (1 + (k : ℚ) + n + n * k) * rec2Q aTilde n (k + 2) +
            (2 * (k : ℚ) + k ^ 2 - 2 * n + n * k + n * k ^ 2 - 2 * n ^ 2 - n ^ 2 * k) *
              rec2Q aTilde (n - 1) (k + 1) +
            (-3 - 4 * (k : ℚ) - k ^ 2 - 4 * n - 5 * n * k - n * k ^ 2 - n ^ 2 - n ^ 2 * k) *
              rec2Q aTilde (n - 1) (k + 2) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [rec1Q, rec2Q, Nat.add_sub_cancel]
      push_cast
      ring
    rw [hcomb, rec1Q_aTilde hn (by omega), rec1Q_aTilde hn (by omega),
      rec1Q_aTilde hn (by omega), rec2Q_aTilde_pos n (by omega),
      rec2Q_aTilde_pos n (by omega), rec2Q_aTilde_pos (n - 1) (by omega),
      rec2Q_aTilde_pos (n - 1) (by omega)]
    ring

/-- The bivariate extension `aTilde` is D-finite on all of `ℕ × ℕ`. -/
theorem aTilde_isBivariateDFinite : IsBivariateDFinite aTilde :=
  ⟨⟨4, pureNCoeff, mvColPoly_pureNCoeff_last_ne_zero, aTilde_pureN_rec⟩,
   ⟨4, pureKCoeff, mvRowPoly_pureKCoeff_last_ne_zero, aTilde_pureK_rec⟩⟩

/-- **Main bivariate D-finiteness theorem on the half-plane**: `a_{n,k}` is bivariate D-finite on
the half-plane `n ≤ 2k`. -/
theorem lisCount_isBivariateDFiniteOn_halfPlane :
    IsBivariateDFiniteOn {p : ℕ × ℕ | p.1 ≤ 2 * p.2} fun n k ↦ (lisCount n k : ℚ) :=
  ⟨aTilde, aTilde_isBivariateDFinite, fun _ _ h ↦ aTilde_eq_lisCount h⟩

/-- **Main bivariate D-finiteness theorem on the sector**: `a_{n,k}` is bivariate D-finite inside
the sector $n / 2 \le k \le n$. -/
theorem lisCount_isBivariateDFiniteOn_sector :
    IsBivariateDFiniteOn {p : ℕ × ℕ | p.1 ≤ 2 * p.2 ∧ p.2 ≤ p.1}
      fun n k ↦ (lisCount n k : ℚ) :=
  ⟨aTilde, aTilde_isBivariateDFinite, fun _ _ h ↦ aTilde_eq_lisCount h.1⟩

end Papers.arxiv_2609_02220.PermLIS
