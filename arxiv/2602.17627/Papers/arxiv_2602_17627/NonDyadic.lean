module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph D. Lakey, "Towards direct
   $L^2$-bounds for maximal partial sums of Walsh--Fourier series: The case of dyadic partial
   sums", arXiv:2602.17627, https://arxiv.org/abs/2602.17627. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17627.Branching
public import Papers.arxiv_2602_17627.LevelIntertwiner
public import Papers.arxiv_2602_17627.LevelMatrix

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Dyadic Trimmed Two-Branch Matrices, Total Correlation, and Certified Norms

This module formalizes Section 6 of Lakey (`arXiv:2602.17627`),
establishing:
1. The total correlation $T_A = \sum_{i, j} \langle \mathbf{a}_i, \mathbf{a}_j \rangle =
   \mathbf{1}^T A^T A \mathbf{1} = \sum_r (\sum_j A_{r, j})^2 \ge 0$ of a real matrix $A$.
2. The symmetric two-branch DTWH matrix $B_{N-1, N-1}$ (`symmTwoBranchMatrix`) and its trimmed
   non-dyadic counterpart $B_{N-1, N-1}^{\mathrm{trim}}$ (`trimmedTwoBranchMatrix`), proving that
   trimming zeroes out precisely the bottom negative entry $-2^{-N/2}$ in each right-half column
   (`trimmedTwoBranchMatrix_eq_trim_bottom_neg`).
3. Exact closed-form formulas for the total correlations $T_{W_N^{\mathrm{opt}}}$,
   $T_{B_{N-1, N-1}}$, and $T_{B_{N-1, N-1}^{\mathrm{trim}}}$, together with the $N = 7$ chain
   $T_{B_{6, 6}} = 191 < T_{W_7^{\mathrm{opt}}} = 191.5 < T_{B_{6, 6}^{\mathrm{trim}}} =
   191 + 683/64 \approx 201.6719$.
4. The $(2N) \times (2N)$ level Gram reduction of $(B_{N-1, N-1}^{\mathrm{trim}})^T
   B_{N-1, N-1}^{\mathrm{trim}}$ and certified Euclidean operator norm bounds for $N = 4, 7, 8$:
   $\|B_{3, 3}^{\mathrm{trim}}\| < 1.363 < \|M_4\| = \|W_4^{\mathrm{opt}}\|$ and
   $\|W_7^{\mathrm{opt}}\| = \|M_7\| < 1.4744 < \|B_{6, 6}^{\mathrm{trim}}\| < 1.4749 <
   \|M_8\| = \|W_8^{\mathrm{opt}}\|$.

## Main declarations

* `Papers.arxiv_2602_17627.totalCorrelation`,
  `Papers.arxiv_2602_17627.totalCorrelation_eq_sum_sq_rowSum`,
  `Papers.arxiv_2602_17627.totalCorrelation_eq_one_quad`,
  `Papers.arxiv_2602_17627.totalCorrelation_eq_sum_gram`,
  `Papers.arxiv_2602_17627.totalCorrelation_nonneg`: matrix total correlation $T_A$.
* `Papers.arxiv_2602_17627.symmTwoBranchExp`,
  `Papers.arxiv_2602_17627.symmTwoBranchMatrix`,
  `Papers.arxiv_2602_17627.trimmedTwoBranchLen`,
  `Papers.arxiv_2602_17627.trimmedTwoBranchMatrix`,
  `Papers.arxiv_2602_17627.trimmedTwoBranchMatrix_eq_trim_bottom_neg`: symmetric two-branch
  matrix $B_{N-1, N-1}$ and trimmed matrix $B_{N-1, N-1}^{\mathrm{trim}}$.
* `Papers.arxiv_2602_17627.totalCorrelation_standardTruncatedWH`,
  `Papers.arxiv_2602_17627.totalCorrelation_symmTwoBranchMatrix`,
  `Papers.arxiv_2602_17627.totalCorrelation_trimmedTwoBranchMatrix`,
  `Papers.arxiv_2602_17627.totalCorrelation_standardTruncatedWH_seven`,
  `Papers.arxiv_2602_17627.totalCorrelation_symmTwoBranchMatrix_seven`,
  `Papers.arxiv_2602_17627.totalCorrelation_trimmedTwoBranchMatrix_seven`,
  `Papers.arxiv_2602_17627.totalCorrelation_seven_chain`: closed-form total correlations.
* `Papers.arxiv_2602_17627.branchLevel`,
  `Papers.arxiv_2602_17627.branchClass`,
  `Papers.arxiv_2602_17627.trimmedLevelWeight`,
  `Papers.arxiv_2602_17627.trimmedGramBlock`,
  `Papers.arxiv_2602_17627.trimmedLevelMatrix`,
  `Papers.arxiv_2602_17627.gram_trimmedTwoBranchMatrix_apply`,
  `Papers.arxiv_2602_17627.gram_trimmedTwoBranchMatrix_mulVec_lift`,
  `Papers.arxiv_2602_17627.opNorm_trimmedTwoBranchMatrix_four_lt`,
  `Papers.arxiv_2602_17627.opNorm_trimmedTwoBranchMatrix_four_lt_levelMatrix_four`,
  `Papers.arxiv_2602_17627.opNorm_trimmedTwoBranchMatrix_four_lt_standardTruncatedWH_four`,
  `Papers.arxiv_2602_17627.opNorm_trimmedTwoBranchMatrix_seven_gt`,
  `Papers.arxiv_2602_17627.opNorm_trimmedTwoBranchMatrix_seven_lt`,
  `Papers.arxiv_2602_17627.opNorm_levelMatrix_seven_lt_trimmedTwoBranchMatrix_seven`,
  `Papers.arxiv_2602_17627.opNorm_standardTruncatedWH_seven_lt_trimmedTwoBranchMatrix_seven`,
  `Papers.arxiv_2602_17627.opNorm_trimmedTwoBranchMatrix_seven_lt_levelMatrix_eight`,
  `Papers.arxiv_2602_17627.opNorm_trimmedTwoBranchMatrix_seven_lt_standardTruncatedWH_eight`:
  $(2N) \times (2N)$ level Gram reduction and certified operator norm comparisons.

## Source correspondence

* `\label{sect:discussion}`: `totalCorrelation`, `totalCorrelation_eq_sum_sq_rowSum`,
  `totalCorrelation_eq_one_quad`, `totalCorrelation_eq_sum_gram`, `totalCorrelation_nonneg`,
  `totalCorrelation_standardTruncatedWH`, `totalCorrelation_symmTwoBranchMatrix`,
  `totalCorrelation_trimmedTwoBranchMatrix`, `totalCorrelation_standardTruncatedWH_seven`,
  `totalCorrelation_symmTwoBranchMatrix_seven`, `totalCorrelation_trimmedTwoBranchMatrix_seven`,
  `totalCorrelation_seven_chain`, `opNorm_trimmedTwoBranchMatrix_four_lt`,
  `opNorm_trimmedTwoBranchMatrix_four_lt_levelMatrix_four`,
  `opNorm_trimmedTwoBranchMatrix_four_lt_standardTruncatedWH_four`,
  `opNorm_trimmedTwoBranchMatrix_seven_gt`, `opNorm_trimmedTwoBranchMatrix_seven_lt`,
  `opNorm_levelMatrix_seven_lt_trimmedTwoBranchMatrix_seven`,
  `opNorm_standardTruncatedWH_seven_lt_trimmedTwoBranchMatrix_seven`,
  `opNorm_trimmedTwoBranchMatrix_seven_lt_levelMatrix_eight`,
  `opNorm_trimmedTwoBranchMatrix_seven_lt_standardTruncatedWH_eight`.
* `\label{fig:biopt33_trim}`: `symmTwoBranchExp`, `symmTwoBranchMatrix`, `trimmedTwoBranchLen`,
  `trimmedTwoBranchMatrix`, `trimmedTwoBranchMatrix_eq_trim_bottom_neg`.
-/

public section

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2602_17627

/-! ### Section 6.1: Total Correlation of a Matrix -/

/-- Total correlation `T_A = ∑_{i, j} ⟨a_i, a_j⟩` of an `m × n` real matrix `A`. -/
def totalCorrelation {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (fun r ↦ A r i) ⬝ᵥ (fun r ↦ A r j)

/-- Unfolding lemma for `totalCorrelation`. -/
theorem totalCorrelation_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    totalCorrelation A = ∑ i : Fin n, ∑ j : Fin n, (fun r ↦ A r i) ⬝ᵥ (fun r ↦ A r j) := by
  rw [totalCorrelation]

/-- Total correlation equals the sum of squared row sums: `T_A = ∑_r (∑_j A_{r, j})²`. -/
theorem totalCorrelation_eq_sum_sq_rowSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    totalCorrelation A = ∑ r : Fin m, (∑ j : Fin n, A r j) ^ 2 := by
  rw [totalCorrelation_def]; simp_rw [dotProduct]
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin m, A r i * A r j
      = ∑ i : Fin n, ∑ r : Fin m, ∑ j : Fin n, A r i * A r j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin n, A r i * A r j := Finset.sum_comm
    _ = ∑ r : Fin m, (∑ j : Fin n, A r j) ^ 2 :=
          Finset.sum_congr rfl fun r _ ↦ by rw [sq, Fintype.sum_mul_sum]

/-- Total correlation equals the all-ones quadratic form `1ᵀ Aᵀ A 1`. -/
theorem totalCorrelation_eq_one_quad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    totalCorrelation A =
      (fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ ((Aᵀ * A) *ᵥ (fun _ : Fin n ↦ (1 : ℝ))) := by
  rw [totalCorrelation_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, one_mul, mul_one]

/-- Total correlation equals the sum of all entries of the Gram matrix `Aᵀ * A`. -/
theorem totalCorrelation_eq_sum_gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    totalCorrelation A = ∑ i : Fin n, ∑ j : Fin n, (Aᵀ * A) i j := by
  rw [totalCorrelation_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [dotProduct, Matrix.mul_apply]

/-- Total correlation of any real matrix is nonnegative. -/
theorem totalCorrelation_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ totalCorrelation A := by
  rw [totalCorrelation_eq_sum_sq_rowSum]; exact Finset.sum_nonneg fun r _ ↦ sq_nonneg _

/-! ### Section 6.2: Symmetric Two-Branch Matrix $B_{N-1, N-1}$ and Trimmed Matrix -/

private theorem sub_two_pow_lt_two_pow {N j : ℕ} (hN : 1 ≤ N) (hge : 2 ^ (N - 1) ≤ j)
    (hj : j < 2 ^ N) : j - 2 ^ (N - 1) < 2 ^ (N - 1) := by
  have hpow : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
    (conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); ring
  omega

/-- Level index `a ∈ Fin N` of column `j` in the symmetric two-branch construction (`1 ≤ N`). -/
def branchLevel (N : ℕ) (hN : 1 ≤ N) (j : Fin (2 ^ N)) : Fin N :=
  if hj : j.val < 2 ^ (N - 1) then
    ⟨(standardTruncatedExp (N - 1) ⟨j.val, hj⟩).val, by
      have := (standardTruncatedExp (N - 1) ⟨j.val, hj⟩).isLt; omega⟩
  else
    ⟨(standardTruncatedExp (N - 1) ⟨j.val - 2 ^ (N - 1), by
      have hpow : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
        (conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); ring
      have := j.isLt; omega⟩).val, by
      have hpow : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
        (conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); ring
      have := (standardTruncatedExp (N - 1) ⟨j.val - 2 ^ (N - 1), by
        have := j.isLt; omega⟩).isLt
      omega⟩

/-- Unfolding lemma for `branchLevel`. -/
theorem branchLevel_def (N : ℕ) (hN : 1 ≤ N) (j : Fin (2 ^ N)) :
    branchLevel N hN j =
      if hj : j.val < 2 ^ (N - 1) then
        ⟨(standardTruncatedExp (N - 1) ⟨j.val, hj⟩).val, by
          have := (standardTruncatedExp (N - 1) ⟨j.val, hj⟩).isLt; omega⟩
      else
        ⟨(standardTruncatedExp (N - 1) ⟨j.val - 2 ^ (N - 1), by
          have hpow : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
            (conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); ring
          have := j.isLt; omega⟩).val, by
          have hpow : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
            (conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); ring
          have := (standardTruncatedExp (N - 1) ⟨j.val - 2 ^ (N - 1), by
            have := j.isLt; omega⟩).isLt
          omega⟩ := by
  rw [branchLevel]

/-- Dyadic truncation exponent map of the symmetric two-branch matrix `B_{N-1, N-1}`. -/
def symmTwoBranchExp (N : ℕ) (hN : 1 ≤ N) (j : Fin (2 ^ N)) : Fin (N + 1) :=
  ⟨(branchLevel N hN j).val + 1, by have := (branchLevel N hN j).isLt; omega⟩

/-- Unfolding lemma for `symmTwoBranchExp`. -/
theorem symmTwoBranchExp_def (N : ℕ) (hN : 1 ≤ N) (j : Fin (2 ^ N)) :
    symmTwoBranchExp N hN j =
      ⟨(branchLevel N hN j).val + 1, by have := (branchLevel N hN j).isLt; omega⟩ := by
  rw [symmTwoBranchExp]

/-- The symmetric two-branch DTWH matrix `B_{N-1, N-1}`. -/
noncomputable def symmTwoBranchMatrix (N : ℕ) (hN : 1 ≤ N) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ :=
  dyadicTruncatedWH N (symmTwoBranchExp N hN)

/-- Unfolding lemma for `symmTwoBranchMatrix`. -/
theorem symmTwoBranchMatrix_def (N : ℕ) (hN : 1 ≤ N) :
    symmTwoBranchMatrix N hN = dyadicTruncatedWH N (symmTwoBranchExp N hN) := by
  rw [symmTwoBranchMatrix]

/-- Entrywise evaluation of `symmTwoBranchMatrix`. -/
@[simp, grind =]
theorem symmTwoBranchMatrix_apply (N : ℕ) (hN : 1 ≤ N) (n j : Fin (2 ^ N)) :
    symmTwoBranchMatrix N hN n j =
      if n.val < 2 ^ ((branchLevel N hN j).val + 1) then walshHadamard N n j else 0 := by
  rw [symmTwoBranchMatrix, dyadicTruncatedWH_apply, symmTwoBranchExp_def]

/-- Column truncation length map of the trimmed two-branch matrix `B_{N-1, N-1}^{trim}`. -/
def trimmedTwoBranchLen (N : ℕ) (hN : 1 ≤ N) (j : Fin (2 ^ N)) : ℕ :=
  if j.val < 2 ^ (N - 1) then
    2 ^ ((branchLevel N hN j).val + 1)
  else
    2 ^ ((branchLevel N hN j).val + 1) - 1

/-- Unfolding lemma for `trimmedTwoBranchLen`. -/
theorem trimmedTwoBranchLen_def (N : ℕ) (hN : 1 ≤ N) (j : Fin (2 ^ N)) :
    trimmedTwoBranchLen N hN j =
      if j.val < 2 ^ (N - 1) then
        2 ^ ((branchLevel N hN j).val + 1)
      else
        2 ^ ((branchLevel N hN j).val + 1) - 1 := by
  rw [trimmedTwoBranchLen]

/-- The trimmed two-branch TWH matrix `B_{N-1, N-1}^{trim}`. -/
noncomputable def trimmedTwoBranchMatrix (N : ℕ) (hN : 1 ≤ N) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ :=
  truncatedWalshHadamard N (trimmedTwoBranchLen N hN)

/-- Unfolding lemma for `trimmedTwoBranchMatrix`. -/
theorem trimmedTwoBranchMatrix_def (N : ℕ) (hN : 1 ≤ N) :
    trimmedTwoBranchMatrix N hN = truncatedWalshHadamard N (trimmedTwoBranchLen N hN) := by
  rw [trimmedTwoBranchMatrix]

/-- Entrywise evaluation of `trimmedTwoBranchMatrix`. -/
@[simp, grind =]
theorem trimmedTwoBranchMatrix_apply (N : ℕ) (hN : 1 ≤ N) (n j : Fin (2 ^ N)) :
    trimmedTwoBranchMatrix N hN n j =
      if n.val < trimmedTwoBranchLen N hN j then walshHadamard N n j else 0 := by
  rw [trimmedTwoBranchMatrix, truncatedWalshHadamard_apply]

private theorem walshSign_left_half {N n j : ℕ} (hN : 1 ≤ N) (hj : j < 2 ^ (N - 1)) :
    walshSign N n j = walshSign (N - 1) (n / 2) j := by
  have h0 : N - 1 + 1 - 1 - (N - 1) = 0 := by omega
  conv_lhs => rw [show N = (N - 1) + 1 by omega]
  rw [walshSign_def, Finset.prod_range_succ, h0, Nat.div_eq_of_lt hj]
  simp only [Nat.zero_mod, pow_zero, mul_one]
  rw [walshSign_def (N - 1) (n / 2) j]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hexp : N - 1 + 1 - 1 - i = (N - 1 - 1 - i) + 1 := by omega
  rw [hexp, pow_succ', ← Nat.div_div_eq_div_mul]

private theorem walshSign_right_half {N n j : ℕ} (hN : 1 ≤ N) (hge : 2 ^ (N - 1) ≤ j)
    (hj : j < 2 ^ N) :
    walshSign N n j = (-1 : ℝ) ^ (n % 2) * walshSign (N - 1) (n / 2) (j - 2 ^ (N - 1)) := by
  let j₀ := j - 2 ^ (N - 1)
  have hj_eq : j = 2 ^ (N - 1) + j₀ := by omega
  have hj₀ : j₀ < 2 ^ (N - 1) := sub_two_pow_lt_two_pow hN hge hj
  have h0 : N - 1 + 1 - 1 - (N - 1) = 0 := by omega
  conv_lhs => rw [show N = (N - 1) + 1 by omega]
  rw [walshSign_def, Finset.prod_range_succ, h0, pow_zero, Nat.div_one, mul_comm]
  have htop : j / 2 ^ (N - 1) = 1 := by
    rw [hj_eq, Nat.add_div_left _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hj₀]
  rw [htop, pow_one]
  congr 1
  · rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
    norm_num
  rw [walshSign_def (N - 1) (n / 2) j₀]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hexp : N - 1 - i = (N - 1 - 1 - i) + 1 := by omega
  have hndiv : n / 2 ^ (N - 1 + 1 - 1 - i) = (n / 2) / 2 ^ (N - 1 - 1 - i) := by
    rw [show N - 1 + 1 - 1 - i = (N - 1 - 1 - i) + 1 by omega, pow_succ',
      ← Nat.div_div_eq_div_mul]
  have hjdiv : (j / 2 ^ i) % 2 = (j₀ / 2 ^ i) % 2 := by
    have hpow : 2 ^ (N - 1) = 2 ^ (N - 1 - i) * 2 ^ i := by rw [← pow_add]; congr 1; omega
    rw [hj_eq, add_comm (2 ^ (N - 1)), hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
      hexp, pow_succ, mul_comm _ 2, Nat.add_mul_mod_self_left]
  rw [hndiv, hjdiv]

private theorem walshSign_standardTruncatedExp_eq_one {M : ℕ} (n j : Fin (2 ^ M))
    (hn : n.val < 2 ^ (standardTruncatedExp M j).val) :
    walshSign M n.val j.val = 1 := by
  rw [walshSign_def]
  by_cases hj0 : j.val = 0
  · refine Finset.prod_eq_one fun i _ ↦ ?_; simp [hj0]
  · let k := Nat.log 2 j.val
    have hlo : 2 ^ k ≤ j.val := Nat.pow_log_le_self 2 hj0
    have hhi : j.val < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) j.val
    have hexp : (standardTruncatedExp M j).val = M - 1 - k :=
      standardTruncatedExp_of_pow_le hlo hhi
    rw [hexp] at hn
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hik : i ≤ k
    · have hdiv : n.val / 2 ^ (M - 1 - i) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hdiv]
    · have hdiv : j.val / 2 ^ i = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hdiv]

private theorem symmTwoBranchMatrix_left_entry {N : ℕ} (hN : 1 ≤ N) (n j : Fin (2 ^ N))
    (hj : j.val < 2 ^ (N - 1)) :
    symmTwoBranchMatrix N hN n j =
      if n.val < 2 ^ ((branchLevel N hN j).val + 1) then ((2 : ℝ) ^ N)⁻¹.sqrt else 0 := by
  rw [symmTwoBranchMatrix_apply]
  split_ifs with hlt
  · rw [walshHadamard_apply, walshSign_left_half hN hj]
    have hdiv_lt : n.val / 2 < 2 ^ (N - 1) := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ, show N - 1 + 1 = N by omega]
      exact n.isLt
    have hbl : (branchLevel N hN j).val = (standardTruncatedExp (N - 1) ⟨j.val, hj⟩).val := by
      simp [branchLevel_def, hj]
    have hndiv : n.val / 2 < 2 ^ (standardTruncatedExp (N - 1) ⟨j.val, hj⟩).val := by
      rw [← hbl, Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact hlt
    rw [walshSign_standardTruncatedExp_eq_one ⟨n.val / 2, hdiv_lt⟩ ⟨j.val, hj⟩ hndiv, mul_one]
  · rfl

private theorem symmTwoBranchMatrix_right_entry {N : ℕ} (hN : 1 ≤ N) (n j : Fin (2 ^ N))
    (hge : 2 ^ (N - 1) ≤ j.val) :
    symmTwoBranchMatrix N hN n j =
      if n.val < 2 ^ ((branchLevel N hN j).val + 1) then
        ((2 : ℝ) ^ N)⁻¹.sqrt * (-1 : ℝ) ^ (n.val % 2)
      else 0 := by
  rw [symmTwoBranchMatrix_apply]
  split_ifs with hlt
  · rw [walshHadamard_apply, walshSign_right_half hN hge j.isLt]
    have hdiv_lt : n.val / 2 < 2 ^ (N - 1) := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ, show N - 1 + 1 = N by omega]
      exact n.isLt
    have hj₀ : j.val - 2 ^ (N - 1) < 2 ^ (N - 1) := sub_two_pow_lt_two_pow hN hge j.isLt
    have hbl : (branchLevel N hN j).val =
        (standardTruncatedExp (N - 1) ⟨j.val - 2 ^ (N - 1), hj₀⟩).val := by
      simp [branchLevel_def, Nat.not_lt.mpr hge]
    have hndiv : n.val / 2 <
        2 ^ (standardTruncatedExp (N - 1) ⟨j.val - 2 ^ (N - 1), hj₀⟩).val := by
      rw [← hbl, Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact hlt
    rw [walshSign_standardTruncatedExp_eq_one ⟨n.val / 2, hdiv_lt⟩
      ⟨j.val - 2 ^ (N - 1), hj₀⟩ hndiv, mul_one]
  · rfl

private theorem trimmedTwoBranchMatrix_left_entry {N : ℕ} (hN : 1 ≤ N) (n j : Fin (2 ^ N))
    (hj : j.val < 2 ^ (N - 1)) :
    trimmedTwoBranchMatrix N hN n j =
      if n.val < 2 ^ ((branchLevel N hN j).val + 1) then ((2 : ℝ) ^ N)⁻¹.sqrt else 0 := by
  rw [trimmedTwoBranchMatrix_apply, trimmedTwoBranchLen_def, ite_eq_left hj,
    ← symmTwoBranchMatrix_apply, symmTwoBranchMatrix_left_entry hN n j hj]

private theorem trimmedTwoBranchMatrix_right_entry {N : ℕ} (hN : 1 ≤ N) (n j : Fin (2 ^ N))
    (hge : 2 ^ (N - 1) ≤ j.val) :
    trimmedTwoBranchMatrix N hN n j =
      if n.val < 2 ^ ((branchLevel N hN j).val + 1) - 1 then
        ((2 : ℝ) ^ N)⁻¹.sqrt * (-1 : ℝ) ^ (n.val % 2)
      else 0 := by
  have hnot : ¬ (j.val < 2 ^ (N - 1)) := Nat.not_lt.mpr hge
  rw [trimmedTwoBranchMatrix_apply, trimmedTwoBranchLen_def, ite_eq_right hnot]
  split_ifs with hlt
  · have hlt' : n.val < 2 ^ ((branchLevel N hN j).val + 1) := by omega
    have hsymm := symmTwoBranchMatrix_right_entry hN n j hge
    rw [symmTwoBranchMatrix_apply, ite_eq_left hlt'] at hsymm
    rw [ite_eq_left hlt'] at hsymm
    exact hsymm
  · rfl

/-- Trimming characterization: every left-half column of
`symmTwoBranchMatrix N hN` is unchanged with positive bottom nonzero entry `+2^{-N/2}`, while
every right-half column `j ≥ 2^{N-1}` has bottom nonzero entry `-2^{-N/2}` at row
`trimmedTwoBranchLen N hN j`, and `trimmedTwoBranchMatrix N hN` zeroes out precisely that single
bottom negative entry. -/
theorem trimmedTwoBranchMatrix_eq_trim_bottom_neg (N : ℕ) (hN : 1 ≤ N) :
    (∀ (j : Fin (2 ^ N)), j.val < 2 ^ (N - 1) →
      (∃ (hn : 2 ^ (symmTwoBranchExp N hN j).val - 1 < 2 ^ N),
        symmTwoBranchMatrix N hN ⟨2 ^ (symmTwoBranchExp N hN j).val - 1, hn⟩ j =
          ((2 : ℝ) ^ N)⁻¹.sqrt ∧
        ∀ (n : Fin (2 ^ N)), 2 ^ (symmTwoBranchExp N hN j).val - 1 < n.val →
          symmTwoBranchMatrix N hN n j = 0) ∧
      ∀ (n : Fin (2 ^ N)), trimmedTwoBranchMatrix N hN n j = symmTwoBranchMatrix N hN n j) ∧
    (∀ (j : Fin (2 ^ N)), 2 ^ (N - 1) ≤ j.val →
      ∃ (hn : trimmedTwoBranchLen N hN j < 2 ^ N),
        symmTwoBranchMatrix N hN ⟨trimmedTwoBranchLen N hN j, hn⟩ j = -((2 : ℝ) ^ N)⁻¹.sqrt ∧
        (∀ (n : Fin (2 ^ N)), trimmedTwoBranchLen N hN j < n.val →
          symmTwoBranchMatrix N hN n j = 0) ∧
        (∀ (n : Fin (2 ^ N)), trimmedTwoBranchMatrix N hN n j =
          if n.val = trimmedTwoBranchLen N hN j then 0 else symmTwoBranchMatrix N hN n j)) := by
  refine ⟨fun j hj ↦ ?_, fun j hge ↦ ?_⟩
  · have hexp_le : (symmTwoBranchExp N hN j).val ≤ N :=
      Nat.lt_succ_iff.mp (symmTwoBranchExp N hN j).isLt
    have hpow_le : 2 ^ (symmTwoBranchExp N hN j).val ≤ 2 ^ N :=
      Nat.pow_le_pow_right (by omega) hexp_le
    have hpow_pos : 0 < 2 ^ (symmTwoBranchExp N hN j).val := Nat.two_pow_pos _
    have hn : 2 ^ (symmTwoBranchExp N hN j).val - 1 < 2 ^ N := by omega
    refine ⟨⟨hn, ?_, fun n hgt ↦ ?_⟩, fun n ↦ ?_⟩
    · rw [symmTwoBranchMatrix_left_entry hN _ j hj]; dsimp only
      have hlt : 2 ^ (symmTwoBranchExp N hN j).val - 1 < 2 ^ ((branchLevel N hN j).val + 1) := by
        have hval : (symmTwoBranchExp N hN j).val = (branchLevel N hN j).val + 1 := by
          rw [symmTwoBranchExp_def]
        rw [← hval]
        exact Nat.sub_lt hpow_pos zero_lt_one
      rw [ite_eq_left hlt]
    · rw [symmTwoBranchExp_def] at hgt; dsimp only at hgt
      rw [symmTwoBranchMatrix_left_entry hN n j hj, ite_eq_right (by omega)]
    · rw [trimmedTwoBranchMatrix_left_entry hN n j hj, symmTwoBranchMatrix_left_entry hN n j hj]
  · have hexp_le : (branchLevel N hN j).val + 1 ≤ N := by
      have := (branchLevel N hN j).isLt; omega
    have hpow_le : 2 ^ ((branchLevel N hN j).val + 1) ≤ 2 ^ N :=
      Nat.pow_le_pow_right (by omega) hexp_le
    have hpow_pos : 0 < 2 ^ ((branchLevel N hN j).val + 1) := Nat.two_pow_pos _
    have hlen : trimmedTwoBranchLen N hN j = 2 ^ ((branchLevel N hN j).val + 1) - 1 := by
      rw [trimmedTwoBranchLen_def, ite_eq_right (Nat.not_lt.mpr hge)]
    have hn : trimmedTwoBranchLen N hN j < 2 ^ N := by omega
    refine ⟨hn, ?_, fun n hgt ↦ ?_, fun n ↦ ?_⟩
    · rw [symmTwoBranchMatrix_right_entry hN _ j hge]
      have hlt : trimmedTwoBranchLen N hN j < 2 ^ ((branchLevel N hN j).val + 1) := by omega
      rw [ite_eq_left hlt]; dsimp only; rw [hlen]
      have heven : 2 ^ ((branchLevel N hN j).val + 1) = 2 * 2 ^ (branchLevel N hN j).val := by
        rw [pow_succ']
      have hodd : (2 ^ ((branchLevel N hN j).val + 1) - 1) % 2 = 1 := by omega
      rw [hodd]; ring
    · rw [symmTwoBranchMatrix_right_entry hN n j hge, ite_eq_right (by omega)]
    · rw [trimmedTwoBranchMatrix_right_entry hN n j hge,
        symmTwoBranchMatrix_right_entry hN n j hge, hlen]
      by_cases heq : n.val = 2 ^ ((branchLevel N hN j).val + 1) - 1
      · simp [heq]
      · simp only [heq, ↓reduceIte]
        by_cases hlt : n.val < 2 ^ ((branchLevel N hN j).val + 1) - 1
        · have hlt' : n.val < 2 ^ ((branchLevel N hN j).val + 1) := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ (n.val < 2 ^ ((branchLevel N hN j).val + 1)) := by omega
          simp [hlt, hlt']

/-! ### Section 6.3: Closed-Form Total Correlations and $N = 7$ Ordering -/

private theorem inv_two_pow_sqrt_sq (N : ℕ) :
    (((2 : ℝ) ^ N)⁻¹.sqrt) ^ 2 = ((2 : ℝ) ^ N)⁻¹ := by
  rw [sq, Real.mul_self_sqrt (by positivity)]

private theorem card_filter_lt_standardTruncatedExp (N n : ℕ) (hn : n < 2 ^ N) :
    (Finset.univ.filter fun j : Fin (2 ^ N) ↦ n < 2 ^ (standardTruncatedExp N j).val).card =
      if n = 0 then 2 ^ N else 2 ^ (N - 1 - Nat.log 2 n) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hall : (Finset.univ.filter fun j : Fin (2 ^ N) ↦
        0 < 2 ^ (standardTruncatedExp N j).val) = Finset.univ := by ext j; simp
    rw [hall, Finset.card_univ, Fintype.card_fin, ite_eq_left rfl]
  · rw [ite_eq_right hn0]; let m := Nat.log 2 n
    have hm_lo : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn0
    have hm_hi : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) n
    have hmN : m < N := by
      by_contra hge; have : 2 ^ N ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hiff : ∀ j : Fin (2 ^ N),
        n < 2 ^ (standardTruncatedExp N j).val ↔ j.val < 2 ^ (N - 1 - m) := by
      intro j; by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, Nat.two_pow_pos N⟩ := Fin.ext hj0
        subst hj_eq; rw [standardTruncatedExp_def]; simp [hn]
      · let k := Nat.log 2 j.val
        have hk_lo : 2 ^ k ≤ j.val := Nat.pow_log_le_self 2 hj0
        have hk_hi : j.val < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) j.val
        rw [standardTruncatedExp_of_pow_le hk_lo hk_hi]; constructor
        · intro hlt; have hexp : m + 1 ≤ N - 1 - k := by
            by_contra hge
            have : 2 ^ (N - 1 - k) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega); omega
          exact lt_of_lt_of_le hk_hi (Nat.pow_le_pow_right (by omega) (by omega))
        · intro hjlt; have hklt : k < N - 1 - m := by
            by_contra hge
            have : 2 ^ (N - 1 - m) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
          exact lt_of_lt_of_le hm_hi (Nat.pow_le_pow_right (by omega) (by omega))
    have hcard : (Finset.univ.filter fun j : Fin (2 ^ N) ↦
        n < 2 ^ (standardTruncatedExp N j).val).card = (Finset.Iio (2 ^ (N - 1 - m))).card := by
      refine Finset.card_bij (fun j _ ↦ j.val)
        (fun j hj ↦ Finset.mem_Iio.mpr ((hiff j).mp (Finset.mem_filter.mp hj).2))
        (fun _ _ _ _ h ↦ Fin.ext h) (fun b hb ↦ ?_)
      rw [Finset.mem_Iio] at hb
      have hbN : b < 2 ^ N := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega))
      exact ⟨⟨b, hbN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff ⟨b, hbN⟩).mpr hb⟩, rfl⟩
    rw [hcard, Nat.card_Iio]

private theorem geom_sum_two_pow_sub (N : ℕ) :
    ∑ m ∈ Finset.range N, (2 : ℝ) ^ (N - 1 - m) = (2 : ℝ) ^ N - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, show N + 1 - 1 - N = 0 by omega, pow_zero]
    have hshift : ∑ m ∈ Finset.range N, (2 : ℝ) ^ (N + 1 - 1 - m) =
        2 * ∑ m ∈ Finset.range N, (2 : ℝ) ^ (N - 1 - m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm; rw [show N + 1 - 1 - m = (N - 1 - m) + 1 by omega, pow_succ']
    rw [hshift, ih, pow_succ']; ring

/-- Closed-form total correlation of the standard truncated Walsh–Hadamard matrix:
`T_{W_N^{opt}} = (3 · 2^N - 1) / 2`. -/
theorem totalCorrelation_standardTruncatedWH (N : ℕ) :
    totalCorrelation (standardTruncatedWH N) = (3 * (2 : ℝ) ^ N - 1) / 2 := by
  rw [totalCorrelation_eq_sum_sq_rowSum]
  have hrow : ∀ n : Fin (2 ^ N), (∑ j : Fin (2 ^ N), standardTruncatedWH N n j) ^ 2 =
      if n.val = 0 then (2 : ℝ) ^ N
      else (2 : ℝ) ^ (N - 1 - Nat.log 2 n.val) *
        ((2 : ℝ) ^ (N - 1 - Nat.log 2 n.val) * ((2 : ℝ) ^ N)⁻¹) := by
    intro n
    have hsum : ∑ j : Fin (2 ^ N), standardTruncatedWH N n j =
        ((Finset.univ.filter fun j : Fin (2 ^ N) ↦
          n.val < 2 ^ (standardTruncatedExp N j).val).card : ℝ) * ((2 : ℝ) ^ N)⁻¹.sqrt := by
      have hterm : ∀ j : Fin (2 ^ N), standardTruncatedWH N n j =
          if n.val < 2 ^ (standardTruncatedExp N j).val then ((2 : ℝ) ^ N)⁻¹.sqrt else 0 := by
        intro j; rw [standardTruncatedWH_apply]; split_ifs with hlt
        · rw [walshHadamard_apply, walshSign_standardTruncatedExp_eq_one n j hlt, mul_one]
        · rfl
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, card_filter_lt_standardTruncatedExp N n.val n.isLt]
    split_ifs with hn0
    · push_cast
      rw [mul_pow, inv_two_pow_sqrt_sq, sq, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    · push_cast; rw [mul_pow, inv_two_pow_sqrt_sq, sq, mul_assoc]
  have hpow1 : 2 ^ N = (2 ^ N - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ if n = 0 then (2 : ℝ) ^ N
    else (2 : ℝ) ^ (N - 1 - Nat.log 2 n) *
      ((2 : ℝ) ^ (N - 1 - Nat.log 2 n) * ((2 : ℝ) ^ N)⁻¹)), hpow1, Finset.sum_range_succ']
  have hne1 : ∀ x : ℕ, x + 1 ≠ 0 := fun _ ↦ by omega
  simp only [↓reduceIte, hne1]
  have htail : ∑ x ∈ Finset.range (2 ^ N - 1),
      (2 : ℝ) ^ (N - 1 - Nat.log 2 (x + 1)) *
        ((2 : ℝ) ^ (N - 1 - Nat.log 2 (x + 1)) * ((2 : ℝ) ^ N)⁻¹) =
      ∑ m ∈ Finset.range N, (2 : ℝ) ^ (N - 1 - m) / 2 := by
    have hdecomp : Finset.range (2 ^ N - 1) =
        (Finset.range N).biUnion fun m ↦ Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1) := by
      ext x; simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_Ico]; constructor
      · intro hx; refine ⟨Nat.log 2 (x + 1), ?_, ?_, ?_⟩
        · by_contra hge
          have : 2 ^ N ≤ 2 ^ Nat.log 2 (x + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hle := Nat.pow_log_le_self 2 (by omega : x + 1 ≠ 0); omega
        · have := Nat.pow_log_le_self 2 (by omega : x + 1 ≠ 0); omega
        · have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (x + 1); omega
      · rintro ⟨m, hm, _, hhi⟩
        have : 2 ^ (m + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hdisj : ((Finset.range N : Set ℕ)).PairwiseDisjoint
        fun m ↦ Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1) := by
      intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hxa hxb; simp only [Finset.mem_Ico] at hxa hxb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega); omega
      · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega); omega
    rw [hdecomp, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_range] at hm
    have hconst : ∀ x ∈ Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1),
        (2 : ℝ) ^ (N - 1 - Nat.log 2 (x + 1)) *
          ((2 : ℝ) ^ (N - 1 - Nat.log 2 (x + 1)) * ((2 : ℝ) ^ N)⁻¹) =
        (2 : ℝ) ^ (N - 1 - m) * ((2 : ℝ) ^ (N - 1 - m) * ((2 : ℝ) ^ N)⁻¹) := by
      intro x hx; simp only [Finset.mem_Ico] at hx
      have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hm2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have hlog : Nat.log 2 (x + 1) = m :=
        (Nat.log_eq_iff (by omega)).mpr ⟨by omega, by omega⟩
      rw [hlog]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico]
    have hcard : 2 ^ (m + 1) - 1 - (2 ^ m - 1) = 2 ^ m := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; rw [pow_succ']; omega
    rw [hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ m * (2 : ℝ) ^ (N - 1 - m) = (2 : ℝ) ^ (N - 1) := by
      rw [← pow_add]; congr 1; omega
    have hN1 : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    calc (2 : ℝ) ^ m * ((2 : ℝ) ^ (N - 1 - m) * ((2 : ℝ) ^ (N - 1 - m) * ((2 : ℝ) ^ N)⁻¹))
        = ((2 : ℝ) ^ m * (2 : ℝ) ^ (N - 1 - m)) * (2 : ℝ) ^ (N - 1 - m) * ((2 : ℝ) ^ N)⁻¹ := by
          ring
      _ = (2 : ℝ) ^ (N - 1 - m) * ((2 : ℝ) ^ (N - 1) * (2 * (2 : ℝ) ^ (N - 1))⁻¹) := by
          rw [hpow, hN1]; ring
      _ = (2 : ℝ) ^ (N - 1 - m) / 2 := by
          have h2N : (2 : ℝ) ^ (N - 1) ≠ 0 := by positivity
          field_simp
  rw [htail, ← Finset.sum_div, geom_sum_two_pow_sub N]; ring

private theorem sum_fin_two_pow_split {N : ℕ} (hN : 1 ≤ N) (f : Fin (2 ^ N) → ℝ) :
    ∑ j : Fin (2 ^ N), f j =
      (∑ j₀ : Fin (2 ^ (N - 1)), f ⟨j₀.val,
        lt_of_lt_of_le j₀.isLt (Nat.pow_le_pow_right (by omega) (by omega))⟩) +
      (∑ j₀ : Fin (2 ^ (N - 1)), f ⟨2 ^ (N - 1) + j₀.val, by
        have := j₀.isLt
        (conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); omega⟩) := by
  have hpow : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
    (conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); ring
  let e : Fin (2 ^ (N - 1)) ⊕ Fin (2 ^ (N - 1)) ≃ Fin (2 ^ N) :=
    finSumFinEquiv.trans (finCongr hpow.symm)
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j₀ _ ↦ congrArg f (Fin.ext ?_); simp [e]
  · refine Finset.sum_congr rfl fun j₀ _ ↦ congrArg f (Fin.ext ?_); simp [e]; omega

private theorem sum_fin_two_pow_pairs {N : ℕ} (hN : 1 ≤ N) (f : Fin (2 ^ N) → ℝ) :
    ∑ n : Fin (2 ^ N), f n =
      ∑ r : Fin (2 ^ (N - 1)),
        (f ⟨2 * r.val, by
          have := r.isLt
          (conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); omega⟩ +
         f ⟨2 * r.val + 1, by
          have := r.isLt
          (conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); omega⟩) := by
  have hpow : 2 ^ N = 2 ^ (N - 1) * 2 := by
    (conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']); ring
  let e : Fin (2 ^ (N - 1)) × Fin 2 ≃ Fin (2 ^ N) :=
    finProdFinEquiv.trans (finCongr hpow.symm)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fin.sum_univ_two]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg f (Fin.ext ?_); simp [e]
  · refine congrArg f (Fin.ext ?_); simp [e]; omega

private theorem symmTwoBranchMatrix_rowSum_eq {N : ℕ} (hN : 1 ≤ N) (n : Fin (2 ^ N)) :
    (∑ j : Fin (2 ^ N), symmTwoBranchMatrix N hN n j) =
      if n.val % 2 = 0 then
        Real.sqrt 2 * ∑ j₀ : Fin (2 ^ (N - 1)),
          standardTruncatedWH (N - 1) ⟨n.val / 2, by
            rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ, show N - 1 + 1 = N by omega]
            exact n.isLt⟩ j₀
      else 0 := by
  rw [sum_fin_two_pow_split hN]
  have hscale : ((2 : ℝ) ^ N)⁻¹.sqrt = (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ (N - 1))⁻¹.sqrt := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    rw [mul_inv, Real.sqrt_mul (by positivity), Real.sqrt_inv]
  have hdiv_lt : n.val / 2 < 2 ^ (N - 1) := by
    rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ, show N - 1 + 1 = N by omega]
    exact n.isLt
  have hleft : ∑ j₀ : Fin (2 ^ (N - 1)), symmTwoBranchMatrix N hN n ⟨j₀.val,
      lt_of_lt_of_le j₀.isLt (Nat.pow_le_pow_right (by omega) (by omega))⟩ =
      (Real.sqrt 2)⁻¹ * ∑ j₀ : Fin (2 ^ (N - 1)),
        standardTruncatedWH (N - 1) ⟨n.val / 2, hdiv_lt⟩ j₀ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    rw [symmTwoBranchMatrix_left_entry hN _ _ j₀.isLt, standardTruncatedWH_apply]
    have hbl : (branchLevel N hN ⟨j₀.val,
        lt_of_lt_of_le j₀.isLt (Nat.pow_le_pow_right (by omega) (by omega))⟩).val =
        (standardTruncatedExp (N - 1) j₀).val := by
      rw [branchLevel_def, dite_eq_left j₀.isLt]
    rw [hbl]
    have hcond : n.val < 2 ^ ((standardTruncatedExp (N - 1) j₀).val + 1) ↔
        n.val / 2 < 2 ^ (standardTruncatedExp (N - 1) j₀).val := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
    by_cases hlt : n.val / 2 < 2 ^ (standardTruncatedExp (N - 1) j₀).val
    · rw [ite_eq_left (hcond.mpr hlt), ite_eq_left hlt, walshHadamard_apply,
        walshSign_standardTruncatedExp_eq_one ⟨n.val / 2, hdiv_lt⟩ j₀ hlt, mul_one, hscale]
    · rw [ite_eq_right (mt hcond.mp hlt), ite_eq_right hlt, mul_zero]
  have hright : ∑ j₀ : Fin (2 ^ (N - 1)), symmTwoBranchMatrix N hN n ⟨2 ^ (N - 1) + j₀.val, by
      have := j₀.isLt
      (conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); omega⟩ =
      (-1 : ℝ) ^ (n.val % 2) * ((Real.sqrt 2)⁻¹ * ∑ j₀ : Fin (2 ^ (N - 1)),
        standardTruncatedWH (N - 1) ⟨n.val / 2, hdiv_lt⟩ j₀) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    have hge : 2 ^ (N - 1) ≤ 2 ^ (N - 1) + j₀.val := by omega
    have hltN : 2 ^ (N - 1) + j₀.val < 2 ^ N := by
      have := j₀.isLt; (conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); omega
    rw [symmTwoBranchMatrix_right_entry hN _ _ hge, standardTruncatedWH_apply]
    have hbl : (branchLevel N hN ⟨2 ^ (N - 1) + j₀.val, hltN⟩).val =
        (standardTruncatedExp (N - 1) j₀).val := by
      rw [branchLevel_def, dite_eq_right (Nat.not_lt.mpr hge)]
      dsimp only
      have harg : (⟨2 ^ (N - 1) + j₀.val - 2 ^ (N - 1),
          sub_two_pow_lt_two_pow hN hge hltN⟩ : Fin (2 ^ (N - 1))) = j₀ :=
        Fin.ext (by dsimp only; omega)
      rw [harg]
    rw [hbl]
    have hcond : n.val < 2 ^ ((standardTruncatedExp (N - 1) j₀).val + 1) ↔
        n.val / 2 < 2 ^ (standardTruncatedExp (N - 1) j₀).val := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
    by_cases hlt : n.val / 2 < 2 ^ (standardTruncatedExp (N - 1) j₀).val
    · rw [ite_eq_left (hcond.mpr hlt), ite_eq_left hlt, walshHadamard_apply,
        walshSign_standardTruncatedExp_eq_one ⟨n.val / 2, hdiv_lt⟩ j₀ hlt, mul_one, hscale]
      ring
    · rw [ite_eq_right (mt hcond.mp hlt), ite_eq_right hlt, mul_zero, mul_zero]
  rw [hleft, hright]
  have hmod : n.val % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases h : n.val % 2
  · simp only [↓reduceIte, pow_zero, one_mul]
    have h2 : (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp; linarith
    linear_combination h2 *
      (∑ j₀ : Fin (2 ^ (N - 1)), standardTruncatedWH (N - 1) ⟨n.val / 2, hdiv_lt⟩ j₀)
  · simp

/-- Closed-form total correlation of the symmetric two-branch matrix:
`T_{B_{N-1, N-1}} = 3 · 2^{N - 1} - 1`. -/
theorem totalCorrelation_symmTwoBranchMatrix (N : ℕ) (hN : 1 ≤ N) :
    totalCorrelation (symmTwoBranchMatrix N hN) = 3 * (2 : ℝ) ^ (N - 1) - 1 := by
  rw [totalCorrelation_eq_sum_sq_rowSum, sum_fin_two_pow_pairs hN]
  have hterm : ∀ r : Fin (2 ^ (N - 1)),
      (∑ j : Fin (2 ^ N), symmTwoBranchMatrix N hN ⟨2 * r.val, by
        have := r.isLt; (conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); omega⟩ j) ^ 2 +
      (∑ j : Fin (2 ^ N), symmTwoBranchMatrix N hN ⟨2 * r.val + 1, by
        have := r.isLt; (conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); omega⟩ j) ^ 2 =
      2 * (∑ j₀ : Fin (2 ^ (N - 1)), standardTruncatedWH (N - 1) r j₀) ^ 2 := by
    intro r
    rw [symmTwoBranchMatrix_rowSum_eq hN, symmTwoBranchMatrix_rowSum_eq hN]
    have heven : (2 * r.val) % 2 = 0 := by omega
    have hodd : ¬ ((2 * r.val + 1) % 2 = 0) := by omega
    rw [ite_eq_left heven, ite_eq_right hodd]
    simp only [zero_pow (by omega : 2 ≠ 0), add_zero, mul_pow, Real.sq_sqrt zero_le_two]
    have harg : (⟨(2 * r.val) / 2, by
        rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ, show N - 1 + 1 = N by omega]
        have := r.isLt; (conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); omega⟩ :
        Fin (2 ^ (N - 1))) = r := Fin.ext (by dsimp only; omega)
    rw [harg]
  simp_rw [hterm, ← Finset.mul_sum, ← totalCorrelation_eq_sum_sq_rowSum,
    totalCorrelation_standardTruncatedWH (N - 1)]
  ring

private theorem trimmedTwoBranchMatrix_rowSum_even {N : ℕ} (hN : 1 ≤ N) (r : Fin (2 ^ (N - 1))) :
    (∑ j : Fin (2 ^ N), trimmedTwoBranchMatrix N hN ⟨2 * r.val, by
      have := r.isLt; (conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); omega⟩ j) =
    (∑ j : Fin (2 ^ N), symmTwoBranchMatrix N hN ⟨2 * r.val, by
      have := r.isLt; (conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); omega⟩ j) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.val < 2 ^ (N - 1)
  · exact ((trimmedTwoBranchMatrix_eq_trim_bottom_neg N hN).1 j hj).2 _
  · obtain ⟨_, _, _, htrim⟩ := (trimmedTwoBranchMatrix_eq_trim_bottom_neg N hN).2 j (by omega)
    rw [htrim]
    have hlen : trimmedTwoBranchLen N hN j = 2 ^ ((branchLevel N hN j).val + 1) - 1 := by
      rw [trimmedTwoBranchLen_def, ite_eq_right hj]
    have hne : (2 * r.val : ℕ) ≠ trimmedTwoBranchLen N hN j := by
      have hpos : 0 < 2 ^ ((branchLevel N hN j).val + 1) := Nat.two_pow_pos _
      have heven : 2 ^ ((branchLevel N hN j).val + 1) = 2 * 2 ^ (branchLevel N hN j).val := by
        rw [pow_succ']
      omega
    simp [hne]

private theorem trimmedTwoBranchMatrix_rowSum_odd {N : ℕ} (hN : 1 ≤ N) (r : Fin (2 ^ (N - 1))) :
    (∑ j : Fin (2 ^ N), trimmedTwoBranchMatrix N hN ⟨2 * r.val + 1, by
      have := r.isLt; (conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); omega⟩ j) =
      ((Finset.univ.filter fun j₀ : Fin (2 ^ (N - 1)) ↦
        2 ^ ((standardTruncatedExp (N - 1) j₀).val + 1) - 1 = 2 * r.val + 1).card : ℝ) *
      ((2 : ℝ) ^ N)⁻¹.sqrt := by
  let n : Fin (2 ^ N) := ⟨2 * r.val + 1, by
    have := r.isLt; (conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); omega⟩
  have hodd : ¬ ((2 * r.val + 1) % 2 = 0) := by omega
  have hsymm0 : ∑ j : Fin (2 ^ N), symmTwoBranchMatrix N hN n j = 0 := by
    rw [symmTwoBranchMatrix_rowSum_eq hN, ite_eq_right hodd]
  have hdiff : ∑ j : Fin (2 ^ N),
      (trimmedTwoBranchMatrix N hN n j - symmTwoBranchMatrix N hN n j) =
      ((Finset.univ.filter fun j₀ : Fin (2 ^ (N - 1)) ↦
        2 ^ ((standardTruncatedExp (N - 1) j₀).val + 1) - 1 = 2 * r.val + 1).card : ℝ) *
      ((2 : ℝ) ^ N)⁻¹.sqrt := by
    rw [sum_fin_two_pow_split hN]
    have hleft0 : ∑ j₀ : Fin (2 ^ (N - 1)),
        (trimmedTwoBranchMatrix N hN n ⟨j₀.val,
           lt_of_lt_of_le j₀.isLt (Nat.pow_le_pow_right (by omega) (by omega))⟩ -
         symmTwoBranchMatrix N hN n ⟨j₀.val,
           lt_of_lt_of_le j₀.isLt (Nat.pow_le_pow_right (by omega) (by omega))⟩) = 0 := by
      refine Finset.sum_eq_zero fun j₀ _ ↦ ?_
      rw [((trimmedTwoBranchMatrix_eq_trim_bottom_neg N hN).1 _ j₀.isLt).2 n, sub_self]
    rw [hleft0, zero_add]
    have hright : ∀ j₀ : Fin (2 ^ (N - 1)),
        trimmedTwoBranchMatrix N hN n ⟨2 ^ (N - 1) + j₀.val, by
          have := j₀.isLt; (conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); omega⟩ -
        symmTwoBranchMatrix N hN n ⟨2 ^ (N - 1) + j₀.val, by
          have := j₀.isLt; (conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); omega⟩ =
        if 2 ^ ((standardTruncatedExp (N - 1) j₀).val + 1) - 1 = 2 * r.val + 1 then
          ((2 : ℝ) ^ N)⁻¹.sqrt
        else 0 := by
      intro j₀
      let j : Fin (2 ^ N) := ⟨2 ^ (N - 1) + j₀.val, by
        have := j₀.isLt; (conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); omega⟩
      have hge : 2 ^ (N - 1) ≤ j.val := by simp [j]
      obtain ⟨hn', hbot, _, htrim⟩ := (trimmedTwoBranchMatrix_eq_trim_bottom_neg N hN).2 j hge
      have hlen : trimmedTwoBranchLen N hN j =
          2 ^ ((standardTruncatedExp (N - 1) j₀).val + 1) - 1 := by
        simp [trimmedTwoBranchLen_def, branchLevel_def, j, Nat.not_lt.mpr hge]
      rw [htrim n]
      by_cases heq : 2 ^ ((standardTruncatedExp (N - 1) j₀).val + 1) - 1 = 2 * r.val + 1
      · have hn_eq : n = ⟨trimmedTwoBranchLen N hN j, hn'⟩ := Fin.ext (by simp [n, hlen, heq])
        have hcond_eq : n.val = trimmedTwoBranchLen N hN j := by simp [n, hlen, heq]
        rw [ite_eq_left heq, ite_eq_left hcond_eq, hn_eq, hbot]; ring
      · have hcond_ne : n.val ≠ trimmedTwoBranchLen N hN j := by simp only [n, hlen]; omega
        rw [ite_eq_right heq, ite_eq_right hcond_ne, sub_self]
    simp_rw [hright, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, hsymm0, sub_zero] at hdiff; exact hdiff

private theorem card_filter_standardTruncatedExp_eq {M : ℕ} (s : Fin (M + 1)) :
    (Finset.univ.filter fun j : Fin (2 ^ M) ↦ standardTruncatedExp M j = s).card =
      levelWeight (M - s.val) := by
  by_cases hsM : s.val = M
  · have hiff : ∀ j : Fin (2 ^ M), standardTruncatedExp M j = s ↔ j.val = 0 := by
      intro j; constructor
      · intro heq; by_contra hj0
        have hjlt := j.isLt
        by_cases hM0 : M = 0
        · subst hM0; simp at hjlt; omega
        · have hval : (standardTruncatedExp M j).val = M - 1 - Nat.log 2 j.val := by
            rw [standardTruncatedExp_def]; simp [hj0]
          have hsval := congrArg Fin.val heq; rw [hval, hsM] at hsval; omega
      · intro hj0; ext; rw [standardTruncatedExp_def]; simp [hj0, hsM]
    have hset : (Finset.univ.filter fun j : Fin (2 ^ M) ↦ standardTruncatedExp M j = s) =
        {⟨0, Nat.two_pow_pos M⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [hiff, Fin.ext_iff]
    rw [hset, Finset.card_singleton, hsM, Nat.sub_self, levelWeight_zero]
  · let k := M - 1 - s.val
    have hs_lt : s.val < M := by have := s.isLt; omega
    have hiff : ∀ j : Fin (2 ^ M),
        standardTruncatedExp M j = s ↔ 2 ^ k ≤ j.val ∧ j.val < 2 ^ (k + 1) := by
      intro j; constructor
      · intro heq; have hsval := congrArg Fin.val heq
        by_cases hj0 : j.val = 0
        · rw [standardTruncatedExp_def] at hsval; simp [hj0] at hsval; omega
        · have hlog_lt : Nat.log 2 j.val < M := by
            by_contra hge
            have : 2 ^ M ≤ 2 ^ Nat.log 2 j.val := Nat.pow_le_pow_right (by omega) (by omega)
            have := Nat.pow_log_le_self 2 hj0; have := j.isLt; omega
          have hval : (standardTruncatedExp M j).val = M - 1 - Nat.log 2 j.val := by
            rw [standardTruncatedExp_def]; simp [hj0]
          have hlog : Nat.log 2 j.val = k := by omega
          rw [← hlog]; exact ⟨Nat.pow_log_le_self 2 hj0, Nat.lt_pow_succ_log_self (by omega) j.val⟩
      · rintro ⟨hlo, hhi⟩; ext; rw [standardTruncatedExp_of_pow_le hlo hhi]; omega
    have hcard : (Finset.univ.filter fun j : Fin (2 ^ M) ↦ standardTruncatedExp M j = s).card =
        (Finset.range (2 ^ k)).card := by
      refine Finset.card_bij (fun j _ ↦ j.val - 2 ^ k) (fun j hj ↦ ?_)
        (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun b hb ↦ ?_)
      · rw [Finset.mem_filter] at hj; obtain ⟨hlo, hhi⟩ := (hiff j).mp hj.2
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
        exact Finset.mem_range.mpr (by omega)
      · rw [Finset.mem_filter] at hj₁ hj₂
        have hlo₁ := ((hiff j₁).mp hj₁.2).1; have hlo₂ := ((hiff j₂).mp hj₂.2).1
        exact Fin.ext (by omega)
      · have hb_lt := Finset.mem_range.mp hb
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
        have hbM : 2 ^ k + b < 2 ^ M :=
          lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) (by omega : k + 1 ≤ M))
        refine ⟨⟨2 ^ k + b, hbM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hiff ⟨2 ^ k + b, hbM⟩).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, ?_⟩
        dsimp only; omega
    rw [hcard, Finset.card_range, show M - s.val = k + 1 by omega, levelWeight_succ]

private theorem sum_four_pow_sub (M : ℕ) :
    ∑ u ∈ Finset.range M, (4 : ℝ) ^ u = ((4 : ℝ) ^ M - 1) / 3 := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring

/-- Closed-form total correlation of the trimmed two-branch matrix:
`T_{B_{N-1, N-1}^{trim}} = 3 · 2^{N - 1} - 1 + (2^{N - 2} + 2^{1 - N}) / 3` for `1 ≤ N`. -/
theorem totalCorrelation_trimmedTwoBranchMatrix (N : ℕ) (hN : 1 ≤ N) :
    totalCorrelation (trimmedTwoBranchMatrix N hN) =
      3 * (2 : ℝ) ^ (N - 1) - 1 + ((2 : ℝ) ^ ((N : ℤ) - 2) + (2 : ℝ) ^ (1 - (N : ℤ))) / 3 := by
  rw [totalCorrelation_eq_sum_sq_rowSum, sum_fin_two_pow_pairs hN, Finset.sum_add_distrib]
  have heven_sum : ∑ r : Fin (2 ^ (N - 1)),
      (∑ j : Fin (2 ^ N), trimmedTwoBranchMatrix N hN ⟨2 * r.val, by
        have := r.isLt
        (conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); omega⟩ j) ^ 2 =
      3 * (2 : ℝ) ^ (N - 1) - 1 := by
    simp_rw [trimmedTwoBranchMatrix_rowSum_even hN]
    have hsymm := totalCorrelation_symmTwoBranchMatrix N hN
    rw [totalCorrelation_eq_sum_sq_rowSum, sum_fin_two_pow_pairs hN,
      Finset.sum_add_distrib] at hsymm
    have hodd : ∀ r : Fin (2 ^ (N - 1)), ¬ ((2 * r.val + 1) % 2 = 0) := fun r ↦ by omega
    have hzero : ∑ r : Fin (2 ^ (N - 1)),
        (∑ j : Fin (2 ^ N), symmTwoBranchMatrix N hN ⟨2 * r.val + 1, by
          have := r.isLt
          (conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); omega⟩ j) ^ 2 =
        0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [symmTwoBranchMatrix_rowSum_eq hN, ite_eq_right (hodd r)]; norm_num
    rw [hzero, add_zero] at hsymm; exact hsymm
  rw [heven_sum]; congr 1
  simp_rw [trimmedTwoBranchMatrix_rowSum_odd hN, mul_pow, inv_two_pow_sqrt_sq, ← Finset.sum_mul]
  let idx : Fin N → Fin (2 ^ (N - 1)) := fun s ↦ ⟨2 ^ s.val - 1, by
    have hle : 2 ^ s.val ≤ 2 ^ (N - 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (by have := s.isLt; omega))
    have hpos : 0 < 2 ^ s.val := Nat.two_pow_pos _; omega⟩
  have hidx_inj : Function.Injective idx := by
    intro s₁ s₂ h; have hv := congrArg Fin.val h; simp only [idx] at hv
    have hp1 : 0 < 2 ^ s₁.val := Nat.two_pow_pos _; have hp2 : 0 < 2 ^ s₂.val := Nat.two_pow_pos _
    have hpow : 2 ^ s₁.val = 2 ^ s₂.val := by omega
    exact Fin.ext ((Nat.pow_right_injective (by omega : 1 < 2)) hpow)
  have hodd_sum : ∑ r : Fin (2 ^ (N - 1)),
      ((Finset.univ.filter fun j₀ : Fin (2 ^ (N - 1)) ↦
        2 ^ ((standardTruncatedExp (N - 1) j₀).val + 1) - 1 = 2 * r.val + 1).card : ℝ) ^ 2 =
      ∑ s : Fin N, ((levelWeight (N - 1 - s.val) : ℕ) : ℝ) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))]
    · rw [Finset.sum_image (fun s₁ _ s₂ _ h ↦ hidx_inj h)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hfilt : (Finset.univ.filter fun j₀ : Fin (2 ^ (N - 1)) ↦
          2 ^ ((standardTruncatedExp (N - 1) j₀).val + 1) - 1 = 2 * (idx s).val + 1) =
          (Finset.univ.filter fun j₀ : Fin (2 ^ (N - 1)) ↦
            standardTruncatedExp (N - 1) j₀ = ⟨s.val, by have := s.isLt; omega⟩) := by
        ext j₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]
        have hp1 : 0 < 2 ^ s.val := Nat.two_pow_pos _
        have hp2 : 0 < 2 ^ ((standardTruncatedExp (N - 1) j₀).val + 1) := Nat.two_pow_pos _
        have h2s : 2 * (2 ^ s.val - 1) + 1 = 2 ^ (s.val + 1) - 1 := by rw [pow_succ']; omega
        rw [h2s]; constructor
        · intro heq
          have hpow : 2 ^ ((standardTruncatedExp (N - 1) j₀).val + 1) = 2 ^ (s.val + 1) := by
            omega
          have hexp := (Nat.pow_right_injective (by omega : 1 < 2)) hpow
          exact Fin.ext (by dsimp only; omega)
        · intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; rw [hv]
      rw [hfilt, card_filter_standardTruncatedExp_eq ⟨s.val, by have := s.isLt; omega⟩]
    · intro r _ hr; rw [Finset.mem_image, not_exists] at hr
      have hemp : (Finset.univ.filter fun j₀ : Fin (2 ^ (N - 1)) ↦
          2 ^ ((standardTruncatedExp (N - 1) j₀).val + 1) - 1 = 2 * r.val + 1) = ∅ := by
        ext j₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; intro heq
        let s : Fin N := ⟨(standardTruncatedExp (N - 1) j₀).val, by
          have := (standardTruncatedExp (N - 1) j₀).isLt; omega⟩
        apply hr s; refine ⟨Finset.mem_univ s, Fin.ext ?_⟩; simp only [idx, s]
        have hp1 : 0 < 2 ^ (standardTruncatedExp (N - 1) j₀).val := Nat.two_pow_pos _
        have hp2 : 0 < 2 ^ ((standardTruncatedExp (N - 1) j₀).val + 1) := Nat.two_pow_pos _
        have h2s : 2 ^ ((standardTruncatedExp (N - 1) j₀).val + 1) =
            2 * 2 ^ (standardTruncatedExp (N - 1) j₀).val := by rw [pow_succ']
        omega
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_pow (by omega)]
  have hN1_eq : (N - 1) + 1 = N := by omega
  rw [hodd_sum, Fin.sum_univ_eq_sum_range (fun s ↦ ((levelWeight (N - 1 - s) : ℕ) : ℝ) ^ 2),
    ← hN1_eq, Finset.sum_range_succ,
    show N - 1 + 1 - 1 - (N - 1) = 0 by omega, levelWeight_zero, Nat.cast_one, one_pow]
  have hgeom : ∑ s ∈ Finset.range (N - 1),
      ((levelWeight ((N - 1 + 1) - 1 - s) : ℕ) : ℝ) ^ 2 =
      ((4 : ℝ) ^ (N - 1) - 1) / 3 := by
    have hterm : ∀ s ∈ Finset.range (N - 1),
        ((levelWeight ((N - 1 + 1) - 1 - s) : ℕ) : ℝ) ^ 2 =
          (4 : ℝ) ^ (N - 2 - s) := fun s hs ↦ by
      rw [Finset.mem_range] at hs
      have hexp : (N - 1 + 1) - 1 - s = (N - 2 - s) + 1 := by omega
      rw [hexp, levelWeight_succ, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [Finset.sum_congr rfl hterm,
      ← Finset.sum_range_reflect (fun j ↦ (4 : ℝ) ^ (N - 2 - j)) (N - 1)]
    have hrefl : ∀ j ∈ Finset.range (N - 1),
        (4 : ℝ) ^ (N - 2 - (N - 1 - 1 - j)) = (4 : ℝ) ^ j := fun j hj ↦ by
      rw [Finset.mem_range] at hj; congr 1; omega
    rw [Finset.sum_congr rfl hrefl, sum_four_pow_sub (N - 1)]
  rw [hgeom, hN1_eq]
  have h4 : (4 : ℝ) ^ (N - 1) = (2 : ℝ) ^ (2 * (N - 1)) := by rw [pow_mul]; norm_num
  have h2_2N : (2 : ℝ) ^ (2 * (N - 1)) = (2 : ℝ) ^ N * (2 : ℝ) ^ ((N : ℤ) - 2) := by
    have hexp : ((2 * (N - 1) : ℕ) : ℤ) = (N : ℤ) + ((N : ℤ) - 2) := by
      have hcast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Nat.cast_sub hN
      omega
    rw [← zpow_natCast, hexp, zpow_add₀ (by norm_num), zpow_natCast]
  have h2_1N : ((2 : ℝ) ^ N)⁻¹ = (2 : ℝ) ^ (1 - (N : ℤ)) / 2 := by
    have hexp : (1 - (N : ℤ)) = -(N : ℤ) + 1 := by ring
    rw [hexp, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, zpow_one]; ring
  have hcancel : (2 : ℝ) ^ (1 - (N : ℤ)) * (2 : ℝ) ^ N = 2 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
  rw [h4, h2_2N, h2_1N]
  have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp
  linear_combination ((2 : ℝ) ^ ((N : ℤ) - 2)) * hcancel

/-- Exact `N = 7` total correlation of `W_7^{opt}` (`T_{W_7^{opt}} = 383 / 2 = 191.5`). -/
theorem totalCorrelation_standardTruncatedWH_seven :
    totalCorrelation (standardTruncatedWH 7) = 383 / 2 := by
  rw [totalCorrelation_standardTruncatedWH]; norm_num

/-- Exact `N = 7` total correlation of `B_{6, 6}` (`T_{B_{6, 6}} = 191`). -/
theorem totalCorrelation_symmTwoBranchMatrix_seven :
    totalCorrelation (symmTwoBranchMatrix 7 (by omega)) = 191 := by
  rw [totalCorrelation_symmTwoBranchMatrix]; norm_num

/-- Exact `N = 7` total correlation of `B_{6, 6}^{trim}`
(`T_{B_{6, 6}^{trim}} = 191 + 683 / 64 = 12907 / 64`). -/
theorem totalCorrelation_trimmedTwoBranchMatrix_seven :
    totalCorrelation (trimmedTwoBranchMatrix 7 (by omega)) = 191 + 683 / 64 := by
  rw [totalCorrelation_trimmedTwoBranchMatrix]; norm_num

/-- Strict ordering of total correlations at `N = 7`:
`T_{B_{6, 6}} < T_{W_7^{opt}} < T_{B_{6, 6}^{trim}}`. -/
theorem totalCorrelation_seven_chain :
    totalCorrelation (symmTwoBranchMatrix 7 (by omega)) <
      totalCorrelation (standardTruncatedWH 7) ∧
    totalCorrelation (standardTruncatedWH 7) <
      totalCorrelation (trimmedTwoBranchMatrix 7 (by omega)) := by
  rw [totalCorrelation_symmTwoBranchMatrix_seven, totalCorrelation_standardTruncatedWH_seven,
    totalCorrelation_trimmedTwoBranchMatrix_seven]
  constructor <;> norm_num

/-! ### Section 6.4: $(2N) \times (2N)$ Level Gram Reduction and Certified Norm Bounds -/

/-- Level class `u ∈ Fin (2 * N)` of column `j` in `trimmedTwoBranchMatrix N hN`:
`0, …, N - 1` for left-half columns and `N, …, 2N - 1` for right-half columns. -/
def branchClass (N : ℕ) (hN : 1 ≤ N) (j : Fin (2 ^ N)) : Fin (2 * N) :=
  if j.val < 2 ^ (N - 1) then
    ⟨(branchLevel N hN j).val, by have := (branchLevel N hN j).isLt; omega⟩
  else
    ⟨N + (branchLevel N hN j).val, by have := (branchLevel N hN j).isLt; omega⟩

/-- Unfolding lemma for `branchClass`. -/
theorem branchClass_def (N : ℕ) (hN : 1 ≤ N) (j : Fin (2 ^ N)) :
    branchClass N hN j =
      if j.val < 2 ^ (N - 1) then
        ⟨(branchLevel N hN j).val, by have := (branchLevel N hN j).isLt; omega⟩
      else
        ⟨N + (branchLevel N hN j).val, by have := (branchLevel N hN j).isLt; omega⟩ := by
  rw [branchClass]

/-- Column multiplicity `w_u` of level class `u ∈ Fin (2 * N)` in `Fin (2 ^ N)`. -/
def trimmedLevelWeight (N : ℕ) (u : Fin (2 * N)) : ℕ :=
  levelWeight (N - 1 - u.val % N)

/-- Unfolding lemma for `trimmedLevelWeight`. -/
theorem trimmedLevelWeight_def (N : ℕ) (u : Fin (2 * N)) :
    trimmedLevelWeight N u = levelWeight (N - 1 - u.val % N) := by
  rw [trimmedLevelWeight]

/-- Block Gram entry `G_{block}(u, v)` between level classes `u, v ∈ Fin (2 * N)` of
`trimmedTwoBranchMatrix N hN`. -/
noncomputable def trimmedGramBlock (N : ℕ) (u v : Fin (2 * N)) : ℝ :=
  let a := u.val % N
  let b := v.val % N
  if u.val < N ∧ v.val < N then ((2 : ℝ) ^ (min a b + 1)) / (2 : ℝ) ^ N
  else if N ≤ u.val ∧ N ≤ v.val then ((2 : ℝ) ^ (min a b + 1) - 1) / (2 : ℝ) ^ N
  else if u.val < N ∧ N ≤ v.val then if b ≤ a then ((2 : ℝ) ^ N)⁻¹ else 0
  else if a ≤ b then ((2 : ℝ) ^ N)⁻¹ else 0

/-- Unfolding lemma for `trimmedGramBlock`. -/
theorem trimmedGramBlock_def (N : ℕ) (u v : Fin (2 * N)) :
    trimmedGramBlock N u v =
      let a := u.val % N
      let b := v.val % N
      if u.val < N ∧ v.val < N then ((2 : ℝ) ^ (min a b + 1)) / (2 : ℝ) ^ N
      else if N ≤ u.val ∧ N ≤ v.val then ((2 : ℝ) ^ (min a b + 1) - 1) / (2 : ℝ) ^ N
      else if u.val < N ∧ N ≤ v.val then if b ≤ a then ((2 : ℝ) ^ N)⁻¹ else 0
      else if a ≤ b then ((2 : ℝ) ^ N)⁻¹ else 0 := by
  rw [trimmedGramBlock]

private theorem trimmedGramBlock_nonneg (N : ℕ) (u v : Fin (2 * N)) :
    0 ≤ trimmedGramBlock N u v := by
  rw [trimmedGramBlock_def]; dsimp only
  split_ifs
  · positivity
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (min (u.val % N) (v.val % N) + 1) := one_le_pow₀ (by norm_num)
    positivity
  · positivity
  · exact le_rfl
  · positivity
  · exact le_rfl

private theorem sum_neg_one_mod_two (M : ℕ) :
    ∑ n ∈ Finset.range M, (-1 : ℝ) ^ (n % 2) = if M % 2 = 0 then 0 else 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have hmod : M % 2 < 2 := Nat.mod_lt _ (by omega)
    interval_cases h : M % 2
    · have h1 : (M + 1) % 2 = 1 := by omega
      simp [h1]
    · have h0 : (M + 1) % 2 = 0 := by omega
      simp [h0]

private theorem trimmedGramBlock_symm (N : ℕ) (u v : Fin (2 * N)) :
    trimmedGramBlock N u v = trimmedGramBlock N v u := by
  rw [trimmedGramBlock_def, trimmedGramBlock_def]; dsimp only
  by_cases hu : u.val < N <;> by_cases hv : v.val < N
  · simp [hu, hv, Nat.min_comm]
  · simp [hu, hv, Nat.not_le.mpr hu, Nat.not_lt.mp hv]
  · simp [hu, hv, Nat.not_lt.mp hu, Nat.not_le.mpr hv]
  · simp [hu, hv, Nat.not_lt.mp hu, Nat.not_lt.mp hv, Nat.min_comm]

private theorem gram_trimmedTwoBranchMatrix_lr (N : ℕ) (hN : 1 ≤ N) (j k : Fin (2 ^ N))
    (hj : j.val < 2 ^ (N - 1)) (hge_k : 2 ^ (N - 1) ≤ k.val) :
    (∑ n : Fin (2 ^ N), trimmedTwoBranchMatrix N hN n j * trimmedTwoBranchMatrix N hN n k) =
      trimmedGramBlock N (branchClass N hN j) (branchClass N hN k) := by
  have hju : (branchClass N hN j).val < N := by
    have := (branchLevel N hN j).isLt; simp [branchClass_def, hj, this]
  have hja : (branchClass N hN j).val % N = (branchLevel N hN j).val := by
    have := (branchLevel N hN j).isLt; simp [branchClass_def, hj, Nat.mod_eq_of_lt this]
  have hku : N ≤ (branchClass N hN k).val := by
    simp [branchClass_def, Nat.not_lt.mpr hge_k]
  have hkb : (branchClass N hN k).val % N = (branchLevel N hN k).val := by
    have := (branchLevel N hN k).isLt
    simp [branchClass_def, Nat.not_lt.mpr hge_k, Nat.add_mod_left, Nat.mod_eq_of_lt this]
  rw [trimmedGramBlock_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨hju, hku⟩, hja, hkb]
  let a := (branchLevel N hN j).val
  let b := (branchLevel N hN k).val
  let M := min (2 ^ (a + 1)) (2 ^ (b + 1) - 1)
  have haN : a + 1 ≤ N := by have := (branchLevel N hN j).isLt; omega
  have hMN : M ≤ 2 ^ N := le_trans (min_le_left _ _) (Nat.pow_le_pow_right (by omega) haN)
  simp_rw [trimmedTwoBranchMatrix_left_entry hN _ j hj,
    trimmedTwoBranchMatrix_right_entry hN _ k hge_k]
  rw [Fin.sum_univ_eq_sum_range (fun n ↦
      (if n < 2 ^ (a + 1) then ((2 : ℝ) ^ N)⁻¹.sqrt else 0) *
      (if n < 2 ^ (b + 1) - 1 then ((2 : ℝ) ^ N)⁻¹.sqrt * (-1 : ℝ) ^ (n % 2) else 0)),
    ← Finset.sum_subset (Finset.range_mono hMN)]
  · have hterm : ∀ n ∈ Finset.range M,
        (if n < 2 ^ (a + 1) then ((2 : ℝ) ^ N)⁻¹.sqrt else 0) *
        (if n < 2 ^ (b + 1) - 1 then ((2 : ℝ) ^ N)⁻¹.sqrt * (-1 : ℝ) ^ (n % 2) else 0) =
        ((2 : ℝ) ^ N)⁻¹ * (-1 : ℝ) ^ (n % 2) := by
      intro n hn; rw [Finset.mem_range] at hn
      rw [ite_eq_left (lt_of_lt_of_le hn (min_le_left _ _)),
        ite_eq_left (lt_of_lt_of_le hn (min_le_right _ _)),
        ← mul_assoc, Real.mul_self_sqrt (by positivity)]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_neg_one_mod_two]
    by_cases hba : b ≤ a
    · have hle : 2 ^ (b + 1) - 1 ≤ 2 ^ (a + 1) :=
        le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by omega) (by omega))
      have hM_eq : M = 2 ^ (b + 1) - 1 := min_eq_right hle
      have hpos : 0 < 2 ^ (b + 1) := Nat.two_pow_pos _
      have heven : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
      have hodd : ¬ (M % 2 = 0) := by omega
      rw [ite_eq_left hba, ite_eq_right hodd, mul_one]
    · have hle : 2 ^ (a + 1) ≤ 2 ^ (b + 1) - 1 := by
        have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        have h3 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
        omega
      have hM_eq : M = 2 ^ (a + 1) := min_eq_left hle
      have heven : M % 2 = 0 := by rw [hM_eq, pow_succ']; omega
      rw [ite_eq_right hba, ite_eq_left heven, mul_zero]
  · intro n _ hnm; rw [Finset.mem_range, not_lt] at hnm
    by_cases hlt : n < 2 ^ (a + 1)
    · have hnot : ¬ (n < 2 ^ (b + 1) - 1) := by omega
      rw [ite_eq_right hnot, mul_zero]
    · rw [ite_eq_right hlt, zero_mul]

/-- Exact entrywise formula for the Gram matrix `(B_{N-1, N-1}^{trim})ᵀ * B_{N-1, N-1}^{trim}`. -/
theorem gram_trimmedTwoBranchMatrix_apply (N : ℕ) (hN : 1 ≤ N) (j k : Fin (2 ^ N)) :
    ((trimmedTwoBranchMatrix N hN)ᵀ * trimmedTwoBranchMatrix N hN) j k =
      trimmedGramBlock N (branchClass N hN j) (branchClass N hN k) := by
  have hclass_left : ∀ i : Fin (2 ^ N), i.val < 2 ^ (N - 1) →
      (branchClass N hN i).val < N ∧ (branchClass N hN i).val % N = (branchLevel N hN i).val := by
    intro i hi; have hlt := (branchLevel N hN i).isLt
    simp only [branchClass_def, hi, ↓reduceIte, Nat.mod_eq_of_lt hlt, hlt, and_self]
  have hclass_right : ∀ i : Fin (2 ^ N), 2 ^ (N - 1) ≤ i.val →
      N ≤ (branchClass N hN i).val ∧ (branchClass N hN i).val % N = (branchLevel N hN i).val := by
    intro i hi; have hlt := (branchLevel N hN i).isLt
    simp only [branchClass_def, Nat.not_lt.mpr hi, ↓reduceIte, Nat.add_mod_left,
      Nat.mod_eq_of_lt hlt, le_add_iff_nonneg_right, zero_le, and_self]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  by_cases hj : j.val < 2 ^ (N - 1) <;> by_cases hk : k.val < 2 ^ (N - 1)
  · obtain ⟨hju, hja⟩ := hclass_left j hj
    obtain ⟨hku, hkb⟩ := hclass_left k hk
    rw [trimmedGramBlock_def, ite_eq_left ⟨hju, hku⟩, hja, hkb]
    let m := min (branchLevel N hN j).val (branchLevel N hN k).val
    have hmN : m + 1 ≤ N := by have := (branchLevel N hN j).isLt; omega
    have hpow_le : 2 ^ (m + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) hmN
    simp_rw [trimmedTwoBranchMatrix_left_entry hN _ j hj,
      trimmedTwoBranchMatrix_left_entry hN _ k hk]
    rw [Fin.sum_univ_eq_sum_range (fun n ↦
        (if n < 2 ^ ((branchLevel N hN j).val + 1) then ((2 : ℝ) ^ N)⁻¹.sqrt else 0) *
        (if n < 2 ^ ((branchLevel N hN k).val + 1) then ((2 : ℝ) ^ N)⁻¹.sqrt else 0)),
      ← Finset.sum_subset (Finset.range_mono hpow_le)]
    · have hterm : ∀ n ∈ Finset.range (2 ^ (m + 1)),
          (if n < 2 ^ ((branchLevel N hN j).val + 1) then ((2 : ℝ) ^ N)⁻¹.sqrt else 0) *
          (if n < 2 ^ ((branchLevel N hN k).val + 1) then ((2 : ℝ) ^ N)⁻¹.sqrt else 0) =
          ((2 : ℝ) ^ N)⁻¹ := by
        intro n hn; rw [Finset.mem_range] at hn
        have h1 : n < 2 ^ ((branchLevel N hN j).val + 1) :=
          lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega))
        have h2 : n < 2 ^ ((branchLevel N hN k).val + 1) :=
          lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega))
        rw [ite_eq_left h1, ite_eq_left h2, Real.mul_self_sqrt (by positivity)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
    · intro n _ hnm; rw [Finset.mem_range, not_lt] at hnm
      by_cases hle : (branchLevel N hN j).val ≤ (branchLevel N hN k).val
      · have hm_eq : m = (branchLevel N hN j).val := min_eq_left hle
        rw [hm_eq] at hnm; rw [ite_eq_right (Nat.not_lt.mpr hnm), zero_mul]
      · have hm_eq : m = (branchLevel N hN k).val := min_eq_right (by omega)
        rw [hm_eq] at hnm; rw [ite_eq_right (Nat.not_lt.mpr hnm), mul_zero]
  · exact gram_trimmedTwoBranchMatrix_lr N hN j k hj (Nat.not_lt.mp hk)
  · rw [trimmedGramBlock_symm, ← gram_trimmedTwoBranchMatrix_lr N hN k j hk (Nat.not_lt.mp hj)]
    exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  · have hge_j : 2 ^ (N - 1) ≤ j.val := Nat.not_lt.mp hj
    have hge_k : 2 ^ (N - 1) ≤ k.val := Nat.not_lt.mp hk
    obtain ⟨hju, hja⟩ := hclass_right j hge_j
    obtain ⟨hku, hkb⟩ := hclass_right k hge_k
    rw [trimmedGramBlock_def, ite_eq_right (by omega), ite_eq_left ⟨hju, hku⟩, hja, hkb]
    let m := min (branchLevel N hN j).val (branchLevel N hN k).val
    have hmN : m + 1 ≤ N := by have := (branchLevel N hN j).isLt; omega
    have hpow_le : 2 ^ (m + 1) - 1 ≤ 2 ^ N :=
      le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by omega) hmN)
    simp_rw [trimmedTwoBranchMatrix_right_entry hN _ j hge_j,
      trimmedTwoBranchMatrix_right_entry hN _ k hge_k]
    rw [Fin.sum_univ_eq_sum_range (fun n ↦
        (if n < 2 ^ ((branchLevel N hN j).val + 1) - 1 then
          ((2 : ℝ) ^ N)⁻¹.sqrt * (-1 : ℝ) ^ (n % 2) else 0) *
        (if n < 2 ^ ((branchLevel N hN k).val + 1) - 1 then
          ((2 : ℝ) ^ N)⁻¹.sqrt * (-1 : ℝ) ^ (n % 2) else 0)),
      ← Finset.sum_subset (Finset.range_mono hpow_le)]
    · have hterm : ∀ n ∈ Finset.range (2 ^ (m + 1) - 1),
          (if n < 2 ^ ((branchLevel N hN j).val + 1) - 1 then
            ((2 : ℝ) ^ N)⁻¹.sqrt * (-1 : ℝ) ^ (n % 2) else 0) *
          (if n < 2 ^ ((branchLevel N hN k).val + 1) - 1 then
            ((2 : ℝ) ^ N)⁻¹.sqrt * (-1 : ℝ) ^ (n % 2) else 0) =
          ((2 : ℝ) ^ N)⁻¹ := by
        intro n hn; rw [Finset.mem_range] at hn
        have h1 : n < 2 ^ ((branchLevel N hN j).val + 1) - 1 := by
          have : 2 ^ (m + 1) ≤ 2 ^ ((branchLevel N hN j).val + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have h2 : n < 2 ^ ((branchLevel N hN k).val + 1) - 1 := by
          have : 2 ^ (m + 1) ≤ 2 ^ ((branchLevel N hN k).val + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [ite_eq_left h1, ite_eq_left h2]
        have hsq := inv_two_pow_sqrt_sq N; rw [sq] at hsq
        have hsign : (-1 : ℝ) ^ (n % 2) * (-1 : ℝ) ^ (n % 2) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; simp
        calc ((2 : ℝ) ^ N)⁻¹.sqrt * (-1 : ℝ) ^ (n % 2) *
              (((2 : ℝ) ^ N)⁻¹.sqrt * (-1 : ℝ) ^ (n % 2))
            = (((2 : ℝ) ^ N)⁻¹.sqrt * ((2 : ℝ) ^ N)⁻¹.sqrt) *
                ((-1 : ℝ) ^ (n % 2) * (-1 : ℝ) ^ (n % 2)) := by ring
          _ = ((2 : ℝ) ^ N)⁻¹ := by rw [hsq, hsign, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]
    · intro n _ hnm; rw [Finset.mem_range, not_lt] at hnm
      by_cases hle : (branchLevel N hN j).val ≤ (branchLevel N hN k).val
      · have hm_eq : m = (branchLevel N hN j).val := min_eq_left hle
        rw [hm_eq] at hnm; rw [ite_eq_right (Nat.not_lt.mpr hnm), zero_mul]
      · have hm_eq : m = (branchLevel N hN k).val := min_eq_right (by omega)
        rw [hm_eq] at hnm; rw [ite_eq_right (Nat.not_lt.mpr hnm), mul_zero]

/-- The `(2N) × (2N)` weighted level Gram matrix of `trimmedTwoBranchMatrix N hN`. -/
noncomputable def trimmedLevelMatrix (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.of fun u v ↦ (trimmedLevelWeight N v : ℝ) * trimmedGramBlock N u v

/-- Unfolding lemma for `trimmedLevelMatrix`. -/
theorem trimmedLevelMatrix_def (N : ℕ) :
    trimmedLevelMatrix N =
      Matrix.of fun u v ↦ (trimmedLevelWeight N v : ℝ) * trimmedGramBlock N u v := by
  rw [trimmedLevelMatrix]

/-- Entrywise evaluation of `trimmedLevelMatrix`. -/
@[simp, grind =]
theorem trimmedLevelMatrix_apply (N : ℕ) (u v : Fin (2 * N)) :
    trimmedLevelMatrix N u v = (trimmedLevelWeight N v : ℝ) * trimmedGramBlock N u v := by
  rw [trimmedLevelMatrix, Matrix.of_apply]

private theorem card_fiber_branchClass (N : ℕ) (hN : 1 ≤ N) (u : Fin (2 * N)) :
    (Finset.univ.filter fun j : Fin (2 ^ N) ↦ branchClass N hN j = u).card =
      trimmedLevelWeight N u := by
  let s : Fin ((N - 1) + 1) := ⟨u.val % N, by have := Nat.mod_lt u.val hN; omega⟩
  rw [trimmedLevelWeight_def, ← card_filter_standardTruncatedExp_eq s]
  by_cases hu : u.val < N
  · have hlt_of : ∀ j : Fin (2 ^ N), branchClass N hN j = u → j.val < 2 ^ (N - 1) := by
      intro j hj; by_contra hge
      have hval := congrArg Fin.val hj
      rw [branchClass_def, ite_eq_right hge] at hval; dsimp only at hval; omega
    refine Finset.card_bij
      (fun j hj ↦ ⟨j.val, hlt_of j (Finset.mem_filter.mp hj).2⟩)
      (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (2 ^ (N - 1)) → ℕ) h))
      (fun j₀ hj₀ ↦ ?_)
    · rw [Finset.mem_filter] at hj ⊢
      have hj_lt := hlt_of j hj.2
      refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
      have hval := congrArg Fin.val hj.2
      rw [branchClass_def, ite_eq_left hj_lt] at hval; dsimp only at hval
      rw [branchLevel_def, dite_eq_left hj_lt] at hval; dsimp only at hval
      simp only [s, Nat.mod_eq_of_lt hu]; exact hval
    · rw [Finset.mem_filter] at hj₀
      have hj_lt : j₀.val < 2 ^ (N - 1) := j₀.isLt
      have hj_N : j₀.val < 2 ^ N :=
        lt_of_lt_of_le hj_lt (Nat.pow_le_pow_right (by omega) (by omega))
      refine ⟨⟨j₀.val, hj_N⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩, rfl⟩
      have hval := congrArg Fin.val hj₀.2; simp only [s] at hval
      rw [branchClass_def, ite_eq_left hj_lt]; dsimp only
      rw [branchLevel_def, dite_eq_left hj_lt]; dsimp only
      rw [hval, Nat.mod_eq_of_lt hu]
  · have hu_ge : N ≤ u.val := Nat.not_lt.mp hu
    have humod : u.val % N = u.val - N := by
      rw [Nat.mod_eq_sub_mod hu_ge, Nat.mod_eq_of_lt (by have := u.isLt; omega)]
    have hge_of : ∀ j : Fin (2 ^ N), branchClass N hN j = u → 2 ^ (N - 1) ≤ j.val := by
      intro j hj; by_contra hlt
      have hval := congrArg Fin.val hj
      rw [branchClass_def, ite_eq_left (Nat.not_le.mp hlt)] at hval; dsimp only at hval
      have := (branchLevel N hN j).isLt; omega
    refine Finset.card_bij
      (fun j hj ↦ ⟨j.val - 2 ^ (N - 1),
        sub_two_pow_lt_two_pow hN (hge_of j (Finset.mem_filter.mp hj).2) j.isLt⟩)
      (fun j hj ↦ ?_)
      (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun j₀ hj₀ ↦ ?_)
    · rw [Finset.mem_filter] at hj ⊢
      have hge := hge_of j hj.2
      refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
      have hval := congrArg Fin.val hj.2
      rw [branchClass_def, ite_eq_right (Nat.not_lt.mpr hge)] at hval; dsimp only at hval
      rw [branchLevel_def, dite_eq_right (Nat.not_lt.mpr hge)] at hval; dsimp only at hval
      simp only [s, humod] at hval ⊢; omega
    · have hv := congrArg (Fin.val : Fin (2 ^ (N - 1)) → ℕ) h; dsimp only at hv
      have hge₁ := hge_of j₁ (Finset.mem_filter.mp hj₁).2
      have hge₂ := hge_of j₂ (Finset.mem_filter.mp hj₂).2
      exact Fin.ext (by omega)
    · rw [Finset.mem_filter] at hj₀
      have hpow : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
        (conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]); ring
      have hj_N : 2 ^ (N - 1) + j₀.val < 2 ^ N := by have := j₀.isLt; omega
      have hge : 2 ^ (N - 1) ≤ 2 ^ (N - 1) + j₀.val := by omega
      refine ⟨⟨2 ^ (N - 1) + j₀.val, hj_N⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩, ?_⟩
      · have hval := congrArg Fin.val hj₀.2; simp only [s] at hval
        rw [branchClass_def, ite_eq_right (Nat.not_lt.mpr hge)]; dsimp only
        rw [branchLevel_def, dite_eq_right (Nat.not_lt.mpr hge)]; dsimp only
        have hsub : (⟨2 ^ (N - 1) + j₀.val - 2 ^ (N - 1),
            sub_two_pow_lt_two_pow hN hge hj_N⟩ : Fin (2 ^ (N - 1))) = j₀ :=
          Fin.ext (by dsimp only; omega)
        rw [hsub, hval, humod]; have := u.isLt; omega
      · ext; dsimp only; omega

/-- Action of the Gram matrix `(B_{N-1, N-1}^{trim})ᵀ * B_{N-1, N-1}^{trim}` on a level-constant
vector `k ↦ v (branchClass N hN k)` reduces to the `(2N) × (2N)` matrix product
`trimmedLevelMatrix N *ᵥ v`. -/
theorem gram_trimmedTwoBranchMatrix_mulVec_lift (N : ℕ) (hN : 1 ≤ N)
    (v : Fin (2 * N) → ℝ) (j : Fin (2 ^ N)) :
    (((trimmedTwoBranchMatrix N hN)ᵀ * trimmedTwoBranchMatrix N hN) *ᵥ
        fun k ↦ v (branchClass N hN k)) j =
      (trimmedLevelMatrix N *ᵥ v) (branchClass N hN j) := by
  simp only [Matrix.mulVec, dotProduct, gram_trimmedTwoBranchMatrix_apply,
    trimmedLevelMatrix_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (g := branchClass N hN) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin (2 ^ N) ↦ branchClass N hN k = u),
      trimmedGramBlock N (branchClass N hN j) (branchClass N hN k) * v (branchClass N hN k) =
      trimmedGramBlock N (branchClass N hN j) u * v u := fun k hk ↦ by
    rw [(Finset.mem_filter.mp hk).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_fiber_branchClass N hN u,
    nsmul_eq_mul]
  ring

private theorem isSymm_gram_trimmedTwoBranchMatrix (N : ℕ) (hN : 1 ≤ N) :
    (((trimmedTwoBranchMatrix N hN)ᵀ * trimmedTwoBranchMatrix N hN)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private theorem gram_trimmedTwoBranchMatrix_nonneg (N : ℕ) (hN : 1 ≤ N) (j k : Fin (2 ^ N)) :
    0 ≤ ((trimmedTwoBranchMatrix N hN)ᵀ * trimmedTwoBranchMatrix N hN) j k := by
  rw [gram_trimmedTwoBranchMatrix_apply]; exact trimmedGramBlock_nonneg N _ _

private theorem opNorm_trimmedTwoBranchMatrix_lt_of_cert (N : ℕ) (hN : 1 ≤ N)
    (v : Fin (2 * N) → ℝ) (hv : ∀ u, 0 < v u) {R : ℝ} (hR : 0 ≤ R)
    (hcert : ∀ u, (trimmedLevelMatrix N *ᵥ v) u < R ^ 2 * v u) :
    ‖trimmedTwoBranchMatrix N hN‖ < R := by
  have hG_lt : ‖(trimmedTwoBranchMatrix N hN)ᵀ * trimmedTwoBranchMatrix N hN‖ < R ^ 2 := by
    refine opNorm_lt_of_mulVec_lt_of_isSymm_nonneg (Nat.two_pow_pos N)
      (isSymm_gram_trimmedTwoBranchMatrix N hN) (gram_trimmedTwoBranchMatrix_nonneg N hN)
      (fun j ↦ hv (branchClass N hN j)) fun j ↦ ?_
    rw [gram_trimmedTwoBranchMatrix_mulVec_lift]; exact hcert (branchClass N hN j)
  have hsq := Matrix.l2_opNorm_conjTranspose_mul_self (trimmedTwoBranchMatrix N hN)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hsq; rw [hsq] at hG_lt
  nlinarith [norm_nonneg (trimmedTwoBranchMatrix N hN)]

private theorem gt_opNorm_trimmedTwoBranchMatrix_of_cert (N : ℕ) (hN : 1 ≤ N)
    (v : Fin (2 * N) → ℝ) (hv : ∀ u, 0 < v u) {r : ℝ}
    (hcert : ∀ u, r ^ 2 * v u ≤ (trimmedLevelMatrix N *ᵥ v) u) :
    r ≤ ‖trimmedTwoBranchMatrix N hN‖ := by
  have hG_ge : r ^ 2 ≤ ‖(trimmedTwoBranchMatrix N hN)ᵀ * trimmedTwoBranchMatrix N hN‖ := by
    refine le_opNorm_of_le_mulVec (v := fun j ↦ v (branchClass N hN j))
      (fun h ↦ (hv (branchClass N hN ⟨0, Nat.two_pow_pos N⟩)).ne'
        (congrFun h ⟨0, Nat.two_pow_pos N⟩))
      (fun j ↦ (hv (branchClass N hN j)).le) (sq_nonneg r) fun j ↦ ?_
    rw [gram_trimmedTwoBranchMatrix_mulVec_lift]; exact hcert (branchClass N hN j)
  have hsq := Matrix.l2_opNorm_conjTranspose_mul_self (trimmedTwoBranchMatrix N hN)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hsq; rw [hsq] at hG_ge
  nlinarith [norm_nonneg (trimmedTwoBranchMatrix N hN)]

private def levelWeightInt (i : ℕ) : ℤ :=
  if i = 0 then 1 else ((2 ^ (i - 1) : ℕ) : ℤ)

private theorem cast_levelWeightInt (i : ℕ) : (levelWeightInt i : ℝ) = (levelWeight i : ℝ) := by
  unfold levelWeightInt; rw [levelWeight_def]; split_ifs <;> push_cast <;> rfl

private def trimmedGramBlockInt (N : ℕ) (u v : Fin (2 * N)) : ℤ :=
  let a := u.val % N
  let b := v.val % N
  if u.val < N ∧ v.val < N then ((2 ^ (min a b + 1) : ℕ) : ℤ)
  else if N ≤ u.val ∧ N ≤ v.val then ((2 ^ (min a b + 1) : ℕ) : ℤ) - 1
  else if u.val < N ∧ N ≤ v.val then if b ≤ a then 1 else 0
  else if a ≤ b then 1 else 0

private theorem cast_trimmedGramBlockInt (N : ℕ) (u v : Fin (2 * N)) :
    (trimmedGramBlockInt N u v : ℝ) = ((2 : ℝ) ^ N) * trimmedGramBlock N u v := by
  unfold trimmedGramBlockInt; rw [trimmedGramBlock_def]; dsimp only
  have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
  split_ifs <;> push_cast <;> field_simp <;> ring

private def trimmedLevelMatrixInt (N : ℕ) (u v : Fin (2 * N)) : ℤ :=
  levelWeightInt (N - 1 - v.val % N) * trimmedGramBlockInt N u v

private def dotInt : {m : ℕ} → (Fin m → ℤ) → (Fin m → ℤ) → ℤ
  | 0, _, _ => 0
  | _ + 1, a, b => a 0 * b 0 + dotInt (fun i ↦ a i.succ) (fun i ↦ b i.succ)

private theorem sum_eq_dotInt : ∀ {m : ℕ} (a b : Fin m → ℤ), ∑ x : Fin m, a x * b x = dotInt a b
  | 0, _, _ => by simp [dotInt]
  | _ + 1, a, b => by rw [Fin.sum_univ_succ, dotInt, sum_eq_dotInt]

private theorem trimmedLevelMatrix_mulVec_cast (N : ℕ) (v : Fin (2 * N) → ℤ) (u : Fin (2 * N)) :
    (trimmedLevelMatrix N *ᵥ fun x ↦ (v x : ℝ)) u =
      ((dotInt (trimmedLevelMatrixInt N u) v : ℤ) : ℝ) * ((2 : ℝ) ^ N)⁻¹ := by
  rw [← sum_eq_dotInt]
  simp only [Matrix.mulVec, dotProduct, trimmedLevelMatrix_apply, trimmedLevelWeight_def,
    trimmedLevelMatrixInt, Int.cast_sum, Int.cast_mul, cast_levelWeightInt,
    cast_trimmedGramBlockInt, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp

private def certTrimVec4 : Fin 8 → ℤ := ![282, 477, 719, 1000, 190, 223, 275, 343]

/-- Certified upper bound `‖B_{3, 3}^{trim}‖ < 1.363`. -/
theorem opNorm_trimmedTwoBranchMatrix_four_lt :
    ‖trimmedTwoBranchMatrix 4 (by omega)‖ < (1363 : ℝ) / 1000 := by
  have hv_pos : ∀ u : Fin 8, 0 < certTrimVec4 u := by decide
  have hcert : ∀ u : Fin 8,
      1000 ^ 2 * dotInt (trimmedLevelMatrixInt 4 u) certTrimVec4 <
        16 * 1363 ^ 2 * certTrimVec4 u := by decide
  refine opNorm_trimmedTwoBranchMatrix_lt_of_cert 4 (by omega) (fun u ↦ (certTrimVec4 u : ℝ))
    (fun u ↦ Int.cast_pos.mpr (hv_pos u)) (by norm_num) fun u ↦ ?_
  rw [trimmedLevelMatrix_mulVec_cast]; have hq := Int.cast_lt (R := ℝ).mpr (hcert u)
  push_cast at hq; linarith

/-- At `N = 4`, `‖B_{3, 3}^{trim}‖ < 1.363 < 1.365 < ‖M_4‖`. -/
theorem opNorm_trimmedTwoBranchMatrix_four_lt_levelMatrix_four :
    ‖trimmedTwoBranchMatrix 4 (by omega)‖ < ‖levelMatrix 4‖ := by
  linarith [opNorm_trimmedTwoBranchMatrix_four_lt, opNorm_levelMatrix_four_gt]

/-- At `N = 4`, `‖B_{3, 3}^{trim}‖ < ‖W_4^{opt}‖`. -/
theorem opNorm_trimmedTwoBranchMatrix_four_lt_standardTruncatedWH_four :
    ‖trimmedTwoBranchMatrix 4 (by omega)‖ < ‖standardTruncatedWH 4‖ := by
  rw [opNorm_standardTruncatedWH_eq_opNorm_levelMatrix]
  exact opNorm_trimmedTwoBranchMatrix_four_lt_levelMatrix_four

private def certTrimVec7 : Fin 14 → ℤ :=
  ![9643, 16781, 26580, 39670, 56465, 76891, 100000,
    6487, 7965, 10340, 13879, 18723, 24841, 31899]

/-- Certified lower bound `1.4744 < ‖B_{6, 6}^{trim}‖`. -/
theorem opNorm_trimmedTwoBranchMatrix_seven_gt :
    (14744 : ℝ) / 10000 < ‖trimmedTwoBranchMatrix 7 (by omega)‖ := by
  suffices h : (14745 : ℝ) / 10000 ≤ ‖trimmedTwoBranchMatrix 7 (by omega)‖ by linarith
  have hv_pos : ∀ u : Fin 14, 0 < certTrimVec7 u := by decide
  have hcert : ∀ u : Fin 14, 128 * 14745 ^ 2 * certTrimVec7 u ≤
      10000 ^ 2 * dotInt (trimmedLevelMatrixInt 7 u) certTrimVec7 := by decide
  refine gt_opNorm_trimmedTwoBranchMatrix_of_cert 7 (by omega) (fun u ↦ (certTrimVec7 u : ℝ))
    (fun u ↦ Int.cast_pos.mpr (hv_pos u)) fun u ↦ ?_
  rw [trimmedLevelMatrix_mulVec_cast]; have hq := Int.cast_le (R := ℝ).mpr (hcert u)
  push_cast at hq; linarith

/-- Certified upper bound `‖B_{6, 6}^{trim}‖ < 1.4749`. -/
theorem opNorm_trimmedTwoBranchMatrix_seven_lt :
    ‖trimmedTwoBranchMatrix 7 (by omega)‖ < (14749 : ℝ) / 10000 := by
  have hv_pos : ∀ u : Fin 14, 0 < certTrimVec7 u := by decide
  have hcert : ∀ u : Fin 14, 10000 ^ 2 * dotInt (trimmedLevelMatrixInt 7 u) certTrimVec7 <
      128 * 14749 ^ 2 * certTrimVec7 u := by decide
  refine opNorm_trimmedTwoBranchMatrix_lt_of_cert 7 (by omega) (fun u ↦ (certTrimVec7 u : ℝ))
    (fun u ↦ Int.cast_pos.mpr (hv_pos u)) (by norm_num) fun u ↦ ?_
  rw [trimmedLevelMatrix_mulVec_cast]; have hq := Int.cast_lt (R := ℝ).mpr (hcert u)
  push_cast at hq; linarith

/-- At `N = 7`, `‖M_7‖ < 1.4741 < 1.4744 < ‖B_{6, 6}^{trim}‖`. -/
theorem opNorm_levelMatrix_seven_lt_trimmedTwoBranchMatrix_seven :
    ‖levelMatrix 7‖ < ‖trimmedTwoBranchMatrix 7 (by omega)‖ := by
  linarith [opNorm_levelMatrix_seven_lt, opNorm_trimmedTwoBranchMatrix_seven_gt]

/-- At `N = 7`, `‖W_7^{opt}‖ < ‖B_{6, 6}^{trim}‖`. -/
theorem opNorm_standardTruncatedWH_seven_lt_trimmedTwoBranchMatrix_seven :
    ‖standardTruncatedWH 7‖ < ‖trimmedTwoBranchMatrix 7 (by omega)‖ := by
  rw [opNorm_standardTruncatedWH_eq_opNorm_levelMatrix]
  exact opNorm_levelMatrix_seven_lt_trimmedTwoBranchMatrix_seven

/-- Comparison between `N = 7` and `N + 1 = 8`:
`‖B_{6, 6}^{trim}‖ < 1.4749 < 1.497 < ‖M_8‖`. -/
theorem opNorm_trimmedTwoBranchMatrix_seven_lt_levelMatrix_eight :
    ‖trimmedTwoBranchMatrix 7 (by omega)‖ < ‖levelMatrix 8‖ := by
  linarith [opNorm_trimmedTwoBranchMatrix_seven_lt, opNorm_levelMatrix_eight_gt]

/-- Comparison between `N = 7` and `N + 1 = 8` for `W_8^{opt}`:
`‖B_{6, 6}^{trim}‖ < ‖W_8^{opt}‖`. -/
theorem opNorm_trimmedTwoBranchMatrix_seven_lt_standardTruncatedWH_eight :
    ‖trimmedTwoBranchMatrix 7 (by omega)‖ < ‖standardTruncatedWH 8‖ := by
  rw [opNorm_standardTruncatedWH_eq_opNorm_levelMatrix]
  exact opNorm_trimmedTwoBranchMatrix_seven_lt_levelMatrix_eight

end Papers.arxiv_2602_17627
