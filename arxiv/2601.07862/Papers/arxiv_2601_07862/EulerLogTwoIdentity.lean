module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Calderon, Nikita Kalinin, "Weighted
   error-sum identities for periodic continued fractions and their generalizations",
   arXiv:2601.07862 (v2), https://arxiv.org/abs/2601.07862. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07862.EulerContinuedFractions

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Faster Weighted Error-Sum Identity for log 2

Formalization of Subsection 4.3 ("A faster identity for `log 2`", lines 1275–1386) of Kevin
Calderon and Nikita Kalinin, *Weighted error-sum identities for periodic continued fractions and
their generalizations* (`FQtemplate25g.tex`, `arXiv:2601.07862v2`,
updated `2026-08-03`), building on the arbitrary-field generalized continued fraction API in
`Papers.arxiv_2601_07862.EulerContinuedFractions`.

## Main declarations

- **Series terms and Euler continued fraction coefficients**:
  `Papers.arxiv_2601_07862.logTwoFastTerm`,
  `Papers.arxiv_2601_07862.logTwoFastTerm_def`,
  `Papers.arxiv_2601_07862.logTwoFastTerm_pos`,
  `Papers.arxiv_2601_07862.hasSum_logTwoFastTerm`,
  `Papers.arxiv_2601_07862.logTwoFastCoeffA`,
  `Papers.arxiv_2601_07862.logTwoFastCoeffB`,
  `Papers.arxiv_2601_07862.logTwoFastCoeffA_eq`,
  `Papers.arxiv_2601_07862.logTwoFastCoeffB_two_eq`,
  `Papers.arxiv_2601_07862.logTwoFastCoeffB_eq`.
- **Continuants, convergents, and errors**:
  `Papers.arxiv_2601_07862.logTwoFast_gcfDen_eq`,
  `Papers.arxiv_2601_07862.logTwoFast_convs_eq`,
  `Papers.arxiv_2601_07862.logTwoFast_partNumProd_eq`,
  `Papers.arxiv_2601_07862.logTwoFast_gcfErr_eq`.
- **Faster quadratic error-sum identities for `log 2`**:
  `Papers.arxiv_2601_07862.hasSum_log_two_faster_remainder`,
  `Papers.arxiv_2601_07862.log_two_eq_faster_remainder_tsum`,
  `Papers.arxiv_2601_07862.logTwoFastTail`,
  `Papers.arxiv_2601_07862.logTwoFastTail_def`,
  `Papers.arxiv_2601_07862.logTwoFastTail_eq_two_pow_mul_remainder`,
  `Papers.arxiv_2601_07862.hasSum_log_two_faster_tail`,
  `Papers.arxiv_2601_07862.log_two_eq_faster_tail_tsum`.

## Source correspondence

Corresponds to `FQtemplate25g.tex` (`arXiv:2601.07862v2`,
updated `2026-08-03`), Subsection 4.3 (`lines 1275–1386`):
- `lines 1279–1284`: `Papers.arxiv_2601_07862.logTwoFastTerm`,
  `Papers.arxiv_2601_07862.hasSum_logTwoFastTerm`;
- `lines 1291–1309`: `Papers.arxiv_2601_07862.logTwoFastCoeffA`,
  `Papers.arxiv_2601_07862.logTwoFastCoeffB`,
  `Papers.arxiv_2601_07862.logTwoFastCoeffA_eq`,
  `Papers.arxiv_2601_07862.logTwoFastCoeffB_two_eq`,
  `Papers.arxiv_2601_07862.logTwoFastCoeffB_eq`;
- `lines 1317–1334`: `Papers.arxiv_2601_07862.logTwoFast_gcfDen_eq`,
  `Papers.arxiv_2601_07862.logTwoFast_convs_eq`,
  `Papers.arxiv_2601_07862.logTwoFast_partNumProd_eq`,
  `Papers.arxiv_2601_07862.logTwoFast_gcfErr_eq`;
- `lines 1335–1367`: `Papers.arxiv_2601_07862.hasSum_log_two_faster_remainder`,
  `Papers.arxiv_2601_07862.log_two_eq_faster_remainder_tsum`;
- `lines 1369–1386`: `Papers.arxiv_2601_07862.logTwoFastTail`,
  `Papers.arxiv_2601_07862.logTwoFastTail_eq_two_pow_mul_remainder`,
  `Papers.arxiv_2601_07862.hasSum_log_two_faster_tail`,
  `Papers.arxiv_2601_07862.log_two_eq_faster_tail_tsum`.
-/

public section

namespace Papers.arxiv_2601_07862

open Filter Finset Nat
open scoped Topology

/-! ### Series Terms and Euler Continued Fraction Coefficients -/

/-- The `m`-th term `t_m = 1 / (m * 2^m)` for `m ≥ 1` (and `0` at `m = 0`) of the geometric
series expansion `log 2 = ∑_{m=1}^∞ 1 / (m * 2^m)`. -/
noncomputable def logTwoFastTerm (m : ℕ) : ℝ :=
  if m = 0 then 0 else 1 / ((m : ℝ) * 2 ^ m)

/-- Definitional unfolding for `logTwoFastTerm`. -/
theorem logTwoFastTerm_def (m : ℕ) :
    logTwoFastTerm m = if m = 0 then 0 else 1 / ((m : ℝ) * 2 ^ m) :=
  by rfl

@[simp]
theorem logTwoFastTerm_zero : logTwoFastTerm 0 = 0 := by
  simp [logTwoFastTerm_def]

@[simp]
theorem logTwoFastTerm_succ (m : ℕ) :
    logTwoFastTerm (m + 1) = 1 / (((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1)) := by
  simp [logTwoFastTerm_def]

/-- Positivity of `logTwoFastTerm m` for `m ≥ 1`. -/
theorem logTwoFastTerm_pos {m : ℕ} (hm : 1 ≤ m) : 0 < logTwoFastTerm m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [logTwoFastTerm_succ]
  positivity

private lemma logTwoFastTerm_ne_zero {m : ℕ} (hm : 1 ≤ m) : logTwoFastTerm m ≠ 0 :=
  (logTwoFastTerm_pos hm).ne'

/-- The series `∑_{m=0}^∞ 1 / ((m + 1) * 2^(m + 1))` sums to `Real.log 2`. -/
theorem hasSum_logTwoFastTerm :
    HasSum (fun m : ℕ ↦ logTwoFastTerm (m + 1)) (Real.log 2) := by
  have h12 : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hbase := Real.hasSum_pow_div_natCast h12
  have hlog : -Real.log (1 - 1 / 2 : ℝ) = Real.log 2 := by
    rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rw [hlog, ← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hbase
  have hzero : (1 / 2 : ℝ) ^ 0 / ((0 : ℕ) : ℝ) = 0 := by simp
  rw [hzero, sub_zero] at hbase
  refine hbase.congr_fun fun m ↦ ?_
  rw [logTwoFastTerm_succ, one_div_pow]
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow_ne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  field_simp

/-- Partial denominators of the Euler continued fraction for `∑_{m=1}^∞ t_m`:
`a_0 = 0`, `a_1 = 1`, and `a_n = t_{n-1} + t_n` for `n ≥ 2`. -/
noncomputable def logTwoFastCoeffA : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => logTwoFastTerm (n + 1) + logTwoFastTerm (n + 2)

/-- Partial numerators of the Euler continued fraction for `∑_{m=1}^∞ t_m`:
`b_0 = 0`, `b_1 = t_1`, `b_2 = -t_2`, and `b_n = -t_{n-2} * t_n` for `n ≥ 3`. -/
noncomputable def logTwoFastCoeffB : ℕ → ℝ
  | 0 => 0
  | 1 => logTwoFastTerm 1
  | 2 => -logTwoFastTerm 2
  | n + 3 => -(logTwoFastTerm (n + 1) * logTwoFastTerm (n + 3))

@[simp]
theorem logTwoFastCoeffA_zero : logTwoFastCoeffA 0 = 0 := by rfl

@[simp]
theorem logTwoFastCoeffA_one : logTwoFastCoeffA 1 = 1 := by rfl

@[simp]
theorem logTwoFastCoeffA_add_two (n : ℕ) :
    logTwoFastCoeffA (n + 2) = logTwoFastTerm (n + 1) + logTwoFastTerm (n + 2) :=
  by rfl

@[simp]
theorem logTwoFastCoeffB_zero : logTwoFastCoeffB 0 = 0 := by rfl

@[simp]
theorem logTwoFastCoeffB_one : logTwoFastCoeffB 1 = logTwoFastTerm 1 := by rfl

@[simp]
theorem logTwoFastCoeffB_two : logTwoFastCoeffB 2 = -logTwoFastTerm 2 := by rfl

@[simp]
theorem logTwoFastCoeffB_add_three (n : ℕ) :
    logTwoFastCoeffB (n + 3) = -(logTwoFastTerm (n + 1) * logTwoFastTerm (n + 3)) :=
  by rfl

/-- Closed form `a_n = (3n - 1) / (n (n - 1) 2^n)` for `n ≥ 2` (`FQtemplate25g.tex:1303`). -/
theorem logTwoFastCoeffA_eq {n : ℕ} (hn : 2 ≤ n) :
    logTwoFastCoeffA n =
      (3 * (n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1) * 2 ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [logTwoFastCoeffA_add_two, logTwoFastTerm_succ, logTwoFastTerm_succ]
  have hm1_ne : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hm2_ne : (((m + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hpow_ne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  rw [show m + 2 = (m + 1) + 1 by ring, pow_succ]
  push_cast
  field_simp
  ring

/-- Closed form `b_2 = -1 / 8` (`FQtemplate25g.tex:1307`). -/
theorem logTwoFastCoeffB_two_eq : logTwoFastCoeffB 2 = -1 / 8 := by
  rw [logTwoFastCoeffB_two, logTwoFastTerm_succ]
  norm_num

/-- Closed form `b_n = -1 / (n (n - 2) 2^(2n - 2))` for `n ≥ 3` (`FQtemplate25g.tex:1308`). -/
theorem logTwoFastCoeffB_eq {n : ℕ} (hn : 3 ≤ n) :
    logTwoFastCoeffB n =
      -1 / ((n : ℝ) * ((n : ℝ) - 2) * 2 ^ (2 * n - 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [logTwoFastCoeffB_add_three, logTwoFastTerm_succ, logTwoFastTerm_succ]
  have hexp : 2 * (m + 3) - 2 = (m + 1) + (m + 3) := by omega
  have hm_sub : ((m + 3 : ℕ) : ℝ) - 2 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, pow_add, hm_sub]
  have hm1_ne : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hm3_ne : (((m + 3 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hpow1 : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  have hpow3 : (2 : ℝ) ^ (m + 3) ≠ 0 := by positivity
  field_simp
  ring

private lemma logTwoFastCoeffB_ne_zero {k : ℕ} (hk : 1 ≤ k) : logTwoFastCoeffB k ≠ 0 := by
  rcases k with _ | _ | _ | m
  · omega
  · rw [logTwoFastCoeffB_one]
    exact logTwoFastTerm_ne_zero (by omega)
  · rw [logTwoFastCoeffB_two]
    exact neg_ne_zero.mpr (logTwoFastTerm_ne_zero (by omega))
  · rw [logTwoFastCoeffB_add_three]
    exact neg_ne_zero.mpr (mul_ne_zero (logTwoFastTerm_ne_zero (by omega))
      (logTwoFastTerm_ne_zero (by omega)))

/-! ### Continuants, Convergents, and Errors -/

/-- Convergent denominators satisfy `k_n = ∏_{j=1}^{n-1} t_j` for `n ≥ 1`
(`FQtemplate25g.tex:1321`). -/
theorem logTwoFast_gcfDen_eq {n : ℕ} (hn : 1 ≤ n) :
    gcfDenField logTwoFastCoeffA logTwoFastCoeffB n =
      ∏ j ∈ Finset.range (n - 1), logTwoFastTerm (j + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · rw [zero_add, gcfDenField_succ]
      simp
    · rw [show 1 + 1 = 2 by ring, gcfDenField_succ, gcfDenField_succ]
      simp
    · have hrec := gcfDenField_succ logTwoFastCoeffA logTwoFastCoeffB (k + 2)
      have hcast : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
      rw [hcast] at hrec
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      rw [show (k + 2) + 1 = (k + 3 : ℕ) by ring] at hrec ⊢
      rw [hrec, ih1, ih0, logTwoFastCoeffA_add_two, logTwoFastCoeffB_add_three,
        show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
        show k + 3 - 1 = k + 2 by omega,
        Finset.prod_range_succ _ (k + 1), Finset.prod_range_succ _ k]
      ring

private lemma logTwoFast_gcfDen_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < gcfDenField logTwoFastCoeffA logTwoFastCoeffB n := by
  rw [logTwoFast_gcfDen_eq hn]
  exact Finset.prod_pos fun j _ ↦ logTwoFastTerm_pos (by omega)

private lemma logTwoFast_gcfNum_eq (n : ℕ) :
    gcfNumField logTwoFastCoeffA logTwoFastCoeffB n =
      gcfDenField logTwoFastCoeffA logTwoFastCoeffB n *
        ∑ m ∈ Finset.range n, logTwoFastTerm (m + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · simp
    · rw [gcfNumField_succ, logTwoFast_gcfDen_eq (by omega)]
      simp
    · rw [gcfNumField_succ, gcfNumField_succ, logTwoFast_gcfDen_eq (by omega)]
      simp [Finset.sum_range_succ]
      ring
    · have hrec := gcfNumField_succ logTwoFastCoeffA logTwoFastCoeffB (k + 2)
      have hcast : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
      rw [hcast] at hrec
      have ih2 := ih (k + 2) (by omega)
      have ih1 := ih (k + 1) (by omega)
      have hk2 : gcfDenField logTwoFastCoeffA logTwoFastCoeffB (k + 2 : ℕ) =
          gcfDenField logTwoFastCoeffA logTwoFastCoeffB (k + 1 : ℕ) *
            logTwoFastTerm (k + 1) := by
        rw [logTwoFast_gcfDen_eq (by omega), logTwoFast_gcfDen_eq (by omega),
          show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
          Finset.prod_range_succ]
      have hk3 : gcfDenField logTwoFastCoeffA logTwoFastCoeffB (k + 3 : ℕ) =
          gcfDenField logTwoFastCoeffA logTwoFastCoeffB (k + 2 : ℕ) *
            logTwoFastTerm (k + 2) := by
        rw [logTwoFast_gcfDen_eq (by omega), logTwoFast_gcfDen_eq (by omega),
          show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega,
          Finset.prod_range_succ]
      rw [show (k + 2) + 1 = (k + 3 : ℕ) by ring] at hrec ⊢
      rw [hrec, ih2, ih1, logTwoFastCoeffA_add_two, logTwoFastCoeffB_add_three, hk3, hk2,
        Finset.sum_range_succ (n := k + 2), Finset.sum_range_succ (n := k + 1)]
      ring

/-- Convergents equal the partial sums `S_n = ∑_{m=1}^n t_m` (`FQtemplate25g.tex:1319`). -/
theorem logTwoFast_convs_eq (n : ℕ) :
    (eulerGCFField logTwoFastCoeffA logTwoFastCoeffB).convs n =
      ∑ m ∈ Finset.range n, logTwoFastTerm (m + 1) := by
  rw [eulerGCFField_convs_eq_div, logTwoFast_gcfNum_eq]
  cases n with
  | zero => simp
  | succ m =>
    have hk_ne : gcfDenField logTwoFastCoeffA logTwoFastCoeffB (m + 1 : ℕ) ≠ 0 :=
      (logTwoFast_gcfDen_pos (by omega)).ne'
    field_simp

/-- Partial numerator products satisfy `B_{n+1} = (-1)^n k_n^2 t_n t_{n+1}` for `n ≥ 1`
(`FQtemplate25g.tex:1325-1327`). -/
theorem logTwoFast_partNumProd_eq {n : ℕ} (hn : 1 ≤ n) :
    partNumProdField logTwoFastCoeffB (n + 1) =
      (-1 : ℝ) ^ n * (gcfDenField logTwoFastCoeffA logTwoFastCoeffB n) ^ 2 *
        logTwoFastTerm n * logTwoFastTerm (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    rw [zero_add, partNumProdField_succ, partNumProdField_succ, partNumProdField_zero,
      logTwoFast_gcfDen_eq (by omega)]
    simp [logTwoFastCoeffB_one, logTwoFastCoeffB_two]
  | succ m ih =>
    have hk_succ : gcfDenField logTwoFastCoeffA logTwoFastCoeffB ((m + 1) + 1 : ℕ) =
        gcfDenField logTwoFastCoeffA logTwoFastCoeffB (m + 1 : ℕ) *
          logTwoFastTerm (m + 1) := by
      rw [logTwoFast_gcfDen_eq (by omega), logTwoFast_gcfDen_eq (by omega),
        show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega,
        Finset.prod_range_succ]
    rw [show m + 1 + 1 + 1 = (m + 1 + 1) + 1 by ring, partNumProdField_succ, ih,
      show m + 1 + 1 + 1 = m + 3 by ring, logTwoFastCoeffB_add_three, hk_succ, pow_succ]
    ring

/-- Approximation errors satisfy `ε_n = -k_n (log 2 - S_n)` for `n ≥ 1`
(`FQtemplate25g.tex:1331-1333`). -/
theorem logTwoFast_gcfErr_eq {n : ℕ} (hn : 1 ≤ n) :
    gcfErrField logTwoFastCoeffA logTwoFastCoeffB (Real.log 2) n =
      -(gcfDenField logTwoFastCoeffA logTwoFastCoeffB n *
        (Real.log 2 - ∑ m ∈ Finset.range n, logTwoFastTerm (m + 1))) := by
  have _ := hn
  rw [gcfErrField_def, logTwoFast_gcfNum_eq]
  ring

/-! ### Remainder Bounds and Faster Identities for `log 2` -/

private lemma hasSum_logTwoFast_tail_rem (n : ℕ) :
    HasSum (fun k : ℕ ↦ logTwoFastTerm (k + n + 1))
      (Real.log 2 - ∑ m ∈ Finset.range n, logTwoFastTerm (m + 1)) := by
  simpa only [add_assoc] using (hasSum_nat_add_iff' n).mpr hasSum_logTwoFastTerm

private lemma logTwoFast_rem_nonneg (n : ℕ) :
    0 ≤ Real.log 2 - ∑ m ∈ Finset.range n, logTwoFastTerm (m + 1) := by
  refine (hasSum_logTwoFast_tail_rem n).nonneg fun k ↦ ?_
  exact (logTwoFastTerm_pos (by omega)).le

private lemma logTwoFast_rem_le (n : ℕ) :
    Real.log 2 - ∑ m ∈ Finset.range n, logTwoFastTerm (m + 1) ≤
      2 * logTwoFastTerm (n + 1) := by
  have hgeom : HasSum (fun k : ℕ ↦ logTwoFastTerm (n + 1) * (1 / 2 : ℝ) ^ k)
      (2 * logTwoFastTerm (n + 1)) := by
    have h0 := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (logTwoFastTerm (n + 1))
    have hval : logTwoFastTerm (n + 1) * (1 - 1 / 2 : ℝ)⁻¹ = 2 * logTwoFastTerm (n + 1) := by
      ring
    rwa [hval] at h0
  refine hasSum_le (fun k ↦ ?_) (hasSum_logTwoFast_tail_rem n) hgeom
  rw [logTwoFastTerm_succ, logTwoFastTerm_succ, show k + n + 1 = (n + 1) + k by ring, pow_add]
  have hnum_le : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
  have hden_le : ((n + 1 : ℕ) : ℝ) * (2 ^ (n + 1) * 2 ^ k) ≤
      ((n + 1 + k : ℕ) : ℝ) * (2 ^ (n + 1) * 2 ^ k) :=
    mul_le_mul_of_nonneg_right hnum_le (by positivity)
  rw [one_div_pow, one_div_mul_one_div, mul_assoc]
  exact one_div_le_one_div_of_le (by positivity) hden_le

private lemma tendsto_logTwoFast_boundary :
    Tendsto
      (fun N : ℕ ↦
        gcfErrField logTwoFastCoeffA logTwoFastCoeffB (Real.log 2) ((N : ℤ) - 1) *
          gcfErrField logTwoFastCoeffA logTwoFastCoeffB (Real.log 2) N /
          partNumProdField logTwoFastCoeffB N)
      atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 2]
  have hrem_tend :
      Tendsto (fun M : ℕ ↦ Real.log 2 - ∑ m ∈ Finset.range (M + 2), logTwoFastTerm (m + 1))
        atTop (𝓝 0) := by
    have hs := hasSum_logTwoFastTerm.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
    simpa [sub_self] using (tendsto_const_nhds (x := Real.log 2)).sub hs
  have hbound_tend :
      Tendsto
        (fun M : ℕ ↦ 2 * (Real.log 2 - ∑ m ∈ Finset.range (M + 2), logTwoFastTerm (m + 1)))
        atTop (𝓝 0) := by
    simpa [mul_zero] using hrem_tend.const_mul 2
  have hle (M : ℕ) :
      |gcfErrField logTwoFastCoeffA logTwoFastCoeffB (Real.log 2) (M + 1 : ℕ) *
          gcfErrField logTwoFastCoeffA logTwoFastCoeffB (Real.log 2) (M + 2 : ℕ) /
          partNumProdField logTwoFastCoeffB (M + 2)| ≤
        2 * (Real.log 2 - ∑ m ∈ Finset.range (M + 2), logTwoFastTerm (m + 1)) := by
    have hk1_ne : gcfDenField logTwoFastCoeffA logTwoFastCoeffB (M + 1 : ℕ) ≠ 0 :=
      (logTwoFast_gcfDen_pos (by omega)).ne'
    have ht1_ne : logTwoFastTerm (M + 1) ≠ 0 := logTwoFastTerm_ne_zero (by omega)
    have ht2_ne : logTwoFastTerm (M + 2) ≠ 0 := logTwoFastTerm_ne_zero (by omega)
    have hk2 : gcfDenField logTwoFastCoeffA logTwoFastCoeffB (M + 2 : ℕ) =
        gcfDenField logTwoFastCoeffA logTwoFastCoeffB (M + 1 : ℕ) *
          logTwoFastTerm (M + 1) := by
      rw [logTwoFast_gcfDen_eq (by omega), logTwoFast_gcfDen_eq (by omega),
        show M + 2 - 1 = M + 1 by omega, show M + 1 - 1 = M by omega, Finset.prod_range_succ]
    have hid :
        gcfErrField logTwoFastCoeffA logTwoFastCoeffB (Real.log 2) (M + 1 : ℕ) *
            gcfErrField logTwoFastCoeffA logTwoFastCoeffB (Real.log 2) (M + 2 : ℕ) /
            partNumProdField logTwoFastCoeffB (M + 2) =
          (-1 : ℝ) ^ (M + 1) *
            ((Real.log 2 - ∑ m ∈ Finset.range (M + 1), logTwoFastTerm (m + 1)) *
              (Real.log 2 - ∑ m ∈ Finset.range (M + 2), logTwoFastTerm (m + 1)) /
              logTwoFastTerm (M + 2)) := by
      rw [logTwoFast_gcfErr_eq (by omega), logTwoFast_gcfErr_eq (by omega),
        logTwoFast_partNumProd_eq (by omega), hk2]
      have hpow_ne : (-1 : ℝ) ^ (M + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hpow_sq : ((-1 : ℝ) ^ (M + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      field_simp
      rw [hpow_sq]
      ring
    rw [hid, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hRM1_nonneg : 0 ≤ Real.log 2 - ∑ m ∈ Finset.range (M + 1), logTwoFastTerm (m + 1) :=
      logTwoFast_rem_nonneg (M + 1)
    have hRM2_nonneg : 0 ≤ Real.log 2 - ∑ m ∈ Finset.range (M + 2), logTwoFastTerm (m + 1) :=
      logTwoFast_rem_nonneg (M + 2)
    have ht2_pos : 0 < logTwoFastTerm (M + 2) := logTwoFastTerm_pos (by omega)
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hRM1_nonneg hRM2_nonneg) ht2_pos.le)]
    have hRM1_le : Real.log 2 - ∑ m ∈ Finset.range (M + 1), logTwoFastTerm (m + 1) ≤
        2 * logTwoFastTerm (M + 2) := logTwoFast_rem_le (M + 1)
    calc (Real.log 2 - ∑ m ∈ Finset.range (M + 1), logTwoFastTerm (m + 1)) *
          (Real.log 2 - ∑ m ∈ Finset.range (M + 2), logTwoFastTerm (m + 1)) /
          logTwoFastTerm (M + 2)
        ≤ (2 * logTwoFastTerm (M + 2)) *
            (Real.log 2 - ∑ m ∈ Finset.range (M + 2), logTwoFastTerm (m + 1)) /
            logTwoFastTerm (M + 2) := by
          gcongr
      _ = 2 * (Real.log 2 - ∑ m ∈ Finset.range (M + 2), logTwoFastTerm (m + 1)) := by
          field_simp
  have habs_tend :
      Tendsto
        (fun M : ℕ ↦
          gcfErrField logTwoFastCoeffA logTwoFastCoeffB (Real.log 2) (M + 1 : ℕ) *
            gcfErrField logTwoFastCoeffA logTwoFastCoeffB (Real.log 2) (M + 2 : ℕ) /
            partNumProdField logTwoFastCoeffB (M + 2))
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [neg_zero] using hbound_tend.neg) hbound_tend ?_ ?_
    · filter_upwards with M
      exact neg_le_of_abs_le (hle M)
    · filter_upwards with M
      exact le_of_abs_le (hle M)
  refine habs_tend.congr fun M ↦ ?_
  have hcast : ((M + 2 : ℕ) : ℤ) - 1 = ((M + 1 : ℕ) : ℤ) := by omega
  rw [hcast]

private lemma logTwoFast_faster_summable :
    Summable fun n : ℕ ↦
      (-1 : ℝ) ^ (n + 1) * ((3 * ((n + 1 : ℕ) : ℝ) + 2) * 2 ^ (n + 1)) *
        (Real.log 2 -
          ∑ m ∈ Finset.range (n + 1), 1 / (((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1))) ^ 2 := by
  have hgeom : Summable (fun n : ℕ ↦ (3 : ℝ) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 3
  refine hgeom.of_norm_bounded fun n ↦ ?_
  have hsum_eq :
      ∑ m ∈ Finset.range (n + 1), 1 / (((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1)) =
        ∑ m ∈ Finset.range (n + 1), logTwoFastTerm (m + 1) := by
    refine Finset.sum_congr rfl fun m _ ↦ (logTwoFastTerm_succ m).symm
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hsum_eq]
  have hR_nonneg : 0 ≤ Real.log 2 - ∑ m ∈ Finset.range (n + 1), logTwoFastTerm (m + 1) :=
    logTwoFast_rem_nonneg (n + 1)
  have hR_le :
      Real.log 2 - ∑ m ∈ Finset.range (n + 1), logTwoFastTerm (m + 1) ≤
        2 * logTwoFastTerm (n + 2) :=
    logTwoFast_rem_le (n + 1)
  have hw_nonneg : 0 ≤ (3 * ((n + 1 : ℕ) : ℝ) + 2) * 2 ^ (n + 1) := by positivity
  rw [abs_of_nonneg hw_nonneg, abs_of_nonneg (sq_nonneg _)]
  calc (3 * ((n + 1 : ℕ) : ℝ) + 2) * 2 ^ (n + 1) *
        (Real.log 2 - ∑ m ∈ Finset.range (n + 1), logTwoFastTerm (m + 1)) ^ 2
      ≤ (3 * ((n + 1 : ℕ) : ℝ) + 2) * 2 ^ (n + 1) * (2 * logTwoFastTerm (n + 2)) ^ 2 := by
        gcongr
    _ = (3 * (n : ℝ) + 5) / ((((n + 2 : ℕ) : ℝ) ^ 2) * 2 ^ (n + 1)) := by
        rw [logTwoFastTerm_succ, show n + 1 + 1 = n + 2 by ring, pow_succ (2 : ℝ) (n + 1)]
        have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hpow : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
        push_cast
        field_simp
        ring
    _ ≤ (3 * ((n + 2 : ℕ) : ℝ)) / ((((n + 2 : ℕ) : ℝ) ^ 2) * 2 ^ (n + 1)) := by
        gcongr
        push_cast
        linarith
    _ = 3 / (((n + 2 : ℕ) : ℝ) * 2 ^ (n + 1)) := by
        have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
    _ ≤ 3 * (1 / 2 : ℝ) ^ n := by
        have hn2 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
        have hden : (2 : ℝ) ^ n ≤ ((n + 2 : ℕ) : ℝ) * 2 ^ (n + 1) := by
          calc (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := by
                rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
            _ ≤ ((n + 2 : ℕ) : ℝ) * 2 ^ (n + 1) :=
                le_mul_of_one_le_left (by positivity) hn2
        rw [one_div_pow, mul_one_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden

/-- Faster quadratic error-sum identity for `log 2` in remainder form
(`FQtemplate25g.tex:1358-1367`):
`∑_{n=1}^∞ (-1)^n (3n + 2) 2^n (log 2 - ∑_{m=1}^n 1 / (m 2^m))^2 = log 2 - 2 (log 2)^2`. -/
theorem hasSum_log_two_faster_remainder :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ (n + 1) * ((3 * ((n + 1 : ℕ) : ℝ) + 2) * 2 ^ (n + 1)) *
          (Real.log 2 -
            ∑ m ∈ Finset.range (n + 1), 1 / (((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1))) ^ 2)
      (Real.log 2 - 2 * (Real.log 2) ^ 2) := by
  have htend := tendsto_eulerGCF_field_err_sq (fun _ hk ↦ logTwoFastCoeffB_ne_zero hk)
    tendsto_logTwoFast_boundary
  rw [← tendsto_add_atTop_iff_nat 2] at htend
  have hterm_eq (n : ℕ) :
      logTwoFastCoeffA (n + 2) / partNumProdField logTwoFastCoeffB (n + 2) *
          (gcfErrField logTwoFastCoeffA logTwoFastCoeffB (Real.log 2)
            (((n + 2 : ℕ) : ℤ) - 1)) ^ 2 =
        (-1 : ℝ) ^ (n + 1) * ((3 * ((n + 1 : ℕ) : ℝ) + 2) * 2 ^ (n + 1)) *
          (Real.log 2 -
            ∑ m ∈ Finset.range (n + 1), 1 / (((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1))) ^ 2 := by
    have hcast : ((n + 2 : ℕ) : ℤ) - 1 = (n + 1 : ℕ) := by omega
    rw [hcast, logTwoFastCoeffA_add_two, logTwoFast_partNumProd_eq (by omega),
      logTwoFast_gcfErr_eq (by omega)]
    have hk_ne : gcfDenField logTwoFastCoeffA logTwoFastCoeffB (n + 1 : ℕ) ≠ 0 :=
      (logTwoFast_gcfDen_pos (by omega)).ne'
    have ht1_ne : logTwoFastTerm (n + 1) ≠ 0 := logTwoFastTerm_ne_zero (by omega)
    have ht2_ne : logTwoFastTerm (n + 2) ≠ 0 := logTwoFastTerm_ne_zero (by omega)
    have hpow_ne : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpow_sq : ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hinv :
        1 / logTwoFastTerm (n + 1) + 1 / logTwoFastTerm (n + 2) =
          (3 * ((n + 1 : ℕ) : ℝ) + 2) * 2 ^ (n + 1) := by
      rw [logTwoFastTerm_succ, logTwoFastTerm_succ, one_div_one_div, one_div_one_div,
        show n + 1 + 1 = (n + 1) + 1 by ring, pow_succ]
      push_cast
      ring
    have hsum_eq :
        ∑ m ∈ Finset.range (n + 1), logTwoFastTerm (m + 1) =
          ∑ m ∈ Finset.range (n + 1), 1 / (((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1)) := by
      refine Finset.sum_congr rfl fun m _ ↦ logTwoFastTerm_succ m
    rw [hsum_eq, ← hinv]
    field_simp
    rw [hpow_sq]
    ring
  have hpartial :
      Tendsto
        (fun N : ℕ ↦
          ∑ n ∈ Finset.range N,
            (-1 : ℝ) ^ (n + 1) * ((3 * ((n + 1 : ℕ) : ℝ) + 2) * 2 ^ (n + 1)) *
              (Real.log 2 -
                ∑ m ∈ Finset.range (n + 1), 1 / (((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1))) ^ 2)
        atTop (𝓝 (Real.log 2 - 2 * (Real.log 2) ^ 2)) := by
    have htend_sub := htend.sub_const (2 * (Real.log 2) ^ 2)
    refine htend_sub.congr fun N ↦ ?_
    have h0 :
        logTwoFastCoeffA 0 / partNumProdField logTwoFastCoeffB 0 *
            (gcfErrField logTwoFastCoeffA logTwoFastCoeffB (Real.log 2) ((0 : ℤ) - 1)) ^ 2 =
          0 := by
      simp [logTwoFastCoeffA_zero]
    have h1 :
        logTwoFastCoeffA 1 / partNumProdField logTwoFastCoeffB 1 *
            (gcfErrField logTwoFastCoeffA logTwoFastCoeffB (Real.log 2) ((1 : ℤ) - 1)) ^ 2 =
          2 * (Real.log 2) ^ 2 := by
      rw [show (1 : ℤ) - 1 = 0 by omega, gcfErrField_zero, logTwoFastCoeffA_zero,
        logTwoFastCoeffA_one, partNumProdField_succ, partNumProdField_zero,
        logTwoFastCoeffB_one, logTwoFastTerm_succ]
      norm_num
    have htail :
        ∑ k ∈ Finset.range N,
            logTwoFastCoeffA (k + 2) / partNumProdField logTwoFastCoeffB (k + 2) *
              (gcfErrField logTwoFastCoeffA logTwoFastCoeffB (Real.log 2)
                (((k + 2 : ℕ) : ℤ) - 1)) ^ 2 =
          ∑ n ∈ Finset.range N,
            (-1 : ℝ) ^ (n + 1) * ((3 * ((n + 1 : ℕ) : ℝ) + 2) * 2 ^ (n + 1)) *
              (Real.log 2 -
                ∑ m ∈ Finset.range (n + 1), 1 / (((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1))) ^ 2 := by
      refine Finset.sum_congr rfl fun n _ ↦ hterm_eq n
    have hshift :
        ∑ k ∈ Finset.range (N + 2),
            logTwoFastCoeffA k / partNumProdField logTwoFastCoeffB k *
              (gcfErrField logTwoFastCoeffA logTwoFastCoeffB (Real.log 2)
                ((k : ℤ) - 1)) ^ 2 =
          (∑ k ∈ Finset.range N,
            logTwoFastCoeffA (k + 2) / partNumProdField logTwoFastCoeffB (k + 2) *
              (gcfErrField logTwoFastCoeffA logTwoFastCoeffB (Real.log 2)
                (((k + 2 : ℕ) : ℤ) - 1)) ^ 2) +
            (logTwoFastCoeffA 1 / partNumProdField logTwoFastCoeffB 1 *
              (gcfErrField logTwoFastCoeffA logTwoFastCoeffB (Real.log 2)
                ((1 : ℤ) - 1)) ^ 2 +
            logTwoFastCoeffA 0 / partNumProdField logTwoFastCoeffB 0 *
              (gcfErrField logTwoFastCoeffA logTwoFastCoeffB (Real.log 2)
                ((0 : ℤ) - 1)) ^ 2) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      ring
    linarith [hshift, h0, h1, htail]
  have htsum_eq :
      (∑' n : ℕ,
        (-1 : ℝ) ^ (n + 1) * ((3 * ((n + 1 : ℕ) : ℝ) + 2) * 2 ^ (n + 1)) *
          (Real.log 2 -
            ∑ m ∈ Finset.range (n + 1), 1 / (((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1))) ^ 2) =
        Real.log 2 - 2 * (Real.log 2) ^ 2 :=
    tendsto_nhds_unique logTwoFast_faster_summable.hasSum.tendsto_sum_nat hpartial
  rw [← htsum_eq]
  exact logTwoFast_faster_summable.hasSum

/-- Faster `tsum` identity for `log 2` in remainder form (`FQtemplate25g.tex:1358-1367`). -/
theorem log_two_eq_faster_remainder_tsum :
    Real.log 2 =
      2 * (Real.log 2) ^ 2 +
        ∑' n : ℕ,
          (-1 : ℝ) ^ (n + 1) * ((3 * ((n + 1 : ℕ) : ℝ) + 2) * 2 ^ (n + 1)) *
            (Real.log 2 -
              ∑ m ∈ Finset.range (n + 1), 1 / (((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1))) ^ 2 := by
  linarith [hasSum_log_two_faster_remainder.tsum_eq]

/-- Shifted tail `E_n = ∑_{j=1}^∞ 1 / ((n + j) * 2^j)` (`FQtemplate25g.tex:1371-1373`). -/
noncomputable def logTwoFastTail (n : ℕ) : ℝ :=
  ∑' j : ℕ, 1 / (((n + j + 1 : ℕ) : ℝ) * 2 ^ (j + 1))

/-- Definitional unfolding for `logTwoFastTail`. -/
theorem logTwoFastTail_def (n : ℕ) :
    logTwoFastTail n = ∑' j : ℕ, 1 / (((n + j + 1 : ℕ) : ℝ) * 2 ^ (j + 1)) :=
  by rfl

/-- Exact scaling relation `E_n = 2^n R_n` (`FQtemplate25g.tex:1371-1373`). -/
theorem logTwoFastTail_eq_two_pow_mul_remainder (n : ℕ) :
    logTwoFastTail n =
      2 ^ n *
        (Real.log 2 - ∑ m ∈ Finset.range n, 1 / (((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1))) := by
  have hsum_eq :
      ∑ m ∈ Finset.range n, logTwoFastTerm (m + 1) =
        ∑ m ∈ Finset.range n, 1 / (((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1)) := by
    refine Finset.sum_congr rfl fun m _ ↦ logTwoFastTerm_succ m
  have htail := (hasSum_logTwoFast_tail_rem n).mul_left ((2 : ℝ) ^ n)
  rw [hsum_eq] at htail
  have hcongr :
      HasSum (fun j : ℕ ↦ 1 / (((n + j + 1 : ℕ) : ℝ) * 2 ^ (j + 1)))
        (2 ^ n *
          (Real.log 2 - ∑ m ∈ Finset.range n, 1 / (((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1)))) := by
    refine htail.congr_fun fun j ↦ ?_
    rw [logTwoFastTerm_succ, show j + n + 1 = n + j + 1 by ring,
      show n + j + 1 = n + (j + 1) by ring, pow_add (2 : ℝ) n (j + 1)]
    have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hden_ne : (((n + (j + 1) : ℕ) : ℝ)) * (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    field_simp
  rw [logTwoFastTail_def]
  exact hcongr.tsum_eq

/-- Faster quadratic error-sum identity for `log 2` in shifted-tail form
(`FQtemplate25g.tex:1377-1386`):
`∑_{n=1}^∞ (-1)^n ((3n + 2) / 2^n) (∑_{j=1}^∞ 1 / ((n + j) 2^j))^2 = log 2 - 2 (log 2)^2`. -/
theorem hasSum_log_two_faster_tail :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ (n + 1) * ((3 * ((n + 1 : ℕ) : ℝ) + 2) / 2 ^ (n + 1)) *
          (logTwoFastTail (n + 1)) ^ 2)
      (Real.log 2 - 2 * (Real.log 2) ^ 2) := by
  refine hasSum_log_two_faster_remainder.congr_fun fun n ↦ ?_
  rw [logTwoFastTail_eq_two_pow_mul_remainder (n + 1)]
  have hpow_ne : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  field_simp

/-- Faster `tsum` identity for `log 2` in shifted-tail form (`FQtemplate25g.tex:1377-1386`). -/
theorem log_two_eq_faster_tail_tsum :
    Real.log 2 =
      2 * (Real.log 2) ^ 2 +
        ∑' n : ℕ,
          (-1 : ℝ) ^ (n + 1) * ((3 * ((n + 1 : ℕ) : ℝ) + 2) / 2 ^ (n + 1)) *
            (logTwoFastTail (n + 1)) ^ 2 := by
  linarith [hasSum_log_two_faster_tail.tsum_eq]

end Papers.arxiv_2601_07862
