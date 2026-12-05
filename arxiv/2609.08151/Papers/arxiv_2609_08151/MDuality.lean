module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Sangyeop Woo, and Ernest K. Ryu,
"M-duality in fixed-point problems for general normed spaces", arXiv:2609.08151 (v1),
https://arxiv.org/abs/2609.08151v1. Original paper copyright (c) 2026 Jongmin Lee, Sangyeop Woo,
and Ernest K. Ryu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_08151.Tightness
public import Papers.arxiv_2609_08151.QuadranglePlan

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# M-Duality Theorem and Applications to KM and Halpern Iterations

This module formalizes Section 3 of Lee, Woo, and Ryu, *M-duality in fixed-point problems for
general normed spaces* (`arXiv:2609.08151v1`).

We define the M-dual Mann averaging array `(m^j_i)^M` (`mDualCoeff`), prove its involutivity
`((m^j_i)^M)^M = m^j_i` and preservation of `IsMannCoeffs`, `IsMonotoneMann`, and
`IsSimpleOTMann`, derive the M-dual Mann iteration formula, establish the
first-order residual expansion `R_N = 1 - ∑_{j=1}^N m^N_j + ∑_{0 ≤ i < j ≤ N} c_{i, j} f_{i,
j}`, prove the quadrangle-dual weight identity
`ℓ Δ^2 d_{i, j} = (c_{N - j, N - i})^M`, and deduce the M-duality
theorem `R({m^n_i}, ℓ) = R({m^n_i}^M, ℓ)` together with its corollaries
for reverse-order Krasnosel'skii–Mann (KM) iteration and Halpern / Dual-Halpern iterations.

## Main declarations

- `mDualCoeffPos`, `mDualCoeff`, `mDualCoeff_def`, `mDualCoeff_invol`, `isMannCoeffs_mDualCoeff`,
  `isMonotoneMann_and_isSimpleOTMann_mDualCoeff_iff`, `mannIter_mDualCoeff_succ`.
- `mannFirstOrder`, `mannFirstOrder_def`, `mannDualWeight`, `mannDualWeight_top`,
  `mannDualWeight_rec`, `mannResidualBound_eq_firstOrder_sum`.
- `delta2SimplePlan_dual_eq_simpleMannPlan`, `mul_mannDelta2Dist_eq_mannDualWeight`.
- `mannResidualBound_mDualCoeff`, `worstCaseMannResidual_mDualCoeff`,
  `worstCaseMannResidualSubtype_mDualCoeff`.
- `kmMannCoeffs`, `mDualCoeff_kmMannCoeffs`, `mannResidualBound_kmMannCoeffs_rev`,
  `worstCaseMannResidual_kmMannCoeffs_rev`.
- `halpernMannCoeffs`, `dualHalpernMannCoeffs`, `mDualCoeff_halpernMannCoeffs`,
  `mannIter_dualHalpernMannCoeffs_succ`, `mannResidualBound_dualHalpernMannCoeffs`,
  `worstCaseMannResidual_dualHalpernMannCoeffs`.

## Source correspondence

- `\label{m_dual_coef}`: `mDualCoeff`, `mDualCoeff_invol`, `isMannCoeffs_mDualCoeff`,
  `isMonotoneMann_and_isSimpleOTMann_mDualCoeff_iff`.
- `\label{lem:diff-rec}`: `mannFirstOrder`, `mannDualWeight`,
  `mannResidualBound_eq_firstOrder_sum`.
- `\label{lem:quad_dual}`: `delta2SimplePlan_dual_eq_simpleMannPlan`,
  `mul_mannDelta2Dist_eq_mannDualWeight`.
- `\label{thm:m-dual}`: `mannResidualBound_mDualCoeff`, `worstCaseMannResidual_mDualCoeff`,
  `worstCaseMannResidualSubtype_mDualCoeff`.
- Corollaries 1 and 2 (KM reverse-order & Halpern / Dual-Halpern):
  `mannResidualBound_kmMannCoeffs_rev`, `mannResidualBound_dualHalpernMannCoeffs`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_08151

/-! ### 1. M-dual Mann coefficients and Lemma 1 -/

/-- Positive-column (`1 ≤ i ≤ j ≤ N`) formula for the M-dual Mann averaging coefficient
`(m^j_i)^M = ∑_{k=0}^{j-i} m^{N-i+1}_{N-j+1+k} - ∑_{k=0}^{j-i-1} m^{N-i}_{N-j+1+k}`. -/
@[expose] def mDualCoeffPos (N : ℕ) (m : ℕ → ℕ → ℝ) (j i : ℕ) : ℝ :=
  if 1 ≤ i ∧ i ≤ j ∧ j ≤ N then
    (∑ k ∈ Finset.range (j - i + 1), m (N - i + 1) (N - j + 1 + k)) -
      ∑ k ∈ Finset.range (j - i), m (N - i) (N - j + 1 + k)
  else 0

/-- M-dual Mann averaging array `(m^j_i)^M` (`0 ≤ i ≤ j ≤ N`) associated with `m` at horizon `N`. -/
@[expose] def mDualCoeff (N : ℕ) (m : ℕ → ℕ → ℝ) (j i : ℕ) : ℝ :=
  if i = 0 then 1 - ∑ r ∈ Finset.Icc 1 j, mDualCoeffPos N m j r
  else mDualCoeffPos N m j i

/-- Unfolding formula for `mDualCoeff`. -/
theorem mDualCoeff_def (N : ℕ) (m : ℕ → ℕ → ℝ) (j i : ℕ) :
    mDualCoeff N m j i =
      if i = 0 then 1 - ∑ r ∈ Finset.Icc 1 j, mDualCoeffPos N m j r
      else if 1 ≤ i ∧ i ≤ j ∧ j ≤ N then
        (∑ k ∈ Finset.range (j - i + 1), m (N - i + 1) (N - j + 1 + k)) -
          ∑ k ∈ Finset.range (j - i), m (N - i) (N - j + 1 + k)
      else 0 := rfl

private lemma sum_range_shift_eq_Ico (a n : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range n, g (a + k) = ∑ t ∈ Finset.Ico a (a + n), g t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← add_assoc, Finset.sum_Ico_succ_top (by omega)]

private lemma mDualCoeff_pos_eq_Ico {N : ℕ} (m : ℕ → ℕ → ℝ) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j)
    (hj : j ≤ N) :
    mDualCoeff N m j i =
      (∑ t ∈ Finset.Ico (N - j + 1) (N - i + 2), m (N - i + 1) t) -
        ∑ t ∈ Finset.Ico (N - j + 1) (N - i + 1), m (N - i) t := by
  rw [mDualCoeff_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hi1, hij, hj⟩ h),
    sum_range_shift_eq_Ico, sum_range_shift_eq_Ico,
    show N - j + 1 + (j - i + 1) = N - i + 2 by omega,
    show N - j + 1 + (j - i) = N - i + 1 by omega]

private lemma sum_mDualCoeff_Ico_eq {N : ℕ} (m : ℕ → ℕ → ℝ) {a b j : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b)
    (hbj : b ≤ j) (hj : j ≤ N) :
    ∑ r ∈ Finset.Ico a (b + 1), mDualCoeff N m j r =
      (∑ t ∈ Finset.Ico (N - j + 1) (N - a + 2), m (N - a + 1) t) -
        ∑ t ∈ Finset.Ico (N - j + 1) (N - b + 1), m (N - b) t := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
    exact mDualCoeff_pos_eq_Ico m ha1 hbj hj
  | succ r hr ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih (by omega),
      mDualCoeff_pos_eq_Ico m (by omega) hbj hj,
      show N - (r + 1) + 2 = N - r + 1 by omega,
      show N - (r + 1) + 1 = N - r by omega]
    ring

private lemma sum_mDualCoeff_Icc_one_eq {N : ℕ} (m : ℕ → ℕ → ℝ) {j : ℕ} (hj : j ≤ N) :
    ∑ r ∈ Finset.Icc 1 j, mDualCoeff N m j r = ∑ t ∈ Finset.Ico (N - j + 1) (N + 1), m N t := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj1
  · simp
  · have hicc : Finset.Icc 1 j = Finset.Ico 1 (j + 1) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hicc, sum_mDualCoeff_Ico_eq m le_rfl hj1 le_rfl hj,
      show N - 1 + 2 = N + 1 by omega, show N - 1 + 1 = N by omega,
      Finset.Ico_self, Finset.sum_empty, sub_zero]

/-- Explicit tail-sum formula `(m^j_0)^M = ∑_{t=0}^{N-j} m^N_t` for `0 ≤ j ≤ N`. -/
theorem mDualCoeff_zero_eq_sum {N : ℕ} {m : ℕ → ℕ → ℝ} (hm : IsMannCoeffs N m) {j : ℕ}
    (hj : j ≤ N) :
    mDualCoeff N m j 0 = ∑ t ∈ Finset.range (N - j + 1), m N t := by
  have h0 : mDualCoeff N m j 0 = 1 - ∑ r ∈ Finset.Icc 1 j, mDualCoeff N m j r := by
    simp only [mDualCoeff, ↓reduceIte]
    refine congrArg (1 - ·) (Finset.sum_congr rfl fun r hr ↦ ?_)
    rw [Finset.mem_Icc] at hr
    simp only [show r ≠ 0 by omega, ↓reduceIte]
  rw [h0, sum_mDualCoeff_Icc_one_eq m hj]
  have hsum := hm.sum_eq_one le_rfl
  rw [← Finset.sum_range_add_sum_Ico (m N) (by omega : N - j + 1 ≤ N + 1)] at hsum
  linarith

/-- Difference-of-prefix-sums formula `(m^j_i)^M = ∑_{t=0}^{N-j} (m^{N-i}_t - m^{N-i+1}_t)` for
`1 ≤ i ≤ j ≤ N`. -/
theorem mDualCoeff_pos_eq_sum_diff {N : ℕ} {m : ℕ → ℕ → ℝ} (hm : IsMannCoeffs N m) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) :
    mDualCoeff N m j i = ∑ t ∈ Finset.range (N - j + 1), (m (N - i) t - m (N - i + 1) t) := by
  rw [mDualCoeff_pos_eq_Ico m hi1 hij hj, Finset.sum_sub_distrib]
  have h1 := hm.sum_eq_one (by omega : N - i + 1 ≤ N)
  have h2 := hm.sum_eq_one (by omega : N - i ≤ N)
  rw [show N - i + 1 + 1 = N - i + 2 by omega,
    ← Finset.sum_range_add_sum_Ico (m (N - i + 1)) (by omega : N - j + 1 ≤ N - i + 2)] at h1
  rw [← Finset.sum_range_add_sum_Ico (m (N - i)) (by omega : N - j + 1 ≤ N - i + 1)] at h2
  linarith

/-- Diagonal preservation `(m^j_j)^M = m^{N-j+1}_{N-j+1}` for `1 ≤ j ≤ N`. -/
theorem mDualCoeff_diag {N : ℕ} (m : ℕ → ℕ → ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    mDualCoeff N m j j = m (N - j + 1) (N - j + 1) := by
  rw [mDualCoeff_pos_eq_Ico m hj1 le_rfl hjN, show N - j + 2 = (N - j + 1) + 1 by omega,
    Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, sub_zero]

/-- Involutivity of the M-dual transformation: `((m^j_i)^M)^M = m^j_i` for `0 ≤ i ≤ j ≤ N`. -/
theorem mDualCoeff_invol {N : ℕ} {m : ℕ → ℕ → ℝ} (hm : IsMannCoeffs N m) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ N) :
    mDualCoeff N (mDualCoeff N m) j i = m j i := by
  have hpos : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ N →
      mDualCoeff N (mDualCoeff N m) b a = m b a := by
    intro a b ha1 hab hbN
    rw [mDualCoeff_pos_eq_Ico (mDualCoeff N m) ha1 hab hbN]
    have h1 : ∑ t ∈ Finset.Ico (N - b + 1) (N - a + 2), mDualCoeff N m (N - a + 1) t =
        ∑ s ∈ Finset.Ico a (b + 1), m b s := by
      have ha' : 1 ≤ N - b + 1 := by omega
      have hb' : N - b + 1 ≤ N - a + 1 := by omega
      have hj' : N - a + 1 ≤ N := by omega
      have heq := sum_mDualCoeff_Ico_eq m ha' hb' le_rfl hj'
      rw [show N - (N - a + 1) = a - 1 by omega, show a - 1 + 1 = a by omega,
        show N - (N - b + 1) + 2 = b + 1 by omega,
        show N - (N - b + 1) + 1 = b by omega,
        Finset.Ico_self, Finset.sum_empty, sub_zero] at heq
      exact heq
    have h2 : ∑ t ∈ Finset.Ico (N - b + 1) (N - a + 1), mDualCoeff N m (N - a) t =
        ∑ s ∈ Finset.Ico (a + 1) (b + 1), m b s := by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have ha' : 1 ≤ N - b + 1 := by omega
        have hb' : N - b + 1 ≤ N - a := by omega
        have hj' : N - a ≤ N := by omega
        have heq := sum_mDualCoeff_Ico_eq m ha' hb' le_rfl hj'
        rw [show N - (N - a) = a by omega,
          show N - (N - b + 1) + 2 = b + 1 by omega,
          show N - (N - b + 1) + 1 = b by omega,
          Finset.Ico_self, Finset.sum_empty, sub_zero] at heq
        exact heq
    rw [h1, h2]
    have hsplit : Finset.Ico a (b + 1) = insert a (Finset.Ico (a + 1) (b + 1)) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    ring
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
  · have h0 : mDualCoeff N (mDualCoeff N m) j 0 =
        1 - ∑ r ∈ Finset.Icc 1 j, mDualCoeff N (mDualCoeff N m) j r := by
      simp only [mDualCoeff, ↓reduceIte]
      refine congrArg (1 - ·) (Finset.sum_congr rfl fun r hr ↦ ?_)
      rw [Finset.mem_Icc] at hr
      simp only [show r ≠ 0 by omega, ↓reduceIte]
    have hsum_r : ∑ r ∈ Finset.Icc 1 j, mDualCoeff N (mDualCoeff N m) j r =
        ∑ r ∈ Finset.Icc 1 j, m j r := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      exact hpos hr.1 hr.2 hj
    rw [h0, hsum_r]
    have hrow := hm.sum_eq_one hj
    rw [Finset.sum_range_succ'] at hrow
    have hicc : Finset.Icc 1 j = Finset.Ico 1 (j + 1) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hsh : ∑ k ∈ Finset.range j, m j (1 + k) = ∑ k ∈ Finset.range j, m j (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
    rw [hicc, show j + 1 = 1 + j by omega, ← sum_range_shift_eq_Ico 1 j (m j), hsh]
    linarith
  · exact hpos hi1 hij hj

/-- Under `IsMannCoeffs N m` and `IsMonotoneMann N m`, the M-dual array `mDualCoeff N m` is a
valid Mann coefficient array (`IsMannCoeffs N (mDualCoeff N m)`). -/
theorem isMannCoeffs_mDualCoeff {N : ℕ} {m : ℕ → ℕ → ℝ} (hm : IsMannCoeffs N m)
    (hmono : IsMonotoneMann N m) :
    IsMannCoeffs N (mDualCoeff N m) := by
  refine isMannCoeffs_iff.mpr ⟨fun j hj i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
    · rw [mDualCoeff_zero_eq_sum hm hj]
      exact Finset.sum_nonneg fun t ht ↦ hm.nonneg le_rfl (by have := Finset.mem_range.mp ht; omega)
    · rw [mDualCoeff_pos_eq_sum_diff hm hi1 hi hj]
      refine Finset.sum_nonneg fun t ht ↦ ?_
      have htr := Finset.mem_range.mp ht
      have hlt : t < N - i + 1 := by omega
      have hleN : N - i + 1 ≤ N := by omega
      exact sub_nonneg.mpr (hmono.le_pred hlt hleN)
  · rw [Finset.sum_range_succ', mDualCoeff_zero_eq_sum hm hj]
    have hsum_r : ∑ k ∈ Finset.range j, mDualCoeff N m j (k + 1) =
        ∑ r ∈ Finset.Icc 1 j, mDualCoeff N m j r := by
      have hicc : Finset.Icc 1 j = Finset.Ico 1 (j + 1) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hicc, show j + 1 = 1 + j by omega, ← sum_range_shift_eq_Ico 1 j (mDualCoeff N m j)]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]
    rw [hsum_r, sum_mDualCoeff_Icc_one_eq m hj, add_comm,
      Finset.sum_range_add_sum_Ico (m N) (by omega : N - j + 1 ≤ N + 1)]
    exact hm.sum_eq_one le_rfl

private lemma isMonotoneMann_and_isSimpleOTMann_mDualCoeff_of {N : ℕ} {m : ℕ → ℕ → ℝ}
    (hm : IsMannCoeffs N m) (hmono : IsMonotoneMann N m) (hsim : IsSimpleOTMann N m) :
    IsMonotoneMann N (mDualCoeff N m) ∧ IsSimpleOTMann N (mDualCoeff N m) := by
  refine ⟨isMonotoneMann_iff.mpr fun i j hij hj ↦ ?_,
    isSimpleOTMann_iff.mpr fun i j hij hj ↦ ?_⟩
  · rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
    · rw [mDualCoeff_zero_eq_sum hm hj, mDualCoeff_zero_eq_sum hm (by omega),
        show N - (j - 1) + 1 = (N - j + 1) + 1 by omega]
      conv_rhs => rw [Finset.sum_range_succ]
      have hnn := hm.nonneg le_rfl (by omega : N - j + 1 ≤ N)
      linarith
    · rw [mDualCoeff_pos_eq_Ico m hi1 hij.le hj,
        mDualCoeff_pos_eq_Ico m hi1 (by omega : i ≤ j - 1) (by omega),
        show N - (j - 1) + 1 = (N - j + 1) + 1 by omega]
      have hs1 : Finset.Ico (N - j + 1) (N - i + 2) =
          insert (N - j + 1) (Finset.Ico ((N - j + 1) + 1) (N - i + 2)) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hs2 : Finset.Ico (N - j + 1) (N - i + 1) =
          insert (N - j + 1) (Finset.Ico ((N - j + 1) + 1) (N - i + 1)) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hs1, Finset.sum_insert (by simp), hs2, Finset.sum_insert (by simp)]
      have hle := hmono.le_pred (by omega : N - j + 1 < N - i + 1) (by omega : N - i + 1 ≤ N)
      rw [show N - i + 1 - 1 = N - i by omega] at hle
      linarith
  · rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
    · have hmD := isMannCoeffs_mDualCoeff hm hmono
      have hrow := hmD.sum_eq_one hj
      rw [Finset.sum_range_succ] at hrow
      have hmD0 : mDualCoeff N m 0 0 = 1 := by
        rw [mDualCoeff_zero_eq_sum hm (Nat.zero_le N), Nat.sub_zero]
        exact hm.sum_eq_one le_rfl
      rw [Nat.Ico_zero_eq_range, hmD0]
      have hnn := hmD.nonneg hj le_rfl
      linarith
    · have hico_eq : Finset.Ico i j = Finset.Ico i ((j - 1) + 1) := by congr 1; omega
      rw [hico_eq, mDualCoeff_diag m hi1 (hij.le.trans hj),
        sum_mDualCoeff_Ico_eq m hi1 (by omega : i ≤ j - 1) (by omega) hj,
        show N - (j - 1) = N - j + 1 by omega,
        show N - j + 1 + 1 = (N - j + 1) + 1 by omega,
        Nat.Ico_succ_singleton, Finset.sum_singleton]
      have hsplit : Finset.Ico (N - j + 1) (N - i + 2) =
          insert (N - i + 1) (Finset.Ico (N - j + 1) (N - i + 1)) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hsim' := hsim.sum_Ico_le (by omega : N - j + 1 < N - i + 1) (by omega : N - i + 1 ≤ N)
      linarith

/-- Lemma 1: for any Mann coefficient array `m`, its M-dual
`mDualCoeff N m` satisfies `IsMannCoeffs`, `IsMonotoneMann`, and `IsSimpleOTMann` if and only if
`m` satisfies `IsMonotoneMann` and `IsSimpleOTMann`. -/
theorem isMonotoneMann_and_isSimpleOTMann_mDualCoeff_iff {N : ℕ} {m : ℕ → ℕ → ℝ}
    (hm : IsMannCoeffs N m) :
    (IsMannCoeffs N (mDualCoeff N m) ∧ IsMonotoneMann N (mDualCoeff N m) ∧
      IsSimpleOTMann N (mDualCoeff N m)) ↔
    (IsMonotoneMann N m ∧ IsSimpleOTMann N m) := by
  refine ⟨fun ⟨hmD, hmonoD, hsimD⟩ ↦ ?_, fun ⟨hmono, hsim⟩ ↦
    ⟨isMannCoeffs_mDualCoeff hm hmono,
      isMonotoneMann_and_isSimpleOTMann_mDualCoeff_of hm hmono hsim⟩⟩
  obtain ⟨hmonoDD, hsimDD⟩ := isMonotoneMann_and_isSimpleOTMann_mDualCoeff_of hmD hmonoD hsimD
  have hmDD : IsMannCoeffs N m :=
    isMannCoeffs_iff.mpr ⟨fun n hn i hi ↦ by
      rw [← mDualCoeff_invol hm hi hn]
      exact (isMannCoeffs_mDualCoeff hmD hmonoD).nonneg hn hi,
    fun n hn ↦ by
      rw [← (isMannCoeffs_mDualCoeff hmD hmonoD).sum_eq_one hn]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact (mDualCoeff_invol hm hi' hn).symm⟩
  refine ⟨isMonotoneMann_iff.mpr fun i j hij hj ↦ ?_,
    isSimpleOTMann_iff.mpr fun i j hij hj ↦ ?_⟩
  · rw [← mDualCoeff_invol hmDD hij.le hj,
      ← mDualCoeff_invol hmDD (by omega : i ≤ j - 1) (by omega)]
    exact hmonoDD.le_pred hij hj
  · rw [← mDualCoeff_invol hmDD le_rfl (hij.le.trans hj)]
    have hsum : ∑ l ∈ Finset.Ico i j, m j l =
        ∑ l ∈ Finset.Ico i j, mDualCoeff N (mDualCoeff N m) j l :=
      Finset.sum_congr rfl fun l hl ↦ by
        rw [Finset.mem_Ico] at hl
        exact (mDualCoeff_invol hmDD hl.2.le hj).symm
    rw [hsum]
    exact hsimDD.sum_Ico_le hij hj

/-- Explicit step recurrence of the M-dual Mann iteration (Section 3.1): for `0 ≤ n ≤ N - 1`,
`x^{n+1} = m^{N-n}_{N-n} • T x^n + ∑_{j=0}^{n-1} (...) • T x^j +`
`(1 - ∑_{i=0}^n m^N_{N-i}) • x^0`. -/
theorem mannIter_mDualCoeff_succ {X : Type*} [AddCommGroup X] [Module ℝ X] (T : X → X) (x₀ : X)
    {N : ℕ} {m : ℕ → ℕ → ℝ} (hm : IsMannCoeffs N m) {n : ℕ} (hn : n < N) :
    mannIter T (mDualCoeff N m) x₀ (n + 1) =
      m (N - n) (N - n) • T (mannIter T (mDualCoeff N m) x₀ n) +
        (∑ j ∈ Finset.range n,
          ((∑ i ∈ Finset.range (n - j + 1), m (N - j) (N - n + i)) -
            ∑ i ∈ Finset.range (n - j), m (N - j - 1) (N - n + i)) •
            T (mannIter T (mDualCoeff N m) x₀ j)) +
        (1 - ∑ i ∈ Finset.range (n + 1), m N (N - i)) • x₀ := by
  have hmD0 : mDualCoeff N m 0 0 = 1 := by
    rw [mDualCoeff_zero_eq_sum hm (Nat.zero_le N), Nat.sub_zero]
    exact hm.sum_eq_one le_rfl
  rw [mannIter_eq_sum T hmD0 x₀ (n + 1), Finset.sum_range_succ', mannStepEval_zero,
    Finset.sum_range_succ]
  simp only [mannStepEval_succ]
  have htop : mDualCoeff N m (n + 1) (n + 1) = m (N - n) (N - n) := by
    rw [mDualCoeff_diag m (by omega) (by omega), show N - (n + 1) + 1 = N - n by omega]
  have hmid : ∑ j ∈ Finset.range n,
      mDualCoeff N m (n + 1) (j + 1) • T (mannIter T (mDualCoeff N m) x₀ j) =
      ∑ j ∈ Finset.range n,
        ((∑ i ∈ Finset.range (n - j + 1), m (N - j) (N - n + i)) -
          ∑ i ∈ Finset.range (n - j), m (N - j - 1) (N - n + i)) •
          T (mannIter T (mDualCoeff N m) x₀ j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn := Finset.mem_range.mp hj
    simp only [mDualCoeff, Nat.succ_ne_zero, ↓reduceIte, mDualCoeffPos,
      (by omega : 1 ≤ j + 1 ∧ j + 1 ≤ n + 1 ∧ n + 1 ≤ N), and_self]
    rw [show n + 1 - (j + 1) + 1 = n - j + 1 by omega,
      show n + 1 - (j + 1) = n - j by omega,
      show N - (j + 1) + 1 = N - j by omega,
      show N - (j + 1) = N - j - 1 by omega,
      show N - (n + 1) + 1 = N - n by omega]
  have hinit : mDualCoeff N m (n + 1) 0 = 1 - ∑ i ∈ Finset.range (n + 1), m N (N - i) := by
    simp only [mDualCoeff, ↓reduceIte]
    refine congrArg (1 - ·) ?_
    have hsub : ∑ r ∈ Finset.Icc 1 (n + 1), mDualCoeffPos N m (n + 1) r =
        ∑ r ∈ Finset.Icc 1 (n + 1), mDualCoeff N m (n + 1) r :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [Finset.mem_Icc] at hr
        simp only [mDualCoeff, show r ≠ 0 by omega, ↓reduceIte]
    rw [hsub, sum_mDualCoeff_Icc_one_eq m (by omega), show N - (n + 1) + 1 = N - n by omega,
      show N + 1 = N - n + (n + 1) by omega,
      ← sum_range_shift_eq_Ico (N - n) (n + 1) (m N)]
    have hrev : ∑ k ∈ Finset.range (n + 1), m N (N - n + k) =
        ∑ i ∈ Finset.range (n + 1), m N (N - i) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin := Finset.mem_range.mp hi
      congr 1; omega
    exact hrev
  rw [htop, hmid, hinit]
  abel

/-! ### 2. First-order residual expansion and Lemma 2 -/

/-- First-order boundary contribution `f_{i, j} = m^i_0 - m^j_0` (`0 ≤ i < j ≤ N`) in the
recursive expansion of `d_{i, j}`. -/
@[expose] def mannFirstOrder (m : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  m i 0 - m j 0

/-- Unfolding formula for `mannFirstOrder`. -/
theorem mannFirstOrder_def (m : ℕ → ℕ → ℝ) (i j : ℕ) :
    mannFirstOrder m i j = m i 0 - m j 0 := rfl

private def mannDualWeightAux (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ : ℝ) : ℕ → ℕ → ℝ
  | 0, i => if i < N then ℓ * m N (i + 1) else 0
  | d + 1, i =>
    if i < N - (d + 1) ∧ d + 1 ≤ N then
      ℓ * ∑ l ∈ (Finset.Icc (N - (d + 1) + 1) N).attach,
        ∑ k ∈ Finset.Ico (i + 1) l.1,
          simpleMannPlan m k l.1 (i + 1) (N - (d + 1) + 1) *
            mannDualWeightAux N m ℓ (N - l.1) k
    else 0
termination_by d _ => d
decreasing_by
  have hl := Finset.mem_Icc.mp l.2
  omega

/-- Backward-recursive coefficient `c_{i, j}` (`0 ≤ i < j ≤ N`) of `f_{i, j}` in the first-order
expansion of `mannResidualBound m ℓ N`. -/
def mannDualWeight (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ : ℝ) (i j : ℕ) : ℝ :=
  if j ≤ N then mannDualWeightAux N m ℓ (N - j) i else 0

/-- Terminal-column formula `c_{n, N} = ℓ m^N_{n + 1}` for `0 ≤ n < N`. -/
theorem mannDualWeight_top {N : ℕ} (m : ℕ → ℕ → ℝ) (ℓ : ℝ) {n : ℕ} (hn : n < N) :
    mannDualWeight N m ℓ n N = ℓ * m N (n + 1) := by
  simp only [mannDualWeight, le_rfl, ↓reduceIte, Nat.sub_self, mannDualWeightAux, hn]

/-- Backward recurrence
`c_{i, j} = ℓ ∑_{l = j + 1}^N ∑_{k = i + 1}^{l - 1} z^{k, l}_{i + 1, j + 1} c_{k, l}`
for `0 ≤ i < j < N`. -/
theorem mannDualWeight_rec {N : ℕ} (m : ℕ → ℕ → ℝ) (ℓ : ℝ) {i j : ℕ} (hij : i < j) (hj : j < N) :
    mannDualWeight N m ℓ i j =
      ℓ * ∑ l ∈ Finset.Icc (j + 1) N,
        ∑ k ∈ Finset.Ico (i + 1) l,
          simpleMannPlan m k l (i + 1) (j + 1) * mannDualWeight N m ℓ k l := by
  have hd : N - j = (N - j - 1) + 1 := by omega
  rw [mannDualWeight, ite_eq_left_iff.mpr (fun h ↦ absurd hj.le h), hd]
  simp only [mannDualWeightAux]
  rw [show N - j - 1 + 1 = N - j by omega, show N - (N - j) = j by omega,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hij, Nat.sub_le N j⟩ h)]
  congr 1
  rw [← Finset.sum_attach (Finset.Icc (j + 1) N)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl := Finset.mem_Icc.mp l.2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mannDualWeight, ite_eq_left_iff.mpr (fun h ↦ absurd hl.2 h)]

private lemma mannOTDist_eq_firstOrder_add_sum {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N m) (hmono : IsMonotoneMann N m) (hsim : IsSimpleOTMann N m)
    (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) {k l : ℕ} (hkl : k < l) (hl : l ≤ N) :
    mannOTDist m ℓ (k : ℤ) (l : ℤ) =
      mannFirstOrder m k l +
        ∑ j ∈ Finset.Icc 1 (l - 1), ∑ i ∈ Finset.range j,
          ℓ * simpleMannPlan m k l (i + 1) (j + 1) * mannOTDist m ℓ (i : ℤ) (j : ℤ) := by
  rw [mannOTDist_eq_simpleMannPlan hm hmono hsim hℓ₀ hℓ₁ hkl.le hl, Finset.sum_range_succ']
  have hs0 : (∑ t ∈ Finset.range (l + 1),
        simpleMannPlan m k l 0 t * (ℓ * mannOTDist m ℓ (((0 : ℕ) : ℤ) - 1) ((t : ℤ) - 1))) =
      mannFirstOrder m k l := by
    rw [show l + 1 = (l - 1 + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ',
      show l - 1 + 1 = l by omega]
    have h00 : simpleMannPlan m k l 0 0 *
        (ℓ * mannOTDist m ℓ (((0 : ℕ) : ℤ) - 1) (((0 : ℕ) : ℤ) - 1)) = 0 := by
      rw [show (((0 : ℕ) : ℤ) - 1) = -1 from rfl, mannOTDist_neg_one_neg_one]; ring
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk1
    · have h0l : simpleMannPlan m 0 l 0 l *
          (ℓ * mannOTDist m ℓ (((0 : ℕ) : ℤ) - 1) ((l : ℤ) - 1)) =
          1 - ∑ r ∈ Finset.range l, m l r := by
        have hlm : ((l : ℤ) - 1) = ((l - 1 : ℕ) : ℤ) := by omega
        rw [show (((0 : ℕ) : ℤ) - 1) = -1 from rfl, hlm, mannOTDist_neg_one_nat,
          mul_one_div_cancel hℓ₀.ne', mul_one, simpleMannPlan_def, hm.zero_zero,
          Nat.Ico_zero_eq_range,
          ite_eq_right_iff.mpr (fun h : 0 = l ↦ by omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd hkl h)]
        split_ifs <;> first | exfalso; omega | rfl
      have hmid : ∑ t ∈ Finset.range (l - 1),
          simpleMannPlan m 0 l 0 (t + 1) *
            (ℓ * mannOTDist m ℓ (((0 : ℕ) : ℤ) - 1) (((t + 1 : ℕ) : ℤ) - 1)) =
          ∑ t ∈ Finset.range (l - 1), m l (t + 1) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htl := Finset.mem_range.mp ht
        have htm : (((t + 1 : ℕ) : ℤ) - 1) = (t : ℤ) := by omega
        rw [show (((0 : ℕ) : ℤ) - 1) = -1 from rfl, htm, mannOTDist_neg_one_nat,
          mul_one_div_cancel hℓ₀.ne', mul_one, simpleMannPlan_def,
          ite_eq_right_iff.mpr (fun _ : 0 = l ↦ by omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd hkl h),
          ite_eq_right_iff.mpr (fun _ ↦ by omega),
          ite_eq_left_iff.mpr (fun _ ↦ by omega)]
      have htot := hm.sum_eq_one hl
      have htot' := htot
      rw [Finset.sum_range_succ] at htot
      rw [Finset.sum_range_succ', show l = (l - 1) + 1 by omega, Finset.sum_range_succ,
        show l - 1 + 1 = l by omega] at htot'
      rw [h00, hmid, h0l, mannFirstOrder_def, hm.zero_zero]
      linarith
    · have h0l : simpleMannPlan m k l 0 l *
          (ℓ * mannOTDist m ℓ (((0 : ℕ) : ℤ) - 1) ((l : ℤ) - 1)) =
          mannFirstOrder m k l := by
        have hlm : ((l : ℤ) - 1) = ((l - 1 : ℕ) : ℤ) := by omega
        rw [show (((0 : ℕ) : ℤ) - 1) = -1 from rfl, hlm, mannOTDist_neg_one_nat,
          mul_one_div_cancel hℓ₀.ne', mul_one, mannFirstOrder_def, simpleMannPlan_def,
          ite_eq_right_iff.mpr (fun _ : k = l ↦ by omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd hkl h),
          ite_eq_right_iff.mpr (fun _ ↦ by omega),
          ite_eq_right_iff.mpr (fun _ ↦ by omega),
          ite_eq_left_iff.mpr (fun _ ↦ by omega)]
      have hmid : ∑ t ∈ Finset.range (l - 1),
          simpleMannPlan m k l 0 (t + 1) *
            (ℓ * mannOTDist m ℓ (((0 : ℕ) : ℤ) - 1) (((t + 1 : ℕ) : ℤ) - 1)) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have htl := Finset.mem_range.mp ht
        rw [simpleMannPlan_def,
          ite_eq_right_iff.mpr (fun _ : k = l ↦ by omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd hkl h),
          ite_eq_right_iff.mpr (fun _ ↦ by omega),
          ite_eq_right_iff.mpr (fun _ ↦ by omega),
          ite_eq_right_iff.mpr (fun _ ↦ by omega),
          ite_eq_right_iff.mpr (fun _ ↦ by omega)]
        ring
      rw [h00, hmid, add_zero, zero_add, h0l]
  rw [hs0, add_comm]
  congr 1
  have hshift : ∀ s ∈ Finset.range k,
      (∑ t ∈ Finset.range (l + 1),
        simpleMannPlan m k l (s + 1) t *
          (ℓ * mannOTDist m ℓ (((s + 1 : ℕ) : ℤ) - 1) ((t : ℤ) - 1))) =
      ∑ j ∈ Finset.Icc 1 (l - 1),
        ℓ * simpleMannPlan m k l (s + 1) (j + 1) * mannOTDist m ℓ (s : ℤ) (j : ℤ) := by
    intro s hs
    have hsk := Finset.mem_range.mp hs
    rw [Finset.sum_range_succ']
    have ht0 : simpleMannPlan m k l (s + 1) 0 *
        (ℓ * mannOTDist m ℓ (((s + 1 : ℕ) : ℤ) - 1) (((0 : ℕ) : ℤ) - 1)) = 0 := by
      rw [simpleMannPlan_def,
        ite_eq_right_iff.mpr (fun _ : k = l ↦ by omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd hkl h),
        ite_eq_right_iff.mpr (fun _ ↦ by omega),
        ite_eq_right_iff.mpr (fun _ ↦ by omega),
        ite_eq_right_iff.mpr (fun _ ↦ by omega),
        ite_eq_right_iff.mpr (fun _ ↦ by omega)]
      ring
    rw [ht0, add_zero]
    have hicc : Finset.Icc 1 (l - 1) = Finset.Ico 1 l := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hpad : (∑ t ∈ Finset.range l,
          simpleMannPlan m k l (s + 1) (t + 1) *
            (ℓ * mannOTDist m ℓ (((s + 1 : ℕ) : ℤ) - 1) (((t + 1 : ℕ) : ℤ) - 1))) =
        ∑ t ∈ Finset.range (l - 1),
          simpleMannPlan m k l (s + 1) (1 + t + 1) *
            (ℓ * mannOTDist m ℓ (((s + 1 : ℕ) : ℤ) - 1) (((1 + t + 1 : ℕ) : ℤ) - 1)) := by
      have hl_eq : Finset.range l = Finset.range ((l - 1) + 1) := by congr 1; omega
      rw [hl_eq, Finset.sum_range_succ']
      have h0 : simpleMannPlan m k l (s + 1) (0 + 1) *
          (ℓ * mannOTDist m ℓ (((s + 1 : ℕ) : ℤ) - 1) (((0 + 1 : ℕ) : ℤ) - 1)) = 0 := by
        rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs1
        · rw [show (((0 + 1 : ℕ) : ℤ) - 1) = (0 : ℤ) from rfl,
            mannOTDist_self hm hℓ₀ (i := (0 : ℤ)) (by omega) (by omega)]
          ring
        · rw [simpleMannPlan_def,
            ite_eq_right_iff.mpr (fun _ : k = l ↦ by omega),
            ite_eq_left_iff.mpr (fun h ↦ absurd hkl h),
            ite_eq_right_iff.mpr (fun _ ↦ by omega),
            ite_eq_right_iff.mpr (fun _ ↦ by omega),
            ite_eq_right_iff.mpr (fun _ ↦ by omega),
            ite_eq_right_iff.mpr (fun _ ↦ by omega)]
          ring
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun t _ ↦ by rw [add_comm 1 t]
    rw [hicc, show l = 1 + (l - 1) by omega, ← sum_range_shift_eq_Ico 1 (l - 1),
      show 1 + (l - 1) = l by omega, hpad]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsm : (((s + 1 : ℕ) : ℤ) - 1) = (s : ℤ) := by omega
    have htm : (((1 + t + 1 : ℕ) : ℤ) - 1) = ((1 + t : ℕ) : ℤ) := by omega
    rw [hsm, htm]; ring
  rw [Finset.sum_congr rfl hshift, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj1, hjl⟩ := Finset.mem_Icc.mp hj
  rcases le_or_gt k j with hkj | hjk
  · have hsub : Finset.range k ⊆ Finset.range j := Finset.range_mono hkj
    rw [← Finset.sum_subset hsub]
    intro i hi hni
    rw [Finset.mem_range] at hi hni
    simp only [simpleMannPlan_def, hkl.ne, hkl, ↓reduceIte]
    split_ifs <;> first | exfalso; omega | ring
  · have hsub : Finset.range j ⊆ Finset.range k := Finset.range_mono hjk.le
    rw [Finset.sum_subset hsub]
    intro i hi hni
    rw [Finset.mem_range] at hi hni
    rcases eq_or_lt_of_le (Nat.not_lt.mp hni) with rfl | hji
    · rw [mannOTDist_self hm hℓ₀ (by omega) (by omega)]; ring
    · simp only [simpleMannPlan_def, hkl.ne, hkl, ↓reduceIte]
      split_ifs <;> first | exfalso; omega | ring

/-- Lemma 2: under `IsMannCoeffs`, `IsMonotoneMann`, and
`IsSimpleOTMann`, the recursive residual bound expands in terms of first-order differences
`f_{i, j} = m^i_0 - m^j_0` and backward weights `c_{i, j}` as
`R_N = 1 - ∑_{j=1}^N m^N_j + ∑_{0 ≤ i < j ≤ N} c_{i, j} f_{i, j}`. -/
theorem mannResidualBound_eq_firstOrder_sum {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N m) (hmono : IsMonotoneMann N m) (hsim : IsSimpleOTMann N m)
    (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    mannResidualBound N m ℓ =
      (1 - ∑ j ∈ Finset.Icc 1 N, m N j) +
        ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range j,
          mannDualWeight N m ℓ i j * mannFirstOrder m i j := by
  have hres : mannResidualBound N m ℓ =
      (1 - ∑ j ∈ Finset.Icc 1 N, m N j) +
        ∑ i ∈ Finset.range N, mannDualWeight N m ℓ i N * mannOTDist m ℓ (i : ℤ) (N : ℤ) := by
    rw [mannResidualBound_def, Finset.sum_range_succ']
    have h0 : m N 0 * (ℓ * mannOTDist m ℓ (((0 : ℕ) : ℤ) - 1) (N : ℤ)) = m N 0 := by
      rw [show (((0 : ℕ) : ℤ) - 1) = -1 from rfl, mannOTDist_neg_one_nat,
        mul_one_div_cancel hℓ₀.ne', mul_one]
    have hm0 : m N 0 = 1 - ∑ j ∈ Finset.Icc 1 N, m N j := by
      have hsum := hm.sum_eq_one le_rfl
      rw [Finset.sum_range_succ'] at hsum
      have hsh : ∑ k ∈ Finset.range N, m N (k + 1) = ∑ t ∈ Finset.Icc 1 N, m N t := by
        have hicc : Finset.Icc 1 N = Finset.Ico 1 (1 + N) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hicc, ← sum_range_shift_eq_Ico 1 N (m N)]
        exact Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
      rw [hsh] at hsum
      linarith
    rw [h0, hm0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN := Finset.mem_range.mp hi
    rw [mannDualWeight_top m ℓ hiN, show (((i + 1 : ℕ) : ℤ) - 1) = (i : ℤ) by omega]
    ring
  rw [hres]
  congr 1
  have hexp : ∑ l ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range l,
        mannDualWeight N m ℓ k l * mannOTDist m ℓ (k : ℤ) (l : ℤ) =
      (∑ l ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range l,
        mannDualWeight N m ℓ k l * mannFirstOrder m k l) +
      ∑ j ∈ Finset.Icc 1 (N - 1), ∑ i ∈ Finset.range j,
        mannDualWeight N m ℓ i j * mannOTDist m ℓ (i : ℤ) (j : ℤ) := by
    have hstep : ∑ l ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range l,
          mannDualWeight N m ℓ k l * mannOTDist m ℓ (k : ℤ) (l : ℤ) =
        (∑ l ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range l,
          mannDualWeight N m ℓ k l * mannFirstOrder m k l) +
        ∑ l ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range l,
          ∑ j ∈ Finset.Icc 1 (l - 1), ∑ i ∈ Finset.range j,
            mannDualWeight N m ℓ k l *
              (ℓ * simpleMannPlan m k l (i + 1) (j + 1) * mannOTDist m ℓ (i : ℤ) (j : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkl := Finset.mem_range.mp hk
      rw [mannOTDist_eq_firstOrder_add_sum hm hmono hsim hℓ₀ hℓ₁ hkl hl.2, mul_add,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hstep]
    congr 1
    -- Reorder the 4-fold sum `(l, k, j, i)` to `(j, i, l, k)` and apply `mannDualWeight_rec`
    have hreord :
        (∑ l ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range l,
          ∑ j ∈ Finset.Icc 1 (l - 1), ∑ i ∈ Finset.range j,
            mannDualWeight N m ℓ k l *
              (ℓ * simpleMannPlan m k l (i + 1) (j + 1) * mannOTDist m ℓ (i : ℤ) (j : ℤ))) =
        ∑ j ∈ Finset.Icc 1 (N - 1), ∑ i ∈ Finset.range j,
          (ℓ * ∑ l ∈ Finset.Icc (j + 1) N, ∑ k ∈ Finset.Ico (i + 1) l,
            simpleMannPlan m k l (i + 1) (j + 1) * mannDualWeight N m ℓ k l) *
            mannOTDist m ℓ (i : ℤ) (j : ℤ) := by
      let S₁ := (Finset.Icc 1 N).sigma fun l ↦ Finset.range l
      let S₂ := (Finset.Icc 1 (N - 1)).sigma fun j ↦ Finset.range j
      have hlhs :
          (∑ l ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range l,
            ∑ j ∈ Finset.Icc 1 (l - 1), ∑ i ∈ Finset.range j,
              mannDualWeight N m ℓ k l *
                (ℓ * simpleMannPlan m k l (i + 1) (j + 1) * mannOTDist m ℓ (i : ℤ) (j : ℤ))) =
          ∑ p ∈ S₁, ∑ q ∈ S₂,
            if q.1 < p.1 then
              mannDualWeight N m ℓ p.2 p.1 *
                (ℓ * simpleMannPlan m p.2 p.1 (q.2 + 1) (q.1 + 1) *
                  mannOTDist m ℓ (q.2 : ℤ) (q.1 : ℤ))
            else 0 := by
        dsimp only [S₁, S₂]
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Finset.mem_Icc] at hl
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_sigma]
        have hsub : Finset.Icc 1 (l - 1) ⊆ Finset.Icc 1 (N - 1) := fun j hj ↦ by
          rw [Finset.mem_Icc] at hj ⊢; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j < l) h).symm
        · intro j hj hnj
          rw [Finset.mem_Icc] at hj hnj
          exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by
            dsimp only at h; omega
      have hrhs :
          (∑ j ∈ Finset.Icc 1 (N - 1), ∑ i ∈ Finset.range j,
            (ℓ * ∑ l ∈ Finset.Icc (j + 1) N, ∑ k ∈ Finset.Ico (i + 1) l,
              simpleMannPlan m k l (i + 1) (j + 1) * mannDualWeight N m ℓ k l) *
              mannOTDist m ℓ (i : ℤ) (j : ℤ)) =
          ∑ q ∈ S₂, ∑ p ∈ S₁,
            if q.1 < p.1 then
              mannDualWeight N m ℓ p.2 p.1 *
                (ℓ * simpleMannPlan m p.2 p.1 (q.2 + 1) (q.1 + 1) *
                  mannOTDist m ℓ (q.2 : ℤ) (q.1 : ℤ))
            else 0 := by
        dsimp only [S₁, S₂]
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij := Finset.mem_range.mp hi
        rw [Finset.sum_sigma, Finset.mul_sum, Finset.sum_mul]
        have hsub : Finset.Icc (j + 1) N ⊆ Finset.Icc 1 N := fun l hl ↦ by
          rw [Finset.mem_Icc] at hl ⊢; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [Finset.mem_Icc] at hl
          rw [Finset.mul_sum, Finset.sum_mul]
          have hsub_k : Finset.Ico (i + 1) l ⊆ Finset.range l := fun k hk ↦ by
            rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
          rw [← Finset.sum_subset hsub_k]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j < l) h]
            ring
          · intro k hk hnk
            rw [Finset.mem_range] at hk; rw [Finset.mem_Ico] at hnk
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j < l) h, simpleMannPlan_def,
              ite_eq_right_iff.mpr fun h : k = l ↦ by omega,
              ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k < l) h]
            dsimp only
            split_ifs <;> first | exfalso; omega | ring
        · intro l hl hnl
          rw [Finset.mem_Icc] at hl hnl
          exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by
            dsimp only at h; omega
      rw [hlhs, hrhs, Finset.sum_comm]
    rw [hreord]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij := Finset.mem_range.mp hi
    rw [← mannDualWeight_rec m ℓ hij (by omega)]
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN1
  · simp
  · have hsplit : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N ∉ Finset.Icc 1 (N - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem]
    rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem] at hexp
    linarith

/-! ### 3. Quadrangle-dual weight identity & M-duality -/

/-- Dual plan correspondence: for `1 ≤ k ≤ i < j ≤ N` and `k < l ≤ j`,
`Δ^2 z^{N - l + 1, N - k + 1}_{N - j + 1, N - i + 1}(m) = z^{i, j}_{k, l}(m^M)`. -/
theorem delta2SimplePlan_dual_eq_simpleMannPlan {N : ℕ} {m : ℕ → ℕ → ℝ} (hm : IsMannCoeffs N m)
    {k i l j : ℕ} (hk1 : 1 ≤ k) (hki : k ≤ i) (hij : i < j) (hj : j ≤ N) (hkl : k < l)
    (hlj : l ≤ j) :
    delta2SimplePlan m (N - l + 1) (N - k + 1) (N - j + 1) (N - i + 1) =
      simpleMannPlan (mDualCoeff N m) i j k l := by
  rw [delta2SimplePlan_eq_cases hm (by omega : 1 ≤ N - l + 1) (by omega : N - l + 1 < N - k + 1)
    (by omega : N - k + 1 ≤ N), simpleMannPlan_def]
  simp only [hij.ne, hij, ↓reduceIte]
  by_cases h1 : k = i ∧ i + 1 ≤ l ∧ l ≤ j - 1
  · rcases h1 with ⟨rfl, hil, hlj'⟩
    rw [mDualCoeff_pos_eq_Ico m (by omega : 1 ≤ l) hlj hj,
      show N - l + 1 - 1 = N - l by omega,
      show N - l + 1 + 1 = N - l + 2 by omega]
    have hsplit : Finset.Ico (N - j + 1) (N - l + 2) =
        insert (N - l + 1) (Finset.Ico (N - j + 1) (N - l + 1)) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    split_ifs <;> first | exfalso; omega | (rw [Finset.sum_sub_distrib]; linarith)
  · by_cases h2 : k < i ∧ l = j
    · obtain ⟨hki', hlj_eq⟩ := h2
      rw [hlj_eq, mDualCoeff_pos_eq_Ico m hk1 hki'.le (hij.le.trans hj),
        mDualCoeff_pos_eq_Ico m hk1 (hki'.le.trans hij.le) hj,
        show N - k + 1 - 1 = N - k by omega]
      have h1' : (∑ t ∈ Finset.Ico (N - i + 1) (N - k + 2), m (N - k + 1) t) -
          (∑ t ∈ Finset.Ico (N - j + 1) (N - k + 2), m (N - k + 1) t) =
          -∑ t ∈ Finset.Ico (N - j + 1) (N - i + 1), m (N - k + 1) t := by
        rw [← Finset.sum_Ico_consecutive (m (N - k + 1))
          (by omega : N - j + 1 ≤ N - i + 1) (by omega : N - i + 1 ≤ N - k + 2)]
        ring
      have h2' : (∑ t ∈ Finset.Ico (N - j + 1) (N - k + 1), m (N - k) t) -
          (∑ t ∈ Finset.Ico (N - i + 1) (N - k + 1), m (N - k) t) =
          ∑ t ∈ Finset.Ico (N - j + 1) (N - i + 1), m (N - k) t := by
        rw [← Finset.sum_Ico_consecutive (m (N - k))
          (by omega : N - j + 1 ≤ N - i + 1) (by omega : N - i + 1 ≤ N - k + 1)]
        ring
      rw [Finset.sum_sub_distrib]
      split_ifs <;> first | exfalso; omega | linarith
    · by_cases h3 : k = i ∧ l = j
      · obtain ⟨hki_eq, hlj_eq⟩ := h3
        have hico_j : Finset.Ico i j = Finset.Ico i (j - 1 + 1) := by congr 1; omega
        rw [hki_eq, hlj_eq, hico_j, mDualCoeff_diag m (by omega : 1 ≤ i) (hij.le.trans hj),
          sum_mDualCoeff_Ico_eq m (by omega : 1 ≤ i) (by omega : i ≤ j - 1) (by omega) hj,
          show N - (j - 1) = N - j + 1 by omega,
          show N - j + 1 + 1 = (N - j + 1) + 1 by omega,
          Nat.Ico_succ_singleton, Finset.sum_singleton]
        have hsplit : Finset.Ico (N - j + 1) (N - i + 2) =
            insert (N - i + 1) (Finset.Ico (N - j + 1) (N - i + 1)) := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        split_ifs <;> first | exfalso; omega | linarith
      · split_ifs <;> first | exfalso; omega | rfl

/-- Proposition 2: under `IsMannCoeffs`, `IsMonotoneMann`, and
`IsSimpleOTMann`, for every `0 ≤ i < j ≤ N`,
`ℓ Δ^2 d_{i, j} = (c_{N - j, N - i})^M`. -/
theorem mul_mannDelta2Dist_eq_mannDualWeight {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N m) (hmono : IsMonotoneMann N m) (hsim : IsSimpleOTMann N m)
    (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    ∀ {i j : ℕ}, i < j → j ≤ N →
      ℓ * mannDelta2Dist m ℓ (i : ℤ) (j : ℤ) =
        mannDualWeight N (mDualCoeff N m) ℓ (N - j) (N - i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro j hij hj
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
    · rw [Nat.cast_zero, mannDelta2Dist_zero_nat hm hℓ₀ hij hj, Nat.sub_zero,
        mannDualWeight_top (mDualCoeff N m) ℓ (by omega : N - j < N),
        show N - j + 1 = N - (j - 1) by omega,
        mDualCoeff_pos_eq_Ico m (by omega : 1 ≤ N - (j - 1)) (Nat.sub_le N _) le_rfl,
        show N - N + 1 = 1 by omega,
        show N - (N - (j - 1)) + 2 = j + 1 by omega,
        show N - (N - (j - 1)) + 1 = j by omega,
        show N - (N - (j - 1)) = j - 1 by omega]
      have hs1 := hm.sum_eq_one hj
      rw [Finset.sum_range_succ'] at hs1
      have hsh1 : ∑ k ∈ Finset.range j, m j (k + 1) = ∑ t ∈ Finset.Ico 1 (j + 1), m j t := by
        rw [show j + 1 = 1 + j by omega, ← sum_range_shift_eq_Ico 1 j (m j)]
        exact Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
      have hs2 := hm.sum_eq_one (by omega : j - 1 ≤ N)
      rw [Finset.sum_range_succ', show j - 1 = 0 + (j - 1) by omega, zero_add] at hs2
      have hsh2 : ∑ k ∈ Finset.range (j - 1), m (j - 1) (k + 1) =
          ∑ t ∈ Finset.Ico 1 j, m (j - 1) t := by
        have hicc : Finset.Ico 1 j = Finset.Ico 1 (1 + (j - 1)) := by congr 1; omega
        rw [hicc, ← sum_range_shift_eq_Ico 1 (j - 1) (m (j - 1))]
        refine Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
      rw [hsh1] at hs1; rw [hsh2] at hs2
      congr 1
      linarith
    · rw [mannDelta2Dist_eq_sum hm hmono hsim hℓ₀ hℓ₁ hi1 hij hj,
        mannDualWeight_rec (mDualCoeff N m) ℓ (by omega : N - j < N - i) (by omega : N - i < N)]
      simp_rw [Finset.mul_sum]
      have hlhs :
          (∑ l ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc 1 i,
            ℓ * (delta2SimplePlan m i j k l *
              (ℓ * mannDelta2Dist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)))) =
          ∑ k ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc (k + 1) j,
            ℓ * (delta2SimplePlan m i j k l *
              mannDualWeight N (mDualCoeff N m) ℓ (N - l + 1) (N - k + 1)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hsub : Finset.Icc (k + 1) j ⊆ Finset.Icc 1 j := fun l hl ↦ by
          rw [Finset.mem_Icc] at hl ⊢; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [Finset.mem_Icc] at hl
          have hkm : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
          have hlm : ((l : ℤ) - 1) = ((l - 1 : ℕ) : ℤ) := by omega
          rw [hkm, hlm, ih (k - 1) (by omega) (by omega : k - 1 < l - 1) (by omega : l - 1 ≤ N),
            show N - (l - 1) = N - l + 1 by omega, show N - (k - 1) = N - k + 1 by omega]
        · intro l hl hnl
          rw [Finset.mem_Icc] at hl hnl
          rw [delta2SimplePlan_eq_zero_of_le hm hi1 hij hj (by omega : l ≤ k)]
          ring
      rw [hlhs]
      let S₁ := (Finset.Icc 1 i).sigma fun k ↦ Finset.Icc (k + 1) j
      let S₂ := (Finset.Icc (N - i + 1) N).sigma fun L ↦ Finset.Ico (N - j + 1) L
      have h1 :
          (∑ k ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc (k + 1) j,
            ℓ * (delta2SimplePlan m i j k l *
              mannDualWeight N (mDualCoeff N m) ℓ (N - l + 1) (N - k + 1))) =
          ∑ p ∈ S₁,
            ℓ * (delta2SimplePlan m i j p.1 p.2 *
              mannDualWeight N (mDualCoeff N m) ℓ (N - p.2 + 1) (N - p.1 + 1)) := by
        dsimp only [S₁]
        rw [Finset.sum_sigma]
      have h2 :
          (∑ L ∈ Finset.Icc (N - i + 1) N, ∑ K ∈ Finset.Ico (N - j + 1) L,
            ℓ * (simpleMannPlan (mDualCoeff N m) K L (N - j + 1) (N - i + 1) *
              mannDualWeight N (mDualCoeff N m) ℓ K L)) =
          ∑ q ∈ S₂,
            ℓ * (simpleMannPlan (mDualCoeff N m) q.2 q.1 (N - j + 1) (N - i + 1) *
              mannDualWeight N (mDualCoeff N m) ℓ q.2 q.1) := by
        dsimp only [S₂]
        rw [Finset.sum_sigma]
      rw [h1, h2]
      refine Finset.sum_bij (fun p _ ↦ ⟨N - p.1 + 1, N - p.2 + 1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨p1, p2⟩ hp
        dsimp only [S₁, S₂] at hp ⊢
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico] at hp ⊢
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · rintro ⟨p1, p2⟩ hp₁ ⟨q1, q2⟩ hp₂ heq
        dsimp only [S₁] at hp₁ hp₂
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
        have hfst := congrArg Sigma.fst heq
        have hsnd := congrArg Sigma.snd heq
        dsimp only at hfst hsnd
        simp only [Sigma.mk.inj_iff, heq_eq_eq]
        exact ⟨by omega, by omega⟩
      · rintro ⟨q1, q2⟩ hq
        refine ⟨⟨N - q1 + 1, N - q2 + 1⟩, ?_, ?_⟩
        · dsimp only [S₁, S₂] at hq ⊢
          simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico] at hq ⊢
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        · dsimp only [S₂] at hq
          simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico] at hq
          simp only [Sigma.mk.inj_iff, heq_eq_eq]
          exact ⟨by omega, by omega⟩
      · rintro ⟨p1, p2⟩ hp
        dsimp only [S₁] at hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
        have hp1 : 1 ≤ p1 := hp.1.1
        have hp1i : p1 ≤ i := hp.1.2
        have hp2 : p1 + 1 ≤ p2 := hp.2.1
        have hp2j : p2 ≤ j := hp.2.2
        have hd2 := delta2SimplePlan_dual_eq_simpleMannPlan hm (k := N - j + 1)
          (i := N - p2 + 1) (l := N - i + 1) (j := N - p1 + 1) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
        rw [show N - (N - i + 1) + 1 = i by omega,
          show N - (N - j + 1) + 1 = j by omega,
          show N - (N - p1 + 1) + 1 = p1 by omega,
          show N - (N - p2 + 1) + 1 = p2 by omega] at hd2
        exact congrArg
          (fun x ↦ ℓ * (x * mannDualWeight N (mDualCoeff N m) ℓ (N - p2 + 1) (N - p1 + 1))) hd2

/-- Theorem 1 (`\label{thm:m-dual}`, M-duality theorem for `mannResidualBound`): under
`IsMannCoeffs`, `IsMonotoneMann`, and `IsSimpleOTMann`, the M-dual Mann iteration has the exact
same tight residual bound `R({m^n_i}^M, ℓ) = R({m^n_i}, ℓ)`. -/
theorem mannResidualBound_mDualCoeff {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N m) (hmono : IsMonotoneMann N m) (hsim : IsSimpleOTMann N m)
    (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    mannResidualBound N (mDualCoeff N m) ℓ = mannResidualBound N m ℓ := by
  have hmD := isMannCoeffs_mDualCoeff hm hmono
  obtain ⟨hmonoD, hsimD⟩ := isMonotoneMann_and_isSimpleOTMann_mDualCoeff_of hm hmono hsim
  rw [mannResidualBound_eq_firstOrder_sum hmD hmonoD hsimD hℓ₀ hℓ₁,
    mannResidualBound_def, Finset.sum_range_succ']
  have h0 : m N 0 * (ℓ * mannOTDist m ℓ (((0 : ℕ) : ℤ) - 1) (N : ℤ)) =
      1 - ∑ j ∈ Finset.Icc 1 N, mDualCoeff N m N j := by
    rw [show (((0 : ℕ) : ℤ) - 1) = -1 from rfl, mannOTDist_neg_one_nat,
      mul_one_div_cancel hℓ₀.ne', mul_one,
      sum_mDualCoeff_Icc_one_eq m le_rfl, Nat.sub_self, zero_add]
    have hsum := hm.sum_eq_one le_rfl
    rw [Finset.sum_range_succ'] at hsum
    have hsh : ∑ k ∈ Finset.range N, m N (k + 1) = ∑ t ∈ Finset.Ico 1 (N + 1), m N t := by
      rw [show N + 1 = 1 + N by omega, ← sum_range_shift_eq_Ico 1 N (m N)]
      exact Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
    rw [hsh] at hsum
    linarith
  rw [h0, add_comm]
  congr 1
  have hsum_i :
      (∑ i ∈ Finset.range N,
        m N (i + 1) * (ℓ * mannOTDist m ℓ (((i + 1 : ℕ) : ℤ) - 1) (N : ℤ))) =
      ∑ i ∈ Finset.range N, ∑ l ∈ Finset.Icc (i + 1) N, ∑ k ∈ Finset.range (i + 1),
        m N (i + 1) * (ℓ * mannDelta2Dist m ℓ (k : ℤ) (l : ℤ)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN := Finset.mem_range.mp hi
    rw [show (((i + 1 : ℕ) : ℤ) - 1) = (i : ℤ) by omega,
      ← sum_sum_mannDelta2Dist_eq hm hℓ₀ hiN.le le_rfl]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_i]
  let S₁ := (Finset.Icc 1 N).sigma fun l ↦ Finset.range l
  let S₂ := (Finset.Icc 1 N).sigma fun L ↦ Finset.range L
  have hreind :
      (∑ i ∈ Finset.range N, ∑ l ∈ Finset.Icc (i + 1) N, ∑ k ∈ Finset.range (i + 1),
        m N (i + 1) * (ℓ * mannDelta2Dist m ℓ (k : ℤ) (l : ℤ))) =
      ∑ L ∈ Finset.Icc 1 N, ∑ K ∈ Finset.range L,
        mannDualWeight N (mDualCoeff N m) ℓ K L * mannFirstOrder (mDualCoeff N m) K L := by
    have h1 :
        (∑ i ∈ Finset.range N, ∑ l ∈ Finset.Icc (i + 1) N, ∑ k ∈ Finset.range (i + 1),
          m N (i + 1) * (ℓ * mannDelta2Dist m ℓ (k : ℤ) (l : ℤ))) =
        ∑ p ∈ S₁, (∑ i ∈ Finset.Ico p.2 p.1, m N (i + 1)) *
          (ℓ * mannDelta2Dist m ℓ (p.2 : ℤ) (p.1 : ℤ)) := by
      dsimp only [S₁]
      rw [Finset.sum_sigma]
      have hpad :
          (∑ i ∈ Finset.range N, ∑ l ∈ Finset.Icc (i + 1) N, ∑ k ∈ Finset.range (i + 1),
            m N (i + 1) * (ℓ * mannDelta2Dist m ℓ (k : ℤ) (l : ℤ))) =
          ∑ l ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range l, ∑ i ∈ Finset.Ico k l,
            m N (i + 1) * (ℓ * mannDelta2Dist m ℓ (k : ℤ) (l : ℤ)) := by
        have hlhs_sim :
            (∑ i ∈ Finset.range N, ∑ l ∈ Finset.Icc (i + 1) N, ∑ k ∈ Finset.range (i + 1),
              m N (i + 1) * (ℓ * mannDelta2Dist m ℓ (k : ℤ) (l : ℤ))) =
            ∑ i ∈ Finset.range N, ∑ l ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range N,
              if i < l ∧ k ≤ i then m N (i + 1) * (ℓ * mannDelta2Dist m ℓ (k : ℤ) (l : ℤ))
              else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiN := Finset.mem_range.mp hi
          have hsub_l : Finset.Icc (i + 1) N ⊆ Finset.Icc 1 N := fun l hl ↦ by
            rw [Finset.mem_Icc] at hl ⊢; omega
          rw [← Finset.sum_subset hsub_l]
          · refine Finset.sum_congr rfl fun l hl ↦ ?_
            rw [Finset.mem_Icc] at hl
            have hsub_k : Finset.range (i + 1) ⊆ Finset.range N := Finset.range_mono (by omega)
            rw [← Finset.sum_subset hsub_k]
            · refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hki := Finset.mem_range.mp hk
              exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h).symm
            · intro k hk hnk
              rw [Finset.mem_range] at hk hnk
              exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega)
          · intro l hl hnl
            rw [Finset.mem_Icc] at hl hnl
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)
        have hrhs_sim :
            (∑ l ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range l, ∑ i ∈ Finset.Ico k l,
              m N (i + 1) * (ℓ * mannDelta2Dist m ℓ (k : ℤ) (l : ℤ))) =
            ∑ i ∈ Finset.range N, ∑ l ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range N,
              if i < l ∧ k ≤ i then m N (i + 1) * (ℓ * mannDelta2Dist m ℓ (k : ℤ) (l : ℤ))
              else 0 := by
          have hpad_i :
              (∑ l ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range l, ∑ i ∈ Finset.Ico k l,
                m N (i + 1) * (ℓ * mannDelta2Dist m ℓ (k : ℤ) (l : ℤ))) =
              ∑ l ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range N,
                if i < l ∧ k ≤ i then m N (i + 1) * (ℓ * mannDelta2Dist m ℓ (k : ℤ) (l : ℤ))
                else 0 := by
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            rw [Finset.mem_Icc] at hl
            have hsub_k : Finset.range l ⊆ Finset.range N := Finset.range_mono hl.2
            rw [← Finset.sum_subset hsub_k]
            · refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkl := Finset.mem_range.mp hk
              have hsub_i : Finset.Ico k l ⊆ Finset.range N := fun i hi ↦ by
                rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
              rw [← Finset.sum_subset hsub_i]
              · refine Finset.sum_congr rfl fun i hi ↦ ?_
                rw [Finset.mem_Ico] at hi
                exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h).symm
              · intro i hi hni
                rw [Finset.mem_range] at hi; rw [Finset.mem_Ico] at hni
                exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2, h.1⟩ hni
            · intro k hk hnk
              rw [Finset.mem_range] at hk hnk
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              exact ite_eq_right_iff.mpr fun h ↦ absurd (lt_of_le_of_lt h.2 h.1) hnk
          calc
            (∑ l ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range l, ∑ i ∈ Finset.Ico k l,
              m N (i + 1) * (ℓ * mannDelta2Dist m ℓ (k : ℤ) (l : ℤ)))
            _ = ∑ l ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range N,
                if i < l ∧ k ≤ i then m N (i + 1) * (ℓ * mannDelta2Dist m ℓ (k : ℤ) (l : ℤ))
                else 0 := hpad_i
            _ = ∑ k ∈ Finset.range N, ∑ l ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range N,
                if i < l ∧ k ≤ i then m N (i + 1) * (ℓ * mannDelta2Dist m ℓ (k : ℤ) (l : ℤ))
                else 0 := Finset.sum_comm
            _ = ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range N, ∑ l ∈ Finset.Icc 1 N,
                if i < l ∧ k ≤ i then m N (i + 1) * (ℓ * mannDelta2Dist m ℓ (k : ℤ) (l : ℤ))
                else 0 := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ l ∈ Finset.Icc 1 N,
                if i < l ∧ k ≤ i then m N (i + 1) * (ℓ * mannDelta2Dist m ℓ (k : ℤ) (l : ℤ))
                else 0 := Finset.sum_comm
            _ = ∑ i ∈ Finset.range N, ∑ l ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range N,
                if i < l ∧ k ≤ i then m N (i + 1) * (ℓ * mannDelta2Dist m ℓ (k : ℤ) (l : ℤ))
                else 0 := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        rw [hlhs_sim, hrhs_sim]
      rw [hpad]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
    have h2 :
        (∑ L ∈ Finset.Icc 1 N, ∑ K ∈ Finset.range L,
          mannDualWeight N (mDualCoeff N m) ℓ K L * mannFirstOrder (mDualCoeff N m) K L) =
        ∑ q ∈ S₂,
          mannDualWeight N (mDualCoeff N m) ℓ q.2 q.1 *
            mannFirstOrder (mDualCoeff N m) q.2 q.1 := by
      dsimp only [S₂]
      rw [Finset.sum_sigma]
    rw [h1, h2]
    refine Finset.sum_bij (fun p _ ↦ ⟨N - p.2, N - p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨p1, p2⟩ hp
      dsimp only [S₁, S₂] at hp ⊢
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨p1, p2⟩ hp₁ ⟨q1, q2⟩ hp₂ heq
      dsimp only [S₁] at hp₁ hp₂
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp₁ hp₂
      have hfst := congrArg Sigma.fst heq
      have hsnd := congrArg Sigma.snd heq
      dsimp only at hfst hsnd
      simp only [Sigma.mk.inj_iff, heq_eq_eq]
      exact ⟨by omega, by omega⟩
    · rintro ⟨q1, q2⟩ hq
      refine ⟨⟨N - q2, N - q1⟩, ?_, ?_⟩
      · dsimp only [S₁, S₂] at hq ⊢
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq ⊢
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · dsimp only [S₂] at hq
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
        simp only [Sigma.mk.inj_iff, heq_eq_eq]
        exact ⟨by omega, by omega⟩
    · rintro ⟨p1, p2⟩ hp
      dsimp only [S₁] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
      rw [← mul_mannDelta2Dist_eq_mannDualWeight hm hmono hsim hℓ₀ hℓ₁ hp.2 hp.1.2,
        mannFirstOrder_def, mDualCoeff_zero_eq_sum hm (by omega : N - p1 ≤ N),
        mDualCoeff_zero_eq_sum hm (by omega : N - p2 ≤ N),
        show N - (N - p1) = p1 by omega, show N - (N - p2) = p2 by omega,
        ← Finset.sum_range_add_sum_Ico (m N) (by omega : p2 + 1 ≤ p1 + 1)]
      have hico_eq : ∑ r ∈ Finset.Ico (p2 + 1) (p1 + 1), m N r =
          ∑ i ∈ Finset.Ico p2 p1, m N (i + 1) := by
        have h1' : ∑ r ∈ Finset.Ico (p2 + 1) (p1 + 1), m N r =
            ∑ s ∈ Finset.range (p1 - p2), m N (p2 + 1 + s) := by
          rw [show p1 + 1 = (p2 + 1) + (p1 - p2) by omega,
            ← sum_range_shift_eq_Ico (p2 + 1) (p1 - p2) (m N)]
        have h2' : ∑ i ∈ Finset.Ico p2 p1, m N (i + 1) =
            ∑ s ∈ Finset.range (p1 - p2), m N (p2 + s + 1) := by
          rw [show p1 = p2 + (p1 - p2) by omega,
            ← sum_range_shift_eq_Ico p2 (p1 - p2) (fun i ↦ m N (i + 1)),
            show p2 + (p1 - p2) - p2 = p1 - p2 by omega]
        rw [h1', h2']
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        congr 1; omega
      rw [hico_eq]
      ring
  exact hreind.symm

/-- Theorem 1 (`\label{thm:m-dual}`, universal worst-case residual formulation): under
`IsMannCoeffs`, `IsMonotoneMann`, and `IsSimpleOTMann`, the worst-case normalized terminal
residual over ambient `ℓ`-Lipschitz self-maps coincides for `m` and `mDualCoeff N m`. -/
theorem worstCaseMannResidual_mDualCoeff.{u} {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N m) (hmono : IsMonotoneMann N m) (hsim : IsSimpleOTMann N m)
    (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    worstCaseMannResidual.{u} N (mDualCoeff N m) ℓ = worstCaseMannResidual.{u} N m ℓ := by
  rw [worstCaseMannResidual_eq_mannResidualBound.{u} (isMannCoeffs_mDualCoeff hm hmono) hℓ₀ hℓ₁,
    worstCaseMannResidual_eq_mannResidualBound.{u} hm hℓ₀ hℓ₁,
    mannResidualBound_mDualCoeff hm hmono hsim hℓ₀ hℓ₁]

/-- Theorem 1 (`\label{thm:m-dual}`, domain-subtype self-map formulation): under
`IsMannCoeffs`, `IsMonotoneMann`, and `IsSimpleOTMann`, the worst-case normalized terminal
residual over domain-subtype `ℓ`-Lipschitz self-maps `T₀ : B → B` coincides for `m` and
`mDualCoeff N m`. -/
theorem worstCaseMannResidualSubtype_mDualCoeff.{u} {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N m) (hmono : IsMonotoneMann N m) (hsim : IsSimpleOTMann N m)
    (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    worstCaseMannResidualSubtype.{u} N (mDualCoeff N m) ℓ =
      worstCaseMannResidualSubtype.{u} N m ℓ := by
  rw [worstCaseMannResidualSubtype_eq_worstCaseMannResidual.{u} (isMannCoeffs_mDualCoeff hm hmono),
    worstCaseMannResidualSubtype_eq_worstCaseMannResidual.{u} hm,
    worstCaseMannResidual_mDualCoeff.{u} hm hmono hsim hℓ₀ hℓ₁]

/-! ### 4. Applications to KM and Halpern / Dual-Halpern iterations (Corollaries 1 & 2) -/

/-- Agreement of two Mann coefficient arrays on `0 ≤ i ≤ n ≤ N` implies equality of their
residual bounds `mannResidualBound N · ℓ`. -/
theorem mannResidualBound_congr {N : ℕ} {m₁ m₂ : ℕ → ℕ → ℝ}
    (h : ∀ n ≤ N, ∀ i ≤ n, m₁ n i = m₂ n i) (ℓ : ℝ) :
    mannResidualBound N m₁ ℓ = mannResidualBound N m₂ ℓ := by
  rw [mannResidualBound_def, mannResidualBound_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [h N le_rfl i hiN,
    mannOTDist_congr ℓ (fun n hn k hk ↦ h n (by omega) k hk)]

/-- Krasnosel'skii–Mann (KM) triangular array for averaging factors `{α n}`:
`x^0 = x^0` and `x^n = α_n x^{n-1} + (1 - α_n) T x^{n-1}` (`n ≥ 1`), so
`m^n_0 = ∏_{r=1}^n α_r` and `m^n_i = (1 - α_i) ∏_{r=i+1}^n α_r` for `1 ≤ i ≤ n`. -/
def kmMannCoeffs (α : ℕ → ℝ) (n i : ℕ) : ℝ :=
  if i = 0 then ∏ r ∈ Finset.Icc 1 n, α r
  else if i ≤ n then (1 - α i) * ∏ r ∈ Finset.Icc (i + 1) n, α r
  else 0

/-- Explicit KM recurrence: `x^{n+1} = α_{n+1} • x^n + (1 - α_{n+1}) • T x^n`. -/
theorem mannIter_kmMannCoeffs_succ {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (α : ℕ → ℝ) (n : ℕ) :
    mannIter T (kmMannCoeffs α) x₀ (n + 1) =
      α (n + 1) • mannIter T (kmMannCoeffs α) x₀ n +
        (1 - α (n + 1)) • T (mannIter T (kmMannCoeffs α) x₀ n) := by
  have hm0 : kmMannCoeffs α 0 0 = 1 := by
    simp only [kmMannCoeffs, ↓reduceIte, Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one),
      Finset.prod_empty]
  rw [mannIter_eq_sum T hm0 x₀ (n + 1), Finset.sum_range_succ]
  congr 1
  · rw [mannIter_eq_sum T hm0 x₀ n, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [smul_smul]
    congr 1
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
    · simp only [kmMannCoeffs, ↓reduceIte]
      have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.prod_insert (by simp)]
    · simp only [kmMannCoeffs, hi1.ne', ↓reduceIte, hin, Nat.le_succ_of_le hin]
      have hins : Finset.Icc (i + 1) (n + 1) = insert (n + 1) (Finset.Icc (i + 1) n) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.prod_insert (by simp)]
      ring
  · have htop : kmMannCoeffs α (n + 1) (n + 1) = 1 - α (n + 1) := by
      simp only [kmMannCoeffs, Nat.succ_ne_zero, ↓reduceIte, le_rfl,
        Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self (n + 1)), Finset.prod_empty, mul_one]
    rw [htop, mannStepEval_succ]

private lemma sum_kmMannCoeffs_Ico (α : ℕ → ℝ) {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    ∑ t ∈ Finset.Ico k (n + 1), kmMannCoeffs α n t = 1 - ∏ r ∈ Finset.Icc k n, α r := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, n + 1 - k = d := ⟨n + 1 - k, rfl⟩
  induction d generalizing k with
  | zero =>
    obtain rfl : k = n + 1 := by omega
    simp only [Finset.Ico_self, Finset.sum_empty,
      Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self n), Finset.prod_empty, sub_self]
  | succ d ih =>
    have hkn' : k ≤ n := by omega
    have hsplit : Finset.Ico k (n + 1) = insert k (Finset.Ico (k + 1) (n + 1)) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hp : Finset.Icc k n = insert k (Finset.Icc (k + 1) n) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih (by omega) (by omega) (by omega),
      hp, Finset.prod_insert (by simp)]
    have hk_val : kmMannCoeffs α n k = (1 - α k) * ∏ r ∈ Finset.Icc (k + 1) n, α r := by
      rw [kmMannCoeffs, ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_left_iff.mpr fun h ↦ absurd hkn' h]
    rw [hk_val]
    ring

/-- M-dual of the KM coefficient array is the KM coefficient array with reversed weights
`n ↦ α (N + 1 - n)` on `0 ≤ i ≤ n ≤ N`. -/
theorem mDualCoeff_kmMannCoeffs {N : ℕ} {α : ℕ → ℝ} (hm : IsMannCoeffs N (kmMannCoeffs α))
    {i n : ℕ} (hin : i ≤ n) (hn : n ≤ N) :
    mDualCoeff N (kmMannCoeffs α) n i = kmMannCoeffs (fun k ↦ α (N + 1 - k)) n i := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn1
  · obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hin
    rw [mDualCoeff_zero_eq_sum hm (Nat.zero_le N), Nat.sub_zero, hm.sum_eq_one le_rfl]
    simp only [kmMannCoeffs, ↓reduceIte, Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one),
      Finset.prod_empty]
  · rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
    · rw [mDualCoeff_zero_eq_sum hm hn, Finset.sum_range_succ']
      have htot := hm.sum_eq_one le_rfl
      rw [← Finset.sum_range_add_sum_Ico (kmMannCoeffs α N) (by omega : N - n + 1 ≤ N + 1),
        Finset.sum_range_succ',
        sum_kmMannCoeffs_Ico α (by omega : 1 ≤ N - n + 1) (by omega)] at htot
      have h0 : kmMannCoeffs α N 0 = ∏ r ∈ Finset.Icc 1 N, α r := by
        simp only [kmMannCoeffs, ↓reduceIte]
      have h0' : kmMannCoeffs (fun k ↦ α (N + 1 - k)) n 0 =
          ∏ r ∈ Finset.Icc 1 n, α (N + 1 - r) := by
        simp only [kmMannCoeffs, ↓reduceIte]
      rw [h0] at htot
      rw [h0']
      have hprod : ∏ r ∈ Finset.Icc (N - n + 1) N, α r = ∏ s ∈ Finset.Icc 1 n, α (N + 1 - s) := by
        refine Finset.prod_bij (fun r _ ↦ N + 1 - r) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
        · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
        · intro s hs; rw [Finset.mem_Icc] at hs
          exact ⟨N + 1 - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r hr; rw [Finset.mem_Icc] at hr; congr 1; omega
      linarith
    · rcases lt_or_eq_of_le hin with hlt | rfl
      · simp only [kmMannCoeffs, hi1.ne', ↓reduceIte, hlt.le]
        rw [mDualCoeff_pos_eq_Ico (kmMannCoeffs α) (by omega : 1 ≤ i) hlt.le hn,
          sum_kmMannCoeffs_Ico α (by omega : 1 ≤ N - n + 1) (by omega),
          sum_kmMannCoeffs_Ico α (by omega : 1 ≤ N - n + 1) (by omega)]
        have hp : Finset.Icc (N - n + 1) (N - i + 1) =
            insert (N - i + 1) (Finset.Icc (N - n + 1) (N - i)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hp, Finset.prod_insert (by simp), show N - i + 1 = N + 1 - i by omega]
        have hprod : ∏ r ∈ Finset.Icc (N - n + 1) (N - i), α r =
            ∏ s ∈ Finset.Icc (i + 1) n, α (N + 1 - s) := by
          refine Finset.prod_bij (fun r _ ↦ N + 1 - r) ?_ ?_ ?_ ?_
          · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
          · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
          · intro s hs; rw [Finset.mem_Icc] at hs
            exact ⟨N + 1 - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r hr; rw [Finset.mem_Icc] at hr; congr 1; omega
        rw [← hprod]
        ring
      · rw [mDualCoeff_diag (kmMannCoeffs α) hi1 hn]
        conv_lhs => rw [kmMannCoeffs]
        conv_rhs => rw [kmMannCoeffs]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd (le_rfl : N - i + 1 ≤ N - i + 1) h),
          ite_eq_right_iff.mpr (fun h ↦ by omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd (le_rfl : i ≤ i) h),
          Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self _),
          Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self _),
          Finset.prod_empty, Finset.prod_empty, mul_one, mul_one,
          show N - i + 1 = N + 1 - i by omega]

private lemma isMannCoeffs_kmMannCoeffs_rev {N : ℕ} {α : ℕ → ℝ}
    (hm : IsMannCoeffs N (kmMannCoeffs α)) (hmono : IsMonotoneMann N (kmMannCoeffs α)) :
    IsMannCoeffs N (kmMannCoeffs (fun k ↦ α (N + 1 - k))) :=
  isMannCoeffs_iff.mpr ⟨fun n hn i hi ↦ by
    rw [← mDualCoeff_kmMannCoeffs hm hi hn]
    exact (isMannCoeffs_mDualCoeff hm hmono).nonneg hn hi,
  fun n hn ↦ by
    rw [← (isMannCoeffs_mDualCoeff hm hmono).sum_eq_one hn]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (mDualCoeff_kmMannCoeffs hm hi' hn).symm⟩

/-- Corollary 1: under `IsMonotoneMann` and `IsSimpleOTMann`, the KM iterations with averaging
factors `{α n}_{n=1}^N` and `{α (N + 1 - n)}_{n=1}^N` share the same residual bound `R_N`. -/
theorem mannResidualBound_kmMannCoeffs_rev {N : ℕ} {α : ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N (kmMannCoeffs α)) (hmono : IsMonotoneMann N (kmMannCoeffs α))
    (hsim : IsSimpleOTMann N (kmMannCoeffs α)) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    mannResidualBound N (kmMannCoeffs (fun k ↦ α (N + 1 - k))) ℓ =
      mannResidualBound N (kmMannCoeffs α) ℓ := by
  have heq : mannResidualBound N (kmMannCoeffs (fun k ↦ α (N + 1 - k))) ℓ =
      mannResidualBound N (mDualCoeff N (kmMannCoeffs α)) ℓ :=
    mannResidualBound_congr (fun n hn i hi ↦ (mDualCoeff_kmMannCoeffs hm hi hn).symm) ℓ
  rw [heq, mannResidualBound_mDualCoeff hm hmono hsim hℓ₀ hℓ₁]

/-- Corollary 1 (universal worst-case residual formulation): KM iterations with `{α n}` and
`{α (N + 1 - n)}` have the same worst-case normalized residual. -/
theorem worstCaseMannResidual_kmMannCoeffs_rev.{u} {N : ℕ} {α : ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N (kmMannCoeffs α)) (hmono : IsMonotoneMann N (kmMannCoeffs α))
    (hsim : IsSimpleOTMann N (kmMannCoeffs α)) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    worstCaseMannResidual.{u} N (kmMannCoeffs (fun k ↦ α (N + 1 - k))) ℓ =
      worstCaseMannResidual.{u} N (kmMannCoeffs α) ℓ := by
  rw [worstCaseMannResidual_eq_mannResidualBound.{u}
        (isMannCoeffs_kmMannCoeffs_rev hm hmono) hℓ₀ hℓ₁,
    worstCaseMannResidual_eq_mannResidualBound.{u} hm hℓ₀ hℓ₁,
    mannResidualBound_kmMannCoeffs_rev hm hmono hsim hℓ₀ hℓ₁]

/-- Halpern triangular array for anchoring factors `{α n}`:
`x^n = (1 - α_n) x^0 + α_n T x^{n-1}` (`n ≥ 1`), i.e. `m^0_0 = 1`, `m^n_0 = 1 - α_n`,
`m^n_n = α_n`, and `0` otherwise. -/
@[expose] def halpernMannCoeffs (α : ℕ → ℝ) (n i : ℕ) : ℝ :=
  if n = 0 then if i = 0 then 1 else 0
  else if i = 0 then 1 - α n
  else if i = n then α n
  else 0

/-- Dual-Halpern triangular array at horizon `N` associated with anchoring factors `{α n}`:
`m^0_0 = 1`, `m^n_0 = 1 - α_N`, `m^n_i = α_{N + 1 - i} - α_{N - i}` (`1 ≤ i < n`), and
`m^n_n = α_{N + 1 - n}` (`1 ≤ n ≤ N`). -/
@[expose] def dualHalpernMannCoeffs (N : ℕ) (α : ℕ → ℝ) (n i : ℕ) : ℝ :=
  if n = 0 then if i = 0 then 1 else 0
  else if i = 0 then 1 - α N
  else if i < n then α (N + 1 - i) - α (N - i)
  else if i = n then α (N + 1 - n)
  else 0

/-- Unfolding formula for `halpernMannCoeffs`. -/
theorem halpernMannCoeffs_def (α : ℕ → ℝ) (n i : ℕ) :
    halpernMannCoeffs α n i =
      if n = 0 then if i = 0 then 1 else 0
      else if i = 0 then 1 - α n
      else if i = n then α n
      else 0 := rfl

/-- Unfolding formula for `dualHalpernMannCoeffs`. -/
theorem dualHalpernMannCoeffs_def (N : ℕ) (α : ℕ → ℝ) (n i : ℕ) :
    dualHalpernMannCoeffs N α n i =
      if n = 0 then if i = 0 then 1 else 0
      else if i = 0 then 1 - α N
      else if i < n then α (N + 1 - i) - α (N - i)
      else if i = n then α (N + 1 - n)
      else 0 := rfl

/-- M-dual of `halpernMannCoeffs α` equals `dualHalpernMannCoeffs N α` on `0 ≤ i ≤ n ≤ N`. -/
theorem mDualCoeff_halpernMannCoeffs {N : ℕ} {α : ℕ → ℝ} (hm : IsMannCoeffs N (halpernMannCoeffs α))
    {i n : ℕ} (hin : i ≤ n) (hn : n ≤ N) :
    mDualCoeff N (halpernMannCoeffs α) n i = dualHalpernMannCoeffs N α n i := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn1
  · obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hin
    rw [mDualCoeff_zero_eq_sum hm (Nat.zero_le N), Nat.sub_zero, hm.sum_eq_one le_rfl]
    simp only [dualHalpernMannCoeffs, ↓reduceIte]
  · rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
    · rw [mDualCoeff_zero_eq_sum hm hn]
      have hdh0 : dualHalpernMannCoeffs N α n 0 = 1 - α N := by
        simp only [dualHalpernMannCoeffs]; split_ifs <;> first | exfalso; omega | rfl
      rw [hdh0]
      have hsplit : Finset.range (N - n + 1) = insert 0 (Finset.Icc 1 (N - n)) := by
        ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h0 : halpernMannCoeffs α N 0 = 1 - α N := by
        simp only [halpernMannCoeffs]; split_ifs <;> first | exfalso; omega | rfl
      have hrest : ∑ t ∈ Finset.Icc 1 (N - n), halpernMannCoeffs α N t = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          rw [Finset.mem_Icc] at ht
          simp only [halpernMannCoeffs]; split_ifs <;> first | exfalso; omega | rfl
      rw [h0, hrest, add_zero]
    · rcases lt_or_eq_of_le hin with hlt | rfl
      · have hdh_mid : dualHalpernMannCoeffs N α n i = α (N + 1 - i) - α (N - i) := by
          simp only [dualHalpernMannCoeffs]; split_ifs <;> first | exfalso; omega | rfl
        rw [hdh_mid]
        simp only [mDualCoeff, hi1.ne', ↓reduceIte, mDualCoeffPos, (by omega : 1 ≤ i),
          hlt.le, hn, and_self]
        have h1 : ∑ k ∈ Finset.range (n - i + 1),
            halpernMannCoeffs α (N - i + 1) (N - n + 1 + k) = α (N - i + 1) := by
          rw [Finset.sum_range_succ]
          have hzero : ∑ k ∈ Finset.range (n - i),
              halpernMannCoeffs α (N - i + 1) (N - n + 1 + k) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              have hk' := Finset.mem_range.mp hk
              simp only [halpernMannCoeffs]; split_ifs <;> first | exfalso; omega | rfl
          rw [hzero, zero_add]
          simp only [halpernMannCoeffs]; split_ifs <;> first | exfalso; omega | rfl
        have h2 : ∑ k ∈ Finset.range (n - i),
            halpernMannCoeffs α (N - i) (N - n + 1 + k) = α (N - i) := by
          rw [show n - i = (n - i - 1) + 1 by omega, Finset.sum_range_succ]
          have hzero : ∑ k ∈ Finset.range (n - i - 1),
              halpernMannCoeffs α (N - i) (N - n + 1 + k) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              have hk' := Finset.mem_range.mp hk
              simp only [halpernMannCoeffs]; split_ifs <;> first | exfalso; omega | rfl
          rw [hzero, zero_add]
          simp only [halpernMannCoeffs]; split_ifs <;> first | exfalso; omega | rfl
        rw [h1, h2, show N - i + 1 = N + 1 - i by omega]
      · rw [mDualCoeff_diag (halpernMannCoeffs α) hi1 hn]
        simp only [halpernMannCoeffs, dualHalpernMannCoeffs]
        split_ifs <;> first | exfalso; omega | congr 1; omega

private lemma isMannCoeffs_dualHalpernMannCoeffs {N : ℕ} {α : ℕ → ℝ}
    (hm : IsMannCoeffs N (halpernMannCoeffs α)) (hmono : IsMonotoneMann N (halpernMannCoeffs α)) :
    IsMannCoeffs N (dualHalpernMannCoeffs N α) :=
  isMannCoeffs_iff.mpr ⟨fun n hn i hi ↦ by
    rw [← mDualCoeff_halpernMannCoeffs hm hi hn]
    exact (isMannCoeffs_mDualCoeff hm hmono).nonneg hn hi,
  fun n hn ↦ by
    rw [← (isMannCoeffs_mDualCoeff hm hmono).sum_eq_one hn]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (mDualCoeff_halpernMannCoeffs hm hi' hn).symm⟩

/-- Explicit Dual-Halpern recurrence (Section 3.3):
`x^{n+1} = α_{N-n} • T x^n + ∑_{i=0}^{n-1} (α_{N-i} - α_{N-i-1}) • T x^i + (1 - α_N) • x^0`
for `0 ≤ n ≤ N - 1`. -/
theorem mannIter_dualHalpernMannCoeffs_succ {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) {N : ℕ} (α : ℕ → ℝ) {n : ℕ} (hn : n < N) :
    mannIter T (dualHalpernMannCoeffs N α) x₀ (n + 1) =
      α (N - n) • T (mannIter T (dualHalpernMannCoeffs N α) x₀ n) +
        (∑ i ∈ Finset.range n,
          (α (N - i) - α (N - i - 1)) •
            T (mannIter T (dualHalpernMannCoeffs N α) x₀ i)) +
        (1 - α N) • x₀ := by
  have hm0 : dualHalpernMannCoeffs N α 0 0 = 1 := by simp only [dualHalpernMannCoeffs, ↓reduceIte]
  rw [mannIter_eq_sum T hm0 x₀ (n + 1), Finset.sum_range_succ', mannStepEval_zero,
    Finset.sum_range_succ]
  simp only [mannStepEval_succ]
  have htop : dualHalpernMannCoeffs N α (n + 1) (n + 1) = α (N - n) := by
    simp only [dualHalpernMannCoeffs]; split_ifs <;> first | exfalso; omega | congr 1; omega
  have hmid : ∑ i ∈ Finset.range n,
      dualHalpernMannCoeffs N α (n + 1) (i + 1) •
        T (mannIter T (dualHalpernMannCoeffs N α) x₀ i) =
      ∑ i ∈ Finset.range n,
        (α (N - i) - α (N - i - 1)) • T (mannIter T (dualHalpernMannCoeffs N α) x₀ i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin := Finset.mem_range.mp hi
    have hcoeff : dualHalpernMannCoeffs N α (n + 1) (i + 1) = α (N - i) - α (N - i - 1) := by
      simp only [dualHalpernMannCoeffs]
      split_ifs <;> first | exfalso; omega |
        rw [show N + 1 - (i + 1) = N - i by omega, show N - (i + 1) = N - i - 1 by omega]
    rw [hcoeff]
  have hinit : dualHalpernMannCoeffs N α (n + 1) 0 = 1 - α N := by
    simp only [dualHalpernMannCoeffs]; split_ifs <;> first | exfalso; omega | rfl
  rw [htop, hmid, hinit]
  abel

/-- Corollary 2: under `IsMonotoneMann` and `IsSimpleOTMann`, the Halpern iteration with
anchoring factors `{α n}_{n=1}^N` and the corresponding Dual-Halpern iteration share the same
residual bound `R_N`. -/
theorem mannResidualBound_dualHalpernMannCoeffs {N : ℕ} {α : ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N (halpernMannCoeffs α)) (hmono : IsMonotoneMann N (halpernMannCoeffs α))
    (hsim : IsSimpleOTMann N (halpernMannCoeffs α)) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    mannResidualBound N (dualHalpernMannCoeffs N α) ℓ =
      mannResidualBound N (halpernMannCoeffs α) ℓ := by
  have heq : mannResidualBound N (dualHalpernMannCoeffs N α) ℓ =
      mannResidualBound N (mDualCoeff N (halpernMannCoeffs α)) ℓ :=
    mannResidualBound_congr (fun n hn i hi ↦ (mDualCoeff_halpernMannCoeffs hm hi hn).symm) ℓ
  rw [heq, mannResidualBound_mDualCoeff hm hmono hsim hℓ₀ hℓ₁]

/-- Corollary 2 (universal worst-case residual formulation): Halpern and Dual-Halpern iterations
share the same worst-case normalized residual. -/
theorem worstCaseMannResidual_dualHalpernMannCoeffs.{u} {N : ℕ} {α : ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N (halpernMannCoeffs α)) (hmono : IsMonotoneMann N (halpernMannCoeffs α))
    (hsim : IsSimpleOTMann N (halpernMannCoeffs α)) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    worstCaseMannResidual.{u} N (dualHalpernMannCoeffs N α) ℓ =
      worstCaseMannResidual.{u} N (halpernMannCoeffs α) ℓ := by
  rw [worstCaseMannResidual_eq_mannResidualBound.{u}
        (isMannCoeffs_dualHalpernMannCoeffs hm hmono) hℓ₀ hℓ₁,
    worstCaseMannResidual_eq_mannResidualBound.{u} hm hℓ₀ hℓ₁,
    mannResidualBound_dualHalpernMannCoeffs hm hmono hsim hℓ₀ hℓ₁]

end Papers.arxiv_2609_08151
