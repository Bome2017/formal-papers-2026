module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "Noisy Nonreciprocal
   Pairwise Comparisons: Scale Variation, Noise Calibration, and Admissible Ranking Regions",
   arXiv:2604.04588 (v1), https://arxiv.org/abs/2604.04588. Original paper copyright (c) 2026
   Jean-Pierre Magnot, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2604_04588.LeastSquares

/-!
# Residual Quadratic Indicators and Plug-In Noise Estimators

Formalizes the quadratic residual indicators `IR_2` and `IC_2`, their exact orthogonal
decompositions, and the plug-in noise calibration estimators `\widehat\sigma^2` and `\widehat\rho`
for `arXiv:2604.04588v1` (`main_19_.tex`, Sections 4.2, 4.4--4.5).

## Main declarations

* `Papers.«arxiv-2604.04588».IR2_nonneg`, `Papers.«arxiv-2604.04588».IC2_nonneg`,
  `Papers.«arxiv-2604.04588».IR2_eq_four_mul_symmPart`,
  `Papers.«arxiv-2604.04588».IC2_eq_add_antisymmPart_symmPart`,
  `Papers.«arxiv-2604.04588».IC2_antisymmPart_eq`,
  `Papers.«arxiv-2604.04588».IC2_symmPart_eq`,
  `Papers.«arxiv-2604.04588».IC2_eq_zero_iff_offDiag_rankMatrix`: exact orthogonal decompositions
  and structural characterization of `IR_2` (`\label{eq:IR2corr}`) and `IC_2`
  (`\label{eq:IC2corr}`).
* `Papers.«arxiv-2604.04588».sum_offDiag_scaleMatrix_sq`,
  `Papers.«arxiv-2604.04588».sum_offDiag_antisymmPart_residualMatrix`: off-diagonal squared
  Frobenius identities for `scaleMatrix s` and `antisymmPart (residualMatrix X)`.
* `Papers.«arxiv-2604.04588».sigmaSqHat_nonneg`, `Papers.«arxiv-2604.04588».sigmaHat_nonneg`,
  `Papers.«arxiv-2604.04588».sigmaHat_sq`, `Papers.«arxiv-2604.04588».neg_one_le_rhoHat`,
  `Papers.«arxiv-2604.04588».IR2_eq_zero_of_IC2_eq_zero`,
  `Papers.«arxiv-2604.04588».one_sub_rhoHat_mul_sigmaSqHat`,
  `Papers.«arxiv-2604.04588».twoThirds_IC2_sub_half_IR2_residualMatrix`,
  `Papers.«arxiv-2604.04588».one_sub_rhoHat_mul_sigmaSqHat_nonneg_of_symmRowSumMean_eq_zero`,
  `Papers.«arxiv-2604.04588».rhoHat_le_one_of_symmRowSumMean_eq_zero`,
  `Papers.«arxiv-2604.04588».rhoHat_gt_one_counterexample`: noise calibration estimators
  (`\label{eq:sigmahatcorr}`, `\label{eq:rhohatcorr}`), exact orthogonal identity for
  `1 - \widehat\rho`, and the counterexample with `\widehat\rho = 5 > 1`.

## Source correspondence

* `main_19_.tex` (`arXiv:2604.04588v1`), Sections 4.2, 4.4--4.5.

## Formalization notes

* Section 4.5 & Section 5.3 (`main_19_.tex` lines 870--875, 1034--1076): the unclipped plug-in
  `\widehat\rho` can exceed `1` when the symmetric part has nonzero global off-diagonal mean
  `\bar r ≠ 0`; see `twoThirds_IC2_sub_half_IR2_residualMatrix`,
  `rhoHat_le_one_of_symmRowSumMean_eq_zero`, and `rhoHat_gt_one_counterexample`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2604_04588

/-! ### Quadratic Indicators `IR_2` and `IC_2` (Section 4.2) -/

section QuadraticIndicators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegativity of the residual reciprocity indicator `IR_2(Y)`. -/
theorem IR2_nonneg (Y : Matrix ι ι ℝ) : 0 ≤ IR2 Y := by
  rw [IR2_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) ?_
  · split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  · by_cases h0 : Fintype.card ι = 0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h0)
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1)

/-- Nonnegativity of the residual triangular indicator `IC_2(Y)`. -/
theorem IC2_nonneg (Y : Matrix ι ι ℝ) : 0 ≤ IC2 Y := by
  rw [IC2_def]
  refine div_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_) ?_
  · split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  · rcases lt_trichotomy (Fintype.card ι) 1 with h0 | h1 | hgt1
    · have hc0 : Fintype.card ι = 0 := by omega
      simp [hc0]
    · simp [h1]
    · have h1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr (by omega)
      have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hgt1
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1)) (sub_nonneg.mpr h2)

/-- Expression of `IR_2(Y)` in terms of the off-diagonal squared entries of `symmPart Y`. -/
theorem IR2_eq_four_mul_symmPart (Y : Matrix ι ι ℝ) :
    IR2 Y =
      (4 * ∑ i : ι, ∑ j : ι, if i ≠ j then symmPart Y i j ^ 2 else 0) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  rw [IR2_def]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, symmPart_apply]
    ring

/-- Exact orthogonal decomposition `IC_2(Y) = IC_2(K(Y)) + IC_2(H(Y))` into antisymmetric and
symmetric parts for every square matrix `Y`. -/
theorem IC2_eq_add_antisymmPart_symmPart (Y : Matrix ι ι ℝ) :
    IC2 Y = IC2 (antisymmPart Y) + IC2 (symmPart Y) := by
  let K := antisymmPart Y
  let H := symmPart Y
  let A : ι → ι → ι → ℝ := fun i j k ↦ K i k - K i j - K j k
  let B : ι → ι → ι → ℝ := fun i j k ↦ H i k - H i j - H j k
  have hY : ∀ i j : ι, Y i j = K i j + H i j := fun i j ↦
    congrFun (congrFun (antisymmPart_add_symmPart Y).symm i) j
  have hcross : ∑ i : ι, ∑ j : ι, ∑ k : ι,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then A i j k * B i j k else 0) = 0 := by
    have hswap :
        (∑ i : ι, ∑ j : ι, ∑ k : ι,
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then A i j k * B i j k else 0)) =
          ∑ i : ι, ∑ j : ι, ∑ k : ι,
            -(if i ≠ j ∧ j ≠ k ∧ i ≠ k then A i j k * B i j k else 0) := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i k ↦ if i ≠ j ∧ j ≠ k ∧ i ≠ k then A i j k * B i j k else 0)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hA : A k j i = -A i j k := by
        simp only [A, K, antisymmPart_apply]
        ring
      have hB : B k j i = B i j k := by
        simp only [B, H, symmPart_apply]
        ring
      by_cases h1 : k ≠ j ∧ j ≠ i ∧ k ≠ i
      · have h2 : i ≠ j ∧ j ≠ k ∧ i ≠ k := ⟨h1.2.1.symm, h1.1.symm, h1.2.2.symm⟩
        simp [h1, h2, hA, hB]
      · have h2 : ¬ (i ≠ j ∧ j ≠ k ∧ i ≠ k) := fun h ↦ h1 ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩
        simp [h1, h2]
    simp_rw [Finset.sum_neg_distrib] at hswap
    linarith
  have hterm : ∀ i j k : ι,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then (Y i k - Y i j - Y j k) ^ 2 else 0) =
        (if i ≠ j ∧ j ≠ k ∧ i ≠ k then A i j k ^ 2 else 0) +
          2 * (if i ≠ j ∧ j ≠ k ∧ i ≠ k then A i j k * B i j k else 0) +
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then B i j k ^ 2 else 0) := by
    intro i j k
    split_ifs
    · simp only [A, B, hY]
      ring
    · ring
  rw [IC2_def, IC2_def, IC2_def, ← add_div]
  congr 1
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  rfl

omit [DecidableEq ι] in
private lemma sum_triple_unrestricted (M : ι → ι → ℝ) (R C : ι → ℝ)
    (hR : ∀ i : ι, ∑ j : ι, M i j = R i) (hC : ∀ j : ι, ∑ i : ι, M i j = C j) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι, (M i k - M i j - M j k) ^ 2 =
      3 * (Fintype.card ι : ℝ) * (∑ i : ι, ∑ j : ι, M i j ^ 2) -
        2 * ∑ i : ι, R i ^ 2 - 2 * ∑ i : ι, C i ^ 2 + 2 * ∑ i : ι, R i * C i := by
  have hexp : ∀ i j k : ι,
      (M i k - M i j - M j k) ^ 2 =
        M i k ^ 2 + M i j ^ 2 + M j k ^ 2 -
          2 * (M i k * M i j) - 2 * (M i k * M j k) + 2 * (M i j * M j k) :=
    fun i j k ↦ by ring
  have hsplit :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, (M i k - M i j - M j k) ^ 2) =
        (∑ i : ι, ∑ j : ι, ∑ k : ι, M i k ^ 2) +
          (∑ i : ι, ∑ j : ι, ∑ k : ι, M i j ^ 2) +
          (∑ i : ι, ∑ j : ι, ∑ k : ι, M j k ^ 2) -
          2 * (∑ i : ι, ∑ j : ι, ∑ k : ι, M i k * M i j) -
          2 * (∑ i : ι, ∑ j : ι, ∑ k : ι, M i k * M j k) +
          2 * (∑ i : ι, ∑ j : ι, ∑ k : ι, M i j * M j k) := by
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have t1 : ∑ i : ι, ∑ _j : ι, ∑ k : ι, M i k ^ 2 =
      (Fintype.card ι : ℝ) * ∑ i : ι, ∑ k : ι, M i k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have t2 : ∑ i : ι, ∑ j : ι, ∑ _k : ι, M i j ^ 2 =
      (Fintype.card ι : ℝ) * ∑ i : ι, ∑ j : ι, M i j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have t3 : ∑ _i : ι, ∑ j : ι, ∑ k : ι, M j k ^ 2 =
      (Fintype.card ι : ℝ) * ∑ j : ι, ∑ k : ι, M j k ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have t4 : ∑ i : ι, ∑ j : ι, ∑ k : ι, M i k * M i j = ∑ i : ι, R i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.sum_mul, hR i, ← Finset.mul_sum, hR i, sq]
  have t5 : ∑ i : ι, ∑ j : ι, ∑ k : ι, M i k * M j k = ∑ k : ι, C k ^ 2 := by
    rw [Finset.sum_comm]
    have hswap1 : ∀ j : ι,
        (∑ i : ι, ∑ k : ι, M i k * M j k) = ∑ k : ι, ∑ i : ι, M i k * M j k :=
      fun j ↦ Finset.sum_comm
    simp_rw [hswap1, ← Finset.sum_mul, hC]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, hC k, sq]
  have t6 : ∑ i : ι, ∑ j : ι, ∑ k : ι, M i j * M j k = ∑ j : ι, R j * C j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← Finset.mul_sum, hR j, ← Finset.sum_mul, hC j, mul_comm]
  rw [hsplit, t1, t2, t3, t4, t5, t6]
  ring

/-- Exact formula for `IC_2(K)` when `K` is reciprocal (`IsReciprocal K`):
`IC_2(K) = (3n \sum_{i ≠ j} K_{ij}^2 - 6n^2 \sum_i \widehat u_i(K)^2) / (n(n-1)(n-2))`. -/
theorem IC2_antisymmPart_eq {K : Matrix ι ι ℝ} (hK : IsReciprocal K) :
    IC2 K =
      (3 * (Fintype.card ι : ℝ) * (∑ i : ι, ∑ j : ι, if i ≠ j then K i j ^ 2 else 0) -
          6 * (Fintype.card ι : ℝ) ^ 2 * ∑ i : ι, uHatOf K i ^ 2) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2)) := by
  have hdiag : ∀ i : ι, K i i = 0 := fun i ↦ hK.diag_eq_zero i
  have hdrop : ∀ i j k : ι,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then (K i k - K i j - K j k) ^ 2 else 0) =
        (K i k - K i j - K j k) ^ 2 := by
    intro i j k
    by_cases hij : i = j
    · subst hij; simp [hdiag]
    · by_cases hjk : j = k
      · subst hjk; simp [hdiag]
      · by_cases hik : i = k
        · subst hik; simp [hdiag, hK i j]
        · simp [hij, hjk, hik]
  have hoff : (∑ i : ι, ∑ j : ι, if i ≠ j then K i j ^ 2 else 0) =
      ∑ i : ι, ∑ j : ι, K i j ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [hdiag]
    · simp [hij]
  have hrow : ∀ i : ι, ∑ j : ι, K i j = (Fintype.card ι : ℝ) * uHatOf K i := by
    intro i
    by_cases h0 : Fintype.card ι = 0
    · rw [Fintype.card_eq_zero_iff] at h0
      exact (IsEmpty.false i).elim
    · have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      simp only [uHatOf_apply]
      rw [mul_div_cancel₀ _ hn]
  have hcol : ∀ j : ι, ∑ i : ι, K i j = -((Fintype.card ι : ℝ) * uHatOf K j) := by
    intro j
    have hswap : ∑ i : ι, K i j = ∑ i : ι, -K j i := Finset.sum_congr rfl fun i _ ↦ by
      have h := hK j i
      linarith
    rw [hswap, Finset.sum_neg_distrib, hrow j]
  rw [IC2_def]
  congr 1
  have hsum_drop :
      (∑ i : ι, ∑ j : ι, ∑ k : ι,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then (K i k - K i j - K j k) ^ 2 else 0) =
        ∑ i : ι, ∑ j : ι, ∑ k : ι, (K i k - K i j - K j k) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ hdrop i j k
  rw [hsum_drop, sum_triple_unrestricted K _ _ hrow hcol, hoff]
  have hsq_neg : (∑ i : ι, (-((Fintype.card ι : ℝ) * uHatOf K i)) ^ 2) =
      (Fintype.card ι : ℝ) ^ 2 * ∑ i : ι, uHatOf K i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsq_pos : (∑ i : ι, ((Fintype.card ι : ℝ) * uHatOf K i) ^ 2) =
      (Fintype.card ι : ℝ) ^ 2 * ∑ i : ι, uHatOf K i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hprod :
      (∑ i : ι, ((Fintype.card ι : ℝ) * uHatOf K i) *
        (-((Fintype.card ι : ℝ) * uHatOf K i))) =
        -((Fintype.card ι : ℝ) ^ 2 * ∑ i : ι, uHatOf K i ^ 2) := by
    have hneg :
        (∑ i : ι, ((Fintype.card ι : ℝ) * uHatOf K i) *
          (-((Fintype.card ι : ℝ) * uHatOf K i))) =
          ∑ i : ι, -((Fintype.card ι : ℝ) ^ 2 * uHatOf K i ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hneg, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hsq_pos, hsq_neg, hprod]
  ring

private lemma sum_triple_symm {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    (∑ i : ι, ∑ j : ι, ∑ k : ι,
      if i ≠ j ∧ j ≠ k ∧ i ≠ k then (H i k - H i j - H j k) ^ 2 else 0) =
      (3 * (Fintype.card ι : ℝ) - 4) *
          (∑ i : ι, ∑ j : ι, if i ≠ j then H i j ^ 2 else 0) -
        2 * ∑ i : ι, symmRowSum H i ^ 2 := by
  let H0 : ι → ι → ℝ := fun i j ↦ if i = j then 0 else H i j
  have hH0_symm : ∀ a b : ι, H0 a b = H0 b a := by
    intro a b
    by_cases hab : a = b
    · subst hab; rfl
    · simp only [H0, hab, Ne.symm hab, ↓reduceIte, hH.apply a b]
  have hrow0 : ∀ i : ι, ∑ j : ι, H0 i j = symmRowSum H i := by
    intro i
    rw [symmRowSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j <;> simp [H0, hij, eq_comm]
  have hcol0 : ∀ j : ι, ∑ i : ι, H0 i j = symmRowSum H j := by
    intro j
    have hswap : ∑ i : ι, H0 i j = ∑ i : ι, H0 j i :=
      Finset.sum_congr rfl fun i _ ↦ hH0_symm i j
    rw [hswap, hrow0 j]
  have hoff0 : (∑ i : ι, ∑ j : ι, if i ≠ j then H i j ^ 2 else 0) =
      ∑ i : ι, ∑ j : ι, H0 i j ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j <;> simp [H0, hij]
  have hsplit : ∀ i j k : ι,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then (H i k - H i j - H j k) ^ 2 else 0) =
        (H0 i k - H0 i j - H0 j k) ^ 2 -
          (if i = k ∧ i ≠ j then 4 * H0 i j ^ 2 else 0) := by
    intro i j k
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik; simp [H0]
      · simp [H0, hik]
    · by_cases hjk : j = k
      · subst hjk; simp [H0, hij]
      · by_cases hik : i = k
        · subst hik
          have hH0_ii : H0 i i = 0 := by simp [H0]
          have hH0_ij : H0 i j = H i j := by simp [H0, hij]
          have hH0_ji : H0 j i = H i j := by simp [H0, Ne.symm hij, hH.apply i j]
          simp only [hij, ne_eq, not_false_eq_true, not_true_eq_false, and_false, ↓reduceIte,
            and_self]
          rw [hH0_ii, hH0_ij, hH0_ji]
          ring
        · simp [H0, hij, hjk, hik]
  have hdeg : ∑ i : ι, ∑ j : ι, ∑ k : ι,
      (if i = k ∧ i ≠ j then 4 * H0 i j ^ 2 else 0) =
      4 * ∑ i : ι, ∑ j : ι, H0 i j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [H0]
    · have hrew : ∀ k : ι,
          (if i = k ∧ i ≠ j then 4 * H0 i j ^ 2 else 0) =
            (if k = i then 4 * H0 i j ^ 2 else 0) := by
        intro k
        by_cases hik : k = i
        · subst hik; simp [hij]
        · simp [hik, Ne.symm hik]
      simp_rw [hrew]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsq_self : (∑ i : ι, symmRowSum H i * symmRowSum H i) = ∑ i : ι, symmRowSum H i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq (symmRowSum H i)).symm
  simp_rw [hsplit, Finset.sum_sub_distrib]
  rw [sum_triple_unrestricted H0 _ _ hrow0 hcol0, hdeg, hoff0, hsq_self]
  ring

/-- Exact formula for `IC_2(H)` when `H` is symmetric (`H.IsSymm`):
`IC_2(H) = ((3n - 4) \sum_{i ≠ j} H_{ij}^2 - 2 \sum_i r_i(H)^2) / (n(n-1)(n-2))`. -/
theorem IC2_symmPart_eq {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    IC2 H =
      ((3 * (Fintype.card ι : ℝ) - 4) *
          (∑ i : ι, ∑ j : ι, if i ≠ j then H i j ^ 2 else 0) -
          2 * ∑ i : ι, symmRowSum H i ^ 2) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2)) := by
  rw [IC2_def, sum_triple_symm hH]

/-- Remark in Section 4.2 (`main_19_.tex` line 811): when `2 < Fintype.card ι`, `IC_2(Y) = 0` holds
if and only if `Y` agrees off the diagonal with a rank-difference matrix `v_i - v_j`. -/
theorem IC2_eq_zero_iff_offDiag_rankMatrix (hcard : 2 < Fintype.card ι) (Y : Matrix ι ι ℝ) :
    IC2 Y = 0 ↔ ∃ v : ι → ℝ, ∀ ⦃i j : ι⦄, i ≠ j → Y i j = v i - v j := by
  have hdenom : (0 : ℝ) <
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) := by
    have h0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (by omega)
    have h1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
      have : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.mpr (by omega)
      linarith
    have h2 : (0 : ℝ) < (Fintype.card ι : ℝ) - 2 := by
      have : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
      linarith
    exact mul_pos (mul_pos h0 h1) h2
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · rw [IC2_def, div_eq_zero_iff] at hzero
    rcases hzero with hsum | hden
    · rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])] at hsum
      have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨r⟩ := hne
      let Y0 : Matrix ι ι ℝ := Matrix.of fun i j ↦ if i = j then 0 else Y i j
      have hcons : IsAdditivelyConsistent Y0 := by
        intro i j k hij hjk hik
        have hsumj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Finset.sum_nonneg fun k _ ↦
          by split_ifs <;> [exact sq_nonneg _; exact le_rfl])).mp
            (hsum i (Finset.mem_univ _)) j (Finset.mem_univ _)
        have htri := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
          by split_ifs <;> [exact sq_nonneg _; exact le_rfl])).mp
            hsumj k (Finset.mem_univ _)
        simp only [hij, hjk, hik, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
          sq_eq_zero_iff] at htri
        have h1 : Y i k - Y i j - Y j k = 0 := htri
        simp [Y0, hij, hjk, hik]
        linarith
      have hrec : ∀ ⦃x y : ι⦄, x ≠ y → Y0 y x = -Y0 x y := by
        intro x y hxy
        have hsub_ne : (Finset.univ \ ({x, y} : Finset ι)).Nonempty := by
          rw [← Finset.card_pos]
          have hs : ({x, y} : Finset ι).card ≤ 2 := Finset.card_le_two
          have hdiff : (Finset.univ \ ({x, y} : Finset ι)).card + ({x, y} : Finset ι).card =
              Fintype.card ι := by
            rw [← Finset.card_univ]
            exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
          omega
        obtain ⟨z, hz⟩ := hsub_ne
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        have h1 : Y0 z y = Y0 z x + Y0 x y := hcons hz.2.1 hxy hz.2.2
        have h2 : Y0 z x = Y0 z y + Y0 y x := hcons hz.2.2 hxy.symm hz.2.1
        linarith
      refine ⟨fun i ↦ Y0 i r, fun i j hij ↦ ?_⟩
      have hY0 : Y i j = Y0 i j := by simp [Y0, hij]
      rw [hY0]
      by_cases hir : i = r
      · subst hir
        rw [hrec hij.symm]
        simp [Y0]
      · by_cases hjr : j = r
        · subst hjr
          simp [Y0]
        · have htri := hcons hir (Ne.symm hjr) hij
          dsimp only
          rw [htri, hrec (Ne.symm hjr)]
          ring
    · linarith
  · rintro ⟨v, hv⟩
    rw [IC2_def]
    have hzero : (∑ i : ι, ∑ j : ι, ∑ k : ι,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then (Y i k - Y i j - Y j k) ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hdist
      · rw [hv hdist.2.2, hv hdist.1, hv hdist.2.1]
        ring
      · rfl
    rw [hzero, zero_div]

/-- Off-diagonal squared Frobenius norm of `scaleMatrix s` for a centered vector `s`:
`\sum_{i ≠ j} (s_i + s_j)^2 = 2(n - 2) \sum_i s_i^2`. -/
theorem sum_offDiag_scaleMatrix_sq {s : ι → ℝ} (hs : IsCentered s) :
    ∑ i : ι, ∑ j : ι, (if i ≠ j then scaleMatrix s i j ^ 2 else 0) =
      2 * ((Fintype.card ι : ℝ) - 2) * ∑ i : ι, s i ^ 2 := by
  have hsplit : ∀ i j : ι,
      (if i ≠ j then scaleMatrix s i j ^ 2 else 0) =
        (s i + s j) ^ 2 - (if j = i then (s i + s j) ^ 2 else 0) := by
    intro i j
    by_cases hij : i = j <;> simp [scaleMatrix_apply, hij, eq_comm]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hfull : ∑ i : ι, ∑ j : ι, (s i + s j) ^ 2 =
      2 * (Fintype.card ι : ℝ) * ∑ i : ι, s i ^ 2 := by
    simpa only [scaleMatrix_apply] using
      (frobeniusNorm_sq (scaleMatrix s)).symm.trans (frobeniusNorm_sq_scaleMatrix hs)
  have hdiag : ∑ i : ι, ∑ j : ι, (if j = i then (s i + s j) ^ 2 else 0) =
      4 * ∑ i : ι, s i ^ 2 := by
    have hrow : ∀ i : ι, ∑ j : ι, (if j = i then (s i + s j) ^ 2 else 0) = 4 * s i ^ 2 := by
      intro i
      rw [Finset.sum_ite_eq' Finset.univ i (fun j ↦ (s i + s j) ^ 2)]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hrow, ← Finset.mul_sum]
  rw [hfull, hdiag]
  ring

/-- Orthogonal Pythagoras identity for the antisymmetric residual matrix:
`\sum_{i ≠ j} K(\widehat E)_{ij}^2 = \sum_{i ≠ j} K(X)_{ij}^2 - 2n \sum_i \widehat u_i(X)^2`. -/
theorem sum_offDiag_antisymmPart_residualMatrix (X : Matrix ι ι ℝ) :
    (∑ i : ι, ∑ j : ι, if i ≠ j then antisymmPart (residualMatrix X) i j ^ 2 else 0) =
      (∑ i : ι, ∑ j : ι, if i ≠ j then antisymmPart X i j ^ 2 else 0) -
        2 * (Fintype.card ι : ℝ) * ∑ i : ι, uHat X i ^ 2 := by
  by_cases hcard : Fintype.card ι = 0
  · rw [Fintype.card_eq_zero_iff] at hcard
    simp
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    let K := antisymmPart X
    let u := uHat X
    have hK_rec : IsReciprocal K := isReciprocal_antisymmPart X
    have hu_cent : ∑ i : ι, u i = 0 := sum_uHat_eq_zero X
    have hrow : ∀ i : ι, ∑ j : ι, K i j = (Fintype.card ι : ℝ) * u i := by
      intro i
      simp only [u, uHat_apply, K]
      rw [mul_div_cancel₀ _ hn]
    have hcol : ∀ j : ι, ∑ i : ι, K i j = -((Fintype.card ι : ℝ) * u j) := by
      intro j
      have hswap : ∑ i : ι, K i j = ∑ i : ι, -K j i := Finset.sum_congr rfl fun i _ ↦ by
        have h := hK_rec j i
        linarith
      rw [hswap, Finset.sum_neg_distrib, hrow j]
    have hcross : ∑ i : ι, ∑ j : ι, K i j * (u i - u j) =
        2 * (Fintype.card ι : ℝ) * ∑ i : ι, u i ^ 2 := by
      have hsplit : ∀ i j : ι, K i j * (u i - u j) = K i j * u i - K i j * u j :=
        fun i j ↦ by ring
      simp_rw [hsplit, Finset.sum_sub_distrib]
      have s1 : ∑ i : ι, ∑ j : ι, K i j * u i =
          (Fintype.card ι : ℝ) * ∑ i : ι, u i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul, hrow i]
        ring
      have s2 : ∑ i : ι, ∑ j : ι, K i j * u j =
          -((Fintype.card ι : ℝ) * ∑ i : ι, u i ^ 2) := by
        rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul, hcol j]
        ring
      rw [s1, s2]
      ring
    have hu_sq : ∑ i : ι, ∑ j : ι, (u i - u j) ^ 2 =
        2 * (Fintype.card ι : ℝ) * ∑ i : ι, u i ^ 2 := by
      simpa only [rankMatrix_apply] using
        (frobeniusNorm_sq (rankMatrix u)).symm.trans (frobeniusNorm_sq_rankMatrix hu_cent)
    have hKE_diag : ∀ i : ι, antisymmPart (residualMatrix X) i i = 0 :=
      antisymmPart_diag (residualMatrix X)
    have hK_diag : ∀ i : ι, K i i = 0 := antisymmPart_diag X
    have hdrop1 : (∑ i : ι, ∑ j : ι,
        if i ≠ j then antisymmPart (residualMatrix X) i j ^ 2 else 0) =
        ∑ i : ι, ∑ j : ι, antisymmPart (residualMatrix X) i j ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, hKE_diag i, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
      · simp [hij]
    have hdrop2 : (∑ i : ι, ∑ j : ι, if i ≠ j then K i j ^ 2 else 0) =
        ∑ i : ι, ∑ j : ι, K i j ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [hK_diag]
      · simp [hij]
    have hexp : ∀ i j : ι,
        antisymmPart (residualMatrix X) i j ^ 2 =
          K i j ^ 2 - 2 * (K i j * (u i - u j)) + (u i - u j) ^ 2 := by
      intro i j
      rw [antisymmPart_residualMatrix, Matrix.sub_apply, rankMatrix_apply]
      ring
    rw [hdrop1, hdrop2]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hcross, hu_sq]
    ring

end QuadraticIndicators

/-! ### Plug-In Estimators `\widehat\sigma^2` and `\widehat\rho` (Sections 4.4--4.5) -/

section NoiseEstimators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegativity of `\widehat\sigma^2`. -/
theorem sigmaSqHat_nonneg (X : Matrix ι ι ℝ) : 0 ≤ sigmaSqHat X := by
  rw [sigmaSqHat_def]
  exact div_nonneg (IC2_nonneg _) (by norm_num)

/-- Nonnegativity of `\widehat\sigma`. -/
theorem sigmaHat_nonneg (X : Matrix ι ι ℝ) : 0 ≤ sigmaHat X :=
  Real.sqrt_nonneg _

/-- Squared residual standard deviation `\widehat\sigma^2 = IC_2(\widehat E) / 3`. -/
theorem sigmaHat_sq (X : Matrix ι ι ℝ) : sigmaHat X ^ 2 = sigmaSqHat X :=
  Real.sq_sqrt (sigmaSqHat_nonneg X)

/-- Lower bound `\widehat\rho ≥ -1` for the opposite-pair residual correlation estimator. -/
theorem neg_one_le_rhoHat (X : Matrix ι ι ℝ) : -1 ≤ rhoHat X := by
  rw [rhoHat_def]
  have hnonneg : 0 ≤ (3 / 2 : ℝ) * (IR2 (residualMatrix X) / IC2 (residualMatrix X)) :=
    mul_nonneg (by norm_num) (div_nonneg (IR2_nonneg _) (IC2_nonneg _))
  linarith

/-- For `2 < Fintype.card ι`, `IC_2(E) = 0` implies `IR_2(E) = 0` for any matrix `E`. -/
theorem IR2_eq_zero_of_IC2_eq_zero (hcard : 2 < Fintype.card ι) {E : Matrix ι ι ℝ}
    (hIC2 : IC2 E = 0) : IR2 E = 0 := by
  obtain ⟨v, hv⟩ := (IC2_eq_zero_iff_offDiag_rankMatrix hcard E).mp hIC2
  rw [IR2_def]
  have hzero : (∑ i : ι, ∑ j : ι, if i ≠ j then (E i j + E j i) ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hij
    · rw [hv hij, hv hij.symm]
      ring
    · rfl
  rw [hzero, zero_div]

/-- Exact algebraic identity `(1 - \widehat\rho)\widehat\sigma^2 = \frac{2}{3} IC_2(\widehat E) -
\frac{1}{2} IR_2(\widehat E)` for `2 < Fintype.card ι` (valid even when `IC_2(\widehat E) = 0`). -/
theorem one_sub_rhoHat_mul_sigmaSqHat (hcard : 2 < Fintype.card ι) (X : Matrix ι ι ℝ) :
    (1 - rhoHat X) * sigmaSqHat X =
      (2 / 3 : ℝ) * IC2 (residualMatrix X) - (1 / 2 : ℝ) * IR2 (residualMatrix X) := by
  rw [rhoHat_def, sigmaSqHat_def]
  by_cases hIC : IC2 (residualMatrix X) = 0
  · have hIR : IR2 (residualMatrix X) = 0 := IR2_eq_zero_of_IC2_eq_zero hcard hIC
    rw [hIC, hIR]
    ring
  · field_simp [hIC]
    ring

/-- Exact orthogonal identity for `1 - \widehat\rho` on `residualMatrix X` (`2 < Fintype.card ι`):
decomposes `\frac{2}{3} IC_2(\widehat E) - \frac{1}{2} IR_2(\widehat E)` into nonnegative
antisymmetric and centered-symmetric residual energies minus a negative term proportional to
`\bar r(H(X))^2`. -/
theorem twoThirds_IC2_sub_half_IR2_residualMatrix (hcard : 2 < Fintype.card ι)
    (X : Matrix ι ι ℝ) :
    let E := residualMatrix X
    let K := antisymmPart E
    let H := symmPart E
    let rbar := symmRowSumMean (symmPart X)
    let n : ℝ := (Fintype.card ι : ℝ)
    (2 / 3 : ℝ) * IC2 E - (1 / 2 : ℝ) * IR2 E =
      (2 / ((n - 1) * (n - 2))) * (∑ i : ι, ∑ j : ι, if i ≠ j then K i j ^ 2 else 0) +
        (4 / (3 * n * (n - 1) * (n - 2))) *
          (∑ i : ι, ∑ j : ι, if i ≠ j then (H i j - rbar / (n - 1)) ^ 2 else 0) -
        (4 * rbar ^ 2) / (3 * (n - 1) ^ 2) := by
  intro E K H rbar n
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : n - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr (by omega)
    linarith
  have hn2 : n - 2 ≠ 0 := by
    have h2 : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
    change (2 : ℝ) < n at h2
    linarith
  have hK_rec : IsReciprocal K := isReciprocal_antisymmPart E
  have hH_symm : H.IsSymm := isSymm_symmPart E
  have hu_zero : ∀ i : ι, uHatOf K i = 0 := fun i ↦
    congrFun (uHatOf_antisymmPart_residualMatrix X) i
  have hrow_const : ∀ i : ι, symmRowSum H i = rbar :=
    symmRowSum_symmPart_residualMatrix hcard X
  have hsum_H : (∑ i : ι, ∑ j : ι, if i ≠ j then H i j else 0) = n * rbar := by
    have hrow' : ∀ i : ι, (∑ j : ι, if i ≠ j then H i j else 0) = rbar := by
      intro i
      have hcon : (∑ j : ι, if i ≠ j then H i j else 0) = symmRowSum H i := by
        rw [symmRowSum_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i = j <;> simp [hij, eq_comm]
      rw [hcon, hrow_const i]
    simp_rw [hrow', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have hshift_sq :
      (∑ i : ι, ∑ j : ι, if i ≠ j then (H i j - rbar / (n - 1)) ^ 2 else 0) =
        (∑ i : ι, ∑ j : ι, if i ≠ j then H i j ^ 2 else 0) - n * rbar ^ 2 / (n - 1) := by
    have hsplit : ∀ i j : ι,
        (if i ≠ j then (H i j - rbar / (n - 1)) ^ 2 else 0) =
          (if i ≠ j then H i j ^ 2 else 0) -
            (2 * rbar / (n - 1)) * (if i ≠ j then H i j else 0) +
            (if i ≠ j then (rbar / (n - 1)) ^ 2 else 0) := by
      intro i j
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]; ring
    have hconst_sum : (∑ i : ι, ∑ j : ι, if i ≠ j then (rbar / (n - 1)) ^ 2 else 0) =
        n * (n - 1) * (rbar / (n - 1)) ^ 2 := by
      have hrow' : ∀ i : ι,
          (∑ j : ι, if i ≠ j then (rbar / (n - 1)) ^ 2 else 0) =
            (n - 1) * (rbar / (n - 1)) ^ 2 := by
        intro i
        have h1 : ∀ j : ι,
            (if i ≠ j then (rbar / (n - 1)) ^ 2 else 0) =
              (rbar / (n - 1)) ^ 2 - (if j = i then (rbar / (n - 1)) ^ 2 else 0) := by
          intro j
          by_cases hij : i = j <;> simp [hij, eq_comm]
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_ite_eq', Finset.mem_univ]
        simp only [↓reduceIte]
        change n * (rbar / (n - 1)) ^ 2 - (rbar / (n - 1)) ^ 2 = (n - 1) * (rbar / (n - 1)) ^ 2
        ring
      simp_rw [hrow', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change n * ((n - 1) * (rbar / (n - 1)) ^ 2) = n * (n - 1) * (rbar / (n - 1)) ^ 2
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_H,
      hconst_sum]
    field_simp [hn1]
    ring
  have hsum_u0 : ∑ i : ι, uHatOf K i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hu_zero i, zero_pow two_ne_zero]
  have hsum_r0 : ∑ i : ι, symmRowSum H i ^ 2 = n * rbar ^ 2 := by
    simp_rw [hrow_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  rw [IC2_eq_add_antisymmPart_symmPart E, IC2_antisymmPart_eq hK_rec, IC2_symmPart_eq hH_symm,
    IR2_eq_four_mul_symmPart E, hsum_u0, hsum_r0, hshift_sq]
  change (2 / 3 : ℝ) *
      ((3 * n * (∑ i : ι, ∑ j : ι, if i ≠ j then K i j ^ 2 else 0) -
          6 * n ^ 2 * 0) / (n * (n - 1) * (n - 2)) +
        ((3 * n - 4) * (∑ i : ι, ∑ j : ι, if i ≠ j then H i j ^ 2 else 0) -
          2 * (n * rbar ^ 2)) / (n * (n - 1) * (n - 2))) -
      (1 / 2 : ℝ) *
        ((4 * ∑ i : ι, ∑ j : ι, if i ≠ j then H i j ^ 2 else 0) / (n * (n - 1))) =
    (2 / ((n - 1) * (n - 2))) * (∑ i : ι, ∑ j : ι, if i ≠ j then K i j ^ 2 else 0) +
      (4 / (3 * n * (n - 1) * (n - 2))) *
        ((∑ i : ι, ∑ j : ι, if i ≠ j then H i j ^ 2 else 0) - n * rbar ^ 2 / (n - 1)) -
      (4 * rbar ^ 2) / (3 * (n - 1) ^ 2)
  field_simp [hn, hn1, hn2]
  ring

/-- When the symmetric part of `X` has zero mean off-diagonal row sum (`\bar r = 0`),
`\widehat\rho ≤ 1` and `(1 - \widehat\rho)\widehat\sigma^2 ≥ 0` hold unconditionally for
`2 < Fintype.card ι`. -/
theorem one_sub_rhoHat_mul_sigmaSqHat_nonneg_of_symmRowSumMean_eq_zero
    (hcard : 2 < Fintype.card ι) {X : Matrix ι ι ℝ} (hrbar : symmRowSumMean (symmPart X) = 0) :
    0 ≤ (1 - rhoHat X) * sigmaSqHat X := by
  rw [one_sub_rhoHat_mul_sigmaSqHat hcard X, twoThirds_IC2_sub_half_IR2_residualMatrix hcard X,
    hrbar]
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < n - 1 := by
    have h1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr (by omega)
    linarith
  have hn2 : (0 : ℝ) < n - 2 := by
    have h2 : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
    change (2 : ℝ) < n at h2
    linarith
  have hK_nonneg : 0 ≤ (2 / ((n - 1) * (n - 2))) *
      (∑ i : ι, ∑ j : ι, if i ≠ j then antisymmPart (residualMatrix X) i j ^ 2 else 0) := by
    refine mul_nonneg (div_nonneg zero_le_two (mul_nonneg hn1.le hn2.le))
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  have hH_nonneg : 0 ≤ (4 / (3 * n * (n - 1) * (n - 2))) *
      (∑ i : ι, ∑ j : ι,
        if i ≠ j then (symmPart (residualMatrix X) i j - 0 / (n - 1)) ^ 2 else 0) := by
    refine mul_nonneg
      (div_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hn.le) hn1.le)
        hn2.le))
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  have hzero_term : (4 * (0 : ℝ) ^ 2) / (3 * (n - 1) ^ 2) = 0 := by norm_num
  rw [hzero_term, sub_zero]
  exact add_nonneg hK_nonneg hH_nonneg

/-- Consequence of `one_sub_rhoHat_mul_sigmaSqHat_nonneg_of_symmRowSumMean_eq_zero`: when
`\bar r(H(X)) = 0` and `2 < Fintype.card ι`, `\widehat\rho ≤ 1`. -/
theorem rhoHat_le_one_of_symmRowSumMean_eq_zero (hcard : 2 < Fintype.card ι)
    {X : Matrix ι ι ℝ} (hrbar : symmRowSumMean (symmPart X) = 0) :
    rhoHat X ≤ 1 := by
  by_cases hIC : IC2 (residualMatrix X) = 0
  · rw [rhoHat_def, hIC, div_zero, mul_zero, zero_sub]
    norm_num
  · have hpos : 0 < sigmaSqHat X := by
      rw [sigmaSqHat_def]
      exact div_pos (lt_of_le_of_ne (IC2_nonneg _) (Ne.symm hIC)) (by norm_num)
    have hprod := one_sub_rhoHat_mul_sigmaSqHat_nonneg_of_symmRowSumMean_eq_zero hcard hrbar
    have h1 : 0 ≤ 1 - rhoHat X := nonneg_of_mul_nonneg_left hprod hpos
    linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Erratum 2 counterexample on `Fin 4`: for `X_{ij} = 1 - δ_{ij}`, all diagonal entries vanish,
yet `IR_2(\widehat E) = 4`, `IC_2(\widehat E) = 1`, `\widehat\sigma^2 = 1/3`, and
`\widehat\rho = 5 > 1`, so `(1 - \widehat\rho)\widehat\sigma^2 = -4/3 < 0`. -/
theorem rhoHat_gt_one_counterexample :
    let X : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    (∀ i : Fin 4, X i i = 0) ∧
      IR2 (residualMatrix X) = 4 ∧
      IC2 (residualMatrix X) = 1 ∧
      sigmaSqHat X = 1 / 3 ∧
      rhoHat X = 5 ∧
      (1 - rhoHat X) * sigmaSqHat X = -4 / 3 := by
  intro X
  have hu : uHat X = 0 := by
    ext i
    fin_cases i <;> simp [uHat_apply, antisymmPart_apply, X, Fin.sum_univ_four]
  have hrow : ∀ i : Fin 4, symmRowSum (symmPart X) i = 3 := by
    intro i
    rw [symmRowSum_def]
    fin_cases i <;> simp [symmPart_apply, X, Fin.sum_univ_four] <;> norm_num
  have hmean : symmRowSumMean (symmPart X) = 3 := by
    simp [symmRowSumMean_def, hrow]
  have hs : sHat X = 0 := by
    ext i
    simp [sHat_apply, hrow i, hmean]
  have hE : residualMatrix X = X := by
    ext i j
    rw [residualMatrix_apply, hu, hs]
    simp
  have hIR2 : IR2 (residualMatrix X) = 4 := by
    rw [hE, IR2_def]
    simp only [Fintype.card_fin, Fin.sum_univ_four, X, Matrix.of_apply, Fin.reduceEq, ↓reduceIte]
    norm_num
  have hIC2 : IC2 (residualMatrix X) = 1 := by
    rw [hE, IC2_def]
    simp only [Fintype.card_fin, Fin.sum_univ_four, X, Matrix.of_apply, Fin.reduceEq, ↓reduceIte]
    norm_num
  refine ⟨fun i ↦ by simp [X], hIR2, hIC2, ?_, ?_, ?_⟩
  · rw [sigmaSqHat_def, hIC2]
  · rw [rhoHat_def, hIR2, hIC2]
    norm_num
  · rw [sigmaSqHat_def, rhoHat_def, hIR2, hIC2]
    norm_num

end NoiseEstimators

end Papers.arxiv_2604_04588
