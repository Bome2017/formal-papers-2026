/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On equivalent
   reformulations of condition derivation closedness", arXiv:2610.06868,
   https://arxiv.org/abs/2610.06868. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06868.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# First Characterization of Derivation Closedness (Section 3.1)

This module formalizes Section 3.1 of Gerhard Schindl, *On equivalent reformulations of condition
derivation closedness* (`arXiv:2610.06868`):

* Theorem 3.1 (`firstcharprop`): the individual and bundled implications and equivalences between
  derivation closedness `(dc)` (`IsDiffStable`), quotient growth (`IsQuotDiffClosed`), quotient
  difference growth (`IsQuotDiffBound`), the weighted quotient-difference series
  (`HasQuotSeriesBound`), root-sequence derivation closedness (`IsRootSeqDiffClosed`) including its
  `d`-step iterated form, and Mandelbrojt quadratic-exponential growth (`IsMandelbrojtDiffClosed`).
* Notes following Theorem 3.1: two-constant reformulations of `(dc)` and Mandelbrojt growth, and
  divergence of the quotient-difference series when `0 < h' ≤ h` (under properness or along a
  uniformly separated subsequence).
* Remark 3.2 (`mgcharrem`): equivalence of shifting `μ_j` to `μ_{j+1}` in the `d`-step root bound
  `μ_j ≤ B M_{dj}^{1/(dj)}` for log-convex `(dc)` sequences, and verification that the `q`-Gevrey
  sequence `M^{(2)}_j = 2^{j^2}` belongs to `ℒ𝒞`, satisfies `(dc)` and the `d = 2` shifted bound,
  and fails moderate growth `(mg)`.

## Main declarations

* `Papers.arxiv_2610_06868.isRootSeqDiffClosed_iff_forall_step`
* `Papers.arxiv_2610_06868.isDiffStable_of_isRootSeqDiffClosed`
* `Papers.arxiv_2610_06868.isMandelbrojtDiffClosed_of_isRootSeqDiffClosed`
* `Papers.arxiv_2610_06868.isDiffStable_iff_isQuotDiffClosed`
* `Papers.arxiv_2610_06868.isQuotDiffClosed_iff_isQuotDiffBound`
* `Papers.arxiv_2610_06868.hasQuotSeriesBound_of_isQuotDiffBound`
* `Papers.arxiv_2610_06868.isRootSeqDiffClosed_of_isDiffStable_of_lowerRootLim_pos`
* `Papers.arxiv_2610_06868.isQuotDiffBound_of_hasQuotSeriesBound_of_isLogConvexWeight`
* `Papers.arxiv_2610_06868.firstcharprop_unconditional`,
  `Papers.arxiv_2610_06868.firstcharprop_of_lowerRootLim_pos`,
  `Papers.arxiv_2610_06868.firstcharprop_of_isLogConvexWeight`
* `Papers.arxiv_2610_06868.isDiffStable_iff_two_const`,
  `Papers.arxiv_2610_06868.isMandelbrojtDiffClosed_iff_two_const`,
  `Papers.arxiv_2610_06868.not_summable_quotSeries_of_le`
* `Papers.arxiv_2610_06868.mgcharrem_shift_iff`,
  `Papers.arxiv_2610_06868.qGevreySeq_two_mgcharrem_witness`

## Source correspondence

* Section 3.1 (`Characterizationdifferencegrowth.tex`, lines 226–316): Theorem `firstcharprop`,
  notes on lines 264–274, and Remark `mgcharrem`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_06868

open Filter Set Topology Ultradifferentiable
open scoped Nat Real

public section

/-! ### Elementary `rpow` and iteration helpers -/

private lemma rpow_natCast_inv_pow {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    (x ^ ((k : ℝ)⁻¹)) ^ k = x := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, inv_mul_cancel₀ hk0, Real.rpow_one]

private lemma pow_rpow_natCast_inv {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    (x ^ k) ^ ((k : ℝ)⁻¹) = x := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_inv_cancel₀ hk0, Real.rpow_one]

private lemma rpow_add_le_of_isRootSeqDiffClosed {M : ℕ → ℝ} {A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ j : ℕ, 1 ≤ j →
      (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) ≤ A * (M j) ^ ((j : ℝ)⁻¹))
    (d : ℕ) :
    ∀ j : ℕ, 1 ≤ j →
      (M (j + d)) ^ (((j + d : ℕ) : ℝ)⁻¹) ≤ A ^ d * (M j) ^ ((j : ℝ)⁻¹) := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  induction d with
  | zero =>
    intro j _
    simp
  | succ d ih =>
    intro j hj
    have hjd : 1 ≤ j + d := by omega
    calc (M (j + (d + 1))) ^ (((j + (d + 1) : ℕ) : ℝ)⁻¹)
        = (M ((j + d) + 1)) ^ ((((j + d) + 1 : ℕ) : ℝ)⁻¹) := by
            simp only [Nat.add_assoc]
      _ ≤ A * (M (j + d)) ^ (((j + d : ℕ) : ℝ)⁻¹) := hA (j + d) hjd
      _ ≤ A * (A ^ d * (M j) ^ ((j : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left (ih j hj) hA0
      _ = A ^ (d + 1) * (M j) ^ ((j : ℝ)⁻¹) := by
            rw [pow_succ', mul_assoc]

private lemma rpow_le_pow_mul_first_of_isRootSeqDiffClosed {M : ℕ → ℝ} {A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ j : ℕ, 1 ≤ j →
      (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) ≤ A * (M j) ^ ((j : ℝ)⁻¹))
    {k : ℕ} (hk : 1 ≤ k) :
    (M k) ^ ((k : ℝ)⁻¹) ≤ A ^ (k - 1) * M 1 := by
  have hiter := rpow_add_le_of_isRootSeqDiffClosed hA1 hA (k - 1) 1 le_rfl
  have hk_eq : 1 + (k - 1) = k := by omega
  simpa only [hk_eq, Nat.cast_one, inv_one, Real.rpow_one] using hiter

private lemma le_pow_mul_first_pow_of_isRootSeqDiffClosed {M : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j)
    {A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ j : ℕ, 1 ≤ j →
      (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) ≤ A * (M j) ^ ((j : ℝ)⁻¹))
    {k : ℕ} (hk : 1 ≤ k) :
    M k ≤ A ^ ((k - 1) * k) * (M 1) ^ k := by
  have hrpow := rpow_le_pow_mul_first_of_isRootSeqDiffClosed hA1 hA hk
  have hnn : 0 ≤ (M k) ^ ((k : ℝ)⁻¹) := Real.rpow_nonneg (hM k).le _
  calc M k = ((M k) ^ ((k : ℝ)⁻¹)) ^ k := (rpow_natCast_inv_pow (hM k).le hk).symm
    _ ≤ (A ^ (k - 1) * M 1) ^ k := pow_le_pow_left₀ hnn hrpow k
    _ = A ^ ((k - 1) * k) * (M 1) ^ k := by rw [mul_pow, ← pow_mul]

/-! ### Individual implications and equivalences in Theorem 3.1 (`firstcharprop`) -/

/-- Equivalence inside `(v)` of Theorem 3.1 (`firstcharprop`): single-step root-sequence growth
is equivalent to `d`-step root-sequence growth for every `d ≥ 1`. -/
theorem isRootSeqDiffClosed_iff_forall_step (M : ℕ → ℝ) :
    IsRootSeqDiffClosed M ↔
      ∀ d : ℕ, 1 ≤ d → ∃ A ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j →
        (M (j + d)) ^ (((j + d : ℕ) : ℝ)⁻¹) ≤ A * (M j) ^ ((j : ℝ)⁻¹) := by
  rw [isRootSeqDiffClosed_iff]
  constructor
  · rintro ⟨A, hA1, hA⟩ d _
    exact ⟨A ^ d, one_le_pow₀ hA1, rpow_add_le_of_isRootSeqDiffClosed hA1 hA d⟩
  · intro hall
    exact hall 1 le_rfl

/-- Implication `(v) ⇒ (i)` in Theorem 3.1 (`firstcharprop`): root-sequence derivation
closedness implies derivation closedness `(dc)` for any positive sequence. -/
theorem isDiffStable_of_isRootSeqDiffClosed {M : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j)
    (hv : IsRootSeqDiffClosed M) : IsDiffStable M := by
  obtain ⟨A, hA1, hA⟩ := (isRootSeqDiffClosed_iff M).mp hv
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  let D : ℝ := max (max (A ^ 2) (M 1)) (M 1 / M 0)
  have hA2_le : A ^ 2 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hM1_le : M 1 ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hD1 : 1 ≤ D := (one_le_pow₀ hA1).trans hA2_le
  refine (isDiffStable_iff M).mpr ⟨D, hD1, fun k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : M 1 / M 0 ≤ D := le_max_right _ _
    have h1 : M 1 ≤ D * M 0 := (div_le_iff₀ (hM 0)).mp h0
    simpa only [zero_add, pow_one] using h1
  · have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hstep : M (k + 1) ≤ A ^ (k + 1) * (M k * (M k) ^ ((k : ℝ)⁻¹)) := by
      have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (hM (k + 1)).le _) (hA k hk) (k + 1)
      rw [rpow_natCast_inv_pow (hM (k + 1)).le hk1, mul_pow,
        pow_succ ((M k) ^ ((k : ℝ)⁻¹)) k, rpow_natCast_inv_pow (hM k).le hk] at hpow
      exact hpow
    have hiter := rpow_le_pow_mul_first_of_isRootSeqDiffClosed hA1 hA hk
    have hbound : M (k + 1) ≤ (A ^ (2 * k) * M 1) * M k := by
      calc M (k + 1)
          ≤ A ^ (k + 1) * (M k * (M k) ^ ((k : ℝ)⁻¹)) := hstep
        _ ≤ A ^ (k + 1) * (M k * (A ^ (k - 1) * M 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hiter (hM k).le) (pow_nonneg hA0 _)
        _ = (A ^ ((k + 1) + (k - 1)) * M 1) * M k := by
            rw [pow_add]; ring
        _ = (A ^ (2 * k) * M 1) * M k := by
            congr 3; omega
    have hcoeff : A ^ (2 * k) * M 1 ≤ D ^ (k + 1) := by
      calc A ^ (2 * k) * M 1
          = (A ^ 2) ^ k * M 1 := by rw [← pow_mul]
        _ ≤ D ^ k * D := mul_le_mul (pow_le_pow_left₀ (sq_nonneg A) hA2_le k)
            hM1_le (hM 1).le (pow_nonneg (zero_le_one.trans hD1) k)
        _ = D ^ (k + 1) := (pow_succ D k).symm
    exact hbound.trans (mul_le_mul_of_nonneg_right hcoeff (hM k).le)

/-- Implication `(v) ⇒ (vi)` in Theorem 3.1 (`firstcharprop`): root-sequence derivation
closedness implies Mandelbrojt quadratic-exponential growth `M_j ≤ C^{j^2 + 1}`. -/
theorem isMandelbrojtDiffClosed_of_isRootSeqDiffClosed {M : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j)
    (hv : IsRootSeqDiffClosed M) : IsMandelbrojtDiffClosed M := by
  obtain ⟨A, hA1, hA⟩ := (isRootSeqDiffClosed_iff M).mp hv
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  let C : ℝ := max (max A (M 1)) (M 0)
  have hA_le : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hM1_le : M 1 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC1 : 1 ≤ C := hA1.trans hA_le
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  refine (isMandelbrojtDiffClosed_iff M).mpr ⟨C, hC1, fun j ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa only [sq, mul_zero, zero_add, pow_one] using le_max_right (max A (M 1)) (M 0)
  · have hiter := le_pow_mul_first_pow_of_isRootSeqDiffClosed hM hA1 hA hj
    have hexp : (j - 1) * j + j ≤ j ^ 2 + 1 := by
      zify [hj]
      nlinarith
    calc M j ≤ A ^ ((j - 1) * j) * (M 1) ^ j := hiter
      _ ≤ C ^ ((j - 1) * j) * C ^ j := mul_le_mul
          (pow_le_pow_left₀ hA0 hA_le _) (pow_le_pow_left₀ (hM 1).le hM1_le j)
          (pow_nonneg (hM 1).le j) (pow_nonneg hC0 _)
      _ = C ^ ((j - 1) * j + j) := (pow_add C _ j).symm
      _ ≤ C ^ (j ^ 2 + 1) := pow_le_pow_right₀ hC1 hexp

/-- Equivalence `(i) ⇔ (ii)` in Theorem 3.1 (`firstcharprop`): derivation closedness `(dc)`
is equivalent to `μ_{j+1} ≤ D^{j+1}` for all `j : ℕ`. -/
theorem isDiffStable_iff_isQuotDiffClosed {M : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j) :
    IsDiffStable M ↔ IsQuotDiffClosed M := by
  rw [isDiffStable_iff, isQuotDiffClosed_iff]
  refine exists_congr fun D ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  rw [weightQuot_succ, div_le_iff₀ (hM j)]

/-- Equivalence `(ii) ⇔ (iii)` in Theorem 3.1 (`firstcharprop`): quotient growth
`μ_{j+1} ≤ D^{j+1}` is equivalent to quotient difference growth `μ_{j+1} - μ_j ≤ A^j`. -/
theorem isQuotDiffClosed_iff_isQuotDiffBound {M : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j) :
    IsQuotDiffClosed M ↔ IsQuotDiffBound M := by
  rw [isQuotDiffClosed_iff, isQuotDiffBound_iff]
  constructor
  · rintro ⟨D, hD1, hD⟩
    refine ⟨D ^ 2, one_le_pow₀ hD1, fun j hj ↦ ?_⟩
    have hq_pos : 0 < weightQuot M j := weightQuot_pos_of_pos hM j
    calc weightQuot M (j + 1) - weightQuot M j
        ≤ weightQuot M (j + 1) := sub_le_self _ hq_pos.le
      _ ≤ D ^ (j + 1) := hD j
      _ ≤ D ^ (2 * j) := pow_le_pow_right₀ hD1 (by omega)
      _ = (D ^ 2) ^ j := pow_mul D 2 j
  · rintro ⟨A, hA1, hA⟩
    let B : ℝ := max A 2
    have hB2 : 2 ≤ B := le_max_right _ _
    have hB1 : 1 ≤ B := (by norm_num : (1 : ℝ) ≤ 2).trans hB2
    have hB0 : 0 ≤ B := zero_le_one.trans hB1
    have hiter : ∀ n : ℕ, 1 ≤ n → weightQuot M n ≤ B ^ n + weightQuot M 1 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        rw [pow_one]
        linarith
      | succ m hm ih =>
        have hdiff : weightQuot M (m + 1) - weightQuot M m ≤ B ^ m :=
          (hA m hm).trans (pow_le_pow_left₀ (zero_le_one.trans hA1) (le_max_left A 2) m)
        have h2B : 2 * B ^ m ≤ B ^ (m + 1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right hB2 (pow_nonneg hB0 m)
        linarith
    let C : ℝ := max B (weightQuot M 1)
    have hC1 : 1 ≤ C := hB1.trans (le_max_left _ _)
    have hC0 : 0 ≤ C := zero_le_one.trans hC1
    let D : ℝ := 2 * C
    have hD1 : 1 ≤ D := by linarith
    refine ⟨D, hD1, fun j ↦ ?_⟩
    have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
    have hB_le : B ^ (j + 1) ≤ C ^ (j + 1) := pow_le_pow_left₀ hB0 (le_max_left _ _) (j + 1)
    have hq1_le : weightQuot M 1 ≤ C ^ (j + 1) := by
      calc weightQuot M 1 ≤ C := le_max_right _ _
        _ = C ^ 1 := (pow_one C).symm
        _ ≤ C ^ (j + 1) := pow_le_pow_right₀ hC1 hj1
    have h2_le : (2 : ℝ) ≤ 2 ^ (j + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) hj1
    calc weightQuot M (j + 1)
        ≤ B ^ (j + 1) + weightQuot M 1 := hiter (j + 1) hj1
      _ ≤ C ^ (j + 1) + C ^ (j + 1) := add_le_add hB_le hq1_le
      _ = 2 * C ^ (j + 1) := by ring
      _ ≤ 2 ^ (j + 1) * C ^ (j + 1) :=
          mul_le_mul_of_nonneg_right h2_le (pow_nonneg hC0 (j + 1))
      _ = D ^ (j + 1) := (mul_pow 2 C (j + 1)).symm

/-- Implication `(iii) ⇒ (iv)` in Theorem 3.1 (`firstcharprop`): quotient difference growth
implies convergence of the weighted quotient-difference series for all `p ≥ 1`. -/
theorem hasQuotSeriesBound_of_isQuotDiffBound {M : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j)
    {p : ℝ} (hp : 1 ≤ p) (hiii : IsQuotDiffBound M) : HasQuotSeriesBound M p := by
  obtain ⟨D, hD1, hD⟩ :=
    (isQuotDiffClosed_iff M).mp ((isQuotDiffClosed_iff_isQuotDiffBound hM).mpr hiii)
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let B : ℝ := 2 * D
  have hB2 : 2 ≤ B := by dsimp [B]; linarith
  have hB0 : 0 < B := by linarith
  let h : ℝ := 1
  let h' : ℝ := (2 * B) ^ p⁻¹
  have h2B_gt1 : 1 < 2 * B := by linarith
  have hh'1 : 1 < h' := Real.one_lt_rpow h2B_gt1 (inv_pos.mpr hp0)
  have hr_eq : ∀ j : ℕ, (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) = ((2 * B)⁻¹) ^ (j + 1) := by
    intro j
    have hdiv : h / h' = (2 * B) ^ (-p⁻¹) := by
      rw [one_div, ← Real.rpow_neg (by positivity)]
    rw [hdiv, ← Real.rpow_natCast ((2 * B)⁻¹) (j + 1), ← Real.rpow_mul (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1
    field_simp [hp0.ne']
  have hdiff_bound : ∀ j : ℕ, |weightQuot M (j + 2) - weightQuot M (j + 1)| ≤ B ^ (j + 2) := by
    intro j
    have hq1 : 0 < weightQuot M (j + 1) := weightQuot_pos_of_pos hM (j + 1)
    have hq2 : 0 < weightQuot M (j + 2) := weightQuot_pos_of_pos hM (j + 2)
    have habs : |weightQuot M (j + 2) - weightQuot M (j + 1)| ≤
        weightQuot M (j + 2) + weightQuot M (j + 1) := by
      calc |weightQuot M (j + 2) - weightQuot M (j + 1)|
          ≤ |weightQuot M (j + 2)| + |weightQuot M (j + 1)| := abs_sub _ _
        _ = weightQuot M (j + 2) + weightQuot M (j + 1) := by
            rw [abs_of_pos hq2, abs_of_pos hq1]
    have hD_step : D ^ (j + 1) ≤ D ^ (j + 2) := pow_le_pow_right₀ hD1 (by omega)
    have h2_step : (2 : ℝ) ≤ 2 ^ (j + 2) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (j + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc |weightQuot M (j + 2) - weightQuot M (j + 1)|
        ≤ weightQuot M (j + 2) + weightQuot M (j + 1) := habs
      _ ≤ D ^ (j + 2) + D ^ (j + 1) := add_le_add (hD (j + 1)) (hD j)
      _ ≤ D ^ (j + 2) + D ^ (j + 2) := add_le_add le_rfl hD_step
      _ = 2 * D ^ (j + 2) := by ring
      _ ≤ 2 ^ (j + 2) * D ^ (j + 2) :=
          mul_le_mul_of_nonneg_right h2_step (pow_nonneg hD0.le (j + 2))
      _ = B ^ (j + 2) := (mul_pow 2 D (j + 2)).symm
  refine (hasQuotSeriesBound_iff M p).mpr ⟨h, h', zero_lt_one, hh'1, ?_⟩
  have hgeom : Summable fun j : ℕ ↦ (B / 2) * (1 / 2 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (B / 2)
  refine hgeom.of_norm_bounded fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, hr_eq j,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (by positivity)) (j + 1))]
  calc ((2 * B)⁻¹) ^ (j + 1) * |weightQuot M (j + 2) - weightQuot M (j + 1)|
      ≤ ((2 * B)⁻¹) ^ (j + 1) * B ^ (j + 2) :=
        mul_le_mul_of_nonneg_left (hdiff_bound j)
          (pow_nonneg (inv_nonneg.mpr (by positivity)) (j + 1))
    _ = (B / 2) * (1 / 2 : ℝ) ^ j := by
        rw [mul_inv, mul_pow, pow_succ B (j + 1)]
        have hB_cancel : B⁻¹ ^ (j + 1) * B ^ (j + 1) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hB0.ne', one_pow]
        calc ((2 : ℝ)⁻¹ ^ (j + 1) * B⁻¹ ^ (j + 1)) * (B ^ (j + 1) * B)
            = ((2 : ℝ)⁻¹ ^ (j + 1) * B) * (B⁻¹ ^ (j + 1) * B ^ (j + 1)) := by ring
          _ = (2 : ℝ)⁻¹ ^ (j + 1) * B := by rw [hB_cancel, mul_one]
          _ = (B / 2) * (1 / 2 : ℝ) ^ j := by
              rw [one_div, pow_succ' ((2 : ℝ)⁻¹) j]; ring

/-- Conditional implication `(i) ⇒ (v)` in Theorem 3.1 (`firstcharprop`): when `M_ι > 0`,
derivation closedness `(dc)` implies root-sequence derivation closedness. -/
theorem isRootSeqDiffClosed_of_isDiffStable_of_lowerRootLim_pos {M : ℕ → ℝ}
    (hM : ∀ j : ℕ, 0 < M j) (hdc : IsDiffStable M) (hlo : (0 : EReal) < lowerRootLim M) :
    IsRootSeqDiffClosed M := by
  obtain ⟨D, hD1, hD⟩ := (isDiffStable_iff M).mp hdc
  obtain ⟨ε, hε, hε_le⟩ := (lowerRootLim_pos_iff hM).mp hlo
  let ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le1 : ε₀ ≤ 1 := min_le_right ε 1
  have hε₀_inv1 : 1 ≤ ε₀⁻¹ := one_le_inv₀ hε₀_pos |>.mpr hε₀_le1
  let A : ℝ := D * ε₀⁻¹
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le hD1 hε₀_inv1
  refine (isRootSeqDiffClosed_iff M).mpr ⟨A, hA1, fun j hj ↦ ?_⟩
  have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
  have hroot_ge : 1 ≤ (M j) ^ ((j : ℝ)⁻¹) / ε₀ :=
    (one_le_div hε₀_pos).mpr ((min_le_left ε 1).trans (hε_le j hj))
  have hpow_le : M (j + 1) ≤ (A * (M j) ^ ((j : ℝ)⁻¹)) ^ (j + 1) := by
    calc M (j + 1)
        ≤ D ^ (j + 1) * M j := hD j
      _ = (D ^ (j + 1) * M j) * 1 := (mul_one _).symm
      _ ≤ (D ^ (j + 1) * M j) * ((M j) ^ ((j : ℝ)⁻¹) / ε₀) :=
          mul_le_mul_of_nonneg_left hroot_ge
            (mul_nonneg (pow_nonneg (zero_le_one.trans hD1) _) (hM j).le)
      _ = (D ^ (j + 1) * ε₀⁻¹) * (M j * (M j) ^ ((j : ℝ)⁻¹)) := by ring
      _ ≤ (D ^ (j + 1) * (ε₀⁻¹) ^ (j + 1)) * (M j * (M j) ^ ((j : ℝ)⁻¹)) := by
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (hM j).le (Real.rpow_nonneg (hM j).le _))
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans hD1) _)
          calc ε₀⁻¹ = (ε₀⁻¹) ^ 1 := (pow_one _).symm
            _ ≤ (ε₀⁻¹) ^ (j + 1) := pow_le_pow_right₀ hε₀_inv1 hj1
      _ = A ^ (j + 1) * (((M j) ^ ((j : ℝ)⁻¹)) ^ j * (M j) ^ ((j : ℝ)⁻¹)) := by
          rw [mul_pow, rpow_natCast_inv_pow (hM j).le hj]
      _ = (A * (M j) ^ ((j : ℝ)⁻¹)) ^ (j + 1) := by
          rw [← pow_succ ((M j) ^ ((j : ℝ)⁻¹)) j, ← mul_pow]
  calc (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹)
      ≤ ((A * (M j) ^ ((j : ℝ)⁻¹)) ^ (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (hM (j + 1)).le hpow_le (by positivity)
    _ = A * (M j) ^ ((j : ℝ)⁻¹) :=
        pow_rpow_natCast_inv
          (mul_nonneg (zero_le_one.trans hA1) (Real.rpow_nonneg (hM j).le _)) hj1

/-- Corollary of `(i) ⇒ (v)` in Theorem 3.1 (`firstcharprop`) for log-convex sequences:
log-convexity guarantees `M_ι > 0`, so `(dc)` implies root-sequence derivation closedness. -/
theorem isRootSeqDiffClosed_of_isDiffStable_of_isLogConvexWeight {M : ℕ → ℝ}
    (hM : IsLogConvexWeight M) (hdc : IsDiffStable M) : IsRootSeqDiffClosed M :=
  isRootSeqDiffClosed_of_isDiffStable_of_lowerRootLim_pos hM.pos hdc
    (lowerRootLim_pos_of_isLogConvexWeight hM)

/-- Conditional implication `(iv) ⇒ (iii)` in Theorem 3.1 (`firstcharprop`): when `M` is
log-convex, convergence of the weighted quotient-difference series implies `IsQuotDiffBound`. -/
theorem isQuotDiffBound_of_hasQuotSeriesBound_of_isLogConvexWeight {M : ℕ → ℝ}
    (hM : IsLogConvexWeight M) {p : ℝ} (hp : 1 ≤ p) (hiv : HasQuotSeriesBound M p) :
    IsQuotDiffBound M := by
  obtain ⟨h, h', hh0, hhh', hsum⟩ := (hasQuotSeriesBound_iff M p).mp hiv
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hh'0 : 0 < h' := hh0.trans hhh'
  let r : ℝ := (h / h') ^ p
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hterm : ∀ j : ℕ,
      (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot M (j + 2) - weightQuot M (j + 1)) =
        r ^ (j + 1) * (weightQuot M (j + 2) - weightQuot M (j + 1)) := by
    intro j
    rw [Real.rpow_mul (div_nonneg hh0.le hh'0.le), Real.rpow_natCast]
  have hsum' : Summable fun j : ℕ ↦
      r ^ (j + 1) * (weightQuot M (j + 2) - weightQuot M (j + 1)) :=
    hsum.congr fun j ↦ hterm j
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hsum'.tendsto_atTop_zero.eventually (Iio_mem_nhds zero_lt_one))
  let C : ℝ := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
    fun j ↦ weightQuot M (j + 2) - weightQuot M (j + 1)
  let A : ℝ := max (max r⁻¹ C) 1
  have hA1 : 1 ≤ A := le_max_right _ _
  have hrinv_le : r⁻¹ ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hC_le : C ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  refine (isQuotDiffBound_iff M).mpr ⟨A, hA1, fun k hk ↦ ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos hk).symm⟩
  have hdiff_nn : 0 ≤ weightQuot M (j + 2) - weightQuot M (j + 1) :=
    sub_nonneg.mpr (hM.weightQuot_mono (Nat.succ_pos j) (Nat.le_succ (j + 1)))
  by_cases hjN : N ≤ j
  · have hlt : r ^ (j + 1) * (weightQuot M (j + 2) - weightQuot M (j + 1)) < 1 := hN j hjN
    have hle_rinv : weightQuot M (j + 2) - weightQuot M (j + 1) ≤ (r⁻¹) ^ (j + 1) := by
      have h1 : weightQuot M (j + 2) - weightQuot M (j + 1) ≤ 1 / r ^ (j + 1) :=
        (le_div_iff₀' (pow_pos hr0 (j + 1))).mpr hlt.le
      simpa only [one_div, inv_pow] using h1
    exact hle_rinv.trans (pow_le_pow_left₀ (inv_nonneg.mpr hr0.le) hrinv_le (j + 1))
  · have hj_mem : j ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hle_C : weightQuot M (j + 2) - weightQuot M (j + 1) ≤ C :=
      Finset.le_sup' (fun i ↦ weightQuot M (i + 2) - weightQuot M (i + 1)) hj_mem
    have hC_nn : 0 ≤ C := hdiff_nn.trans hle_C
    calc weightQuot M (j + 2) - weightQuot M (j + 1)
        ≤ C := hle_C
      _ ≤ A := (le_max_right r⁻¹ C).trans (le_max_left _ _)
      _ = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ (j + 1) := pow_le_pow_right₀ hA1 (Nat.succ_pos j)

/-! ### Bundled Theorem 3.1 (`firstcharprop`) -/

/-- Theorem 3.1 (`firstcharprop`), unconditional part: for every positive sequence `M` and
`p ≥ 1`, `(v) ⇒ (i) ⇔ (ii) ⇔ (iii) ⇒ (iv)` and `(v) ⇒ (vi)`. -/
theorem firstcharprop_unconditional {M : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j)
    {p : ℝ} (hp : 1 ≤ p) :
    (IsRootSeqDiffClosed M → IsDiffStable M) ∧
      (IsDiffStable M ↔ IsQuotDiffClosed M) ∧
      (IsQuotDiffClosed M ↔ IsQuotDiffBound M) ∧
      (IsQuotDiffBound M → HasQuotSeriesBound M p) ∧
      (IsRootSeqDiffClosed M → IsMandelbrojtDiffClosed M) :=
  ⟨isDiffStable_of_isRootSeqDiffClosed hM,
    isDiffStable_iff_isQuotDiffClosed hM,
    isQuotDiffClosed_iff_isQuotDiffBound hM,
    hasQuotSeriesBound_of_isQuotDiffBound hM hp,
    isMandelbrojtDiffClosed_of_isRootSeqDiffClosed hM⟩

/-- Theorem 3.1 (`firstcharprop`), positive lower root-limit case (`M_ι > 0`): adds
`(i) ⇔ (v)`. -/
theorem firstcharprop_of_lowerRootLim_pos {M : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j)
    {p : ℝ} (hp : 1 ≤ p) (hlo : (0 : EReal) < lowerRootLim M) :
    (IsDiffStable M ↔ IsQuotDiffClosed M) ∧
      (IsQuotDiffClosed M ↔ IsQuotDiffBound M) ∧
      (IsQuotDiffBound M → HasQuotSeriesBound M p) ∧
      (IsDiffStable M ↔ IsRootSeqDiffClosed M) ∧
      (IsRootSeqDiffClosed M → IsMandelbrojtDiffClosed M) :=
  ⟨isDiffStable_iff_isQuotDiffClosed hM,
    isQuotDiffClosed_iff_isQuotDiffBound hM,
    hasQuotSeriesBound_of_isQuotDiffBound hM hp,
    ⟨fun hdc ↦ isRootSeqDiffClosed_of_isDiffStable_of_lowerRootLim_pos hM hdc hlo,
      isDiffStable_of_isRootSeqDiffClosed hM⟩,
    isMandelbrojtDiffClosed_of_isRootSeqDiffClosed hM⟩

/-- Theorem 3.1 (`firstcharprop`), log-convex case: for any positive log-convex sequence `M`
and `p ≥ 1`, conditions `(i)`–`(v)` are mutually equivalent and imply `(vi)`. -/
theorem firstcharprop_of_isLogConvexWeight {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    {p : ℝ} (hp : 1 ≤ p) :
    (IsDiffStable M ↔ IsQuotDiffClosed M) ∧
      (IsQuotDiffClosed M ↔ IsQuotDiffBound M) ∧
      (IsQuotDiffBound M ↔ HasQuotSeriesBound M p) ∧
      (HasQuotSeriesBound M p ↔ IsRootSeqDiffClosed M) ∧
      (IsRootSeqDiffClosed M → IsMandelbrojtDiffClosed M) := by
  have h12 := isDiffStable_iff_isQuotDiffClosed hM.pos
  have h23 := isQuotDiffClosed_iff_isQuotDiffBound hM.pos
  have h34 : IsQuotDiffBound M ↔ HasQuotSeriesBound M p :=
    ⟨hasQuotSeriesBound_of_isQuotDiffBound hM.pos hp,
      isQuotDiffBound_of_hasQuotSeriesBound_of_isLogConvexWeight hM hp⟩
  have h15 : IsDiffStable M ↔ IsRootSeqDiffClosed M :=
    ⟨isRootSeqDiffClosed_of_isDiffStable_of_isLogConvexWeight hM,
      isDiffStable_of_isRootSeqDiffClosed hM.pos⟩
  have h45 : HasQuotSeriesBound M p ↔ IsRootSeqDiffClosed M :=
    h34.symm.trans (h23.symm.trans (h12.symm.trans h15))
  exact ⟨h12, h23, h34, h45, isMandelbrojtDiffClosed_of_isRootSeqDiffClosed hM.pos⟩

/-! ### Notes following Theorem 3.1 (lines 264–274) -/

/-- Komatsu's two-constant formulation of `(dc)` (`M_{j+1} ≤ A B^j M_j`) is equivalent to
`IsDiffStable M` (`M_{j+1} ≤ D^{j+1} M_j`). -/
theorem isDiffStable_iff_two_const {M : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j) :
    IsDiffStable M ↔ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ j : ℕ, M (j + 1) ≤ A * B ^ j * M j := by
  rw [isDiffStable_iff]
  constructor
  · rintro ⟨D, hD1, hD⟩
    have hD0 : 0 < D := zero_lt_one.trans_le hD1
    refine ⟨D, D, hD0, hD0, fun j ↦ ?_⟩
    simpa only [pow_succ'] using hD j
  · rintro ⟨A, B, hA0, hB0, hAB⟩
    let D : ℝ := max (max A B) 1
    have hD1 : 1 ≤ D := le_max_right _ _
    have hAD : A ≤ D := (le_max_left _ _).trans (le_max_left _ _)
    have hBD : B ≤ D := (le_max_right _ _).trans (le_max_left _ _)
    refine ⟨D, hD1, fun j ↦ (hAB j).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ (hM j).le
    rw [pow_succ']
    exact mul_le_mul hAD (pow_le_pow_left₀ hB0.le hBD j) (pow_nonneg hB0.le j)
      (zero_le_one.trans hD1)

/-- Two-constant formulation of Mandelbrojt growth (`M_j ≤ A^{j^2} B` for `A, B ≥ 1`) is
equivalent to `IsMandelbrojtDiffClosed M` (`M_j ≤ C^{j^2 + 1}`). -/
theorem isMandelbrojtDiffClosed_iff_two_const (M : ℕ → ℝ) :
    IsMandelbrojtDiffClosed M ↔
      ∃ A ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ), ∀ j : ℕ, M j ≤ A ^ (j ^ 2) * B := by
  rw [isMandelbrojtDiffClosed_iff]
  constructor
  · rintro ⟨C, hC1, hC⟩
    refine ⟨C, hC1, C, hC1, fun j ↦ ?_⟩
    simpa only [pow_succ] using hC j
  · rintro ⟨A, hA1, B, hB1, hAB⟩
    let C : ℝ := max A B
    have hC1 : 1 ≤ C := hA1.trans (le_max_left A B)
    have hC0 : 0 ≤ C := zero_le_one.trans hC1
    refine ⟨C, hC1, fun j ↦ (hAB j).trans ?_⟩
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hA1) (le_max_left A B) _)
      (le_max_right A B) (zero_le_one.trans hB1) (pow_nonneg hC0 _)

/-- Fifth note after Theorem 3.1 (lines 273–274), second criterion: when `M` is log-convex,
`0 < h' ≤ h`, `1 ≤ p`, and `μ_{φ(k)+2} - μ_{φ(k)+1} ≥ δ > 0` along a strictly increasing
subsequence `φ`, the weighted quotient-difference series diverges. -/
theorem not_summable_quotSeries_of_le {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    {h h' p : ℝ} (hh'0 : 0 < h') (hh'h : h' ≤ h) (hp : 1 ≤ p)
    (hsub : ∃ δ > (0 : ℝ), ∃ u : ℕ → ℕ, StrictMono u ∧
      ∀ k : ℕ, δ ≤ weightQuot M (u k + 2) - weightQuot M (u k + 1)) :
    ¬ Summable fun j : ℕ ↦
      (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot M (j + 2) - weightQuot M (j + 1)) := by
  obtain ⟨δ, hδ0, u, hu, hu_ge⟩ := hsub
  intro hsum
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hsum.tendsto_atTop_zero.eventually (Iio_mem_nhds hδ0))
  let j : ℕ := u N
  have hjN : N ≤ j := hu.id_le N
  have hratio : 1 ≤ h / h' := (one_le_div hh'0).mpr hh'h
  have hexp_nn : 0 ≤ p * ((j + 1 : ℕ) : ℝ) :=
    mul_nonneg (zero_le_one.trans hp) (Nat.cast_nonneg _)
  have hpow_ge1 : 1 ≤ (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) :=
    Real.one_le_rpow hratio hexp_nn
  have hdiff_nn : 0 ≤ weightQuot M (j + 2) - weightQuot M (j + 1) :=
    sub_nonneg.mpr (hM.weightQuot_mono (Nat.succ_pos j) (Nat.le_succ (j + 1)))
  have hterm_ge : δ ≤
      (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot M (j + 2) - weightQuot M (j + 1)) := by
    calc δ = 1 * δ := (one_mul δ).symm
      _ ≤ (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot M (j + 2) - weightQuot M (j + 1)) :=
          mul_le_mul hpow_ge1 (hu_ge N) hδ0.le (zero_le_one.trans hpow_ge1)
  linarith [hN j hjN, hterm_ge, hdiff_nn]

/-- Fifth note after Theorem 3.1 (lines 273–274), first criterion: when `M` is log-convex,
`0 < h' ≤ h`, `1 ≤ p`, and `μ_j → +∞`, the weighted quotient-difference series diverges. -/
theorem not_summable_quotSeries_of_tendsto_atTop {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    {h h' p : ℝ} (hh'0 : 0 < h') (hh'h : h' ≤ h) (hp : 1 ≤ p)
    (htop : Tendsto (weightQuot M) atTop atTop) :
    ¬ Summable fun j : ℕ ↦
      (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot M (j + 2) - weightQuot M (j + 1)) := by
  intro hsum
  have hratio : 1 ≤ h / h' := (one_le_div hh'0).mpr hh'h
  have hnn : ∀ j : ℕ, 0 ≤
      (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot M (j + 2) - weightQuot M (j + 1)) := by
    intro j
    refine mul_nonneg (Real.rpow_nonneg (div_nonneg (hh'0.trans_le hh'h).le hh'0.le) _) ?_
    exact sub_nonneg.mpr (hM.weightQuot_mono (Nat.succ_pos j) (Nat.le_succ (j + 1)))
  have hdiff_le : ∀ j : ℕ, weightQuot M (j + 2) - weightQuot M (j + 1) ≤
      (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot M (j + 2) - weightQuot M (j + 1)) := by
    intro j
    have hpow_ge1 : 1 ≤ (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) :=
      Real.one_le_rpow hratio (mul_nonneg (zero_le_one.trans hp) (Nat.cast_nonneg _))
    have hd_nn : 0 ≤ weightQuot M (j + 2) - weightQuot M (j + 1) :=
      sub_nonneg.mpr (hM.weightQuot_mono (Nat.succ_pos j) (Nat.le_succ (j + 1)))
    calc weightQuot M (j + 2) - weightQuot M (j + 1)
        = 1 * (weightQuot M (j + 2) - weightQuot M (j + 1)) := (one_mul _).symm
      _ ≤ (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot M (j + 2) - weightQuot M (j + 1)) :=
          mul_le_mul_of_nonneg_right hpow_ge1 hd_nn
  have htele : ∀ n : ℕ, weightQuot M (n + 1) - weightQuot M 1 ≤
      ∑ j ∈ Finset.range n,
        (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot M (j + 2) - weightQuot M (j + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep := hdiff_le n
      linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_atTop.mp htop (weightQuot M 1 + ∑' j : ℕ,
      (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot M (j + 2) - weightQuot M (j + 1)) + 1))
  have hbound : weightQuot M (N + 1) ≤ weightQuot M 1 + ∑' j : ℕ,
      (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot M (j + 2) - weightQuot M (j + 1)) := by
    have hsum_le : ∑ j ∈ Finset.range N,
        (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot M (j + 2) - weightQuot M (j + 1)) ≤
        ∑' j : ℕ,
          (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot M (j + 2) - weightQuot M (j + 1)) :=
      hsum.sum_le_tsum (Finset.range N) fun j _ ↦ hnn j
    linarith [htele N]
  linarith [hN (N + 1) (Nat.le_succ N)]

/-! ### Remark 3.2 (`mgcharrem`) -/

/-- Remark 3.2 (`mgcharrem`), fixed-parameter form: for a positive log-convex sequence `M`
satisfying `(dc)` and any `d ≥ 1`, `μ_j ≤ B M_{dj}^{1/(dj)}` is equivalent to
`μ_{j+1} ≤ B' M_{dj}^{1/(dj)}` with the same `d`. -/
theorem mgcharrem_shift_iff_of_step {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hdc : IsDiffStable M) {d : ℕ} (hd : 1 ≤ d) :
    (∃ B ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j →
      weightQuot M j ≤ B * (M (d * j)) ^ (((d * j : ℕ) : ℝ)⁻¹)) ↔
    (∃ B' ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j →
      weightQuot M (j + 1) ≤ B' * (M (d * j)) ^ (((d * j : ℕ) : ℝ)⁻¹)) := by
  constructor
  · rintro ⟨B, hB1, hB⟩
    obtain ⟨A, hA1, hA⟩ := (isRootSeqDiffClosed_iff M).mp
      (isRootSeqDiffClosed_of_isDiffStable_of_isLogConvexWeight hM hdc)
    have hB0 : 0 ≤ B := zero_le_one.trans hB1
    refine ⟨B * A ^ d, one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hA1), fun j hj ↦ ?_⟩
    have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
    have hdj : 1 ≤ d * j := Nat.mul_pos hd hj
    have hiter := rpow_add_le_of_isRootSeqDiffClosed hA1 hA d (d * j) hdj
    have hmul_eq : d * (j + 1) = d * j + d := Nat.mul_add_one d j
    calc weightQuot M (j + 1)
        ≤ B * (M (d * (j + 1))) ^ (((d * (j + 1) : ℕ) : ℝ)⁻¹) := hB (j + 1) hj1
      _ = B * (M (d * j + d)) ^ (((d * j + d : ℕ) : ℝ)⁻¹) := by simp only [hmul_eq]
      _ ≤ B * (A ^ d * (M (d * j)) ^ (((d * j : ℕ) : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left hiter hB0
      _ = (B * A ^ d) * (M (d * j)) ^ (((d * j : ℕ) : ℝ)⁻¹) := by ring
  · rintro ⟨B', hB'1, hB'⟩
    refine ⟨B', hB'1, fun j hj ↦ ?_⟩
    exact (hM.weightQuot_mono hj (Nat.le_succ j)).trans (hB' j hj)

/-- Remark 3.2 (`mgcharrem`): for a positive log-convex sequence `M` satisfying `(dc)`,
`∃ d ≥ 1, ∃ B ≥ 1, ∀ j ≥ 1, μ_j ≤ B M_{dj}^{1/(dj)}` is equivalent to its shifted version
with `μ_{j+1}` in place of `μ_j`. -/
theorem mgcharrem_shift_iff {M : ℕ → ℝ} (hM : IsLogConvexWeight M) (hdc : IsDiffStable M) :
    (∃ d : ℕ, 1 ≤ d ∧ ∃ B ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j →
      weightQuot M j ≤ B * (M (d * j)) ^ (((d * j : ℕ) : ℝ)⁻¹)) ↔
    (∃ d : ℕ, 1 ≤ d ∧ ∃ B' ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j →
      weightQuot M (j + 1) ≤ B' * (M (d * j)) ^ (((d * j : ℕ) : ℝ)⁻¹)) :=
  exists_congr fun _ ↦ and_congr_right fun hd ↦ mgcharrem_shift_iff_of_step hM hdc hd

/-- Separation example in Remark 3.2 (`mgcharrem`): the `q`-Gevrey sequence `M^{(2)}_j = 2^{j^2}`
belongs to `ℒ𝒞`, satisfies `(dc)` and the `d = 2` shifted root bound
`μ_{j+1} ≤ B M_{2j}^{1/(2j)}`, and fails moderate growth `(mg)`. -/
theorem qGevreySeq_two_mgcharrem_witness :
    InLCClass (qGevreySeq 2) ∧
      IsDiffStable (qGevreySeq 2) ∧
      ¬ HasModerateGrowth (qGevreySeq 2) ∧
      ∃ B ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j →
        weightQuot (qGevreySeq 2) (j + 1) ≤
          B * (qGevreySeq 2 (2 * j)) ^ (((2 * j : ℕ) : ℝ)⁻¹) := by
  let M : ℕ → ℝ := qGevreySeq 2
  have hM_pos : ∀ j : ℕ, 0 < M j := fun j ↦ by
    simp only [M, qGevreySeq_def]
    positivity
  have hnorm : IsNormalizedWeight M := by
    rw [isNormalizedWeight_iff]
    refine ⟨?_, ?_⟩
    · simp [M]
    · simp only [M, qGevreySeq_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        pow_zero, one_pow, pow_one, Nat.one_le_ofNat]
  have hlc : IsLogConvexWeight M := by
    rw [isLogConvexWeight_iff]
    refine ⟨hM_pos, fun j hj ↦ ?_⟩
    simp only [M, qGevreySeq_def, ← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    zify [hj]
    nlinarith
  have hprop : IsProperWeight M := by
    rw [isProperWeight_iff]
    have hpow2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    refine hpow2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    simp only [M, qGevreySeq_def]
    rw [← Real.rpow_natCast (2 : ℝ) (k ^ 2), ← Real.rpow_mul (by norm_num),
      Nat.cast_pow, sq, mul_assoc, mul_inv_cancel₀ hk0, mul_one, Real.rpow_natCast]
  have hdc : IsDiffStable M := by
    refine (isDiffStable_iff M).mpr ⟨4, by norm_num, fun k ↦ ?_⟩
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    simp only [M, qGevreySeq_def, h4, ← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    nlinarith
  have hnot_mg : ¬ HasModerateGrowth M := by
    rw [hasModerateGrowth_iff]
    rintro ⟨H, hH1, hH⟩
    have hH0 : 0 < H := zero_lt_one.trans_le hH1
    have hbound : ∀ j : ℕ, 1 ≤ j → (2 : ℝ) ^ j ≤ H := by
      intro j hj
      have hjj := hH j j
      simp only [M, qGevreySeq_def] at hjj
      have hsq_exp : (j + j) ^ 2 = 2 * j ^ 2 + (j ^ 2 + j ^ 2) := by ring
      have hlhs : (2 : ℝ) ^ ((j + j) ^ 2) =
          (2 : ℝ) ^ (2 * j ^ 2) * ((2 : ℝ) ^ (j ^ 2) * (2 : ℝ) ^ (j ^ 2)) := by
        rw [hsq_exp, pow_add, pow_add]
      have hrhs : H ^ (j + j) * (2 : ℝ) ^ (j ^ 2) * (2 : ℝ) ^ (j ^ 2) =
          H ^ (j + j) * ((2 : ℝ) ^ (j ^ 2) * (2 : ℝ) ^ (j ^ 2)) := by ring
      rw [hlhs, hrhs] at hjj
      have hcancel : (2 : ℝ) ^ (2 * j ^ 2) ≤ H ^ (j + j) :=
        le_of_mul_le_mul_right hjj
          (mul_pos (pow_pos (by norm_num) (j ^ 2)) (pow_pos (by norm_num) (j ^ 2)))
      have h2j : j + j = 2 * j := by ring
      rw [h2j] at hcancel
      have hpow_le : ((2 : ℝ) ^ j) ^ (2 * j) ≤ H ^ (2 * j) := by
        have hexp2 : j * (2 * j) = 2 * j ^ 2 := by ring
        rw [← pow_mul, hexp2]
        exact hcancel
      exact (pow_le_pow_iff_left₀ (pow_nonneg (by norm_num) j) hH0.le (by omega)).mp hpow_le
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt H (by norm_num : (1 : ℝ) < 2)
    have h1 := hbound (j + 1) (Nat.succ_pos j)
    have h2 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
    linarith
  have hd2 : ∃ B ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j →
      weightQuot M (j + 1) ≤ B * (M (2 * j)) ^ (((2 * j : ℕ) : ℝ)⁻¹) := by
    refine ⟨2, by norm_num, fun j hj ↦ ?_⟩
    have h2j0 : ((2 * j : ℕ) : ℝ) ≠ 0 := by positivity
    have hquot : weightQuot M (j + 1) = (2 : ℝ) ^ (2 * j + 1) := by
      rw [weightQuot_succ]
      simp only [M, qGevreySeq_def]
      have hsq : (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) := by ring
      rw [hsq, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]
    have hrhs : (M (2 * j)) ^ (((2 * j : ℕ) : ℝ)⁻¹) = (2 : ℝ) ^ (2 * j) := by
      simp only [M, qGevreySeq_def]
      rw [← Real.rpow_natCast (2 : ℝ) ((2 * j) ^ 2), ← Real.rpow_mul (by norm_num),
        Nat.cast_pow, sq, mul_assoc, mul_inv_cancel₀ h2j0, mul_one, Real.rpow_natCast]
    rw [hquot, hrhs, pow_succ']
  exact ⟨(inLCClass_iff M).mpr ⟨hnorm, hlc, hprop⟩, hdc, hnot_mg, hd2⟩

end

end Papers.arxiv_2610_06868
