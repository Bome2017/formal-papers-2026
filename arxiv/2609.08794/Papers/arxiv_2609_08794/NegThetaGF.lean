module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Virginia Worf, "MA(1)
   processes with Laplace innovations conditioned to stay positive", arXiv:2609.08794v1,
   https://arxiv.org/abs/2609.08794v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08794.NegThetaSeriesGF

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Generating Functions for Persistence Probabilities with Negative $\theta$

Formalizes Lemma 4.4 (`gf_neg_theta`), Corollary 4.5 (`gf_theta-1`), and the $y = 0$ quotient
identity `\eqref{quotient_hat_P_thetaneg}` of `arXiv:2609.08794` for $\theta < 0$ and
$\xi \in (0, 1)$, identifying `persistenceGF ξ θ y` with the meromorphic expression `negThetaP` on
a neighborhood of $0$ under standard Lean axioms.

## Main declarations

- `negThetaP`, `negThetaP_pos_y`, `negThetaP_nonpos_y`, `negThetaP_zero_y_eq`,
  `negThetaP_theta_neg_one_eq`: unified meromorphic formula for $\hat{P}_{\xi, y, \theta}(z)$
  and its $y = 0$ and $\theta = -1$ specializations.
- `gf_neg_theta`, `gf_theta_neg_one`, `persistenceGF_eq_negThetaP`: Lemma 4.4, Corollary 4.5, and
  their unified form for all $\theta < 0$.

## Source correspondence

Corresponds to Section 4.1 (`\label{gf_neg_theta}`, `\label{gf_theta-1}`, lines 1274--1370) and
equation `\eqref{quotient_hat_P_thetaneg}` (lines 1408--1416) of `arXiv:2609.08794`.

-/

public section

namespace Papers.arxiv_2609_08794

open Filter Set Topology Complex
open scoped Topology

/-- Right-hand meromorphic representation of $\hat{P}_{\xi, y, \theta}(z)$ for $\theta < 0$,
$\xi \in (0, 1)$, and $y \in \mathbb{R}$. -/
noncomputable def negThetaP (θ ξ y : ℝ) (z : ℂ) : ℂ :=
  if 0 < y then
    ((Real.sqrt (negGamma ξ))⁻¹ : ℂ) * qSinShift (-θ) ((negU ξ : ℂ) * z) (-y) +
      negR1Quot θ ξ z * qCosShift (-θ) ((negU ξ : ℂ) * z) (-y)
  else
    qCosShift (-θ) ((negU ξ : ℂ) * z) y -
      (Real.sqrt (negGamma ξ) : ℂ) * negR1Quot θ ξ z * qSinShift (-θ) ((negU ξ : ℂ) * z) y

lemma negThetaP_def (θ ξ y : ℝ) (z : ℂ) :
    negThetaP θ ξ y z =
      if 0 < y then
        ((Real.sqrt (negGamma ξ))⁻¹ : ℂ) * qSinShift (-θ) ((negU ξ : ℂ) * z) (-y) +
          negR1Quot θ ξ z * qCosShift (-θ) ((negU ξ : ℂ) * z) (-y)
      else
        qCosShift (-θ) ((negU ξ : ℂ) * z) y -
          (Real.sqrt (negGamma ξ) : ℂ) * negR1Quot θ ξ z *
            qSinShift (-θ) ((negU ξ : ℂ) * z) y := by
  unfold negThetaP; rfl

@[simp]
lemma negThetaP_zero (θ ξ y : ℝ) : negThetaP θ ξ y 0 = 1 := by
  rw [negThetaP_def]
  split_ifs <;> simp

lemma negThetaP_pos_y {θ ξ y : ℝ} (hy : 0 < y) (z : ℂ) :
    negThetaP θ ξ y z =
      ((Real.sqrt (negGamma ξ))⁻¹ : ℂ) * qSinShift (-θ) ((negU ξ : ℂ) * z) (-y) +
        negR1Quot θ ξ z * qCosShift (-θ) ((negU ξ : ℂ) * z) (-y) := by
  rw [negThetaP_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

lemma negThetaP_nonpos_y {θ ξ y : ℝ} (hy : y ≤ 0) (z : ℂ) :
    negThetaP θ ξ y z =
      qCosShift (-θ) ((negU ξ : ℂ) * z) y -
        (Real.sqrt (negGamma ξ) : ℂ) * negR1Quot θ ξ z *
          qSinShift (-θ) ((negU ξ : ℂ) * z) y := by
  rw [negThetaP_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy)]

/-- Equation `\eqref{quotient_hat_P_thetaneg}` at $y = 0$, valid for all $\theta \in \mathbb{R}$
(in particular all $\theta < 0$), $\xi \in (0, 1)$, and $z \in \mathbb{C}$ with $g(z) \ne 0$. -/
theorem negThetaP_zero_y_eq {θ ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {z : ℂ}
    (hg : negG θ ξ z ≠ 0) :
    negThetaP θ ξ 0 z =
      (qCos (-θ) ((negU ξ : ℂ) * z) ^ 2 + qSin (-θ) ((negU ξ : ℂ) * z) ^ 2) /
        negG θ ξ z := by
  have hs_ne : (Real.sqrt (negGamma ξ) : ℂ) ≠ 0 :=
    by exact_mod_cast (Real.sqrt_pos.mpr (negGamma_pos hξ0 hξ1)).ne'
  rw [negThetaP_nonpos_y le_rfl, qCosShift_zero, qSinShift_zero, negR1Quot_def, negG_def]
  rw [negG_def] at hg
  field_simp [hg, hs_ne]
  ring

/-- Alias for `negThetaP_zero_y_eq`. -/
theorem negThetaP_zero_y {θ ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {z : ℂ}
    (hg : negG θ ξ z ≠ 0) :
    negThetaP θ ξ 0 z =
      (qCos (-θ) ((negU ξ : ℂ) * z) ^ 2 + qSin (-θ) ((negU ξ : ℂ) * z) ^ 2) /
        negG θ ξ z :=
  negThetaP_zero_y_eq hξ0 hξ1 hg

lemma negThetaP_theta_neg_one_eq (ξ y : ℝ) (z : ℂ) :
    negThetaP (-1) ξ y z =
      if 0 < y then
        ((Real.sqrt (negGamma ξ))⁻¹ : ℂ) *
          Complex.sin ((negU ξ : ℂ) * z * (Real.exp (-y) : ℂ)) +
          negR1Quot (-1) ξ z * Complex.cos ((negU ξ : ℂ) * z * (Real.exp (-y) : ℂ))
      else
        Complex.cos ((negU ξ : ℂ) * z * (Real.exp y : ℂ)) -
          (Real.sqrt (negGamma ξ) : ℂ) * negR1Quot (-1) ξ z *
            Complex.sin ((negU ξ : ℂ) * z * (Real.exp y : ℂ)) := by
  rw [negThetaP_def]
  simp only [neg_neg, qSinShift_one, qCosShift_one]

private lemma hasSum_qSinShift_negAlpha_ne_neg_one {θ ξ : ℝ} (hθ : θ < 0) (hθ1 : θ ≠ -1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1 / 2) {s : ℝ} (hs : s ≤ 0) :
    HasSum
      (fun k : ℕ ↦
        (-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1) /
          QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 1) *
          (Real.exp (-negAlpha θ (2 * k + 1) * s) : ℂ))
      (qSinShift (-θ) ((negU ξ : ℂ) * z) s) := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  have hq1 : -θ ≠ 1 := fun h ↦ hθ1 (by linarith)
  have hexp_eq : ∀ n : ℕ, -negAlpha θ n * s = (-θ) * (1 - (-θ) ^ n) / (1 - (-θ)) * s :=
    fun n ↦ by
    rw [negAlpha_eq_of_ne_neg_one hθ1 n]
    have h1θ : 1 + θ ≠ 0 := by intro h; exact hθ1 (by linarith)
    rw [show 1 - (-θ) = 1 + θ by ring]
    field_simp [h1θ]
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · have hsum := hasSum_qSinShift_of_lt_one hq hlt
      (norm_negU_mul_lt_inv_of_lt_two (by linarith) hθ hξ0 hξ1 (by linarith)) s
    refine hsum.congr_fun fun k ↦ ?_
    rw [hexp_eq (2 * k + 1)]
  · have hsumm : Summable fun k : ℕ ↦
        (-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1) /
          QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 1) *
          (Real.exp ((-θ) * (1 - (-θ) ^ (2 * k + 1)) / (1 - (-θ)) * s) : ℂ) := by
      have hcos_norm : Summable fun n : ℕ ↦
          ‖((negU ξ : ℂ) * z) ^ n / QAnalogue.qFactorial ((-θ : ℝ) : ℂ) n‖ := by
        have h1 := Complex.reCLM.summable
          (hasSum_qExp_of_one_le hgt.le (‖(negU ξ : ℂ) * z‖ : ℂ)).summable
        refine h1.congr fun n ↦ ?_
        rw [Complex.reCLM_apply, ← Complex.ofReal_pow, ← ofReal_qFactorial, ← Complex.ofReal_div,
          Complex.ofReal_re, norm_div, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (QCalculus.qFactorial_pos hq.le n).le]
      have hodd_norm : Summable fun k : ℕ ↦
          ‖((negU ξ : ℂ) * z) ^ (2 * k + 1) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 1)‖ :=
        hcos_norm.comp_injective fun a b h ↦ by omega
      refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hodd_norm).of_norm
      have hexp_le : Real.exp ((-θ) * (1 - (-θ) ^ (2 * k + 1)) / (1 - (-θ)) * s) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hpos_num : 0 ≤ (-θ) * (1 - (-θ) ^ (2 * k + 1)) / (1 - (-θ)) := by
          rw [mul_div_assoc]
          exact mul_nonneg hq.le (div_nonneg_of_nonpos
            (sub_nonpos.mpr (one_le_pow₀ hgt.le)) (sub_neg.mpr hgt).le)
        exact mul_nonpos_of_nonneg_of_nonpos hpos_num hs
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_div]
      exact mul_le_of_le_one_right (div_nonneg (norm_nonneg _) (norm_nonneg _)) hexp_le
    rw [qSinShift_of_gt_one hgt]
    refine hsumm.hasSum.congr_fun fun k ↦ ?_
    rw [hexp_eq (2 * k + 1)]

private lemma hasSum_qCosShift_negAlpha_ne_neg_one {θ ξ : ℝ} (hθ : θ < 0) (hθ1 : θ ≠ -1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1 / 2) {s : ℝ} (hs : s ≤ 0) :
    HasSum
      (fun k : ℕ ↦
        (-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k) /
          QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k) *
          (Real.exp (-negAlpha θ (2 * k) * s) : ℂ))
      (qCosShift (-θ) ((negU ξ : ℂ) * z) s) := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  have hq1 : -θ ≠ 1 := fun h ↦ hθ1 (by linarith)
  have hexp_eq : ∀ n : ℕ, -negAlpha θ n * s = (-θ) * (1 - (-θ) ^ n) / (1 - (-θ)) * s :=
    fun n ↦ by
    rw [negAlpha_eq_of_ne_neg_one hθ1 n]
    have h1θ : 1 + θ ≠ 0 := by intro h; exact hθ1 (by linarith)
    rw [show 1 - (-θ) = 1 + θ by ring]
    field_simp [h1θ]
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · have hsum := hasSum_qCosShift_of_lt_one hq hlt
      (norm_negU_mul_lt_inv_of_lt_two (by linarith) hθ hξ0 hξ1 (by linarith)) s
    refine hsum.congr_fun fun k ↦ ?_
    rw [hexp_eq (2 * k)]
  · have hsumm : Summable fun k : ℕ ↦
        (-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k) /
          QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k) *
          (Real.exp ((-θ) * (1 - (-θ) ^ (2 * k)) / (1 - (-θ)) * s) : ℂ) := by
      have hcos_norm : Summable fun n : ℕ ↦
          ‖((negU ξ : ℂ) * z) ^ n / QAnalogue.qFactorial ((-θ : ℝ) : ℂ) n‖ := by
        have h1 := Complex.reCLM.summable
          (hasSum_qExp_of_one_le hgt.le (‖(negU ξ : ℂ) * z‖ : ℂ)).summable
        refine h1.congr fun n ↦ ?_
        rw [Complex.reCLM_apply, ← Complex.ofReal_pow, ← ofReal_qFactorial, ← Complex.ofReal_div,
          Complex.ofReal_re, norm_div, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (QCalculus.qFactorial_pos hq.le n).le]
      have heven_norm : Summable fun k : ℕ ↦
          ‖((negU ξ : ℂ) * z) ^ (2 * k) / QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k)‖ :=
        hcos_norm.comp_injective (mul_right_injective₀ two_ne_zero)
      refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) heven_norm).of_norm
      have hexp_le : Real.exp ((-θ) * (1 - (-θ) ^ (2 * k)) / (1 - (-θ)) * s) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hpos_num : 0 ≤ (-θ) * (1 - (-θ) ^ (2 * k)) / (1 - (-θ)) := by
          rw [mul_div_assoc]
          exact mul_nonneg hq.le (div_nonneg_of_nonpos
            (sub_nonpos.mpr (one_le_pow₀ hgt.le)) (sub_neg.mpr hgt).le)
        exact mul_nonpos_of_nonneg_of_nonpos hpos_num hs
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_div]
      exact mul_le_of_le_one_right (div_nonneg (norm_nonneg _) (norm_nonneg _)) hexp_le
    rw [qCosShift_of_gt_one hgt]
    refine hsumm.hasSum.congr_fun fun k ↦ ?_
    rw [hexp_eq (2 * k)]

private lemma hasSum_qSinShift_negAlpha_neg_one (w : ℂ) (s : ℝ) :
    HasSum
      (fun k : ℕ ↦
        (-1 : ℂ) ^ k * w ^ (2 * k + 1) /
          QAnalogue.qFactorial ((-(-1 : ℝ) : ℝ) : ℂ) (2 * k + 1) *
          (Real.exp (-negAlpha (-1) (2 * k + 1) * s) : ℂ))
      (qSinShift (-(-1 : ℝ)) w s) := by
  rw [neg_neg, qSinShift_one, ← qSin_one]
  refine (hasSum_qSin_of_one_le le_rfl (w * (Real.exp s : ℂ))).congr_fun fun k ↦ ?_
  rw [negAlpha_neg_one, neg_neg, Complex.ofReal_one, mul_pow, ← Complex.ofReal_pow,
    ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_mul]
  push_cast; ring

private lemma hasSum_qCosShift_negAlpha_neg_one (w : ℂ) (s : ℝ) :
    HasSum
      (fun k : ℕ ↦
        (-1 : ℂ) ^ k * w ^ (2 * k) /
          QAnalogue.qFactorial ((-(-1 : ℝ) : ℝ) : ℂ) (2 * k) *
          (Real.exp (-negAlpha (-1) (2 * k) * s) : ℂ))
      (qCosShift (-(-1 : ℝ)) w s) := by
  rw [neg_neg, qCosShift_one, ← qCos_one]
  refine (hasSum_qCos_of_one_le le_rfl (w * (Real.exp s : ℂ))).congr_fun fun k ↦ ?_
  rw [negAlpha_neg_one, neg_neg, Complex.ofReal_one, mul_pow, ← Complex.ofReal_pow,
    ← Real.exp_nat_mul, Nat.cast_mul]
  push_cast; ring

private lemma persistenceGF_eq_negThetaP_of_nonpos_hasSum {θ ξ y : ℝ} (hθ : θ < 0)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {z : ℂ} (hz : ‖z‖ < 1 / 2) (hg : negG θ ξ z ≠ 0)
    (hy : y ≤ 0)
    (hsin :
      HasSum
        (fun k : ℕ ↦
          (-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 1) *
            (Real.exp (-negAlpha θ (2 * k + 1) * y) : ℂ))
        (qSinShift (-θ) ((negU ξ : ℂ) * z) y))
    (hcos :
      HasSum
        (fun k : ℕ ↦
          (-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k) *
            (Real.exp (-negAlpha θ (2 * k) * y) : ℂ))
        (qCosShift (-θ) ((negU ξ : ℂ) * z) y)) :
    (∑' k : ℕ, (persistenceProbStarted ξ θ y (k + 1) : ℂ) * z ^ (k + 1)) =
      qCosShift (-θ) ((negU ξ : ℂ) * z) y - 1 -
        (Real.sqrt (negGamma ξ) : ℂ) * negR1Quot θ ξ z *
          qSinShift (-θ) ((negU ξ : ℂ) * z) y := by
  have h1ξC : (1 - (ξ : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hξ1.ne')
  have hγ_pos : 0 < negGamma ξ := negGamma_pos hξ0 hξ1
  have hs_ne : (Real.sqrt (negGamma ξ) : ℂ) ≠ 0 :=
    by exact_mod_cast (Real.sqrt_pos.mpr hγ_pos).ne'
  have hγC : (negGamma ξ : ℂ) ≠ 0 := by exact_mod_cast hγ_pos.ne'
  let f : ℕ → ℕ → ℂ := fun m i ↦
    ((ξ - 1 : ℂ) ^ i * (negR θ ξ (m + (i + 1)) (m + 1) : ℂ) /
      QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (i + 1) *
      (Real.exp (-negAlpha θ (i + 1) * y) : ℂ)) * z ^ (m + i + 1)
  have hf_bound : ∀ m i : ℕ, ‖f m i‖ ≤ 4 * ‖z‖ * (2 * ‖z‖) ^ m * ((1 / 2) * ‖z‖) ^ i := by
    intro m i
    have hexp_le : Real.exp (-negAlpha θ (i + 1) * y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (negAlpha_nonpos hθ (i + 1))) hy
    have hrew : f m i =
        (((ξ - 1 : ℂ) ^ i * (negR θ ξ (m + (i + 1)) (m + 1) : ℂ) /
          QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (i + 1)) * z ^ (m + i + 1)) *
          (Real.exp (-negAlpha θ (i + 1) * y) : ℂ) := by
      dsimp only [f]; ring
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_right (norm_nonneg _) hexp_le).trans
      (norm_negR_antidiag_le hθ hξ0 hξ1 z m i)
  have hnorm := summable_norm_prod_of_geom_bound (C := 4 * ‖z‖) (r₁ := 2 * ‖z‖)
    (r₂ := 1 / 2 * ‖z‖) (by positivity) (by positivity) (by linarith) (by positivity)
    (by linarith [norm_nonneg z]) hf_bound
  obtain ⟨_, _, _, heq⟩ := tsum_antidiagonal_eq_tsum_comm (f := f) hnorm
  have hP_eq : (∑' k : ℕ, (persistenceProbStarted ξ θ y (k + 1) : ℂ) * z ^ (k + 1)) =
      ∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 p.2 := by
    refine tsum_congr fun k ↦ ?_
    rw [persistenceProbStarted_eq_neg_theta_nonpos hθ hξ0 hξ1 (Nat.succ_pos k) hy,
      ← sum_Icc_one_succ_eq_sum_antidiagonal f k, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hj2 := (Finset.mem_Icc.mp hj).2
    dsimp only [f]
    rw [show j - 1 + 1 = j by omega, show k + 1 - j + j = k + 1 by omega,
      show k + 1 - j + (j - 1) + 1 = k + 1 by omega, ← ofReal_qFactorial]
    push_cast; ring
  let g : ℕ → ℂ := fun i ↦
    ((ξ - 1 : ℂ) * z) ^ i / QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (i + 1) *
      (Real.exp (-negAlpha θ (i + 1) * y) : ℂ) * negRSeries θ ξ (i + 1) z
  have hg_eq : (∑' i : ℕ, ∑' m : ℕ, f m i) = ∑' i : ℕ, g i := by
    refine tsum_congr fun i ↦ ?_
    dsimp only [g]
    rw [negRSeries_def,
      ← (summable_negRSeries_of_norm_lt_half hθ hξ0 hξ1 (i + 1) hz).tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    dsimp only [f]
    rw [mul_pow, show m + i + 1 = i + (m + 1) by omega, pow_add]; ring
  have h_u_rel : ((ξ - 1 : ℂ) * z) ^ 2 * ((negGamma ξ : ℂ))⁻¹ = ((negU ξ : ℂ) * z) ^ 2 := by
    rw [negGamma_def, mul_pow, mul_pow, ← Complex.ofReal_pow, negU_sq hξ0.le hξ1.le]
    push_cast
    field_simp [hξ0.ne', h1ξC]
    ring
  have h_u_1ξ : ((ξ - 1 : ℂ) * z) * (ξ : ℂ) * z = -((negU ξ : ℂ) * z) ^ 2 := by
    rw [mul_pow, ← Complex.ofReal_pow, negU_sq hξ0.le hξ1.le]; push_cast; ring
  have heven : HasSum (fun k : ℕ ↦ g (2 * k))
      (-(Real.sqrt (negGamma ξ) : ℂ) * negR1Quot θ ξ z *
        qSinShift (-θ) ((negU ξ : ℂ) * z) y) := by
    refine (hsin.mul_left (-(Real.sqrt (negGamma ξ) : ℂ) * negR1Quot θ ξ z)).congr_fun fun k ↦ ?_
    dsimp only [g]
    have hfront : -(Real.sqrt (negGamma ξ) : ℂ) * ((negU ξ : ℂ) * z) = ((1 - ξ : ℝ) : ℂ) * z := by
      rw [negU_eq_xi_sub_one_mul_inv_sqrt_negGamma hξ0 hξ1]
      push_cast; field_simp [hs_ne]; ring
    have hq_ne : QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 1) ≠ 0 := by
      rw [← ofReal_qFactorial]; exact_mod_cast (qFactorial_neg_pos hθ (2 * k + 1)).ne'
    have hnum :
        (-(Real.sqrt (negGamma ξ) : ℂ) * negR1Quot θ ξ z) *
            ((-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1)) =
          ((ξ - 1 : ℂ) * z) ^ (2 * k) *
            ((-1 : ℂ) ^ k * ((negGamma ξ : ℂ) ^ k)⁻¹ *
              (((1 - ξ : ℝ) : ℂ) * z * negR1Quot θ ξ z)) := by
      calc (-(Real.sqrt (negGamma ξ) : ℂ) * negR1Quot θ ξ z) *
            ((-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1))
          = (-1 : ℂ) ^ k * (((negU ξ : ℂ) * z) ^ 2) ^ k *
              (-(Real.sqrt (negGamma ξ) : ℂ) * ((negU ξ : ℂ) * z)) * negR1Quot θ ξ z := by
            rw [pow_succ', pow_mul]; ring
        _ = (-1 : ℂ) ^ k * ((((ξ - 1 : ℂ) * z) ^ 2 * (negGamma ξ : ℂ)⁻¹) ^ k) *
              (((1 - ξ : ℝ) : ℂ) * z) * negR1Quot θ ξ z := by
            rw [← h_u_rel, hfront]
        _ = ((ξ - 1 : ℂ) * z) ^ (2 * k) *
              ((-1 : ℂ) ^ k * ((negGamma ξ : ℂ) ^ k)⁻¹ *
                (((1 - ξ : ℝ) : ℂ) * z * negR1Quot θ ξ z)) := by
            rw [mul_pow, ← inv_pow, ← pow_mul ((ξ - 1 : ℂ) * z) 2 k]; ring
    rw [negRSeries_odd_eq hξ0 hξ1 k z, negRSeries_one_eq_of_norm_lt_half hθ hξ0 hξ1 hz hg,
      Complex.ofReal_zpow, zpow_neg, zpow_natCast]
    symm
    calc (-(Real.sqrt (negGamma ξ) : ℂ) * negR1Quot θ ξ z) *
          ((-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 1) *
            (Real.exp (-negAlpha θ (2 * k + 1) * y) : ℂ))
        = ((-(Real.sqrt (negGamma ξ) : ℂ) * negR1Quot θ ξ z) *
            ((-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1))) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 1) *
            (Real.exp (-negAlpha θ (2 * k + 1) * y) : ℂ) := by ring
      _ = _ := by rw [hnum]; field_simp [hγC, hq_ne]
  have hodd : HasSum (fun k : ℕ ↦ g (2 * k + 1))
      (qCosShift (-θ) ((negU ξ : ℂ) * z) y - 1) := by
    have hcos' := hcos
    rw [← hasSum_nat_add_iff' 1] at hcos'
    simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.mul_zero, QAnalogue.qFactorial_zero,
      div_one, negAlpha_zero, neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one] at hcos'
    refine hcos'.congr_fun fun k ↦ ?_
    dsimp only [g]
    have hnum :
        (-1 : ℂ) ^ (k + 1) * ((negU ξ : ℂ) * z) ^ (2 * (k + 1)) =
          ((ξ - 1 : ℂ) * z) ^ (2 * k + 1) *
            ((-1 : ℂ) ^ k * ((negGamma ξ : ℂ) ^ k)⁻¹ * (ξ : ℂ) * z) := by
      calc (-1 : ℂ) ^ (k + 1) * ((negU ξ : ℂ) * z) ^ (2 * (k + 1))
          = (-1 : ℂ) ^ k * (((negU ξ : ℂ) * z) ^ 2) ^ k * (-((negU ξ : ℂ) * z) ^ 2) := by
            rw [pow_succ (-1 : ℂ) k, show 2 * (k + 1) = 2 * k + 2 by omega,
              pow_add ((negU ξ : ℂ) * z) (2 * k) 2, pow_mul]; ring
        _ = (-1 : ℂ) ^ k * ((((ξ - 1 : ℂ) * z) ^ 2 * (negGamma ξ : ℂ)⁻¹) ^ k) *
              (((ξ - 1 : ℂ) * z) * (ξ : ℂ) * z) := by
            rw [← h_u_1ξ, ← h_u_rel]
        _ = ((ξ - 1 : ℂ) * z) ^ (2 * k + 1) *
              ((-1 : ℂ) ^ k * ((negGamma ξ : ℂ) ^ k)⁻¹ * (ξ : ℂ) * z) := by
            simp only [pow_add, pow_mul, mul_pow, inv_pow, pow_one]; ring
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, negRSeries_even_eq hξ0 hξ1 k z,
      Complex.ofReal_zpow, zpow_neg, zpow_natCast, show 2 * (k + 1) = 2 * k + 2 by omega]
    symm
    calc (-1 : ℂ) ^ (k + 1) * ((negU ξ : ℂ) * z) ^ (2 * k + 2) /
          QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 2) *
          (Real.exp (-negAlpha θ (2 * k + 2) * y) : ℂ)
        = ((-1 : ℂ) ^ (k + 1) * ((negU ξ : ℂ) * z) ^ (2 * (k + 1))) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 2) *
            (Real.exp (-negAlpha θ (2 * k + 2) * y) : ℂ) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      _ = _ := by rw [hnum]; ring
  rw [hP_eq, heq, hg_eq, ← tsum_even_add_odd heven.summable hodd.summable, heven.tsum_eq,
    hodd.tsum_eq]
  ring

private lemma persistenceGF_eq_negThetaP_of_pos_hasSum {θ ξ y : ℝ} (hθ : θ < 0)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {z : ℂ} (hz : ‖z‖ < 1 / 2) (hg : negG θ ξ z ≠ 0)
    (hy : 0 < y)
    (hsin_pos :
      HasSum
        (fun k : ℕ ↦
          (-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 1) *
            (Real.exp (-negAlpha θ (2 * k + 1) * (-y)) : ℂ))
        (qSinShift (-θ) ((negU ξ : ℂ) * z) (-y)))
    (hcos_pos :
      HasSum
        (fun k : ℕ ↦
          (-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k) *
            (Real.exp (-negAlpha θ (2 * k) * (-y)) : ℂ))
        (qCosShift (-θ) ((negU ξ : ℂ) * z) (-y))) :
    1 + (∑' k : ℕ, (persistenceProbStarted ξ θ y (k + 1) : ℂ) * z ^ (k + 1)) =
      ((Real.sqrt (negGamma ξ))⁻¹ : ℂ) * qSinShift (-θ) ((negU ξ : ℂ) * z) (-y) +
        negR1Quot θ ξ z * qCosShift (-θ) ((negU ξ : ℂ) * z) (-y) := by
  have h1ξ : 1 - ξ ≠ 0 := (sub_pos.mpr hξ1).ne'
  have hγ_pos : 0 < negGamma ξ := negGamma_pos hξ0 hξ1
  have hs_ne : (Real.sqrt (negGamma ξ) : ℂ) ≠ 0 :=
    by exact_mod_cast (Real.sqrt_pos.mpr hγ_pos).ne'
  let h₁ : ℕ → ℕ → ℂ := fun m i ↦
    ((-(ξ : ℂ)) ^ i * (negS θ ξ (m + (i + 1)) (m + 1) : ℂ) /
      QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (i + 1)) * z ^ (m + i + 1)
  let h₂ : ℕ → ℕ → ℂ := fun m i ↦ h₁ m i * (Real.exp (negAlpha θ (i + 1) * y) : ℂ)
  have hh₁_bound : ∀ m i : ℕ, ‖h₁ m i‖ ≤ 4 * ‖z‖ * (2 * ‖z‖) ^ m * ((1 / 2) * ‖z‖) ^ i := by
    intro m i
    have hfac : 1 ≤ QAnalogue.qFactorial (-θ) (i + 1) := one_le_qFactorial_neg hθ (i + 1)
    have hS : |negS θ ξ (m + (i + 1)) (m + 1)| ≤ (negGamma ξ) ^ (i / 2) * (2 : ℝ) ^ (m + 1) := by
      simpa using abs_negS_le_of_pos hθ hξ0 hξ1 (Nat.succ_pos i) m
    have hpow := xi_pow_mul_negGamma_pow_le hξ0 hξ1 i
    dsimp only [h₁]
    rw [← ofReal_qFactorial, norm_mul, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hξ0.le, Real.norm_eq_abs,
      Real.norm_of_nonneg (qFactorial_neg_pos hθ (i + 1)).le, norm_pow]
    have hdiv1 : ξ ^ i * |negS θ ξ (m + (i + 1)) (m + 1)| / QAnalogue.qFactorial (-θ) (i + 1) ≤
        ξ ^ i * |negS θ ξ (m + (i + 1)) (m + 1)| := div_le_self (by positivity) hfac
    have hmul2 : ξ ^ i * |negS θ ξ (m + (i + 1)) (m + 1)| ≤
        ξ ^ i * ((negGamma ξ) ^ (i / 2) * (2 : ℝ) ^ (m + 1)) :=
      mul_le_mul_of_nonneg_left hS (pow_nonneg hξ0.le i)
    have hmul3 : ξ ^ i * ((negGamma ξ) ^ (i / 2) * (2 : ℝ) ^ (m + 1)) ≤
        (2 * (1 / 2 : ℝ) ^ i) * (2 : ℝ) ^ (m + 1) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (by positivity)
    refine (mul_le_mul_of_nonneg_right (hdiv1.trans (hmul2.trans hmul3))
      (pow_nonneg (norm_nonneg z) _)).trans_eq ?_
    rw [pow_succ (2 : ℝ) m, show m + i + 1 = 1 + m + i by omega, pow_add, pow_add, pow_one,
      mul_pow, mul_pow]
    ring
  have hh₂_bound : ∀ m i : ℕ, ‖h₂ m i‖ ≤ 4 * ‖z‖ * (2 * ‖z‖) ^ m * ((1 / 2) * ‖z‖) ^ i := by
    intro m i
    have hexp_le : Real.exp (negAlpha θ (i + 1) * y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (negAlpha_nonpos hθ (i + 1)) hy.le
    dsimp only [h₂]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_right (norm_nonneg _) hexp_le).trans (hh₁_bound m i)
  have hnorm₁ := summable_norm_prod_of_geom_bound (C := 4 * ‖z‖) (r₁ := 2 * ‖z‖)
    (r₂ := 1 / 2 * ‖z‖) (by positivity) (by positivity) (by linarith) (by positivity)
    (by linarith [norm_nonneg z]) hh₁_bound
  have hnorm₂ := summable_norm_prod_of_geom_bound (C := 4 * ‖z‖) (r₁ := 2 * ‖z‖)
    (r₂ := 1 / 2 * ‖z‖) (by positivity) (by positivity) (by linarith) (by positivity)
    (by linarith [norm_nonneg z]) hh₂_bound
  obtain ⟨hsum_a₁, _, _, heq₁⟩ := tsum_antidiagonal_eq_tsum_comm (f := h₁) hnorm₁
  obtain ⟨hsum_a₂, _, _, heq₂⟩ := tsum_antidiagonal_eq_tsum_comm (f := h₂) hnorm₂
  have hq_summ : Summable fun k : ℕ ↦ (negQ θ ξ (k + 1) : ℂ) * z ^ (k + 1) :=
    summable_negQSeries_of_norm_lt_one hθ hξ0 hξ1 (hz.trans (by norm_num))
  have hP_split : (∑' k : ℕ, (persistenceProbStarted ξ θ y (k + 1) : ℂ) * z ^ (k + 1)) =
      (∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k, h₁ p.1 p.2) -
        (∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k, h₂ p.1 p.2) + negQSeries θ ξ z := by
    rw [negQSeries_def, ← hsum_a₁.tsum_sub hsum_a₂, ← (hsum_a₁.sub hsum_a₂).tsum_add hq_summ]
    refine tsum_congr fun k ↦ ?_
    rw [persistenceProbStarted_eq_neg_theta_nonneg hθ hξ0 hξ1 (Nat.succ_pos k) hy.le,
      Complex.ofReal_add, add_mul]
    congr 1
    rw [← sum_Icc_one_succ_eq_sum_antidiagonal h₁ k,
      ← sum_Icc_one_succ_eq_sum_antidiagonal h₂ k,
      ← Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hj2 := (Finset.mem_Icc.mp hj).2
    dsimp only [h₂, h₁]
    rw [show j - 1 + 1 = j by omega, show k + 1 - j + j = k + 1 by omega,
      show k + 1 - j + (j - 1) + 1 = k + 1 by omega, ← ofReal_qFactorial]
    push_cast; ring
  let g₁ : ℕ → ℂ := fun i ↦
    (-(ξ : ℂ) * z) ^ i / QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (i + 1) *
      negSSeries θ ξ (i + 1) z
  let g₂ : ℕ → ℂ := fun i ↦ g₁ i * (Real.exp (negAlpha θ (i + 1) * y) : ℂ)
  have hg₁_eq : (∑' i : ℕ, ∑' m : ℕ, h₁ m i) = ∑' i : ℕ, g₁ i := by
    refine tsum_congr fun i ↦ ?_
    dsimp only [g₁]
    rw [negSSeries_def,
      ← (summable_negSSeries_of_norm_lt_half hθ hξ0 hξ1 (i + 1) hz).tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    dsimp only [h₁]; rw [mul_pow, show m + i + 1 = i + (m + 1) by omega, pow_add]; ring
  have hg₂_eq : (∑' i : ℕ, ∑' m : ℕ, h₂ m i) = ∑' i : ℕ, g₂ i := by
    refine tsum_congr fun i ↦ ?_
    dsimp only [g₂, g₁]
    rw [mul_assoc, mul_comm (negSSeries _ _ _ _), ← mul_assoc, negSSeries_def,
      ← (summable_negSSeries_of_norm_lt_half hθ hξ0 hξ1 (i + 1) hz).tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    dsimp only [h₂, h₁]
    rw [mul_pow, show m + i + 1 = i + (m + 1) by omega, pow_add]; ring
  have h_ux : (-(ξ : ℂ) * z) ^ 2 * (negGamma ξ : ℂ) = ((negU ξ : ℂ) * z) ^ 2 := by
    rw [negGamma_def, mul_pow, mul_pow, ← Complex.ofReal_pow, negU_sq hξ0.le hξ1.le]
    push_cast; field_simp [hξ0.ne']
  have hfront : -((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * ((negU ξ : ℂ) * z) = (ξ : ℂ) * z := by
    rw [negU_eq_neg_xi_mul_sqrt_negGamma hξ0 hξ1]
    push_cast; field_simp [hs_ne]
  have h_even_num : ∀ k : ℕ,
      -((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * ((-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1)) =
        (-(ξ : ℂ) * z) ^ (2 * k) * ((-1 : ℂ) ^ k * (negGamma ξ : ℂ) ^ k * (ξ : ℂ) * z) := by
    intro k
    calc -((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) *
          ((-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1))
        = (-1 : ℂ) ^ k * (((negU ξ : ℂ) * z) ^ 2) ^ k *
            (-((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * ((negU ξ : ℂ) * z)) := by
          rw [pow_succ', pow_mul]; ring
      _ = (-1 : ℂ) ^ k * ((-(ξ : ℂ) * z) ^ 2 * (negGamma ξ : ℂ)) ^ k * ((ξ : ℂ) * z) := by
          rw [h_ux, hfront]
      _ = (-(ξ : ℂ) * z) ^ (2 * k) * ((-1 : ℂ) ^ k * (negGamma ξ : ℂ) ^ k * (ξ : ℂ) * z) := by
          rw [mul_pow, ← pow_mul (-(ξ : ℂ) * z) 2 k]; ring
  have heven₁ : HasSum (fun k : ℕ ↦ g₁ (2 * k))
      (-((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z)) := by
    refine ((hasSum_qSin_neg_theta_mul hθ hξ0.le hξ1.le hz).mul_left
      (-((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ))).congr_fun fun k ↦ ?_
    dsimp only [g₁]
    rw [negSSeries_odd_eq hξ0 hξ1 k z, div_mul_eq_mul_div, ← h_even_num k, mul_div_assoc']
  have heven₂ : HasSum (fun k : ℕ ↦ g₂ (2 * k))
      (-((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSinShift (-θ) ((negU ξ : ℂ) * z) (-y)) := by
    refine (hsin_pos.mul_left (-((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ))).congr_fun fun k ↦ ?_
    dsimp only [g₂, g₁]
    rw [negSSeries_odd_eq hξ0 hξ1 k z,
      show -negAlpha θ (2 * k + 1) * (-y) = negAlpha θ (2 * k + 1) * y by ring]
    symm
    calc -((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) *
          ((-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 1) *
            (Real.exp (negAlpha θ (2 * k + 1) * y) : ℂ))
        = (-((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) *
              ((-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1))) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 1) *
            (Real.exp (negAlpha θ (2 * k + 1) * y) : ℂ) := by ring
      _ = _ := by rw [h_even_num k]; ring
  have h_odd_num : ∀ k : ℕ,
      (-(ξ : ℂ) * z) ^ (2 * k + 1) *
          ((-1 : ℂ) ^ (k + 1) * (negGamma ξ : ℂ) ^ k * (((1 - ξ : ℝ) : ℂ) * z)) =
        -((-1 : ℂ) ^ (k + 1) * ((negU ξ : ℂ) * z) ^ (2 * (k + 1))) := by
    intro k
    have h1x : (-(ξ : ℂ) * z) * (((1 - ξ : ℝ) : ℂ) * z) = -((negU ξ : ℂ) * z) ^ 2 := by
      rw [mul_pow, ← Complex.ofReal_pow, negU_sq hξ0.le hξ1.le]; push_cast; ring
    calc (-(ξ : ℂ) * z) ^ (2 * k + 1) *
          ((-1 : ℂ) ^ (k + 1) * (negGamma ξ : ℂ) ^ k * (((1 - ξ : ℝ) : ℂ) * z))
        = (-1 : ℂ) ^ (k + 1) * (((-(ξ : ℂ) * z) ^ 2 * (negGamma ξ : ℂ)) ^ k) *
            ((-(ξ : ℂ) * z) * (((1 - ξ : ℝ) : ℂ) * z)) := by
          rw [pow_succ, pow_mul, mul_pow]; ring
      _ = (-1 : ℂ) ^ (k + 1) * (((negU ξ : ℂ) * z) ^ 2) ^ k * (-((negU ξ : ℂ) * z) ^ 2) := by
          rw [h_ux, h1x]
      _ = -((-1 : ℂ) ^ (k + 1) * ((negU ξ : ℂ) * z) ^ (2 * (k + 1))) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add ((negU ξ : ℂ) * z) (2 * k) 2,
            pow_mul]; ring
  have hodd₁ : HasSum (fun k : ℕ ↦ g₁ (2 * k + 1))
      (-negR1Quot θ ξ z * (qCos (-θ) ((negU ξ : ℂ) * z) - 1)) := by
    have hcos' := hasSum_qCos_neg_theta_mul hθ hξ0.le hξ1.le hz
    rw [← hasSum_nat_add_iff' 1] at hcos'
    simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.mul_zero, QAnalogue.qFactorial_zero,
      div_one] at hcos'
    refine (hcos'.mul_left (-negR1Quot θ ξ z)).congr_fun fun k ↦ ?_
    dsimp only [g₁]
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, negSSeries_even_eq hξ0 hξ1 k z,
      negRSeries_one_eq_of_norm_lt_half hθ hξ0 hξ1 hz hg]
    symm
    calc (-negR1Quot θ ξ z) *
          ((-1 : ℂ) ^ (k + 1) * ((negU ξ : ℂ) * z) ^ (2 * (k + 1)) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * (k + 1)))
        = negR1Quot θ ξ z * (-((-1 : ℂ) ^ (k + 1) * ((negU ξ : ℂ) * z) ^ (2 * (k + 1)))) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * (k + 1)) := by ring
      _ = _ := by rw [← h_odd_num k]; ring
  have hodd₂ : HasSum (fun k : ℕ ↦ g₂ (2 * k + 1))
      (-negR1Quot θ ξ z * (qCosShift (-θ) ((negU ξ : ℂ) * z) (-y) - 1)) := by
    have hcos' := hcos_pos
    rw [← hasSum_nat_add_iff' 1] at hcos'
    simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.mul_zero, QAnalogue.qFactorial_zero,
      div_one, negAlpha_zero, neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one] at hcos'
    refine (hcos'.mul_left (-negR1Quot θ ξ z)).congr_fun fun k ↦ ?_
    dsimp only [g₂, g₁]
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, negSSeries_even_eq hξ0 hξ1 k z,
      negRSeries_one_eq_of_norm_lt_half hθ hξ0 hξ1 hz hg,
      show -negAlpha θ (2 * (k + 1)) * (-y) = negAlpha θ (2 * (k + 1)) * y by ring]
    symm
    calc (-negR1Quot θ ξ z) *
          ((-1 : ℂ) ^ (k + 1) * ((negU ξ : ℂ) * z) ^ (2 * (k + 1)) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * (k + 1)) *
            (Real.exp (negAlpha θ (2 * (k + 1)) * y) : ℂ))
        = negR1Quot θ ξ z * (-((-1 : ℂ) ^ (k + 1) * ((negU ξ : ℂ) * z) ^ (2 * (k + 1)))) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * (k + 1)) *
            (Real.exp (negAlpha θ (2 * (k + 1)) * y) : ℂ) := by ring
      _ = _ := by rw [← h_odd_num k]; ring
  have hg₁_val : (∑' i : ℕ, g₁ i) =
      -((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z) -
        negR1Quot θ ξ z * (qCos (-θ) ((negU ξ : ℂ) * z) - 1) := by
    rw [← tsum_even_add_odd heven₁.summable hodd₁.summable, heven₁.tsum_eq, hodd₁.tsum_eq]
    ring
  have hg₂_val : (∑' i : ℕ, g₂ i) =
      -((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSinShift (-θ) ((negU ξ : ℂ) * z) (-y) -
        negR1Quot θ ξ z * (qCosShift (-θ) ((negU ξ : ℂ) * z) (-y) - 1) := by
    rw [← tsum_even_add_odd heven₂.summable hodd₂.summable, heven₂.tsum_eq, hodd₂.tsum_eq]
    ring
  have hcancel : 1 + negQSeries θ ξ z -
      ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z) -
      negR1Quot θ ξ z * qCos (-θ) ((negU ξ : ℂ) * z) = 0 := by
    rw [negQSeries_eq_negR1Quot_of_norm_lt_half hθ hξ0 hξ1 hz hg, negR1Quot_def, negG_def]
    rw [negG_def] at hg
    field_simp [hg, hs_ne]
    ring
  rw [hP_split, heq₁, heq₂, hg₁_eq, hg₂_eq, hg₁_val, hg₂_val]
  linear_combination hcancel

private lemma persistenceGF_eq_negThetaP_of_hasSum {θ ξ y : ℝ} (hθ : θ < 0)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {z : ℂ} (hz : ‖z‖ < 1 / 2) (hg : negG θ ξ z ≠ 0)
    (hsin : y ≤ 0 →
      HasSum
        (fun k : ℕ ↦
          (-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 1) *
            (Real.exp (-negAlpha θ (2 * k + 1) * y) : ℂ))
        (qSinShift (-θ) ((negU ξ : ℂ) * z) y))
    (hcos : y ≤ 0 →
      HasSum
        (fun k : ℕ ↦
          (-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k) *
            (Real.exp (-negAlpha θ (2 * k) * y) : ℂ))
        (qCosShift (-θ) ((negU ξ : ℂ) * z) y))
    (hsin_pos : 0 < y →
      HasSum
        (fun k : ℕ ↦
          (-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 1) *
            (Real.exp (-negAlpha θ (2 * k + 1) * (-y)) : ℂ))
        (qSinShift (-θ) ((negU ξ : ℂ) * z) (-y)))
    (hcos_pos : 0 < y →
      HasSum
        (fun k : ℕ ↦
          (-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k) /
            QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k) *
            (Real.exp (-negAlpha θ (2 * k) * (-y)) : ℂ))
        (qCosShift (-θ) ((negU ξ : ℂ) * z) (-y))) :
    Summable (fun n : ℕ ↦ ‖(persistenceProbStarted ξ θ y n : ℂ) * z ^ n‖) ∧
      persistenceGF ξ θ y z = negThetaP θ ξ y z := by
  have hsumm_norm : Summable fun n : ℕ ↦ ‖(persistenceProbStarted ξ θ y n : ℂ) * z ^ n‖ := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (norm_nonneg z) (by linarith)) fun n ↦ ?_
    rw [norm_norm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (persistenceProbStarted_nonneg _ _ _ _), norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n)
      (persistenceProbStarted_le_one hξ0.le hξ1.le θ y n)
  refine ⟨hsumm_norm, ?_⟩
  rw [persistenceGF_def, hsumm_norm.of_norm.tsum_eq_zero_add,
    persistenceProbStarted_zero hξ0.le hξ1.le, Complex.ofReal_one, pow_zero, mul_one]
  rcases le_or_gt y 0 with hy | hy
  · rw [negThetaP_nonpos_y hy,
      persistenceGF_eq_negThetaP_of_nonpos_hasSum hθ hξ0 hξ1 hz hg hy (hsin hy) (hcos hy)]
    ring
  · rw [negThetaP_pos_y hy,
      persistenceGF_eq_negThetaP_of_pos_hasSum hθ hξ0 hξ1 hz hg hy (hsin_pos hy) (hcos_pos hy)]

/-- Lemma 4.4 (`gf_neg_theta`): for $\theta < 0$, $\theta \ne -1$, $\xi \in (0, 1)$, and
$y \in \mathbb{R}$, there exists $\varepsilon > 0$ such that on $|z| < \varepsilon$,
$\hat{P}_{\xi, y, \theta}(z)$ converges absolutely and equals `negThetaP θ ξ y z`. -/
theorem gf_neg_theta {θ ξ : ℝ} (hθ : θ < 0) (hθ1 : θ ≠ -1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (y : ℝ) :
    ∃ ε > (0 : ℝ), ∀ z : ℂ, ‖z‖ < ε →
      Summable (fun n : ℕ ↦ ‖(persistenceProbStarted ξ θ y n : ℂ) * z ^ n‖) ∧
        persistenceGF ξ θ y z = negThetaP θ ξ y z := by
  obtain ⟨r₀, hr₀, hr_half, hg, _, _⟩ := exists_pos_negG_ne_zero hθ ξ
  refine ⟨r₀, hr₀, fun z hz ↦ ?_⟩
  have hzz : ‖z‖ < 1 / 2 := hz.trans_le hr_half
  exact persistenceGF_eq_negThetaP_of_hasSum hθ hξ0 hξ1 hzz (hg z hz)
    (fun hy ↦ hasSum_qSinShift_negAlpha_ne_neg_one hθ hθ1 hξ0.le hξ1.le hzz hy)
    (fun hy ↦ hasSum_qCosShift_negAlpha_ne_neg_one hθ hθ1 hξ0.le hξ1.le hzz hy)
    (fun hy ↦ hasSum_qSinShift_negAlpha_ne_neg_one hθ hθ1 hξ0.le hξ1.le hzz
      (neg_nonpos.mpr hy.le))
    (fun hy ↦ hasSum_qCosShift_negAlpha_ne_neg_one hθ hθ1 hξ0.le hξ1.le hzz
      (neg_nonpos.mpr hy.le))

/-- Corollary 4.5 (`gf_theta-1`): for $\theta = -1$, $\xi \in (0, 1)$, and $y \in \mathbb{R}$,
$\hat{P}_{\xi, y, -1}(z)$ converges absolutely on a neighborhood of $0$ and equals both
`negThetaP (-1) ξ y z` and the simplified `Complex.cos`/`Complex.sin` representation. -/
theorem gf_theta_neg_one {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (y : ℝ) :
    ∃ ε > (0 : ℝ), ∀ z : ℂ, ‖z‖ < ε →
      Summable (fun n : ℕ ↦ ‖(persistenceProbStarted ξ (-1) y n : ℂ) * z ^ n‖) ∧
        persistenceGF ξ (-1) y z = negThetaP (-1) ξ y z ∧
        persistenceGF ξ (-1) y z =
          if 0 < y then
            ((Real.sqrt (negGamma ξ))⁻¹ : ℂ) *
              Complex.sin ((negU ξ : ℂ) * z * (Real.exp (-y) : ℂ)) +
              negR1Quot (-1) ξ z * Complex.cos ((negU ξ : ℂ) * z * (Real.exp (-y) : ℂ))
          else
            Complex.cos ((negU ξ : ℂ) * z * (Real.exp y : ℂ)) -
              (Real.sqrt (negGamma ξ) : ℂ) * negR1Quot (-1) ξ z *
                Complex.sin ((negU ξ : ℂ) * z * (Real.exp y : ℂ)) := by
  have hθ : (-1 : ℝ) < 0 := by norm_num
  obtain ⟨r₀, hr₀, hr_half, hg, _, _⟩ := exists_pos_negG_ne_zero hθ ξ
  refine ⟨r₀, hr₀, fun z hz ↦ ?_⟩
  have hzz : ‖z‖ < 1 / 2 := hz.trans_le hr_half
  have hres := persistenceGF_eq_negThetaP_of_hasSum hθ hξ0 hξ1 hzz (hg z hz)
    (fun _ ↦ hasSum_qSinShift_negAlpha_neg_one _ y)
    (fun _ ↦ hasSum_qCosShift_negAlpha_neg_one _ y)
    (fun _ ↦ hasSum_qSinShift_negAlpha_neg_one _ (-y))
    (fun _ ↦ hasSum_qCosShift_negAlpha_neg_one _ (-y))
  exact ⟨hres.1, hres.2, hres.2.trans (negThetaP_theta_neg_one_eq ξ y z)⟩

/-- Unified generating-function representation for all $\theta < 0$ (combining Lemma 4.4 and
Corollary 4.5): $\hat{P}_{\xi, y, \theta}(z) = \mathrm{negThetaP}_{\theta, \xi, y}(z)$ on a
disk around $0$. -/
theorem persistenceGF_eq_negThetaP {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (y : ℝ) :
    ∃ ε > (0 : ℝ), ∀ z : ℂ, ‖z‖ < ε →
      Summable (fun n : ℕ ↦ ‖(persistenceProbStarted ξ θ y n : ℂ) * z ^ n‖) ∧
        persistenceGF ξ θ y z = negThetaP θ ξ y z := by
  rcases eq_or_ne θ (-1) with rfl | hθ1
  · obtain ⟨ε, hε, h⟩ := gf_theta_neg_one hξ0 hξ1 y
    exact ⟨ε, hε, fun z hz ↦ ⟨(h z hz).1, (h z hz).2.1⟩⟩
  · exact gf_neg_theta hθ hθ1 hξ0 hξ1 y

end Papers.arxiv_2609_08794
