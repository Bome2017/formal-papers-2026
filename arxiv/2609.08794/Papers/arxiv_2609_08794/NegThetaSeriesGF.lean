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

public import Papers.arxiv_2609_08794.NegThetaParams

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Auxiliary Generating Functions $R^j$, $S^j$, and $Q$ for Negative $\theta$

Formalizes Lemma 4.2 (`gf_other_neg_theta`), the Remark (`R1_analytic_0`), and Corollary 4.3
(`Rj_neg_theta`) of `arXiv:2609.08794` for $\theta < 0$ and $\xi \in (0, 1)$, proving closed-form
expressions for $R^j(z)$, $S^j(z)$, and $Q(z)$ on $|z| < 1/2$ directly from the `NegThetaRecur`
relations under standard Lean axioms.

## Main declarations

- `negSSeries_odd_eq`, `negSSeries_even_eq`, `negSSeries_eq_of_norm_lt_half`: closed forms for
  $S^j(z)$.
- `negRSeries_succ_eq_negSSeries`, `negRSeries_even_eq`, `negRSeries_odd_eq`,
  `negRSeries_eq_of_norm_lt_half`: Corollary 4.3 (`Rj_neg_theta`).
- `negG_mul_negRSeries_one_of_norm_lt_half`, `negRSeries_one_eq_of_norm_lt_half`,
  `negQSeries_eq_negR1Quot_of_norm_lt_half`, `negQSeries_eq_of_norm_lt_half`: closed-form
  identities for $R^1(z)$ and $Q(z)$.
- `R1_analytic_0`, `gf_other_neg_theta`: Remark (`R1_analytic_0`) and Lemma 4.2
  (`gf_other_neg_theta`).

## Source correspondence

Corresponds to Section 4.1 (`\label{gf_other_neg_theta}`, `\label{R1_analytic_0}`,
`\label{Rj_neg_theta}`, lines 1238--1273) of `arXiv:2609.08794`.

-/

public section

namespace Papers.arxiv_2609_08794

open Filter Set Topology Complex
open scoped Topology

/-- Lemma 4.2 (`gf_other_neg_theta`), $S^j(z)$ for odd $j = 2m + 1$:
$S^{2m+1}(z) = (-1)^m \gamma^m \xi z$. -/
theorem negSSeries_odd_eq {θ ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (m : ℕ) (z : ℂ) :
    negSSeries θ ξ (2 * m + 1) z = (-1 : ℂ) ^ m * (negGamma ξ : ℂ) ^ m * (ξ : ℂ) * z := by
  rw [negSSeries_def, tsum_eq_single 0]
  · rw [zero_add, pow_one, show 2 * m + 1 = 1 + 2 * m by omega,
      negS_one_add_two_mul θ hξ0 hξ1 m, negGamma_def]
    push_cast; ring
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [show k + 1 + (2 * m + 1) = (k + 2) + 2 * m by omega,
      negS_add_two_mul_of_two_le θ hξ0 hξ1 (by omega) m, Complex.ofReal_zero, zero_mul]

/-- Lemma 4.2 (`gf_other_neg_theta`), $S^j(z)$ for even $j = 2(m + 1)$:
$S^{2(m+1)}(z) = (-1)^{m+1} \gamma^m R^1(z)$. -/
theorem negSSeries_even_eq {θ ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (m : ℕ) (z : ℂ) :
    negSSeries θ ξ (2 * (m + 1)) z =
      (-1 : ℂ) ^ (m + 1) * (negGamma ξ : ℂ) ^ m * negRSeries θ ξ 1 z := by
  rw [negSSeries_def, negRSeries_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [show n + 2 * (m + 1) = (n + 1) + (2 * m + 1) by omega,
    negS_add_two_mul_add_one θ hξ0 hξ1 (Nat.succ_pos n) m, negGamma_def]
  push_cast; ring

/-- Lemma 4.2 (`gf_other_neg_theta`), unified formula for $S^j(z)$ ($j \ge 1$). -/
theorem negSSeries_eq_of_norm_lt_half {θ ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {j : ℕ} (_hj : 1 ≤ j) (z : ℂ) :
    negSSeries θ ξ j z =
      if Even j then
        (-1 : ℂ) ^ (j / 2) * (negGamma ξ : ℂ) ^ ((j - 2) / 2) * negRSeries θ ξ 1 z
      else
        (-1 : ℂ) ^ ((j - 1) / 2) * (negGamma ξ : ℂ) ^ ((j - 1) / 2) * (ξ : ℂ) * z := by
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hev : Even (k + 1 + (k + 1)) := ⟨k + 1, rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h, show k + 1 + (k + 1) = 2 * (k + 1) by omega,
      negSSeries_even_eq hξ0 hξ1 k z, show 2 * (k + 1) / 2 = k + 1 by omega,
      show (2 * (k + 1) - 2) / 2 = k by omega]
  · have hodd : ¬Even (2 * m + 1) := fun ⟨k, hk⟩ ↦ by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd, negSSeries_odd_eq hξ0 hξ1 m z,
      show (2 * m + 1 - 1) / 2 = m by omega]

/-- Lemma 4.2 (`gf_other_neg_theta`), relation $R^j(z) = \gamma^{-(j-2)} S^{j-1}(z)$ for
$j \ge 2$. -/
theorem negRSeries_succ_eq_negSSeries {θ ξ : ℝ} {j : ℕ} (hj : 2 ≤ j) (z : ℂ) :
    negRSeries θ ξ j z =
      ((negGamma ξ ^ (-((j : ℤ) - 2)) : ℝ) : ℂ) * negSSeries θ ξ (j - 1) z := by
  rw [negRSeries_def, negSSeries_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hexp : -((j : ℤ) - 2) = -(((j - 2 : ℕ) : ℤ)) := by omega
  rw [negR_of_lt θ ξ (Nat.succ_pos n) (by omega),
    show n + j - (n + 1) - 1 = j - 2 by omega, show n + j - 1 = n + (j - 1) by omega,
    hexp, zpow_neg, zpow_natCast, negGamma_def, ← inv_pow, inv_div]
  push_cast; ring

/-- Corollary 4.3 (`Rj_neg_theta`), even $j = 2(m + 1)$:
$R^{2(m+1)}(z) = (-1)^m \gamma^{-m} \xi z$. -/
theorem negRSeries_even_eq {θ ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (m : ℕ) (z : ℂ) :
    negRSeries θ ξ (2 * (m + 1)) z =
      (-1 : ℂ) ^ m * ((negGamma ξ ^ (-(m : ℤ)) : ℝ) : ℂ) * (ξ : ℂ) * z := by
  have hγC : (negGamma ξ : ℂ) ≠ 0 := by exact_mod_cast (negGamma_pos hξ0 hξ1).ne'
  rw [negRSeries_succ_eq_negSSeries (by omega), show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    negSSeries_odd_eq hξ0 hξ1 m z,
    show -(((2 * (m + 1) : ℕ) : ℤ) - 2) = -(((2 * m : ℕ) : ℤ)) by omega,
    zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, two_mul, pow_add]
  push_cast
  field_simp [hγC]

/-- Corollary 4.3 (`Rj_neg_theta`), odd $j = 2m + 1$:
$R^{2m+1}(z) = (-1)^m \gamma^{-m} R^1(z)$. -/
theorem negRSeries_odd_eq {θ ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (m : ℕ) (z : ℂ) :
    negRSeries θ ξ (2 * m + 1) z =
      (-1 : ℂ) ^ m * ((negGamma ξ ^ (-(m : ℤ)) : ℝ) : ℂ) * negRSeries θ ξ 1 z := by
  cases m with
  | zero => simp
  | succ k =>
    have hγC : (negGamma ξ : ℂ) ≠ 0 := by exact_mod_cast (negGamma_pos hξ0 hξ1).ne'
    rw [negRSeries_succ_eq_negSSeries (by omega), show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega,
      negSSeries_even_eq hξ0 hξ1 k z,
      show -(((2 * (k + 1) + 1 : ℕ) : ℤ) - 2) = -(((2 * k + 1 : ℕ) : ℤ)) by omega,
      zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, pow_succ (-1 : ℂ) k,
      show 2 * k + 1 = k + (k + 1) by omega, pow_add]
    push_cast
    field_simp [hγC]

/-- Corollary 4.3 (`Rj_neg_theta`): closed-form expression for $R^j(z)$ ($j \ge 1$) in terms of
$R^1(z)$ and $z$. -/
theorem negRSeries_eq_of_norm_lt_half {θ ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {j : ℕ} (_hj : 1 ≤ j) (z : ℂ) :
    negRSeries θ ξ j z =
      if Even j then
        (-1 : ℂ) ^ ((j - 2) / 2) *
          ((negGamma ξ ^ (-(((j - 2) / 2 : ℕ) : ℤ)) : ℝ) : ℂ) * (ξ : ℂ) * z
      else
        (-1 : ℂ) ^ ((j - 1) / 2) *
          ((negGamma ξ ^ (-(((j - 1) / 2 : ℕ) : ℤ)) : ℝ) : ℂ) * negRSeries θ ξ 1 z := by
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hev : Even (k + 1 + (k + 1)) := ⟨k + 1, rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h, show k + 1 + (k + 1) = 2 * (k + 1) by omega,
      negRSeries_even_eq hξ0 hξ1 k z, show (2 * (k + 1) - 2) / 2 = k by omega]
  · have hodd : ¬Even (2 * m + 1) := fun ⟨k, hk⟩ ↦ by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd, negRSeries_odd_eq hξ0 hξ1 m z,
      show (2 * m + 1 - 1) / 2 = m by omega]

private lemma negQSeries_eq_tsum_negRSeries {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    negQSeries θ ξ z =
      ∑' i : ℕ, ((ξ - 1 : ℂ) * z) ^ i / QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (i + 1) *
        negRSeries θ ξ (i + 1) z := by
  let f : ℕ → ℕ → ℂ := fun m i ↦
    ((ξ - 1 : ℂ) ^ i * (negR θ ξ (m + (i + 1)) (m + 1) : ℂ) /
      QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (i + 1)) * z ^ (m + i + 1)
  have hnorm := summable_norm_prod_of_geom_bound (C := 4 * ‖z‖) (r₁ := 2 * ‖z‖) (r₂ := 1 / 2 * ‖z‖)
    (by positivity) (by positivity) (by linarith) (by positivity)
    (by linarith [norm_nonneg z]) (norm_negR_antidiag_le hθ hξ0 hξ1 z)
  obtain ⟨_, _, _, heq⟩ := tsum_antidiagonal_eq_tsum_comm (f := f) hnorm
  have hQ_eq : negQSeries θ ξ z = ∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 p.2 := by
    rw [negQSeries_def]
    refine tsum_congr fun k ↦ ?_
    rw [negQ_eq_sum_negR θ hξ1.ne (Nat.succ_pos k), ← sum_Icc_one_succ_eq_sum_antidiagonal f k,
      Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hj2 := (Finset.mem_Icc.mp hj).2
    dsimp only [f]
    rw [show j - 1 + 1 = j by omega, show k + 1 - j + j = k + 1 by omega,
      show k + 1 - j + (j - 1) + 1 = k + 1 by omega, ← ofReal_qFactorial]
    push_cast; ring
  rw [hQ_eq, heq]
  refine tsum_congr fun i ↦ ?_
  dsimp only [f]
  rw [negRSeries_def, ← (summable_negRSeries_of_norm_lt_half hθ hξ0 hξ1 (i + 1) hz).tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [mul_pow, show m + i + 1 = i + (m + 1) by omega, pow_add]
  ring

private lemma negQSeries_eq_odd_plus_even {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    negQSeries θ ξ z =
      -(Real.sqrt (negGamma ξ) : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z) *
        (negRSeries θ ξ 1 z / (((1 - ξ : ℝ) : ℂ) * z)) +
        qCos (-θ) ((negU ξ : ℂ) * z) - 1 := by
  have h1ξ : 1 - ξ ≠ 0 := (sub_pos.mpr hξ1).ne'
  have hγ_pos : 0 < negGamma ξ := negGamma_pos hξ0 hξ1
  have hs_ne : Real.sqrt (negGamma ξ) ≠ 0 := (Real.sqrt_pos.mpr hγ_pos).ne'
  have hγC : (negGamma ξ : ℂ) ≠ 0 := by exact_mod_cast hγ_pos.ne'
  have h1ξC : (1 - (ξ : ℂ)) ≠ 0 := by exact_mod_cast h1ξ
  have h_u_rel : ((ξ - 1 : ℂ) * z) ^ 2 * ((negGamma ξ : ℂ))⁻¹ = ((negU ξ : ℂ) * z) ^ 2 := by
    rw [negGamma_def, mul_pow, mul_pow, ← Complex.ofReal_pow, negU_sq hξ0.le hξ1.le]
    push_cast
    field_simp [hξ0.ne', h1ξC]
    ring
  have h_u_1ξ : ((ξ - 1 : ℂ) * z) * (ξ : ℂ) * z = -((negU ξ : ℂ) * z) ^ 2 := by
    rw [mul_pow, ← Complex.ofReal_pow, negU_sq hξ0.le hξ1.le]
    push_cast; ring
  let g : ℕ → ℂ := fun i ↦
    ((ξ - 1 : ℂ) * z) ^ i / QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (i + 1) *
      negRSeries θ ξ (i + 1) z
  have hg_summ : Summable g := by
    let f : ℕ → ℕ → ℂ := fun m i ↦
      ((ξ - 1 : ℂ) ^ i * (negR θ ξ (m + (i + 1)) (m + 1) : ℂ) /
        QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (i + 1)) * z ^ (m + i + 1)
    have hnorm := summable_norm_prod_of_geom_bound (C := 4 * ‖z‖) (r₁ := 2 * ‖z‖)
      (r₂ := 1 / 2 * ‖z‖) (by positivity) (by positivity) (by linarith) (by positivity)
      (by linarith [norm_nonneg z]) (norm_negR_antidiag_le hθ hξ0 hξ1 z)
    obtain ⟨_, _, hcol_outer, _⟩ := tsum_antidiagonal_eq_tsum_comm (f := f) hnorm
    refine hcol_outer.congr fun i ↦ ?_
    dsimp only [g, f]
    rw [negRSeries_def,
      ← (summable_negRSeries_of_norm_lt_half hθ hξ0 hξ1 (i + 1) hz).tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [mul_pow, show m + i + 1 = i + (m + 1) by omega, pow_add]; ring
  have heven : HasSum (fun k : ℕ ↦ g (2 * k))
      (-(Real.sqrt (negGamma ξ) : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z) *
        (negRSeries θ ξ 1 z / (((1 - ξ : ℝ) : ℂ) * z))) := by
    by_cases hz0 : z = 0
    · subst hz0
      have hzero : ∀ k : ℕ, g (2 * k) = 0 := fun k ↦ by simp [g]
      simp [hzero]
    · have hden_ne : (((1 - ξ : ℝ) : ℂ) * z) ≠ 0 := mul_ne_zero (by exact_mod_cast h1ξ) hz0
      have hq_ne : ∀ k : ℕ, QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 1) ≠ 0 := fun k ↦ by
        rw [← ofReal_qFactorial]; exact_mod_cast (qFactorial_neg_pos hθ (2 * k + 1)).ne'
      have hsin := (hasSum_qSin_neg_theta_mul hθ hξ0.le hξ1.le hz).mul_left
        (-(Real.sqrt (negGamma ξ) : ℂ) * (negRSeries θ ξ 1 z / (((1 - ξ : ℝ) : ℂ) * z)))
      have hsin' : HasSum
          (fun j : ℕ ↦
            -(Real.sqrt (negGamma ξ) : ℂ) * (negRSeries θ ξ 1 z / (((1 - ξ : ℝ) : ℂ) * z)) *
              ((-1 : ℂ) ^ j * ((negU ξ : ℂ) * z) ^ (2 * j + 1) /
                QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * j + 1)))
          (-(Real.sqrt (negGamma ξ) : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z) *
            (negRSeries θ ξ 1 z / (((1 - ξ : ℝ) : ℂ) * z))) := by
        simpa only [mul_assoc, mul_comm (negRSeries θ ξ 1 z / _)] using hsin
      refine hsin'.congr_fun fun k ↦ ?_
      dsimp only [g]
      have hfront : -(Real.sqrt (negGamma ξ) : ℂ) * ((negU ξ : ℂ) * z) = ((1 - ξ : ℝ) : ℂ) * z := by
        rw [negU_eq_xi_sub_one_mul_inv_sqrt_negGamma hξ0 hξ1]
        push_cast; field_simp [hs_ne]; ring
      have hnum :
          -(Real.sqrt (negGamma ξ) : ℂ) * (negRSeries θ ξ 1 z / (((1 - ξ : ℝ) : ℂ) * z)) *
              ((-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1)) =
            ((ξ - 1 : ℂ) * z) ^ (2 * k) *
              ((-1 : ℂ) ^ k * ((negGamma ξ : ℂ) ^ k)⁻¹ * negRSeries θ ξ 1 z) := by
        calc -(Real.sqrt (negGamma ξ) : ℂ) * (negRSeries θ ξ 1 z / (((1 - ξ : ℝ) : ℂ) * z)) *
              ((-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1))
            = (-(Real.sqrt (negGamma ξ) : ℂ) * ((negU ξ : ℂ) * z)) /
                (((1 - ξ : ℝ) : ℂ) * z) * (-1 : ℂ) ^ k *
                (((negU ξ : ℂ) * z) ^ 2) ^ k * negRSeries θ ξ 1 z := by
              rw [pow_succ', pow_mul]; ring
          _ = (((1 - ξ : ℝ) : ℂ) * z) / (((1 - ξ : ℝ) : ℂ) * z) * (-1 : ℂ) ^ k *
                ((((ξ - 1 : ℂ) * z) ^ 2 * (negGamma ξ : ℂ)⁻¹) ^ k) * negRSeries θ ξ 1 z := by
              rw [hfront, ← h_u_rel]
          _ = ((ξ - 1 : ℂ) * z) ^ (2 * k) *
                ((-1 : ℂ) ^ k * ((negGamma ξ : ℂ) ^ k)⁻¹ * negRSeries θ ξ 1 z) := by
              rw [div_self hden_ne, one_mul, mul_pow, ← inv_pow, ← pow_mul ((ξ - 1 : ℂ) * z) 2 k]
              ring
      rw [negRSeries_odd_eq hξ0 hξ1 k z, Complex.ofReal_zpow, zpow_neg, zpow_natCast]
      symm
      calc -(Real.sqrt (negGamma ξ) : ℂ) * (negRSeries θ ξ 1 z / (((1 - ξ : ℝ) : ℂ) * z)) *
            ((-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1) /
              QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 1))
          = (-(Real.sqrt (negGamma ξ) : ℂ) * (negRSeries θ ξ 1 z / (((1 - ξ : ℝ) : ℂ) * z)) *
              ((-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1))) /
              QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 1) := by ring
        _ = ((ξ - 1 : ℂ) * z) ^ (2 * k) / QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 1) *
              ((-1 : ℂ) ^ k * ((negGamma ξ : ℂ) ^ k)⁻¹ * negRSeries θ ξ 1 z) := by
            rw [hnum]; ring
  have hodd : HasSum (fun k : ℕ ↦ g (2 * k + 1)) (qCos (-θ) ((negU ξ : ℂ) * z) - 1) := by
    have hcos := hasSum_qCos_neg_theta_mul hθ hξ0.le hξ1.le hz
    rw [← hasSum_nat_add_iff' 1] at hcos
    simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.mul_zero, QAnalogue.qFactorial_zero,
      div_one] at hcos
    refine hcos.congr_fun fun k ↦ ?_
    dsimp only [g]
    have hnum :
        (-1 : ℂ) ^ (k + 1) * ((negU ξ : ℂ) * z) ^ (2 * (k + 1)) =
          ((ξ - 1 : ℂ) * z) ^ (2 * k + 1) *
            ((-1 : ℂ) ^ k * ((negGamma ξ : ℂ) ^ k)⁻¹ * (ξ : ℂ) * z) := by
      calc (-1 : ℂ) ^ (k + 1) * ((negU ξ : ℂ) * z) ^ (2 * (k + 1))
          = (-1 : ℂ) ^ k * (((negU ξ : ℂ) * z) ^ 2) ^ k * (-((negU ξ : ℂ) * z) ^ 2) := by
            simp only [mul_add, mul_one, pow_add, pow_mul, pow_one]; ring
        _ = (-1 : ℂ) ^ k * ((((ξ - 1 : ℂ) * z) ^ 2 * (negGamma ξ : ℂ)⁻¹) ^ k) *
              (((ξ - 1 : ℂ) * z) * (ξ : ℂ) * z) := by
            rw [h_u_rel, h_u_1ξ]
        _ = ((ξ - 1 : ℂ) * z) ^ (2 * k + 1) *
              ((-1 : ℂ) ^ k * ((negGamma ξ : ℂ) ^ k)⁻¹ * (ξ : ℂ) * z) := by
            simp only [pow_add, pow_mul, mul_pow, inv_pow, pow_one]; ring
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, negRSeries_even_eq hξ0 hξ1 k z,
      Complex.ofReal_zpow, zpow_neg, zpow_natCast, div_mul_eq_mul_div, ← hnum]
  rw [negQSeries_eq_tsum_negRSeries hθ hξ0 hξ1 hz]
  change ∑' i : ℕ, g i = _
  rw [← tsum_even_add_odd heven.summable hodd.summable, heven.tsum_eq, hodd.tsum_eq]
  ring

private lemma negR1_add_term_eq_tsum_negSSeries {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    negRSeries θ ξ 1 z =
      ((1 - ξ : ℝ) : ℂ) * z * (1 + negQSeries θ ξ z) +
        ((1 - ξ : ℝ) : ℂ) * z *
          ∑' i : ℕ, ((-(ξ : ℂ)) * z) ^ i / QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (i + 1) *
            negSSeries θ ξ (i + 1) z := by
  have hγ_pos : 0 < negGamma ξ := negGamma_pos hξ0 hξ1
  let f : ℕ → ℕ → ℂ := fun m i ↦
    (((-1 : ℂ) ^ i * (ξ : ℂ) ^ i * ((1 - ξ : ℝ) : ℂ) *
      (negS θ ξ (m + (i + 1)) (m + 1) : ℂ)) /
      QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (i + 1)) * z ^ (m + i + 2)
  have hf_bound : ∀ m i : ℕ,
      ‖f m i‖ ≤ (4 * ‖z‖ ^ 2) * (2 * ‖z‖) ^ m * ((1 / 2) * ‖z‖) ^ i := by
    intro m i
    have hfac : 1 ≤ QAnalogue.qFactorial (-θ) (i + 1) := one_le_qFactorial_neg hθ (i + 1)
    have hS : |negS θ ξ (m + (i + 1)) (m + 1)| ≤ (negGamma ξ) ^ (i / 2) * (2 : ℝ) ^ (m + 1) := by
      simpa using abs_negS_le_of_pos hθ hξ0 hξ1 (Nat.succ_pos i) m
    have hpow := xi_pow_mul_negGamma_pow_le hξ0 hξ1 i
    dsimp only [f]
    rw [← ofReal_qFactorial, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hξ0.le,
      Real.norm_of_nonneg (sub_pos.mpr hξ1).le, Real.norm_eq_abs,
      Real.norm_of_nonneg (qFactorial_neg_pos hθ (i + 1)).le, norm_pow]
    have hdiv1 : ξ ^ i * (1 - ξ) * |negS θ ξ (m + (i + 1)) (m + 1)| /
        QAnalogue.qFactorial (-θ) (i + 1) ≤
        ξ ^ i * (1 - ξ) * |negS θ ξ (m + (i + 1)) (m + 1)| :=
      div_le_self (by positivity) hfac
    have hmul2 : ξ ^ i * (1 - ξ) * |negS θ ξ (m + (i + 1)) (m + 1)| ≤
        ξ ^ i * (1 - ξ) * ((negGamma ξ) ^ (i / 2) * (2 : ℝ) ^ (m + 1)) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    have hmul3 : ξ ^ i * (1 - ξ) * ((negGamma ξ) ^ (i / 2) * (2 : ℝ) ^ (m + 1)) ≤
        (2 * (1 / 2 : ℝ) ^ i) * (2 : ℝ) ^ (m + 1) := by
      have hnn : 0 ≤ ξ ^ i * (negGamma ξ) ^ (i / 2) :=
        mul_nonneg (pow_nonneg hξ0.le i) (pow_nonneg hγ_pos.le (i / 2))
      calc ξ ^ i * (1 - ξ) * ((negGamma ξ) ^ (i / 2) * (2 : ℝ) ^ (m + 1))
          = (1 - ξ) * (ξ ^ i * (negGamma ξ) ^ (i / 2)) * (2 : ℝ) ^ (m + 1) := by ring
        _ ≤ 1 * (2 * (1 / 2 : ℝ) ^ i) * (2 : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) hpow hnn zero_le_one) (by positivity)
        _ = (2 * (1 / 2 : ℝ) ^ i) * (2 : ℝ) ^ (m + 1) := by ring
    refine (mul_le_mul_of_nonneg_right (hdiv1.trans (hmul2.trans hmul3))
      (pow_nonneg (norm_nonneg z) _)).trans_eq ?_
    rw [pow_succ (2 : ℝ) m, show m + i + 2 = 2 + m + i by omega, pow_add, pow_add, mul_pow,
      mul_pow]
    ring
  have hnorm := summable_norm_prod_of_geom_bound (C := 4 * ‖z‖ ^ 2) (r₁ := 2 * ‖z‖)
    (r₂ := 1 / 2 * ‖z‖) (by positivity) (by positivity) (by linarith) (by positivity)
    (by linarith [norm_nonneg z]) hf_bound
  obtain ⟨hsum_anti, _, _, heq⟩ := tsum_antidiagonal_eq_tsum_comm (f := f) hnorm
  have hR_split : negRSeries θ ξ 1 z =
      ((1 - ξ : ℝ) : ℂ) * z +
        ∑' k : ℕ, (negR θ ξ (k + 2) (k + 2) : ℂ) * z ^ (k + 2) := by
    rw [negRSeries_def, (summable_negRSeries_of_norm_lt_half hθ hξ0 hξ1 1 hz).tsum_eq_zero_add]
    simp only [zero_add, pow_one, negR_one_one]
  have hdiag_split : (∑' k : ℕ, (negR θ ξ (k + 2) (k + 2) : ℂ) * z ^ (k + 2)) =
      (∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 p.2) +
        ((1 - ξ : ℝ) : ℂ) * z * negQSeries θ ξ z := by
    have hq0 : Summable fun k : ℕ ↦ (negQ θ ξ (k + 1) : ℂ) * z ^ (k + 1) :=
      summable_negQSeries_of_norm_lt_one hθ hξ0 hξ1 (hz.trans (by norm_num))
    have hq_summ : Summable fun k : ℕ ↦ ((1 - ξ : ℝ) : ℂ) * z * ((negQ θ ξ (k + 1) : ℂ) *
        z ^ (k + 1)) :=
      hq0.mul_left _
    rw [negQSeries_def, ← hq0.tsum_mul_left, ← hsum_anti.tsum_add hq_summ]
    refine tsum_congr fun k ↦ ?_
    rw [negR_diag_succ θ ξ (Nat.succ_pos k), Complex.ofReal_add, Complex.ofReal_mul, add_mul,
      ← sum_Icc_one_succ_eq_sum_antidiagonal f k, Complex.ofReal_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hj2 := (Finset.mem_Icc.mp hj).2
      have h_s1 : k + 1 - j + j = k + 1 := by omega
      have h_s2 : k + 1 - j + (j - 1) + 2 = k + 2 := by omega
      have h_s3 : k + 1 + 1 - j = k + 1 - j + 1 := by omega
      dsimp only [f]
      simp only [Nat.succ_eq_add_one]
      rw [show j - 1 + 1 = j by omega, h_s1, h_s2, h_s3, ← ofReal_qFactorial]
      push_cast; ring
    · rw [pow_succ' z (k + 1)]; ring
  have hcol_S : (∑' i : ℕ, ∑' m : ℕ, f m i) =
      ((1 - ξ : ℝ) : ℂ) * z *
        ∑' i : ℕ, ((-(ξ : ℂ)) * z) ^ i / QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (i + 1) *
          negSSeries θ ξ (i + 1) z := by
    have hs_col : Summable fun i : ℕ ↦ ((-(ξ : ℂ)) * z) ^ i / QAnalogue.qFactorial ((-θ : ℝ) : ℂ)
        (i + 1) * negSSeries θ ξ (i + 1) z := by
      have hterm_b : ∀ i : ℕ, ‖((-(ξ : ℂ)) * z) ^ i / QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (i + 1) *
          negSSeries θ ξ (i + 1) z‖ ≤
          (4 * ‖z‖ * ∑' m : ℕ, (2 * ‖z‖) ^ m) * ((1 / 2) * ‖z‖) ^ i := by
        intro i
        have hfac : 1 ≤ QAnalogue.qFactorial (-θ) (i + 1) := one_le_qFactorial_neg hθ (i + 1)
        have hpow := xi_pow_mul_negGamma_pow_le hξ0 hξ1 i
        have hS' : ∀ m : ℕ,
            |negS θ ξ (m + (i + 1)) (m + 1)| ≤ (negGamma ξ) ^ (i / 2) * (2 : ℝ) ^ (m + 1) :=
          fun m ↦ by simpa using abs_negS_le_of_pos hθ hξ0 hξ1 (Nat.succ_pos i) m
        have hS_norm : Summable fun m : ℕ ↦
            ‖(negS θ ξ (m + (i + 1)) (m + 1) : ℂ) * z ^ (m + 1)‖ := by
          have hb : ∀ m : ℕ, ‖(negS θ ξ (m + (i + 1)) (m + 1) : ℂ) * z ^ (m + 1)‖ ≤
              (negGamma ξ) ^ (i / 2) * (2 * ‖z‖) ^ (m + 1) := fun m ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, mul_pow, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hS' m) (pow_nonneg (norm_nonneg z) _)
          exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
            (((summable_geometric_of_lt_one (by positivity) (by linarith)).comp_injective
              Nat.succ_injective).mul_left _)
        have htsum_b : ‖negSSeries θ ξ (i + 1) z‖ ≤
            (negGamma ξ) ^ (i / 2) * (2 * ‖z‖) * ∑' m : ℕ, (2 * ‖z‖) ^ m := by
          rw [negSSeries_def]
          refine (norm_tsum_le_tsum_norm hS_norm).trans ?_
          have hg2 : Summable fun m : ℕ ↦ (negGamma ξ) ^ (i / 2) * (2 * ‖z‖) * (2 * ‖z‖) ^ m :=
            (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
          refine (hS_norm.tsum_le_tsum (fun m ↦ ?_) hg2).trans_eq ?_
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
            calc |negS θ ξ (m + (i + 1)) (m + 1)| * ‖z‖ ^ (m + 1)
                ≤ ((negGamma ξ) ^ (i / 2) * (2 : ℝ) ^ (m + 1)) * ‖z‖ ^ (m + 1) :=
                  mul_le_mul_of_nonneg_right (hS' m) (pow_nonneg (norm_nonneg z) _)
              _ = (negGamma ξ) ^ (i / 2) * (2 * ‖z‖) * (2 * ‖z‖) ^ m := by
                  rw [pow_succ' (2 : ℝ) m, pow_succ' ‖z‖ m, mul_pow]; ring
          · rw [tsum_mul_left]
        rw [← ofReal_qFactorial, norm_mul, norm_div, norm_pow, norm_mul, norm_neg,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hξ0.le,
          Real.norm_of_nonneg (qFactorial_neg_pos hθ (i + 1)).le, mul_pow]
        calc ξ ^ i * ‖z‖ ^ i / QAnalogue.qFactorial (-θ) (i + 1) * ‖negSSeries θ ξ (i + 1) z‖
            ≤ ξ ^ i * ‖z‖ ^ i *
                ((negGamma ξ) ^ (i / 2) * (2 * ‖z‖) * ∑' m : ℕ, (2 * ‖z‖) ^ m) :=
              mul_le_mul (div_le_self (by positivity) hfac) htsum_b (norm_nonneg _) (by positivity)
          _ = (ξ ^ i * (negGamma ξ) ^ (i / 2)) * (2 * ‖z‖ * ∑' m : ℕ, (2 * ‖z‖) ^ m) *
                ‖z‖ ^ i := by ring
          _ ≤ (2 * (1 / 2 : ℝ) ^ i) * (2 * ‖z‖ * ∑' m : ℕ, (2 * ‖z‖) ^ m) * ‖z‖ ^ i :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hpow
                  (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)))
                (pow_nonneg (norm_nonneg z) _)
          _ = (4 * ‖z‖ * ∑' m : ℕ, (2 * ‖z‖) ^ m) * ((1 / 2) * ‖z‖) ^ i := by
              rw [mul_pow]; ring
      exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_b
        ((summable_geometric_of_lt_one (by positivity) (by linarith [norm_nonneg z])).mul_left
          _)).of_norm
    rw [← hs_col.tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    rw [← mul_assoc (((1 - ξ : ℝ) : ℂ) * z), negSSeries_def,
      ← (summable_negSSeries_of_norm_lt_half hθ hξ0 hξ1 (i + 1) hz).tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    dsimp only [f]
    rw [mul_pow, show m + i + 2 = 1 + i + (m + 1) by omega, pow_add, pow_add, pow_one,
      show -(ξ : ℂ) = (-1 : ℂ) * (ξ : ℂ) by ring, mul_pow]
    ring
  rw [hR_split, hdiag_split, heq, hcol_S]
  ring

private lemma tsum_negSSeries_split {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ((1 - ξ : ℝ) : ℂ) * z *
        ∑' i : ℕ, ((-(ξ : ℂ)) * z) ^ i / QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (i + 1) *
          negSSeries θ ξ (i + 1) z =
      (negU ξ : ℂ) * z * qSin (-θ) ((negU ξ : ℂ) * z) +
        (1 - qCos (-θ) ((negU ξ : ℂ) * z)) * negRSeries θ ξ 1 z := by
  have h1ξ : 1 - ξ ≠ 0 := (sub_pos.mpr hξ1).ne'
  have hγ_pos : 0 < negGamma ξ := negGamma_pos hξ0 hξ1
  have h_ux : ((-(ξ : ℂ)) * z) ^ 2 * (negGamma ξ : ℂ) = ((negU ξ : ℂ) * z) ^ 2 := by
    rw [negGamma_def, mul_pow, mul_pow, ← Complex.ofReal_pow, negU_sq hξ0.le hξ1.le]
    push_cast
    field_simp [hξ0.ne']
  have h_u_1ξ : ((1 - ξ : ℝ) : ℂ) * (ξ : ℂ) * z ^ 2 = ((negU ξ : ℂ) * z) ^ 2 := by
    rw [mul_pow, ← Complex.ofReal_pow, negU_sq hξ0.le hξ1.le]; push_cast; ring
  let g : ℕ → ℂ := fun i ↦
    ((-(ξ : ℂ)) * z) ^ i / QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (i + 1) *
      negSSeries θ ξ (i + 1) z
  have heven : HasSum (fun k : ℕ ↦ g (2 * k))
      (-((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z)) := by
    have hsin := (hasSum_qSin_neg_theta_mul hθ hξ0.le hξ1.le hz).mul_left
      (-((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ))
    refine hsin.congr_fun fun k ↦ ?_
    dsimp only [g]
    have hfront : -((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * ((negU ξ : ℂ) * z) = (ξ : ℂ) * z := by
      rw [negU_eq_neg_xi_mul_sqrt_negGamma hξ0 hξ1]
      push_cast
      have hs_ne : (Real.sqrt (negGamma ξ) : ℂ) ≠ 0 :=
        by exact_mod_cast (Real.sqrt_pos.mpr hγ_pos).ne'
      field_simp [hs_ne]
    have hnum :
        -((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * ((-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1)) =
          (-(ξ : ℂ) * z) ^ (2 * k) * ((-1 : ℂ) ^ k * (negGamma ξ : ℂ) ^ k * (ξ : ℂ) * z) := by
      calc -((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) *
            ((-1 : ℂ) ^ k * ((negU ξ : ℂ) * z) ^ (2 * k + 1))
          = (-1 : ℂ) ^ k * (((negU ξ : ℂ) * z) ^ 2) ^ k *
              (-((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * ((negU ξ : ℂ) * z)) := by
            rw [pow_succ', pow_mul]; ring
        _ = (-1 : ℂ) ^ k * (((-(ξ : ℂ)) * z) ^ 2 * (negGamma ξ : ℂ)) ^ k * ((ξ : ℂ) * z) := by
            rw [h_ux, hfront]
        _ = (-(ξ : ℂ) * z) ^ (2 * k) * ((-1 : ℂ) ^ k * (negGamma ξ : ℂ) ^ k * (ξ : ℂ) * z) := by
            rw [mul_pow, ← pow_mul (-(ξ : ℂ) * z) 2 k]; ring
    rw [negSSeries_odd_eq hξ0 hξ1 k z, div_mul_eq_mul_div, ← hnum, mul_div_assoc']
  have hodd : HasSum (fun k : ℕ ↦ g (2 * k + 1))
      ((1 - qCos (-θ) ((negU ξ : ℂ) * z)) * (negRSeries θ ξ 1 z / (((1 - ξ : ℝ) : ℂ) * z))) := by
    by_cases hz0 : z = 0
    · subst hz0
      have hzero : ∀ k : ℕ, g (2 * k + 1) = 0 := fun k ↦ by simp [g]
      simp [hzero]
    · have hcos := hasSum_qCos_neg_theta_mul hθ hξ0.le hξ1.le hz
      rw [← hasSum_nat_add_iff' 1] at hcos
      simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.mul_zero, QAnalogue.qFactorial_zero,
        div_one] at hcos
      have hcos2 :
          HasSum
            (fun k : ℕ ↦
              -((-1 : ℂ) ^ (k + 1) * ((negU ξ : ℂ) * z) ^ (2 * (k + 1)) /
                  QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * (k + 1))) *
                (negRSeries θ ξ 1 z / (((1 - ξ : ℝ) : ℂ) * z)))
            ((1 - qCos (-θ) ((negU ξ : ℂ) * z)) *
              (negRSeries θ ξ 1 z / (((1 - ξ : ℝ) : ℂ) * z))) := by
        simpa only [neg_sub] using hcos.neg.mul_right (negRSeries θ ξ 1 z / (((1 - ξ : ℝ) : ℂ) * z))
      refine hcos2.congr_fun fun k ↦ ?_
      dsimp only [g]
      have hden_ne : (((1 - ξ : ℝ) : ℂ) * z) ≠ 0 := mul_ne_zero (by exact_mod_cast h1ξ) hz0
      have hq_ne : QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * k + 2) ≠ 0 := by
        rw [← ofReal_qFactorial]; exact_mod_cast (qFactorial_neg_pos hθ (2 * k + 2)).ne'
      have hnum :
          -((-1 : ℂ) ^ (k + 1) * ((negU ξ : ℂ) * z) ^ (2 * (k + 1))) * negRSeries θ ξ 1 z =
            ((-(ξ : ℂ) * z) ^ (2 * k + 1) * (-1 : ℂ) ^ (k + 1) * (negGamma ξ : ℂ) ^ k *
              negRSeries θ ξ 1 z) * (((1 - ξ : ℝ) : ℂ) * z) := by
        calc -((-1 : ℂ) ^ (k + 1) * ((negU ξ : ℂ) * z) ^ (2 * (k + 1))) * negRSeries θ ξ 1 z
            = (-1 : ℂ) ^ k * (((negU ξ : ℂ) * z) ^ 2) ^ k *
                (((negU ξ : ℂ) * z) ^ 2) * negRSeries θ ξ 1 z := by
              simp only [mul_add, mul_one, pow_add, pow_mul, pow_one]; ring
          _ = (-1 : ℂ) ^ k * ((-(ξ : ℂ) * z) ^ 2 * (negGamma ξ : ℂ)) ^ k *
                (((1 - ξ : ℝ) : ℂ) * (ξ : ℂ) * z ^ 2) * negRSeries θ ξ 1 z := by
              rw [h_ux, h_u_1ξ]
          _ = ((-(ξ : ℂ) * z) ^ (2 * k + 1) * (-1 : ℂ) ^ (k + 1) * (negGamma ξ : ℂ) ^ k *
                negRSeries θ ξ 1 z) * (((1 - ξ : ℝ) : ℂ) * z) := by
              simp only [pow_add, pow_mul, mul_pow, pow_one]; ring
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, negSSeries_even_eq hξ0 hξ1 k z,
        show (2 * (k + 1) : ℕ) = 2 * k + 2 by omega, div_mul_eq_mul_div, ← neg_div,
        div_mul_div_comm, div_eq_div_iff hq_ne (mul_ne_zero hq_ne hden_ne),
        show 2 * k + 2 = 2 * (k + 1) by omega]
      calc (-(ξ : ℂ) * z) ^ (2 * k + 1) *
              ((-1 : ℂ) ^ (k + 1) * (negGamma ξ : ℂ) ^ k * negRSeries θ ξ 1 z) *
              (QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * (k + 1)) * (((1 - ξ : ℝ) : ℂ) * z))
          = (((-(ξ : ℂ) * z) ^ (2 * k + 1) * (-1 : ℂ) ^ (k + 1) * (negGamma ξ : ℂ) ^ k *
                negRSeries θ ξ 1 z) * (((1 - ξ : ℝ) : ℂ) * z)) *
              QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * (k + 1)) := by ring
        _ = (-((-1 : ℂ) ^ (k + 1) * ((negU ξ : ℂ) * z) ^ (2 * (k + 1))) * negRSeries θ ξ 1 z) *
              QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * (k + 1)) := by rw [← hnum]
        _ = -((-1 : ℂ) ^ (k + 1) * ((negU ξ : ℂ) * z) ^ (2 * (k + 1))) * negRSeries θ ξ 1 z *
              QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * (k + 1)) := by ring
  have hg_summ : Summable g := heven.summable.even_add_odd hodd.summable
  rw [← tsum_even_add_odd heven.summable hodd.summable, heven.tsum_eq, hodd.tsum_eq]
  have _ := hg_summ
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have h1ξC : ((1 - ξ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1ξ
    have hs_ne : (Real.sqrt (negGamma ξ) : ℂ) ≠ 0 :=
      by exact_mod_cast (Real.sqrt_pos.mpr hγ_pos).ne'
    have hfront : ((1 - ξ : ℝ) : ℂ) * z * (-((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ)) =
        (negU ξ : ℂ) * z := by
      rw [negU_eq_xi_sub_one_mul_inv_sqrt_negGamma hξ0 hξ1]
      push_cast; field_simp [hs_ne]; ring
    rw [mul_add, ← mul_assoc, hfront]
    congr 1
    field_simp [h1ξC, hz0]

/-- Fundamental linear relation for $R^1(z)$ on $|z| < 1/2$:
$g(z) R^1(z) = (1 - \xi) z (\cos_{-\theta}(uz) - \gamma^{-1/2}\sin_{-\theta}(uz))$. -/
theorem negG_mul_negRSeries_one_of_norm_lt_half {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    negG θ ξ z * negRSeries θ ξ 1 z =
      ((1 - ξ : ℝ) : ℂ) * z *
        (qCos (-θ) ((negU ξ : ℂ) * z) -
          ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z)) := by
  have h1 := negR1_add_term_eq_tsum_negSSeries hθ hξ0 hξ1 hz
  rw [tsum_negSSeries_split hθ hξ0 hξ1 hz, negQSeries_eq_odd_plus_even hθ hξ0 hξ1 hz] at h1
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have h1ξ : (1 - ξ : ℝ) ≠ 0 := (sub_pos.mpr hξ1).ne'
    have h1ξC : ((1 - ξ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1ξ
    have hs_ne : (Real.sqrt (negGamma ξ) : ℂ) ≠ 0 :=
      by exact_mod_cast (Real.sqrt_pos.mpr (negGamma_pos hξ0 hξ1)).ne'
    have hux : (negU ξ : ℂ) * z =
        -((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * (((1 - ξ : ℝ) : ℂ) * z) := by
      rw [negU_eq_xi_sub_one_mul_inv_sqrt_negGamma hξ0 hξ1]
      push_cast; field_simp [hs_ne]; ring
    have h1_clean :
        negRSeries θ ξ 1 z =
          -(Real.sqrt (negGamma ξ) : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z) * negRSeries θ ξ 1 z +
            ((1 - ξ : ℝ) : ℂ) * z * qCos (-θ) ((negU ξ : ℂ) * z) +
            (negU ξ : ℂ) * z * qSin (-θ) ((negU ξ : ℂ) * z) +
            (1 - qCos (-θ) ((negU ξ : ℂ) * z)) * negRSeries θ ξ 1 z := by
      conv_lhs => rw [h1]
      field_simp [h1ξC, hz0]
      ring
    have h_rhs :
        ((1 - ξ : ℝ) : ℂ) * z *
            (qCos (-θ) ((negU ξ : ℂ) * z) -
              ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z)) =
          ((1 - ξ : ℝ) : ℂ) * z * qCos (-θ) ((negU ξ : ℂ) * z) +
            (negU ξ : ℂ) * z * qSin (-θ) ((negU ξ : ℂ) * z) := by
      calc ((1 - ξ : ℝ) : ℂ) * z *
            (qCos (-θ) ((negU ξ : ℂ) * z) -
              ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z))
          = ((1 - ξ : ℝ) : ℂ) * z * qCos (-θ) ((negU ξ : ℂ) * z) +
              (-((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * (((1 - ξ : ℝ) : ℂ) * z)) *
                qSin (-θ) ((negU ξ : ℂ) * z) := by ring
        _ = ((1 - ξ : ℝ) : ℂ) * z * qCos (-θ) ((negU ξ : ℂ) * z) +
              (negU ξ : ℂ) * z * qSin (-θ) ((negU ξ : ℂ) * z) := by rw [← hux]
    rw [negG_def, h_rhs]
    linear_combination h1_clean

/-- Closed-form identity $R^1(z) = (1 - \xi) z \cdot \mathrm{negR1Quot}_{\theta, \xi}(z)$
whenever $|z| < 1/2$ and $g(z) \ne 0$. -/
theorem negRSeries_one_eq_of_norm_lt_half {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {z : ℂ} (hz : ‖z‖ < 1 / 2) (hg : negG θ ξ z ≠ 0) :
    negRSeries θ ξ 1 z = ((1 - ξ : ℝ) : ℂ) * z * negR1Quot θ ξ z := by
  rw [negR1Quot_def, mul_div_assoc', ← negG_mul_negRSeries_one_of_norm_lt_half hθ hξ0 hξ1 hz,
    mul_div_cancel_left₀ _ hg]

/-- Closed-form identity for $Q(z)$ without division by $z$, valid for $|z| < 1/2$ and
$g(z) \ne 0$. -/
theorem negQSeries_eq_negR1Quot_of_norm_lt_half {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) {z : ℂ} (hz : ‖z‖ < 1 / 2) (hg : negG θ ξ z ≠ 0) :
    negQSeries θ ξ z =
      -(Real.sqrt (negGamma ξ) : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z) * negR1Quot θ ξ z +
        qCos (-θ) ((negU ξ : ℂ) * z) - 1 := by
  rw [negQSeries_eq_odd_plus_even hθ hξ0 hξ1 hz, negRSeries_one_eq_of_norm_lt_half hθ hξ0 hξ1 hz hg]
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have hden : (((1 - ξ : ℝ) : ℂ) * z) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (sub_pos.mpr hξ1).ne') hz0
    rw [mul_div_cancel_left₀ _ hden]

/-- Closed-form identity for $Q(z)$ in Lemma 4.2 (`gf_other_neg_theta`) for $0 < |z| < 1/2$:
$Q(z) = -\xi^{-1}\gamma^{-1/2} z^{-1} \sin_{-\theta}(uz) R^1(z) + \cos_{-\theta}(uz) - 1$. -/
theorem negQSeries_eq_of_norm_lt_half {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1 / 2) :
    negQSeries θ ξ z =
      -(ξ : ℂ)⁻¹ * ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * z⁻¹ *
        qSin (-θ) ((negU ξ : ℂ) * z) * negRSeries θ ξ 1 z +
        qCos (-θ) ((negU ξ : ℂ) * z) - 1 := by
  rw [negQSeries_eq_odd_plus_even hθ hξ0 hξ1 hz]
  have h1ξ : (1 - ξ : ℝ) ≠ 0 := (sub_pos.mpr hξ1).ne'
  have h1ξC : ((1 - ξ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1ξ
  have hs_ne : (Real.sqrt (negGamma ξ) : ℂ) ≠ 0 :=
    by exact_mod_cast (Real.sqrt_pos.mpr (negGamma_pos hξ0 hξ1)).ne'
  have hξC : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ0.ne'
  have hsqrt_sq : (Real.sqrt (negGamma ξ) : ℂ) ^ 2 = ((1 - ξ : ℝ) : ℂ) / (ξ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (negGamma_pos hξ0 hξ1).le, negGamma_def]
    push_cast; rfl
  have hpref :
      -((ξ : ℂ)⁻¹) * ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * z⁻¹ =
        -(Real.sqrt (negGamma ξ) : ℂ) / (((1 - ξ : ℝ) : ℂ) * z) := by
    field_simp [hξC, hs_ne, hz0, h1ξC]
    rw [hsqrt_sq]
    field_simp [hξC]
  rw [hpref]
  ring

/-- Existence of a small positive disk on which $R^1(z) = (1-\xi) z \, \mathrm{negR1Quot}(z)$. -/
theorem exists_pos_negRSeries_one_eq {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ r₀ > (0 : ℝ), ∀ z : ℂ, ‖z‖ < r₀ →
      negRSeries θ ξ 1 z = ((1 - ξ : ℝ) : ℂ) * z * negR1Quot θ ξ z := by
  obtain ⟨r₀, hr₀, hr_half, hg, _, _⟩ := exists_pos_negG_ne_zero hθ ξ
  exact ⟨r₀, hr₀, fun z hz ↦
    negRSeries_one_eq_of_norm_lt_half hθ hξ0 hξ1 (hz.trans_le hr_half) (hg z hz)⟩

/-- Existence of a small positive disk on which the $Q(z)$ formula of Lemma 4.2 holds. -/
theorem exists_pos_negQSeries_eq {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ r₀ > (0 : ℝ), ∀ z : ℂ, z ≠ 0 → ‖z‖ < r₀ →
      negQSeries θ ξ z =
        -(ξ : ℂ)⁻¹ * ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * z⁻¹ *
          qSin (-θ) ((negU ξ : ℂ) * z) * negRSeries θ ξ 1 z +
          qCos (-θ) ((negU ξ : ℂ) * z) - 1 :=
  ⟨1 / 2, by norm_num, fun _ hz0 hz ↦ negQSeries_eq_of_norm_lt_half hθ hξ0 hξ1 hz0 hz⟩

/-- Remark (`R1_analytic_0`): the quotient $z \mapsto R^1(z) / ((1 - \xi)z)$ has an analytic
extension `negR1Quot θ ξ` in a neighborhood of $z = 0$ taking value $1$ at $0$. -/
theorem R1_analytic_0 {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ r₀ > (0 : ℝ),
      AnalyticOnNhd ℂ (negR1Quot θ ξ) (Metric.ball 0 r₀) ∧
      negR1Quot θ ξ 0 = 1 ∧
      ∀ z : ℂ, z ≠ 0 → ‖z‖ < r₀ →
        negRSeries θ ξ 1 z / (((1 - ξ : ℝ) : ℂ) * z) = negR1Quot θ ξ z := by
  obtain ⟨r₀, hr₀, hr_half, hg, _, hR1_an⟩ := exists_pos_negG_ne_zero hθ ξ
  refine ⟨r₀, hr₀, hR1_an, negR1Quot_zero θ ξ, fun z hz0 hz ↦ ?_⟩
  have hden : (((1 - ξ : ℝ) : ℂ) * z) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (sub_pos.mpr hξ1).ne') hz0
  rw [negRSeries_one_eq_of_norm_lt_half hθ hξ0 hξ1 (hz.trans_le hr_half) (hg z hz),
    mul_div_cancel_left₀ _ hden]

/-- Lemma 4.2 (`gf_other_neg_theta`): complete generating-function identities for $R^1(z)$,
$R^j(z)$ ($j \ge 2$), $Q(z)$, and $S^j(z)$ ($j \ge 1$) on a small disk around $0$ (including both
parity forms in $\xi \gamma^{1/2} z = -u z$). -/
theorem gf_other_neg_theta {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ r₀ > (0 : ℝ),
      (∀ z : ℂ, ‖z‖ < r₀ →
        negRSeries θ ξ 1 z =
          ((1 - ξ : ℝ) : ℂ) * z *
            (qCos (-θ) ((ξ : ℂ) * (Real.sqrt (negGamma ξ) : ℂ) * z) +
              ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) *
                qSin (-θ) ((ξ : ℂ) * (Real.sqrt (negGamma ξ) : ℂ) * z)) /
            (qCos (-θ) ((ξ : ℂ) * (Real.sqrt (negGamma ξ) : ℂ) * z) -
              (Real.sqrt (negGamma ξ) : ℂ) *
                qSin (-θ) ((ξ : ℂ) * (Real.sqrt (negGamma ξ) : ℂ) * z)) ∧
        negRSeries θ ξ 1 z = ((1 - ξ : ℝ) : ℂ) * z * negR1Quot θ ξ z) ∧
      (∀ j : ℕ, 2 ≤ j → ∀ z : ℂ, ‖z‖ < r₀ →
        negRSeries θ ξ j z =
          ((negGamma ξ ^ (-((j : ℤ) - 2)) : ℝ) : ℂ) * negSSeries θ ξ (j - 1) z) ∧
      (∀ z : ℂ, z ≠ 0 → ‖z‖ < r₀ →
        negQSeries θ ξ z =
          (ξ : ℂ)⁻¹ * ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * z⁻¹ *
            qSin (-θ) ((ξ : ℂ) * (Real.sqrt (negGamma ξ) : ℂ) * z) * negRSeries θ ξ 1 z +
            qCos (-θ) ((ξ : ℂ) * (Real.sqrt (negGamma ξ) : ℂ) * z) - 1 ∧
        negQSeries θ ξ z =
          -(ξ : ℂ)⁻¹ * ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * z⁻¹ *
            qSin (-θ) ((negU ξ : ℂ) * z) * negRSeries θ ξ 1 z +
            qCos (-θ) ((negU ξ : ℂ) * z) - 1) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ z : ℂ, ‖z‖ < r₀ →
        negSSeries θ ξ j z =
          if Even j then
            (-1 : ℂ) ^ (j / 2) * (negGamma ξ : ℂ) ^ ((j - 2) / 2) * negRSeries θ ξ 1 z
          else
            (-1 : ℂ) ^ ((j - 1) / 2) * (negGamma ξ : ℂ) ^ ((j - 1) / 2) * (ξ : ℂ) * z) := by
  obtain ⟨r₀, hr₀, hr_half, hg, _, _⟩ := exists_pos_negG_ne_zero hθ ξ
  refine ⟨r₀, hr₀, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hR := negRSeries_one_eq_of_norm_lt_half hθ hξ0 hξ1 (hz.trans_le hr_half) (hg z hz)
    have hpar : (ξ : ℂ) * (Real.sqrt (negGamma ξ) : ℂ) * z = -((negU ξ : ℂ) * z) := by
      rw [negU_eq_neg_xi_mul_sqrt_negGamma hξ0 hξ1]; push_cast; ring
    refine ⟨?_, hR⟩
    rw [hR, hpar, qCos_neg, qSin_neg, negR1Quot_def, negG_def, mul_div_assoc']
    congr 2 <;> ring
  · intro j hj z _
    exact negRSeries_succ_eq_negSSeries hj z
  · intro z hz0 hz
    have hQ := negQSeries_eq_of_norm_lt_half hθ hξ0 hξ1 hz0 (hz.trans_le hr_half)
    have hpar : (ξ : ℂ) * (Real.sqrt (negGamma ξ) : ℂ) * z = -((negU ξ : ℂ) * z) := by
      rw [negU_eq_neg_xi_mul_sqrt_negGamma hξ0 hξ1]; push_cast; ring
    refine ⟨?_, hQ⟩
    rw [hQ, hpar, qSin_neg, qCos_neg]
    ring
  · intro j hj z _
    exact negSSeries_eq_of_norm_lt_half hξ0 hξ1 hj z

end Papers.arxiv_2609_08794
