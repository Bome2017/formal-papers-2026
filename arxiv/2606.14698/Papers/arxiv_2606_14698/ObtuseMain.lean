module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvan Arulandu, "Resolving the Edge of a
   Quantum Pyramid", arXiv:2606.14698 (v1), https://arxiv.org/abs/2606.14698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14698.Defs
public import Papers.arxiv_2606_14698.ObtuseMinimizers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Obtuse Regime Two-Value Bound, Threshold $\tau_o(m)$, and Theorem 3

This module formalizes Section 2.2 (Lemma 2.8), Section 2.3, and
Theorem 3 (`\label{thm:obtuse-59-67}`, Equations (59) and (67)) of `arXiv:2606.14698v1`
(*Resolving the Edge of a Quantum Pyramid* by Alvan Arulandu) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_14698.obtuseMu0_neg`, `Papers.arxiv_2606_14698.obtuseNu0_pos`: signs of
  the obtuse coefficients for $m \ge 3$ and $p \in ((m - 1) / m, 1)$.
- `Papers.arxiv_2606_14698.obtuseObj_obtuseModelVec`,
  `Papers.arxiv_2606_14698.obtuse_two_value_bound`: Lemma 2.8.
- `Papers.arxiv_2606_14698.obtuseThresholdFn`, `Papers.arxiv_2606_14698.obtuseTau`,
  `Papers.arxiv_2606_14698.obtuseThresholdP`: threshold $g(\tau)$, unique root
  $\tau_o(m) \in (0, 1)$, and $p(m)$ for $3 \le m \le 6$, plus
  `Papers.arxiv_2606_14698.obtuseNu1_lt_log_two_of_ge_seven` for $m \ge 7$.
- `Papers.arxiv_2606_14698.obtuse_real_ineq_of_nu1_le_log_two`,
  `Papers.arxiv_2606_14698.obtuse_entropy_ineq_ge_seven`,
  `Papers.arxiv_2606_14698.obtuse_entropy_ineq_le_six`,
  `Papers.arxiv_2606_14698.obtuse_entropy_ineq_fixed`: real-sphere inequality and Theorem 3 on
  `EuclideanSpace ℂ (Fin m)` with equality characterizations.

## Source correspondence

- `obtuse.tex` (lines 193–270): `obtuse_two_value_bound`,
  `obtuseNu1_lt_log_two_of_ge_seven`, `obtuse_entropy_ineq_ge_seven`,
  `obtuse_entropy_ineq_le_six`, `obtuse_entropy_ineq_fixed`.
- `main.tex` (lines 161–186): `obtuseThresholdFn`, `obtuseTau`,
  `obtuseThresholdP`, `obtuse_entropy_ineq_ge_seven`, `obtuse_entropy_ineq_le_six`,
  `obtuse_entropy_ineq_fixed`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14698

open Filter Real Set
open scoped InnerProductSpace Topology

/-! ### Part 1: Parameter Signs, $H_m$ vs $R_m$ Convexity, and Lemma 2.8 -/

section LemmaTwoEight

private lemma p_pos_of_gt {m : ℕ} (hm : 3 ≤ m) {p : ℝ} (hpm : ((m : ℝ) - 1) / m < p) : 0 < p := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  exact (div_pos (by linarith) (by linarith)).trans hpm

private lemma qParam_pos_of_lt {m : ℕ} (hm : 3 ≤ m) {p : ℝ} (hp1 : p < 1) : 0 < qParam m p := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [qParam_eq]; exact div_pos (sub_pos.2 hp1) (by linarith)

private lemma mul_sqrt_qParam_lt_sqrt_p {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) :
    ((m : ℝ) - 1) * Real.sqrt (qParam m p) < Real.sqrt p := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hp0 : 0 < p := p_pos_of_gt hm hpm
  have hq0 : 0 < qParam m p := qParam_pos_of_lt hm hp1
  have hmp : (m : ℝ) - 1 < (m : ℝ) * p := by
    have := mul_lt_mul_of_pos_left hpm hm0; rwa [mul_div_cancel₀ _ hm0.ne'] at this
  have hsq : (((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2 < (Real.sqrt p) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq0.le, Real.sq_sqrt hp0.le, qParam_eq,
      show ((m : ℝ) - 1) ^ 2 * ((1 - p) / ((m : ℝ) - 1)) = ((m : ℝ) - 1) * (1 - p) by
        field_simp [hm1.ne']]
    linarith
  nlinarith [mul_nonneg hm1.le (Real.sqrt_nonneg (qParam m p)), Real.sqrt_nonneg p]

private lemma qParam_lt_p_of_gt {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) : qParam m p < p := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hq0 : 0 < qParam m p := qParam_pos_of_lt hm hp1
  have hsq : Real.sqrt (qParam m p) < Real.sqrt p :=
    lt_trans (by nlinarith [Real.sqrt_pos.2 hq0]) (mul_sqrt_qParam_lt_sqrt_p hm hpm hp1)
  have hsq2 : (Real.sqrt (qParam m p)) ^ 2 < (Real.sqrt p) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (qParam m p), Real.sqrt_nonneg p]
  rwa [Real.sq_sqrt hq0.le, Real.sq_sqrt (p_pos_of_gt hm hpm).le] at hsq2

/-- Sign of $\tilde{\mu}_0(p)$ in the obtuse regime $m \ge 3$, $p \in ((m - 1) / m, 1)$
(`obtuse.tex:17`). -/
theorem obtuseMu0_neg {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) : obtuseMu0 m p < 0 := by
  have hp0 : 0 < p := p_pos_of_gt hm hpm
  have hq0 : 0 < qParam m p := qParam_pos_of_lt hm hp1
  have hden1 : -Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p) < 0 := by
    linarith [mul_sqrt_qParam_lt_sqrt_p hm hpm hp1]
  have hlog : 0 < Real.logb 2 p - Real.logb 2 (qParam m p) := by
    rw [Real.logb, Real.logb, ← sub_div]
    exact div_pos (sub_pos.2 (Real.log_lt_log hq0 (qParam_lt_p_of_gt hm hpm hp1)))
      (Real.log_pos one_lt_two)
  rw [obtuseMu0_eq]
  exact div_neg_of_pos_of_neg (mul_pos (Real.sqrt_pos.2 (mul_pos hp0 hq0)) hlog)
    (mul_neg_of_neg_of_pos hden1 (add_pos (Real.sqrt_pos.2 hp0) (Real.sqrt_pos.2 hq0)))

/-- Sign of $\tilde{\nu}_0(p) = -\tilde{\mu}_0(p) \ln 2$ (`obtuse.tex:17`). -/
theorem obtuseNu0_pos {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) : 0 < obtuseNu0 m p := by
  rw [obtuseNu0_eq]; exact mul_pos (neg_pos.2 (obtuseMu0_neg hm hpm hp1)) (Real.log_pos one_lt_two)

private lemma rParam_gt_sub_one {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) :
    let r := Real.sqrt p / Real.sqrt (qParam m p);
    (m : ℝ) - 1 < r ∧ qParam m p = (r ^ 2 + (m : ℝ) - 1)⁻¹ ∧
      p = r ^ 2 / (r ^ 2 + (m : ℝ) - 1) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hp0 : 0 < p := p_pos_of_gt hm hpm
  have hq0 : 0 < qParam m p := qParam_pos_of_lt hm hp1
  let r : ℝ := Real.sqrt p / Real.sqrt (qParam m p)
  have hlt : (m : ℝ) - 1 < r :=
    (lt_div_iff₀ (Real.sqrt_pos.2 hq0)).2 (mul_sqrt_qParam_lt_sqrt_p hm hpm hp1)
  have hqp : r ^ 2 * qParam m p = p := by
    dsimp [r]; rw [div_pow, Real.sq_sqrt hp0.le, Real.sq_sqrt hq0.le, div_mul_cancel₀ _ hq0.ne']
  have hq_mul : ((m : ℝ) - 1) * qParam m p = 1 - p := by rw [qParam_eq, mul_div_cancel₀ _ hm1.ne']
  have hq_inv : qParam m p = (r ^ 2 + (m : ℝ) - 1)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by linear_combination hqp + hq_mul)
  exact ⟨hlt, hq_inv, by rw [div_eq_mul_inv, ← hq_inv, hqp]⟩

private def obtuseH (m : ℕ) (r : ℝ) : ℝ :=
  Real.log (r ^ 2 + (m : ℝ) - 1) - 2 * r ^ 2 * Real.log r / (r ^ 2 + (m : ℝ) - 1)

private def obtuseR (m : ℕ) (r : ℝ) : ℝ := (r - (m : ℝ) + 1) ^ 2 / (r ^ 2 + (m : ℝ) - 1)

private def obtuseSlope (m : ℕ) (r : ℝ) : ℝ := -2 * r * Real.log r / ((r - (m : ℝ) + 1) * (r + 1))

private def obtuseNumer (m : ℕ) (r : ℝ) : ℝ :=
  (r ^ 2 + (m : ℝ) - 1) * Real.log r - (r - (m : ℝ) + 1) * (r + 1)

private def obtuseNumer' (m : ℕ) (r : ℝ) : ℝ :=
  2 * r * Real.log r + (r ^ 2 + (m : ℝ) - 1) / r - (2 * r - (m : ℝ) + 2)

private def obtuseNumer'' (m : ℕ) (r : ℝ) : ℝ := 2 * Real.log r + 1 - ((m : ℝ) - 1) / r ^ 2

private def obtuseNu1R (m : ℕ) (r : ℝ) : ℝ :=
  Real.log (r ^ 2 + (m : ℝ) - 1) - 2 * r * Real.log r / (r + 1)

private def obtusePhi (m : ℕ) (p r' : ℝ) : ℝ := obtuseH m r' + obtuseNu0 m p * obtuseR m r'

private lemma obtuseNu0_mul_eq_neg_slope {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) :
    obtuseNu0 m p = -obtuseSlope m (Real.sqrt p / Real.sqrt (qParam m p)) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hp0 : 0 < p := p_pos_of_gt hm hpm
  have hq0 : 0 < qParam m p := qParam_pos_of_lt hm hp1
  have hsq : 0 < Real.sqrt (qParam m p) := Real.sqrt_pos.2 hq0
  obtain ⟨hr_gt, _, _⟩ := rParam_gt_sub_one hm hpm hp1
  set r := Real.sqrt p / Real.sqrt (qParam m p)
  have hsp : Real.sqrt p = r * Real.sqrt (qParam m p) := by
    dsimp [r]; rw [div_mul_cancel₀ _ hsq.ne']
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hpq_log : Real.log p - Real.log (qParam m p) = 2 * Real.log r := by
    rw [← Real.log_div hp0.ne' hq0.ne', show p / qParam m p = r ^ 2 by
      dsimp [r]; rw [div_pow, Real.sq_sqrt hp0.le, Real.sq_sqrt hq0.le], Real.log_pow]; ring
  have hsqq : Real.sqrt (qParam m p) ^ 2 = qParam m p := Real.sq_sqrt hq0.le
  have hr1 : r - (m : ℝ) + 1 ≠ 0 := by linarith
  have hr2 : r + 1 ≠ 0 := by linarith
  rw [obtuseNu0_eq, obtuseMu0_eq, obtuseSlope, Real.logb, Real.logb, Real.sqrt_mul hp0.le, hsp]
  have hden : (-(r * Real.sqrt (qParam m p)) + ((m : ℝ) - 1) * Real.sqrt (qParam m p)) *
      (r * Real.sqrt (qParam m p) + Real.sqrt (qParam m p)) =
      -((r - (m : ℝ) + 1) * (r + 1) * qParam m p) := by
    linear_combination -((r - (m : ℝ) + 1) * (r + 1)) * hsqq
  rw [hden]
  calc -(r * Real.sqrt (qParam m p) * Real.sqrt (qParam m p) *
        (Real.log p / Real.log 2 - Real.log (qParam m p) / Real.log 2) /
        (-((r - (m : ℝ) + 1) * (r + 1) * qParam m p))) * Real.log 2
      = r * (Real.sqrt (qParam m p) ^ 2) * (Real.log p - Real.log (qParam m p)) /
          ((r - (m : ℝ) + 1) * (r + 1) * qParam m p) := by
        field_simp [hlog2, hr1, hr2, hq0.ne']
    _ = r * qParam m p * (2 * Real.log r) / ((r - (m : ℝ) + 1) * (r + 1) * qParam m p) := by
        rw [hsqq, hpq_log]
    _ = -(-2 * r * Real.log r / ((r - (m : ℝ) + 1) * (r + 1))) := by
        field_simp [hr1, hr2, hq0.ne']

private lemma obtuseNu1_eq_obtuseNu1R {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) :
    obtuseNu1 m p = obtuseNu1R m (Real.sqrt p / Real.sqrt (qParam m p)) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hp0 : 0 < p := p_pos_of_gt hm hpm
  have hq0 : 0 < qParam m p := qParam_pos_of_lt hm hp1
  have hsq : 0 < Real.sqrt (qParam m p) := Real.sqrt_pos.2 hq0
  obtain ⟨hr_gt, hq_inv, hp_eq⟩ := rParam_gt_sub_one hm hpm hp1
  set r := Real.sqrt p / Real.sqrt (qParam m p)
  have hA : 0 < r ^ 2 + (m : ℝ) - 1 := by nlinarith
  have hr0 : 0 < r := by linarith
  have hsp : Real.sqrt p = r * Real.sqrt (qParam m p) := by
    dsimp [r]; rw [div_mul_cancel₀ _ hsq.ne']
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlogq : Real.log (qParam m p) = -Real.log (r ^ 2 + (m : ℝ) - 1) := by
    rw [hq_inv, Real.log_inv]
  have hlogp : Real.log p = 2 * Real.log r - Real.log (r ^ 2 + (m : ℝ) - 1) := by
    rw [hp_eq, Real.log_div (pow_ne_zero 2 hr0.ne') hA.ne', Real.log_pow]; push_cast; ring
  have hr1 : r + 1 ≠ 0 := by linarith
  rw [obtuseNu1_eq, obtuseMu1_eq, obtuseNu1R, Real.logb, Real.logb, hsp]
  calc -((r * Real.sqrt (qParam m p) * (Real.log p / Real.log 2) +
        Real.sqrt (qParam m p) * (Real.log (qParam m p) / Real.log 2)) /
        (r * Real.sqrt (qParam m p) + Real.sqrt (qParam m p))) * Real.log 2
      = -(r * Real.log p + Real.log (qParam m p)) / (r + 1) := by field_simp [hsq.ne', hlog2, hr1]
    _ = -((r * (2 * Real.log r - Real.log (r ^ 2 + (m : ℝ) - 1)) -
          Real.log (r ^ 2 + (m : ℝ) - 1))) / (r + 1) := by rw [hlogp, hlogq]; ring
    _ = Real.log (r ^ 2 + (m : ℝ) - 1) - 2 * r * Real.log r / (r + 1) := by
        field_simp [hr1]; ring

private lemma obtusePhi_self_eq_obtuseNu1 {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) :
    obtusePhi m p (Real.sqrt p / Real.sqrt (qParam m p)) = obtuseNu1 m p := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hr_gt, _, _⟩ := rParam_gt_sub_one hm hpm hp1
  set r := Real.sqrt p / Real.sqrt (qParam m p)
  have hA : 0 < r ^ 2 + (m : ℝ) - 1 := by nlinarith
  have hr1 : r + 1 ≠ 0 := by linarith
  have hrm : r - (m : ℝ) + 1 ≠ 0 := by linarith
  change obtusePhi m p r = obtuseNu1 m p
  have h0 : obtuseNu0 m p = -obtuseSlope m r := obtuseNu0_mul_eq_neg_slope hm hpm hp1
  have h1 : obtuseNu1 m p = obtuseNu1R m r := obtuseNu1_eq_obtuseNu1R hm hpm hp1
  rw [obtusePhi, h0, h1, obtuseH, obtuseSlope, obtuseR, obtuseNu1R]
  field_simp [hA.ne', hr1, hrm]; ring

private lemma sum_last_ite {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) (f : Fin m → ℝ)
    (hf : ∀ j : Fin m, f j = if j.1 = m - 1 then a else b) :
    (∑ j : Fin m, f j) = a + ((m : ℝ) - 1) * b := by
  have h1 : f ⟨m - 1, by omega⟩ = a := by simp [hf]
  have h2 : ∀ j : Fin m, j ≠ ⟨m - 1, by omega⟩ → f j = b := fun j hj ↦ by
    simp [hf, show j.1 ≠ m - 1 from fun h ↦ hj (Fin.ext h)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨m - 1, by omega⟩), h1,
    Finset.sum_congr rfl fun j hj ↦ h2 j (Finset.mem_erase.1 hj).1, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
    Nat.cast_sub hm, Nat.cast_one]

private lemma sum_sq_of_norm_eq_one_real {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) :
    ∑ j : Fin m, (x.ofLp j) ^ 2 = 1 := by
  have h1 : Real.sqrt (∑ j : Fin m, ‖x.ofLp j‖ ^ 2) ^ 2 = 1 ^ 2 := by
    rw [← EuclideanSpace.norm_eq, hx]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
  simpa [Real.norm_eq_abs, sq_abs] using h1

private lemma obtuseObj_twoVal_eq {m : ℕ} (hm : 2 ≤ m) {ν₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) {s₀ s₂ : ℝ} (hs₀ : 0 < s₀) (hs₂ : 0 < s₂)
    (hx_form : ∀ j : Fin m, x.ofLp j = if j.1 = m - 1 then s₂ else -s₀) :
    obtuseObj ν₀ x = obtuseH m (s₂ / s₀) + ν₀ * obtuseR m (s₂ / s₀) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  let r' : ℝ := s₂ / s₀
  have hr' : 0 < r' := div_pos hs₂ hs₀
  have hs₂_eq : s₂ = r' * s₀ := (div_mul_cancel₀ s₂ hs₀.ne').symm
  have hA : 0 < r' ^ 2 + (m : ℝ) - 1 := by nlinarith
  have hsq := sum_sq_of_norm_eq_one_real hx
  rw [sum_last_ite (by omega) (s₂ ^ 2) (s₀ ^ 2) _ (fun j ↦ by
    by_cases h : j.1 = m - 1 <;> simp [hx_form, h]), hs₂_eq] at hsq
  have hs₀_sq : s₀ ^ 2 = (r' ^ 2 + (m : ℝ) - 1)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by linear_combination hsq)
  have hs₂_sq : s₂ ^ 2 = r' ^ 2 / (r' ^ 2 + (m : ℝ) - 1) := by
    rw [hs₂_eq, mul_pow, hs₀_sq, div_eq_mul_inv]
  have hent : realCoordEntropy x = obtuseH m r' := by
    rw [realCoordEntropy_eq, sum_last_ite (by omega) (s₂ ^ 2 * Real.log (s₂ ^ 2))
      (s₀ ^ 2 * Real.log (s₀ ^ 2)) (fun j ↦ (x.ofLp j) ^ 2 * Real.log ((x.ofLp j) ^ 2))
      (fun j ↦ by by_cases h : j.1 = m - 1 <;> simp [hx_form, h]), hs₂_sq, hs₀_sq,
      Real.log_div (pow_ne_zero 2 hr'.ne') hA.ne', Real.log_inv, Real.log_pow, obtuseH]
    push_cast; field_simp [hA.ne']; ring
  have hsum_sq : (realCoordSum x) ^ 2 = obtuseR m r' := by
    rw [realCoordSum_eq, sum_last_ite (by omega) s₂ (-s₀) _ hx_form, hs₂_eq,
      show r' * s₀ + ((m : ℝ) - 1) * -s₀ = (r' - (m : ℝ) + 1) * s₀ by ring,
      mul_pow, hs₀_sq, obtuseR, div_eq_mul_inv]
  rw [obtuseObj_eq, hent, hsum_sq]

/-- `obtuseModelVec m _ p` attains objective value `obtuseNu1 m p` (`obtuse.tex:198, 241-243`). -/
theorem obtuseObj_obtuseModelVec {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) :
    obtuseObj (obtuseNu0 m p) (obtuseModelVec m (by omega) p) = obtuseNu1 m p := by
  have hp0 : 0 < p := p_pos_of_gt hm hpm
  have hq0 : 0 < qParam m p := qParam_pos_of_lt hm hp1
  rw [obtuseObj_twoVal_eq (by omega) (norm_obtuseModelVec m (by omega) hp0.le hp1.le)
    (Real.sqrt_pos.2 hq0) (Real.sqrt_pos.2 hp0) (fun j ↦ obtuseModelVec_apply m (by omega) p j)]
  exact obtusePhi_self_eq_obtuseNu1 hm hpm hp1

private lemma hasDerivAt_sq_sub (m : ℕ) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 + (m : ℝ) - 1) (2 * r) r := by
  simpa using (((hasDerivAt_id' r).pow 2).add_const (m : ℝ)).sub_const 1

private lemma hasDerivAt_obtuseH {m : ℕ} (hm : 3 ≤ m) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (obtuseH m)
      (-4 * ((m : ℝ) - 1) * r * Real.log r / (r ^ 2 + (m : ℝ) - 1) ^ 2) r := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hA : 0 < r ^ 2 + (m : ℝ) - 1 := by nlinarith
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 * Real.log t) (4 * r * Real.log r + 2 * r) r := by
    have ht2 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * r) r := by
      convert ((hasDerivAt_id' r).pow 2).const_mul 2 using 1; ring
    convert ht2.fun_mul (Real.hasDerivAt_log hr.ne') using 1; field_simp [hr.ne']
  change HasDerivAt (fun t : ℝ ↦ Real.log (t ^ 2 + (m : ℝ) - 1) -
    2 * t ^ 2 * Real.log t / (t ^ 2 + (m : ℝ) - 1)) _ r
  convert ((hasDerivAt_sq_sub m r).log hA.ne').fun_sub
    (hnum.fun_div (hasDerivAt_sq_sub m r) hA.ne') using 1
  field_simp [hA.ne']; ring

private lemma hasDerivAt_obtuseR {m : ℕ} (hm : 3 ≤ m) (r : ℝ) :
    HasDerivAt (obtuseR m)
      (2 * ((m : ℝ) - 1) * (r - (m : ℝ) + 1) * (r + 1) / (r ^ 2 + (m : ℝ) - 1) ^ 2) r := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hA : 0 < r ^ 2 + (m : ℝ) - 1 := by nlinarith [sq_nonneg r]
  have hdnum : HasDerivAt (fun t : ℝ ↦ (t - (m : ℝ) + 1) ^ 2) (2 * (r - (m : ℝ) + 1)) r := by
    have hl : HasDerivAt (fun t : ℝ ↦ t - (m : ℝ) + 1) 1 r := by
      simpa using ((hasDerivAt_id' r).sub_const (m : ℝ)).add_const 1
    convert hl.fun_pow 2 using 1; ring
  change HasDerivAt (fun t : ℝ ↦ (t - (m : ℝ) + 1) ^ 2 / (t ^ 2 + (m : ℝ) - 1)) _ r
  convert hdnum.fun_div (hasDerivAt_sq_sub m r) hA.ne' using 1; field_simp [hA.ne']; ring

private lemma hasDerivAt_obtuseNumer (m : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (obtuseNumer m) (obtuseNumer' m r) r := by
  have h2a : HasDerivAt (fun t : ℝ ↦ t - (m : ℝ) + 1) 1 r := by
    simpa using ((hasDerivAt_id' r).sub_const (m : ℝ)).add_const 1
  have h2b : HasDerivAt (fun t : ℝ ↦ t + 1) 1 r := by simpa using (hasDerivAt_id' r).add_const 1
  change HasDerivAt (fun t : ℝ ↦ (t ^ 2 + (m : ℝ) - 1) * Real.log t -
    (t - (m : ℝ) + 1) * (t + 1)) _ r
  convert ((hasDerivAt_sq_sub m r).fun_mul (Real.hasDerivAt_log hr.ne')).fun_sub
    (h2a.fun_mul h2b) using 1
  rw [obtuseNumer']; field_simp [hr.ne']; ring

private lemma hasDerivAt_obtuseNumer' (m : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (obtuseNumer' m) (obtuseNumer'' m r) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.log t) (2 * Real.log r + 2) r := by
    convert ((hasDerivAt_id' r).const_mul 2).fun_mul (Real.hasDerivAt_log hr.ne') using 1
    field_simp [hr.ne']
  have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + (m : ℝ) - 1) / t) (1 - ((m : ℝ) - 1) / r ^ 2) r := by
    convert (hasDerivAt_sq_sub m r).fun_div (hasDerivAt_id' r) hr.ne' using 1
    field_simp [hr.ne']; ring
  have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t - (m : ℝ) + 2) 2 r := by
    simpa using (((hasDerivAt_id' r).const_mul 2).sub_const (m : ℝ)).add_const 2
  change HasDerivAt (fun t : ℝ ↦ 2 * t * Real.log t + (t ^ 2 + (m : ℝ) - 1) / t -
    (2 * t - (m : ℝ) + 2)) _ r
  convert (h1.fun_add h2).fun_sub h3 using 1; rw [obtuseNumer'']; ring

private lemma obtuseNumer_pos {m : ℕ} (hm : 3 ≤ m) {r : ℝ} (hr : (m : ℝ) - 1 ≤ r) :
    0 < obtuseNumer m r := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_gt1 : (1 : ℝ) < (m : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((m : ℝ) - 1) := Real.log_pos hm1_gt1
  have hnum'' : ∀ t ∈ Ioi ((m : ℝ) - 1), 0 < obtuseNumer'' m t := fun t ht ↦ by
    have hdiv : ((m : ℝ) - 1) / t ^ 2 < 1 := by
      rw [div_lt_one (sq_pos_of_pos (by linarith [ht.out]))]; nlinarith [ht.out]
    have hlogt : 0 < Real.log t := Real.log_pos (hm1_gt1.trans ht.out)
    rw [obtuseNumer'']; linarith
  have hmono' : StrictMonoOn (obtuseNumer' m) (Ici ((m : ℝ) - 1)) :=
    strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun t ht ↦ (hasDerivAt_obtuseNumer' m (by linarith [mem_Ici.1 ht])).continuousAt
        |>.continuousWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hasDerivAt_obtuseNumer' m (by linarith [ht.out])).deriv]
        exact hnum'' t ht
  have hval' : 0 < obtuseNumer' m ((m : ℝ) - 1) := by
    have hne : (m : ℝ) - 1 ≠ 0 := by linarith
    rw [show obtuseNumer' m ((m : ℝ) - 1) = 2 * ((m : ℝ) - 1) * Real.log ((m : ℝ) - 1) by
      rw [obtuseNumer']; field_simp [hne]; ring]
    positivity
  have hmono : StrictMonoOn (obtuseNumer m) (Ici ((m : ℝ) - 1)) :=
    strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun t ht ↦ (hasDerivAt_obtuseNumer m (by linarith [mem_Ici.1 ht])).continuousAt
        |>.continuousWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hasDerivAt_obtuseNumer m (by linarith [ht.out])).deriv]
        exact hval'.trans (hmono' le_rfl ht.out.le ht.out)
  have hval : 0 < obtuseNumer m ((m : ℝ) - 1) := by
    rw [show obtuseNumer m ((m : ℝ) - 1) = (m : ℝ) * ((m : ℝ) - 1) * Real.log ((m : ℝ) - 1) by
      rw [obtuseNumer]; ring]
    positivity
  rcases eq_or_lt_of_le hr with rfl | hgt
  · exact hval
  · exact hval.trans (hmono le_rfl hgt.le hgt)

private lemma hasDerivAt_obtuseSlope {m : ℕ} (hm : 3 ≤ m) {r : ℝ} (hr : (m : ℝ) - 1 < r) :
    HasDerivAt (obtuseSlope m)
      (2 * obtuseNumer m r / ((r - (m : ℝ) + 1) ^ 2 * (r + 1) ^ 2)) r := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : 0 < r := by linarith
  have hden : (r - (m : ℝ) + 1) * (r + 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have hnum : HasDerivAt (fun t : ℝ ↦ -2 * t * Real.log t) (-2 * (Real.log r + 1)) r := by
    convert ((hasDerivAt_id' r).const_mul (-2)).fun_mul (Real.hasDerivAt_log hr0.ne') using 1
    field_simp [hr0.ne']; ring
  have hden_d : HasDerivAt (fun t : ℝ ↦ (t - (m : ℝ) + 1) * (t + 1))
      ((r + 1) + (r - (m : ℝ) + 1)) r := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - (m : ℝ) + 1) 1 r := by
      simpa using ((hasDerivAt_id' r).sub_const (m : ℝ)).add_const 1
    have h2 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 r := by simpa using (hasDerivAt_id' r).add_const 1
    convert h1.fun_mul h2 using 1; ring
  change HasDerivAt (fun t : ℝ ↦ -2 * t * Real.log t / ((t - (m : ℝ) + 1) * (t + 1))) _ r
  convert hnum.fun_div hden_d hden using 1; rw [obtuseNumer]; field_simp [hden]; ring

private lemma strictMonoOn_obtuseSlope {m : ℕ} (hm : 3 ≤ m) :
    StrictMonoOn (obtuseSlope m) (Ioi ((m : ℝ) - 1)) :=
  strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun r hr ↦ (hasDerivAt_obtuseSlope hm hr).continuousAt.continuousWithinAt)
    fun r hr ↦ by
      rw [interior_Ioi] at hr; rw [(hasDerivAt_obtuseSlope hm hr).deriv]
      have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
      exact div_pos (mul_pos two_pos (obtuseNumer_pos hm hr.out.le))
        (mul_pos (sq_pos_of_pos (by linarith [hr.out])) (sq_pos_of_pos (by linarith [hr.out])))

private lemma hasDerivAt_obtuseNu1R {m : ℕ} (hm : 3 ≤ m) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (obtuseNu1R m)
      (-2 * obtuseNumer m r / ((r ^ 2 + (m : ℝ) - 1) * (r + 1) ^ 2)) r := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hA : 0 < r ^ 2 + (m : ℝ) - 1 := by nlinarith
  have hr1 : 0 < r + 1 := by linarith
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.log t) (2 * (Real.log r + 1)) r := by
    convert ((hasDerivAt_id' r).const_mul 2).fun_mul (Real.hasDerivAt_log hr.ne') using 1
    field_simp [hr.ne']
  have hd1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 r := by simpa using (hasDerivAt_id' r).add_const 1
  change HasDerivAt
    (fun t : ℝ ↦ Real.log (t ^ 2 + (m : ℝ) - 1) - 2 * t * Real.log t / (t + 1)) _ r
  convert ((hasDerivAt_sq_sub m r).log hA.ne').fun_sub (hnum.fun_div hd1 hr1.ne') using 1
  rw [obtuseNumer]; field_simp [hA.ne', hr1.ne']; ring

private lemma strictAntiOn_obtuseNu1R {m : ℕ} (hm : 3 ≤ m) :
    StrictAntiOn (obtuseNu1R m) (Ici ((m : ℝ) - 1)) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  exact strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun r hr ↦ (hasDerivAt_obtuseNu1R hm (by linarith [mem_Ici.1 hr])).continuousAt
      |>.continuousWithinAt)
    fun r hr ↦ by
      rw [interior_Ici] at hr; rw [(hasDerivAt_obtuseNu1R hm (by linarith [hr.out])).deriv]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (by norm_num) (obtuseNumer_pos hm hr.out.le))
        (mul_pos (by nlinarith) (sq_pos_of_pos (by linarith [hr.out])))

private lemma hasDerivAt_obtusePhi {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) {r' : ℝ} (hr' : (m : ℝ) - 1 < r') :
    let r := Real.sqrt p / Real.sqrt (qParam m p);
    HasDerivAt (obtusePhi m p) ((obtuseSlope m r' - obtuseSlope m r) *
      (2 * ((m : ℝ) - 1) * (r' - (m : ℝ) + 1) * (r' + 1) /
        (r' ^ 2 + (m : ℝ) - 1) ^ 2)) r' := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hA : 0 < r' ^ 2 + (m : ℝ) - 1 := by nlinarith
  change HasDerivAt (fun t : ℝ ↦ obtuseH m t + obtuseNu0 m p * obtuseR m t) _ r'
  convert (hasDerivAt_obtuseH hm (by linarith : 0 < r')).fun_add
    ((hasDerivAt_obtuseR hm r').const_mul (obtuseNu0 m p)) using 1
  rw [obtuseNu0_mul_eq_neg_slope hm hpm hp1, obtuseSlope]
  have h1 : r' - (m : ℝ) + 1 ≠ 0 := by linarith
  have h2 : r' + 1 ≠ 0 := by linarith
  field_simp [hA.ne', h1, h2]; ring

private lemma continuousOn_obtusePhi {m : ℕ} (hm : 3 ≤ m) (p : ℝ) :
    ContinuousOn (obtusePhi m p) (Ici ((m : ℝ) - 1)) := fun r' hr' ↦ by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  exact ((hasDerivAt_obtuseH hm (by linarith [mem_Ici.1 hr'])).fun_add
    ((hasDerivAt_obtuseR hm r').const_mul (obtuseNu0 m p))).continuousAt.continuousWithinAt

private lemma obtusePhi_ge_self {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) {r' : ℝ} (hr' : (m : ℝ) - 1 ≤ r') :
    obtuseNu1 m p ≤ obtusePhi m p r' ∧
      (obtusePhi m p r' = obtuseNu1 m p ↔ r' = Real.sqrt p / Real.sqrt (qParam m p)) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hr_gt, _, _⟩ := rParam_gt_sub_one hm hpm hp1
  set r := Real.sqrt p / Real.sqrt (qParam m p)
  have hRpos : ∀ {t : ℝ}, (m : ℝ) - 1 < t →
      0 < 2 * ((m : ℝ) - 1) * (t - (m : ℝ) + 1) * (t + 1) / (t ^ 2 + (m : ℝ) - 1) ^ 2 :=
    fun {t} ht ↦ div_pos
      (mul_pos (mul_pos (mul_pos two_pos (by linarith)) (by linarith)) (by linarith))
      (sq_pos_of_pos (by nlinarith))
  have hanti : StrictAntiOn (obtusePhi m p) (Icc ((m : ℝ) - 1) r) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) ((continuousOn_obtusePhi hm p).mono fun _ h ↦ h.1)
      fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hasDerivAt_obtusePhi hm hpm hp1 ht.1).deriv]
        exact mul_neg_of_neg_of_pos (sub_neg.2 (strictMonoOn_obtuseSlope hm ht.1 hr_gt ht.2))
          (hRpos ht.1)
  have hmono : StrictMonoOn (obtusePhi m p) (Ici r) :=
    strictMonoOn_of_deriv_pos (convex_Ici _)
      ((continuousOn_obtusePhi hm p).mono fun _ h ↦ hr_gt.le.trans h)
      fun t ht ↦ by
        rw [interior_Ici] at ht; have ht_gt : (m : ℝ) - 1 < t := hr_gt.trans ht.out
        rw [(hasDerivAt_obtusePhi hm hpm hp1 ht_gt).deriv]
        exact mul_pos (sub_pos.2 (strictMonoOn_obtuseSlope hm hr_gt ht_gt ht.out)) (hRpos ht_gt)
  have hself : obtusePhi m p r = obtuseNu1 m p := obtusePhi_self_eq_obtuseNu1 hm hpm hp1
  rcases lt_trichotomy r' r with hlt | rfl | hgt
  · have hstrict : obtuseNu1 m p < obtusePhi m p r' :=
      hself ▸ hanti ⟨hr', hlt.le⟩ ⟨hr_gt.le, le_rfl⟩ hlt
    exact ⟨hstrict.le, ⟨fun h ↦ absurd h hstrict.ne', fun h ↦ absurd h hlt.ne⟩⟩
  · exact ⟨hself.ge, ⟨fun _ ↦ rfl, fun _ ↦ hself⟩⟩
  · have hstrict : obtuseNu1 m p < obtusePhi m p r' := hself ▸ hmono le_rfl hgt.le hgt
    exact ⟨hstrict.le, ⟨fun h ↦ absurd h hstrict.ne', fun h ↦ absurd h hgt.ne'⟩⟩

/-- Lemma 2.8 (`\label{lemma:obtuse-two}`, `obtuse.tex:193-246`): for $m \ge 3$ and
$p \in ((m - 1) / m, 1)$, nonzero unit-sphere local minimizers of `obtuseObj (obtuseNu0 m p)` are
bounded below by `obtuseNu1 m p`, with equality iff `IsUpToPermNeg x (obtuseModelVec m _ p)`. -/
theorem obtuse_two_value_bound {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) (hx_ne : ∀ j : Fin m, x.ofLp j ≠ 0)
    (hmin : IsLocalMinOn (obtuseObj (obtuseNu0 m p)) {w | ‖w‖ = 1} x) :
    obtuseNu1 m p ≤ obtuseObj (obtuseNu0 m p) x ∧
      (obtuseObj (obtuseNu0 m p) x = obtuseNu1 m p ↔
        IsUpToPermNeg x (obtuseModelVec m (by omega) p)) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨_, x', s₀, s₂, hperm, hx'_sum, hs₀_pos, hs₂_pos, hx'_form⟩ :=
    obtuse_localMin_no_zero_two_value_shape (by omega) (obtuseNu0_pos hm hpm hp1) hx hx_ne hmin
  have hx'_norm : ‖x'‖ = 1 := hperm.symm.norm_eq.trans hx
  let r' : ℝ := s₂ / s₀
  have hr'_ge : (m : ℝ) - 1 ≤ r' := by
    have hsum_single : realCoordSum x' = s₂ - ((m : ℝ) - 1) * s₀ := by
      rw [realCoordSum_eq, sum_last_ite (by omega) s₂ (-s₀) _ hx'_form]; ring
    rw [hsum_single] at hx'_sum; exact (le_div_iff₀ hs₀_pos).2 (by linarith)
  have hobj_eq : obtuseObj (obtuseNu0 m p) x = obtusePhi m p r' := by
    rw [hperm.obtuseObj_eq (obtuseNu0 m p)]
    exact obtuseObj_twoVal_eq (by omega) hx'_norm hs₀_pos hs₂_pos hx'_form
  obtain ⟨hle, heq_iff⟩ := obtusePhi_ge_self hm hpm hp1 hr'_ge
  rw [← hobj_eq] at hle heq_iff
  refine ⟨hle, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have hr'_eq : r' = Real.sqrt p / Real.sqrt (qParam m p) := heq_iff.1 h
    have hq0 : 0 < qParam m p := qParam_pos_of_lt hm hp1
    obtain ⟨_, hq_inv, _⟩ := rParam_gt_sub_one hm hpm hp1
    have hs₂_eq : s₂ = r' * s₀ := (div_mul_cancel₀ s₂ hs₀_pos.ne').symm
    have hsq := sum_sq_of_norm_eq_one_real hx'_norm
    rw [sum_last_ite (by omega) (s₂ ^ 2) (s₀ ^ 2) _ (fun j ↦ by
      by_cases h : j.1 = m - 1 <;> simp [hx'_form, h]), hs₂_eq] at hsq
    have hs₀_sq : s₀ ^ 2 = qParam m p := by
      rw [hq_inv]; refine eq_inv_of_mul_eq_one_right ?_; rw [← hr'_eq]; linear_combination hsq
    have hs₀_eq : s₀ = Real.sqrt (qParam m p) := by
      have hsq' : s₀ ^ 2 = (Real.sqrt (qParam m p)) ^ 2 := by rw [hs₀_sq, Real.sq_sqrt hq0.le]
      nlinarith [Real.sqrt_nonneg (qParam m p)]
    have hs₂_val : s₂ = Real.sqrt p := by
      rw [hs₂_eq, hr'_eq, hs₀_eq, div_mul_cancel₀ _ (Real.sqrt_pos.2 hq0).ne']
    have hx'_model : x' = obtuseModelVec m (by omega) p := by
      ext j; rw [hx'_form j, obtuseModelVec_apply, hs₀_eq, hs₂_val]
    exact hx'_model ▸ hperm
  · rw [h.obtuseObj_eq (obtuseNu0 m p)]; exact obtuseObj_obtuseModelVec hm hpm hp1

end LemmaTwoEight

/-! ### Part 2: Threshold Function $g(\tau)$, Unique Root $\tau_o(m)$, and $p(m)$ -/

section Threshold

/-- Threshold function $g(\tau)$ defining $\tau_o(m)$ for $3 \le m \le 6$ (`main.tex:175`). -/
def obtuseThresholdFn (m : ℕ) (τ : ℝ) : ℝ :=
  Real.logb 2 ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2) / 2) -
    ((m : ℝ) - 1 + τ) / (m : ℝ) * Real.logb 2 (((m : ℝ) - 1 + τ) ^ 2) -
    (1 - τ) / (m : ℝ) * Real.logb 2 ((1 - τ) ^ 2)

/-- Unapplied definitional expansion of `obtuseThresholdFn`. -/
theorem obtuseThresholdFn_def : obtuseThresholdFn = fun (m : ℕ) (τ : ℝ) ↦
    Real.logb 2 ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2) / 2) -
      ((m : ℝ) - 1 + τ) / (m : ℝ) * Real.logb 2 (((m : ℝ) - 1 + τ) ^ 2) -
      (1 - τ) / (m : ℝ) * Real.logb 2 ((1 - τ) ^ 2) := by rfl

/-- Pointwise definitional expansion of `obtuseThresholdFn`. -/
theorem obtuseThresholdFn_eq (m : ℕ) (τ : ℝ) : obtuseThresholdFn m τ =
    Real.logb 2 ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2) / 2) -
      ((m : ℝ) - 1 + τ) / (m : ℝ) * Real.logb 2 (((m : ℝ) - 1 + τ) ^ 2) -
      (1 - τ) / (m : ℝ) * Real.logb 2 ((1 - τ) ^ 2) := by rfl

/-- Unique root $\tau_o(m) \in [0, 1]$ of `obtuseThresholdFn m` (`main.tex:173-176`). -/
def obtuseTau (m : ℕ) : ℝ :=
  Classical.epsilon (fun τ : ℝ ↦ τ ∈ Icc (0 : ℝ) 1 ∧ obtuseThresholdFn m τ = 0)

/-- Unapplied definitional expansion of `obtuseTau`. -/
theorem obtuseTau_def : obtuseTau = fun m : ℕ ↦
    Classical.epsilon (fun τ : ℝ ↦ τ ∈ Icc (0 : ℝ) 1 ∧ obtuseThresholdFn m τ = 0) := by rfl

/-- Threshold probability $p(m) = (m - 1 + \tau_o(m))^2 / (m(m - 1 + \tau_o(m)^2))$
(`main.tex:179`). -/
def obtuseThresholdP (m : ℕ) : ℝ :=
  ((m : ℝ) - 1 + obtuseTau m) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1 + (obtuseTau m) ^ 2))

/-- Unapplied definitional expansion of `obtuseThresholdP`. -/
theorem obtuseThresholdP_def : obtuseThresholdP = fun m : ℕ ↦
    ((m : ℝ) - 1 + obtuseTau m) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1 + (obtuseTau m) ^ 2)) := by rfl

/-- Pointwise definitional expansion of `obtuseThresholdP`. -/
theorem obtuseThresholdP_eq (m : ℕ) : obtuseThresholdP m =
    ((m : ℝ) - 1 + obtuseTau m) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1 + (obtuseTau m) ^ 2)) := by rfl

private def obtusePTau (m : ℕ) (τ : ℝ) : ℝ :=
  ((m : ℝ) - 1 + τ) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2))

private def obtuseRTau (m : ℕ) (τ : ℝ) : ℝ := ((m : ℝ) - 1 + τ) / (1 - τ)

private lemma obtusePTau_qParam {m : ℕ} (hm : 3 ≤ m) (τ : ℝ) :
    qParam m (obtusePTau m τ) = (1 - τ) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2)) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hC : (m : ℝ) - 1 + τ ^ 2 ≠ 0 := by nlinarith [sq_nonneg τ]
  rw [qParam_eq, obtusePTau]
  field_simp [(by linarith : (m : ℝ) ≠ 0), (by linarith : (m : ℝ) - 1 ≠ 0), hC]; ring

private lemma obtusePTau_mem_Ioo {m : ℕ} (hm : 3 ≤ m) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    obtusePTau m τ ∈ Ioo (((m : ℝ) - 1) / m) 1 := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hden : 0 < (m : ℝ) * ((m : ℝ) - 1 + τ ^ 2) := mul_pos hm0 (by nlinarith [sq_nonneg τ])
  refine ⟨?_, ?_⟩
  · rw [obtusePTau, div_lt_div_iff₀ hm0 hden]
    have hle : ((m : ℝ) - 2) * τ ≤ (m : ℝ) - 2 := by nlinarith [hτ.2]
    have hprod := mul_pos (mul_pos hm0 hτ.1)
      (by linarith : 0 < 2 * ((m : ℝ) - 1) - ((m : ℝ) - 2) * τ)
    nlinarith
  · rw [obtusePTau, div_lt_one hden]; nlinarith [mul_pos hm1 (sq_pos_of_pos (sub_pos.2 hτ.2))]

private lemma rParam_obtusePTau {m : ℕ} (hm : 3 ≤ m) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    Real.sqrt (obtusePTau m τ) / Real.sqrt (qParam m (obtusePTau m τ)) = obtuseRTau m τ := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hA : 0 < (m : ℝ) - 1 + τ := by linarith [hτ.1]
  have hB : 0 < 1 - τ := sub_pos.2 hτ.2
  have hs_pos : 0 < Real.sqrt ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2)) :=
    Real.sqrt_pos.2 (mul_pos (by linarith) (by nlinarith [sq_nonneg τ]))
  rw [obtusePTau_qParam hm τ, obtusePTau, obtuseRTau, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq hA.le, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hB.le]
  field_simp [hB.ne', hs_pos.ne']

private lemma obtuseThresholdFn_mul_log_two_eq {m : ℕ} (hm : 3 ≤ m) {τ : ℝ}
    (hτ : τ ∈ Ico (0 : ℝ) 1) :
    obtuseThresholdFn m τ * Real.log 2 = obtuseNu1R m (obtuseRTau m τ) - Real.log 2 := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hA : 0 < (m : ℝ) - 1 + τ := by linarith [hτ.1]
  have hB : 0 < 1 - τ := sub_pos.2 hτ.2
  have hC : 0 < (m : ℝ) - 1 + τ ^ 2 := by nlinarith [sq_nonneg τ]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hr2 : (obtuseRTau m τ) ^ 2 + (m : ℝ) - 1 =
      (m : ℝ) * ((m : ℝ) - 1 + τ ^ 2) / (1 - τ) ^ 2 := by
    rw [obtuseRTau]; field_simp [hB.ne']; ring
  have hr1 : obtuseRTau m τ + 1 = (m : ℝ) / (1 - τ) := by
    rw [obtuseRTau]; field_simp [hB.ne']; ring
  have hlog_m : Real.log ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2)) =
      Real.log ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2) / 2) + Real.log 2 := by
    rw [← Real.log_mul (div_pos (mul_pos hm0 hC) two_pos).ne' two_ne_zero,
      div_mul_cancel₀ _ two_ne_zero]
  have hlog_num : Real.log ((obtuseRTau m τ) ^ 2 + (m : ℝ) - 1) =
      Real.log ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2) / 2) + Real.log 2 - 2 * Real.log (1 - τ) := by
    rw [hr2, Real.log_div (mul_pos hm0 hC).ne' (sq_pos_of_pos hB).ne', Real.log_pow, hlog_m]
    push_cast; ring
  have hlog_r : Real.log (obtuseRTau m τ) = Real.log ((m : ℝ) - 1 + τ) - Real.log (1 - τ) := by
    rw [obtuseRTau, Real.log_div hA.ne' hB.ne']
  have hcoef : 2 * obtuseRTau m τ * Real.log (obtuseRTau m τ) / (obtuseRTau m τ + 1) =
      2 * ((m : ℝ) - 1 + τ) / (m : ℝ) * (Real.log ((m : ℝ) - 1 + τ) - Real.log (1 - τ)) := by
    rw [hr1, hlog_r, obtuseRTau]; field_simp [hB.ne', hm0.ne']
  rw [obtuseThresholdFn_eq, Real.logb, Real.logb, Real.logb, Real.log_pow, Real.log_pow,
    obtuseNu1R, hlog_num, hcoef]
  push_cast; field_simp [hlog2, hm0.ne']; ring

/-- Continuity of `obtuseThresholdFn m` on `[0, 1]` for $m \ge 3$ (`main.tex:175`). -/
theorem continuousOn_obtuseThresholdFn {m : ℕ} (hm3 : 3 ≤ m) :
    ContinuousOn (obtuseThresholdFn m) (Icc (0 : ℝ) 1) := by
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  let F : ℝ → ℝ := fun τ ↦ (Real.log ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2) / 2) -
    ((m : ℝ) - 1 + τ) / (m : ℝ) * Real.log (((m : ℝ) - 1 + τ) ^ 2) -
    2 / (m : ℝ) * ((1 - τ) * Real.log (1 - τ))) / Real.log 2
  have heq : EqOn (obtuseThresholdFn m) F (Icc (0 : ℝ) 1) := fun τ hτ ↦ by
    have hterm : (1 - τ) / (m : ℝ) * Real.logb 2 ((1 - τ) ^ 2) =
        2 / (m : ℝ) * ((1 - τ) * Real.log (1 - τ)) / Real.log 2 := by
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · simp
      · rw [Real.logb, Real.log_pow]; push_cast; ring
    rw [obtuseThresholdFn_eq, hterm, Real.logb, Real.logb]; dsimp [F]; ring
  have h1 : ContinuousOn (fun τ : ℝ ↦ Real.log ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2) / 2))
      (Icc (0 : ℝ) 1) := ContinuousOn.log (((continuous_const.mul
    (continuous_const.add (continuous_pow 2))).div_const 2).continuousOn)
    fun τ _ ↦ by nlinarith [sq_nonneg τ]
  have h2 : ContinuousOn (fun τ : ℝ ↦
      ((m : ℝ) - 1 + τ) / (m : ℝ) * Real.log (((m : ℝ) - 1 + τ) ^ 2)) (Icc (0 : ℝ) 1) :=
    (((continuous_const.add continuous_id).div_const (m : ℝ)).continuousOn).mul
      (ContinuousOn.log (((continuous_const.add continuous_id).pow 2).continuousOn)
        fun τ hτ ↦ pow_ne_zero 2 (by linarith [hτ.1]))
  have h3 : ContinuousOn (fun τ : ℝ ↦ 2 / (m : ℝ) * ((1 - τ) * Real.log (1 - τ)))
      (Icc (0 : ℝ) 1) := (continuous_const.mul
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).continuousOn
  exact (((h1.sub h2).sub h3).div_const (Real.log 2)).congr heq

/-- Strict monotonicity (decreasing) of `obtuseThresholdFn m` on `[0, 1]` (`main.tex:173-176`). -/
theorem strictAntiOn_obtuseThresholdFn {m : ℕ} (hm3 : 3 ≤ m) :
    StrictAntiOn (obtuseThresholdFn m) (Icc (0 : ℝ) 1) := by
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hanti_Ico : StrictAntiOn (obtuseThresholdFn m) (Ico (0 : ℝ) 1) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hlt
    have hB1 : 0 < 1 - τ₁ := sub_pos.2 hτ₁.2
    have hB2 : 0 < 1 - τ₂ := sub_pos.2 hτ₂.2
    have hr_ge : (m : ℝ) - 1 ≤ obtuseRTau m τ₁ := by
      rw [obtuseRTau, le_div_iff₀ hB1]; nlinarith [hτ₁.1]
    have hr_lt : obtuseRTau m τ₁ < obtuseRTau m τ₂ := by
      rw [obtuseRTau, obtuseRTau, div_lt_div_iff₀ hB1 hB2]; nlinarith
    nlinarith [strictAntiOn_obtuseNu1R hm3 hr_ge (hr_ge.trans hr_lt.le) hr_lt,
      obtuseThresholdFn_mul_log_two_eq hm3 hτ₁, obtuseThresholdFn_mul_log_two_eq hm3 hτ₂]
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  rcases lt_or_eq_of_le hτ₂.2 with hτ₂_lt | rfl
  · exact hanti_Ico ⟨hτ₁.1, hlt.trans hτ₂_lt⟩ ⟨hτ₂.1, hτ₂_lt⟩ hlt
  · let τm : ℝ := (τ₁ + 1) / 2
    have hτm_mem : τm ∈ Ico (0 : ℝ) 1 :=
      ⟨by dsimp [τm]; linarith [hτ₁.1], by dsimp [τm]; linarith⟩
    have h1 : obtuseThresholdFn m τm < obtuseThresholdFn m τ₁ :=
      hanti_Ico ⟨hτ₁.1, hlt⟩ hτm_mem (by dsimp [τm]; linarith)
    let u : ℕ → ℝ := fun n ↦ 1 - (1 - τm) / ((n : ℝ) + 2)
    have hu_mem : ∀ n : ℕ, u n ∈ Ico τm 1 := fun n ↦ by
      have hpos : 0 < (1 - τm) / ((n : ℝ) + 2) :=
        div_pos (by linarith [hτm_mem.2]) (by positivity)
      have hle : (1 - τm) / ((n : ℝ) + 2) ≤ 1 - τm :=
        div_le_self (by linarith [hτm_mem.2]) (by linarith [show (0 : ℝ) ≤ n by positivity])
      exact ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    have hu_tend : Tendsto u atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 - τm) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    have htend : Tendsto (fun n : ℕ ↦ obtuseThresholdFn m (u n)) atTop
        (𝓝 (obtuseThresholdFn m 1)) :=
      (continuousOn_obtuseThresholdFn hm3 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hu_tend,
          Eventually.of_forall fun n ↦ ⟨hτm_mem.1.trans (hu_mem n).1, (hu_mem n).2.le⟩⟩)
    have h2 : obtuseThresholdFn m 1 ≤ obtuseThresholdFn m τm :=
      le_of_tendsto htend (Eventually.of_forall fun n ↦ by
        rcases eq_or_lt_of_le (hu_mem n).1 with heq | hgt
        · rw [← heq]
        · exact (hanti_Ico hτm_mem ⟨hτm_mem.1.trans (hu_mem n).1, (hu_mem n).2⟩ hgt).le)
    exact lt_of_le_of_lt h2 h1

/-- Value of `obtuseThresholdFn m` at the right endpoint $\tau = 1$ (`obtuse.tex:259`). -/
theorem obtuseThresholdFn_one {m : ℕ} (hm3 : 3 ≤ m) : obtuseThresholdFn m 1 = -1 := by
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm0 : (0 : ℝ) < m := by linarith
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [obtuseThresholdFn_eq]
  simp only [one_pow, sub_self, zero_pow two_ne_zero, zero_div, Real.logb_zero, mul_zero,
    sub_zero]
  rw [show (m : ℝ) - 1 + 1 = (m : ℝ) by ring, div_self hm0.ne', one_mul,
    show (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 by ring, Real.logb, Real.logb,
    Real.log_div (pow_pos hm0 2).ne' two_ne_zero]
  field_simp [hlog2]; ring

/-- Positivity of `obtuseThresholdFn m` at $\tau = 0$ for $3 \le m \le 6$ (`main.tex:173-176`). -/
theorem obtuseThresholdFn_zero_pos {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) :
    0 < obtuseThresholdFn m 0 := by
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm0 : (0 : ℝ) < m := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmul : (m : ℝ) * obtuseThresholdFn m 0 * Real.log 2 =
      (m : ℝ) * Real.log ((m : ℝ) * ((m : ℝ) - 1) / 2) -
        2 * ((m : ℝ) - 1) * Real.log ((m : ℝ) - 1) := by
    rw [obtuseThresholdFn_eq]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, sub_zero, one_pow, Real.logb_one, mul_zero]
    rw [Real.logb, Real.logb, Real.log_pow]; push_cast; field_simp [hm0.ne', hlog2.ne']
  have hpos : 0 < (m : ℝ) * obtuseThresholdFn m 0 * Real.log 2 := by
    rw [hmul]; rcases (by omega : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6) with rfl | rfl | rfl | rfl
    · have h1 : 3 * Real.log 3 - 4 * Real.log 2 = Real.log (27 / 16) := by
        rw [Real.log_div (by norm_num) (by norm_num), show (27 : ℝ) = 3 ^ 3 by norm_num,
          show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Real.log_pow]; push_cast; ring
      norm_num; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 27 / 16)]
    · have h1 : 4 * Real.log 6 - 6 * Real.log 3 = 2 * Real.log (4 / 3) := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num),
          Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.log_pow]; push_cast; ring
      norm_num; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)]
    · have h1 : 5 * Real.log 10 - 8 * Real.log 4 = Real.log (3125 / 2048) := by
        rw [show (10 : ℝ) = 2 * 5 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.log_mul two_ne_zero (by norm_num), Real.log_pow,
          Real.log_div (by norm_num) (by norm_num), show (3125 : ℝ) = 5 ^ 5 by norm_num,
          show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow, Real.log_pow]; push_cast; ring
      norm_num; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3125 / 2048)]
    · have h1 : 6 * Real.log 15 - 10 * Real.log 5 = 2 * Real.log (27 / 25) := by
        rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num), show (27 : ℝ) = 3 ^ 3 by norm_num,
          show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow, Real.log_pow]; push_cast; ring
      norm_num; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 27 / 25)]
  nlinarith [mul_pos hm0 hlog2]

/-- Existence and uniqueness of the root $\tau_o(m) \in [0, 1]$ for $3 \le m \le 6$
(`main.tex:173-176`). -/
theorem existsUnique_obtuseThresholdFn_zero {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) :
    ∃! τ ∈ Icc (0 : ℝ) 1, obtuseThresholdFn m τ = 0 := by
  have h0 : 0 < obtuseThresholdFn m 0 := obtuseThresholdFn_zero_pos hm3 hm6
  have h1 : obtuseThresholdFn m 1 = -1 := obtuseThresholdFn_one hm3
  obtain ⟨τ, hτ, hz⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    (continuousOn_obtuseThresholdFn hm3)
    (show (0 : ℝ) ∈ Icc (obtuseThresholdFn m 1) (obtuseThresholdFn m 0) from
      ⟨by linarith, by linarith⟩)
  refine ⟨τ, ⟨hτ, hz⟩, fun τ' ⟨hτ', hz'⟩ ↦ ?_⟩
  rcases lt_trichotomy τ' τ with hlt | rfl | hgt
  · exact absurd (hz'.trans hz.symm) (strictAntiOn_obtuseThresholdFn hm3 hτ' hτ hlt).ne'
  · rfl
  · exact absurd (hz.trans hz'.symm) (strictAntiOn_obtuseThresholdFn hm3 hτ hτ' hgt).ne'

/-- For $3 \le m \le 6$, the root `obtuseTau m` lies in the open interval $(0, 1)$. -/
theorem obtuseTau_mem_Ioo {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) :
    obtuseTau m ∈ Ioo (0 : ℝ) 1 := by
  have hspec := Classical.epsilon_spec (existsUnique_obtuseThresholdFn_zero hm3 hm6).exists
  change obtuseTau m ∈ Icc (0 : ℝ) 1 ∧ obtuseThresholdFn m (obtuseTau m) = 0 at hspec
  have hne0 : obtuseTau m ≠ 0 := fun h ↦ by
    have := hspec.2; rw [h] at this; linarith [obtuseThresholdFn_zero_pos hm3 hm6]
  have hne1 : obtuseTau m ≠ 1 := fun h ↦ by
    have := hspec.2; rw [h, obtuseThresholdFn_one hm3] at this; norm_num at this
  exact ⟨lt_of_le_of_ne hspec.1.1 hne0.symm, lt_of_le_of_ne hspec.1.2 hne1⟩

/-- For $3 \le m \le 6$, `obtuseTau m` satisfies `obtuseThresholdFn m (obtuseTau m) = 0`. -/
theorem obtuseThresholdFn_obtuseTau {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) :
    obtuseThresholdFn m (obtuseTau m) = 0 :=
  (Classical.epsilon_spec (existsUnique_obtuseThresholdFn_zero hm3 hm6).exists).2

/-- Uniqueness characterization of `obtuseTau m` on $[0, 1]$ for $3 \le m \le 6$. -/
theorem eq_obtuseTau_of_zero {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hz : obtuseThresholdFn m τ = 0) : τ = obtuseTau m := by
  have hmem := obtuseTau_mem_Ioo hm3 hm6
  exact (existsUnique_obtuseThresholdFn_zero hm3 hm6).unique ⟨hτ, hz⟩
    ⟨⟨hmem.1.le, hmem.2.le⟩, obtuseThresholdFn_obtuseTau hm3 hm6⟩

/-- For $3 \le m \le 6$, `obtuseThresholdP m ∈ ((m - 1) / m, 1)` (`main.tex:179-181`). -/
theorem obtuseThresholdP_mem_Ioo {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) :
    obtuseThresholdP m ∈ Ioo (((m : ℝ) - 1) / m) 1 := by
  rw [obtuseThresholdP_eq]; exact obtusePTau_mem_Ioo hm3 (obtuseTau_mem_Ioo hm3 hm6)

/-- For $3 \le m \le 6$, $\tilde{\nu}_1(p(m)) = \ln 2$ (`obtuse.tex:259`). -/
theorem obtuseNu1_obtuseThresholdP {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) :
    obtuseNu1 m (obtuseThresholdP m) = Real.log 2 := by
  have hτ := obtuseTau_mem_Ioo hm3 hm6; have hp := obtuseThresholdP_mem_Ioo hm3 hm6
  have hr : Real.sqrt (obtuseThresholdP m) / Real.sqrt (qParam m (obtuseThresholdP m)) =
      obtuseRTau m (obtuseTau m) := by rw [obtuseThresholdP_eq]; exact rParam_obtusePTau hm3 hτ
  have heq := obtuseThresholdFn_mul_log_two_eq hm3 ⟨hτ.1.le, hτ.2⟩
  rw [obtuseThresholdFn_obtuseTau hm3 hm6, zero_mul, ← hr,
    ← obtuseNu1_eq_obtuseNu1R hm3 hp.1 hp.2] at heq; linarith

/-- For $3 \le m \le 6$, $\tilde{\mu}_1(p(m)) = -1$ (`main.tex:183`). -/
theorem obtuseMu1_obtuseThresholdP {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) :
    obtuseMu1 m (obtuseThresholdP m) = -1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hnu := obtuseNu1_obtuseThresholdP hm3 hm6; rw [obtuseNu1_eq] at hnu
  linarith [(mul_eq_zero.1 (show (-obtuseMu1 m (obtuseThresholdP m) - 1) * Real.log 2 = 0 by
    linarith)).resolve_right hlog2]

private lemma strictAntiOn_obtuseNu1 {m : ℕ} (hm : 3 ≤ m) :
    StrictAntiOn (obtuseNu1 m) (Ioo (((m : ℝ) - 1) / m) 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hq1 : 0 < qParam m p₁ := qParam_pos_of_lt hm hp₁.2
  have hq2 : 0 < qParam m p₂ := qParam_pos_of_lt hm hp₂.2
  have hp1_pos : 0 < p₁ := p_pos_of_gt hm hp₁.1
  have hp2_pos : 0 < p₂ := p_pos_of_gt hm hp₂.1
  have hq_lt : qParam m p₂ < qParam m p₁ := by
    rw [qParam_eq, qParam_eq]; exact div_lt_div_of_pos_right (sub_lt_sub_left hlt 1) (by linarith)
  let r₁ : ℝ := Real.sqrt p₁ / Real.sqrt (qParam m p₁)
  let r₂ : ℝ := Real.sqrt p₂ / Real.sqrt (qParam m p₂)
  have hr1_pos : 0 < r₁ := div_pos (Real.sqrt_pos.2 hp1_pos) (Real.sqrt_pos.2 hq1)
  have hr2_pos : 0 < r₂ := div_pos (Real.sqrt_pos.2 hp2_pos) (Real.sqrt_pos.2 hq2)
  have hr_sq_lt : r₁ ^ 2 < r₂ ^ 2 := by
    dsimp [r₁, r₂]; rw [div_pow, div_pow, Real.sq_sqrt hp1_pos.le, Real.sq_sqrt hq1.le,
      Real.sq_sqrt hp2_pos.le, Real.sq_sqrt hq2.le, div_lt_div_iff₀ hq1 hq2]; nlinarith
  obtain ⟨hr1_gt, _, _⟩ := rParam_gt_sub_one hm hp₁.1 hp₁.2
  obtain ⟨hr2_gt, _, _⟩ := rParam_gt_sub_one hm hp₂.1 hp₂.2
  rw [obtuseNu1_eq_obtuseNu1R hm hp₁.1 hp₁.2, obtuseNu1_eq_obtuseNu1R hm hp₂.1 hp₂.2]
  exact strictAntiOn_obtuseNu1R hm hr1_gt.le hr2_gt.le (by nlinarith)

/-- For $3 \le m \le 6$ and $p \in (p(m), 1)$, $\tilde{\nu}_1(p) < \ln 2$ (`obtuse.tex:259`). -/
theorem obtuseNu1_lt_log_two_of_gt_thresholdP {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) {p : ℝ}
    (hp_gt : obtuseThresholdP m < p) (hp1 : p < 1) : obtuseNu1 m p < Real.log 2 := by
  have hp_mem := obtuseThresholdP_mem_Ioo hm3 hm6; rw [← obtuseNu1_obtuseThresholdP hm3 hm6]
  exact strictAntiOn_obtuseNu1 hm3 hp_mem ⟨hp_mem.1.trans hp_gt, hp1⟩ hp_gt

/-- For $3 \le m \le 6$ and $p \in [p(m), 1)$, $\tilde{\nu}_1(p) \le \ln 2$ (`obtuse.tex:259`). -/
theorem obtuseNu1_le_log_two_of_ge_thresholdP {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) {p : ℝ}
    (hp_ge : obtuseThresholdP m ≤ p) (hp1 : p < 1) : obtuseNu1 m p ≤ Real.log 2 := by
  rcases eq_or_lt_of_le hp_ge with rfl | hgt
  · exact (obtuseNu1_obtuseThresholdP hm3 hm6).le
  · exact (obtuseNu1_lt_log_two_of_gt_thresholdP hm3 hm6 hgt hp1).le

/-- Closed form for $\tilde{\mu}_0(p(m))$ in Eq. (67) (`main.tex:183`) for $3 \le m \le 6$. -/
theorem obtuseMu0_obtuseThresholdP {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) :
    obtuseMu0 m (obtuseThresholdP m) =
      ((obtuseTau m)⁻¹ - 1) / (m : ℝ) *
        Real.logb 2 (2 * (obtuseTau m - 1) ^ 2 /
          ((m : ℝ) * ((m : ℝ) - 1 + (obtuseTau m) ^ 2))) := by
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm0 : (0 : ℝ) < m := by linarith
  have hτ := obtuseTau_mem_Ioo hm3 hm6; have hp := obtuseThresholdP_mem_Ioo hm3 hm6
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  set τ := obtuseTau m
  have hA : 0 < (m : ℝ) - 1 + τ := by linarith [hτ.1]
  have hB : 0 < 1 - τ := sub_pos.2 hτ.2
  have hC : 0 < (m : ℝ) - 1 + τ ^ 2 := by nlinarith [sq_nonneg τ]
  have hr : Real.sqrt (obtuseThresholdP m) / Real.sqrt (qParam m (obtuseThresholdP m)) =
      obtuseRTau m τ := by rw [obtuseThresholdP_eq]; exact rParam_obtusePTau hm3 hτ
  have hnu0_slope : obtuseNu0 m (obtuseThresholdP m) = -obtuseSlope m (obtuseRTau m τ) := by
    rw [← hr]; exact obtuseNu0_mul_eq_neg_slope hm3 hp.1 hp.2
  have hthr := obtuseThresholdFn_obtuseTau hm3 hm6
  rw [obtuseThresholdFn_eq, Real.logb, Real.logb, Real.logb] at hthr
  have hmul := congr_arg (· * Real.log 2) hthr; field_simp [hlog2, hm0.ne'] at hmul
  have hlog_elim : ((m : ℝ) - 1 + τ) / (m : ℝ) * Real.log (((m : ℝ) - 1 + τ) ^ 2) =
      Real.log ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2) / 2) -
        (1 - τ) / (m : ℝ) * Real.log ((1 - τ) ^ 2) := by field_simp [hm0.ne']; linarith
  have hr_sub : obtuseRTau m τ - (m : ℝ) + 1 = (m : ℝ) * τ / (1 - τ) := by
    rw [obtuseRTau]; field_simp [hB.ne']; ring
  have hr_add : obtuseRTau m τ + 1 = (m : ℝ) / (1 - τ) := by
    rw [obtuseRTau]; field_simp [hB.ne']; ring
  have hlog_rtau : Real.log (obtuseRTau m τ) =
      (Real.log (((m : ℝ) - 1 + τ) ^ 2) - Real.log ((1 - τ) ^ 2)) / 2 := by
    rw [obtuseRTau, Real.log_div hA.ne' hB.ne', Real.log_pow, Real.log_pow]; push_cast; ring
  have hnu0_simpl : obtuseNu0 m (obtuseThresholdP m) =
      (τ⁻¹ - 1) / (m : ℝ) *
        (((m : ℝ) - 1 + τ) / (m : ℝ) * Real.log (((m : ℝ) - 1 + τ) ^ 2) -
          ((m : ℝ) - 1 + τ) / (m : ℝ) * Real.log ((1 - τ) ^ 2)) := by
    rw [hnu0_slope, obtuseSlope, hr_sub, hr_add, hlog_rtau, obtuseRTau]
    field_simp [hB.ne', hm0.ne', hτ.1.ne']
  rw [hlog_elim] at hnu0_simpl
  have hcomb : Real.log ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2) / 2) -
      (1 - τ) / (m : ℝ) * Real.log ((1 - τ) ^ 2) -
      ((m : ℝ) - 1 + τ) / (m : ℝ) * Real.log ((1 - τ) ^ 2) =
      -Real.log (2 * (τ - 1) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2))) := by
    rw [show (τ - 1) ^ 2 = (1 - τ) ^ 2 by ring,
      Real.log_div (mul_pos two_pos (sq_pos_of_pos hB)).ne' (mul_pos hm0 hC).ne',
      Real.log_mul two_ne_zero (sq_pos_of_pos hB).ne',
      Real.log_div (mul_pos hm0 hC).ne' two_ne_zero]; field_simp [hm0.ne']; ring
  rw [hcomb] at hnu0_simpl
  have hnu0_def : obtuseNu0 m (obtuseThresholdP m) =
      -obtuseMu0 m (obtuseThresholdP m) * Real.log 2 := obtuseNu0_eq _ _
  have hgoal : obtuseMu0 m (obtuseThresholdP m) * Real.log 2 =
      (τ⁻¹ - 1) / (m : ℝ) *
        Real.log (2 * (τ - 1) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2))) := by linarith
  rw [Real.logb]; field_simp [hlog2] at hgoal ⊢; exact hgoal

private def obtuseGapFn (x : ℝ) : ℝ :=
  Real.log 2 - Real.log x + (x - 2) / x * Real.log (x - 1)

private def obtuseGapNum (x : ℝ) : ℝ := 2 * (x - 1) * Real.log (x - 1) - x

private lemma hasDerivAt_obtuseGapNum {x : ℝ} (hx : 1 < x) :
    HasDerivAt obtuseGapNum (2 * Real.log (x - 1) + 1) x := by
  have hx1 : 0 < x - 1 := sub_pos.2 hx
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (t - 1)) 2 x := by
    convert ((hasDerivAt_id' x).sub_const 1).const_mul 2 using 1; ring
  change HasDerivAt (fun t : ℝ ↦ 2 * (t - 1) * Real.log (t - 1) - t) _ x
  convert (hlin.fun_mul (((hasDerivAt_id' x).sub_const 1).log hx1.ne')).fun_sub
    (hasDerivAt_id' x) using 1; field_simp [hx1.ne']; ring

private lemma hasDerivAt_obtuseGapFn {x : ℝ} (hx : 1 < x) :
    HasDerivAt obtuseGapFn (obtuseGapNum x / (x ^ 2 * (x - 1))) x := by
  have hx1 : 0 < x - 1 := sub_pos.2 hx; have hx0 : 0 < x := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log 2 - Real.log t) (-x⁻¹) x := by
    simpa using (Real.hasDerivAt_log hx0.ne').const_sub (Real.log 2)
  have hq : HasDerivAt (fun t : ℝ ↦ (t - 2) / t) (2 / x ^ 2) x := by
    convert ((hasDerivAt_id' x).sub_const 2).fun_div (hasDerivAt_id' x) hx0.ne' using 1
    field_simp [hx0.ne']; ring
  change HasDerivAt (fun t : ℝ ↦ Real.log 2 - Real.log t + (t - 2) / t * Real.log (t - 1)) _ x
  convert h1.fun_add (hq.fun_mul (((hasDerivAt_id' x).sub_const 1).log hx1.ne')) using 1
  rw [obtuseGapNum]; field_simp [hx0.ne', hx1.ne']; ring

/-- For $m \ge 7$ and $p \in ((m - 1) / m, 1)$, $\tilde{\nu}_1(p) < \ln 2$
(`obtuse.tex:260-267`). -/
theorem obtuseNu1_lt_log_two_of_ge_seven {m : ℕ} (hm7 : 7 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) : obtuseNu1 m p < Real.log 2 := by
  have hm3 : 3 ≤ m := by omega
  have hm7' : (7 : ℝ) ≤ m := by exact_mod_cast hm7
  have hnum_pos : ∀ x : ℝ, 7 ≤ x → 0 < obtuseGapNum x := by
    have hmono : StrictMonoOn obtuseGapNum (Ici (7 : ℝ)) :=
      strictMonoOn_of_deriv_pos (convex_Ici _)
        (fun x hx ↦ (hasDerivAt_obtuseGapNum (by linarith [mem_Ici.1 hx])).continuousAt
          |>.continuousWithinAt)
        fun x hx ↦ by
          rw [interior_Ici] at hx; rw [(hasDerivAt_obtuseGapNum (by linarith [hx.out])).deriv]
          linarith [Real.log_pos (by linarith [hx.out] : 1 < x - 1)]
    have h7 : 0 < obtuseGapNum 7 := by
      rw [obtuseGapNum, show (7 : ℝ) - 1 = 6 by norm_num]
      linarith [(Real.lt_log_iff_exp_lt (by norm_num)).2
        (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 6)]
    intro x hx; rcases eq_or_lt_of_le hx with rfl | hgt
    · exact h7
    · exact h7.trans (hmono le_rfl hgt.le hgt)
  have hgap_pos : 0 < obtuseGapFn (m : ℝ) := by
    have hmono : StrictMonoOn obtuseGapFn (Ici (7 : ℝ)) :=
      strictMonoOn_of_deriv_pos (convex_Ici _)
        (fun x hx ↦ (hasDerivAt_obtuseGapFn (by linarith [mem_Ici.1 hx])).continuousAt
          |>.continuousWithinAt)
        fun x hx ↦ by
          rw [interior_Ici] at hx; rw [(hasDerivAt_obtuseGapFn (by linarith [hx.out])).deriv]
          exact div_pos (hnum_pos x hx.out.le)
            (mul_pos (sq_pos_of_pos (by linarith [hx.out])) (by linarith [hx.out]))
    have h7 : 0 < obtuseGapFn 7 := by
      have hmul : 7 * obtuseGapFn 7 = Real.log (995328 / 823543) := by
        rw [obtuseGapFn, Real.log_div (by norm_num) (by norm_num),
          show (995328 : ℝ) = 2 ^ 7 * 6 ^ 5 by norm_num,
          show (823543 : ℝ) = 7 ^ 7 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; norm_num; ring
      linarith [show 0 < 7 * obtuseGapFn 7 from hmul ▸ Real.log_pos (by norm_num)]
    rcases eq_or_lt_of_le hm7' with heq | hgt
    · rw [← heq]; exact h7
    · exact h7.trans (hmono le_rfl hgt.le hgt)
  obtain ⟨hr_gt, _, _⟩ := rParam_gt_sub_one hm3 hpm hp1
  have hnu1_lt : obtuseNu1 m p < obtuseNu1R m ((m : ℝ) - 1) := by
    rw [obtuseNu1_eq_obtuseNu1R hm3 hpm hp1]
    exact strictAntiOn_obtuseNu1R hm3 le_rfl hr_gt.le hr_gt
  have hsub1 : obtuseNu1R m ((m : ℝ) - 1) = Real.log 2 - obtuseGapFn (m : ℝ) := by
    have hm0 : (0 : ℝ) < m := by linarith
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    rw [obtuseNu1R, obtuseGapFn,
      show ((m : ℝ) - 1) ^ 2 + (m : ℝ) - 1 = (m : ℝ) * ((m : ℝ) - 1) by ring,
      show ((m : ℝ) - 1 + 1 : ℝ) = (m : ℝ) by ring, Real.log_mul hm0.ne' hm1.ne']
    field_simp [hm0.ne']; ring
  linarith

end Threshold

/-! ### Part 3: Real-Sphere & Complex-Sphere Theorem 3 -/

section TheoremThree

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_obtuseObj (ν₀ : ℝ) (m : ℕ) : Continuous (obtuseObj ν₀ (m := m)) := by
  have heq : obtuseObj ν₀ (m := m) = fun x ↦
      -(∑ j : Fin m, (x.ofLp j) ^ 2 * Real.log ((x.ofLp j) ^ 2)) +
        ν₀ * (∑ j : Fin m, x.ofLp j) ^ 2 := by
    ext x; rw [obtuseObj_eq, realCoordEntropy_eq, realCoordSum_eq]
  rw [heq]
  exact (continuous_sum_finset Finset.univ fun j _ ↦
    Real.continuous_mul_log.comp ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).pow 2)).neg.add
    (continuous_const.mul ((continuous_sum_finset Finset.univ fun j _ ↦
      PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).pow 2))

/-- Real-sphere Theorem 3 (`obtuse.tex:15, 249-270`): for $m \ge 3$, $p \in ((m - 1)/m, 1)$, and
$\tilde{\nu}_1(p) \le \ln 2$, every $x \in \mathbb{S}^{m-1}$ satisfies
`obtuseNu1 m p ≤ obtuseObj (obtuseNu0 m p) x`, with equality characterization. -/
theorem obtuse_real_ineq_of_nu1_le_log_two {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1)
    (hnu1 : obtuseNu1 m p ≤ Real.log 2) {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) :
    obtuseNu1 m p ≤ obtuseObj (obtuseNu0 m p) x ∧
      (obtuseObj (obtuseNu0 m p) x = obtuseNu1 m p ↔
        IsUpToPermNeg x (obtuseModelVec m (by omega) p) ∨
          (obtuseNu1 m p = Real.log 2 ∧ IsUpToPermNeg x (pairDiffVec m (by omega)))) := by
  have hν₀ : 0 < obtuseNu0 m p := obtuseNu0_pos hm hpm hp1
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1).Nonempty :=
    ⟨pairDiffVec m (by omega), mem_sphere_zero_iff_norm.2 (norm_pairDiffVec m (by omega))⟩
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1
    ).exists_isMinOn hne (continuous_obtuseObj (obtuseNu0 m p) m).continuousOn
  have hxstar_norm : ‖xstar‖ = 1 := mem_sphere_zero_iff_norm.1 hxstar_mem
  have hxstar_min' : ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ = 1 →
      obtuseObj (obtuseNu0 m p) xstar ≤ obtuseObj (obtuseNu0 m p) w := fun w hw ↦
    hxstar_min (mem_sphere_zero_iff_norm.2 hw)
  have hstar_ge : obtuseNu1 m p ≤ obtuseObj (obtuseNu0 m p) xstar := by
    by_cases hzero : ∃ k : Fin m, xstar.ofLp k = 0
    · obtain ⟨_, hval⟩ := obtuse_zero_coord_minimizer hm hν₀.ne' hxstar_norm hzero hxstar_min'
      linarith
    · push Not at hzero
      exact (obtuse_two_value_bound hm hpm hp1 hxstar_norm hzero
        (eventually_nhdsWithin_of_forall fun w hw ↦ hxstar_min' w hw)).1
  refine ⟨hstar_ge.trans (hxstar_min' x hx), ⟨fun heq ↦ ?_, fun hor ↦ ?_⟩⟩
  · have hx_min : ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ = 1 →
        obtuseObj (obtuseNu0 m p) x ≤ obtuseObj (obtuseNu0 m p) w := fun w hw ↦ by
      rw [heq]; exact hstar_ge.trans (hxstar_min' w hw)
    by_cases hzero : ∃ k : Fin m, x.ofLp k = 0
    · obtain ⟨hperm, hval⟩ := obtuse_zero_coord_minimizer hm hν₀.ne' hx hzero hx_min
      exact Or.inr ⟨heq.symm.trans hval, hperm⟩
    · push Not at hzero
      exact Or.inl ((obtuse_two_value_bound hm hpm hp1 hx hzero
        (eventually_nhdsWithin_of_forall fun w hw ↦ hx_min w hw)).2.1 heq)
  · rcases hor with hmodel | ⟨hlog, hpair⟩
    · rw [hmodel.obtuseObj_eq (obtuseNu0 m p)]; exact obtuseObj_obtuseModelVec hm hpm hp1
    · rw [hpair.obtuseObj_eq (obtuseNu0 m p), obtuseObj_eq, realCoordEntropy_pairDiffVec,
        realCoordSum_pairDiffVec, zero_pow two_ne_zero, mul_zero, add_zero, hlog]

private lemma sum_sq_of_norm_eq_one_complex {m : ℕ} {z : EuclideanSpace ℂ (Fin m)}
    (hz : ‖z‖ = 1) : ∑ j : Fin m, ‖z.ofLp j‖ ^ 2 = 1 := by
  have h1 : Real.sqrt (∑ j : Fin m, ‖z.ofLp j‖ ^ 2) ^ 2 = 1 ^ 2 := by
    rw [← EuclideanSpace.norm_eq, hz]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1; simpa using h1

private lemma re_quad_obtuse_eval {m : ℕ} (μ₀ μ₁ : ℝ) {z : EuclideanSpace ℂ (Fin m)}
    (hz : ‖z‖ = 1) :
    let Λ : Matrix (Fin m) (Fin m) ℝ := fun j k ↦ (if j = k then -μ₁ else 0) + μ₀;
    Complex.re (∑ j : Fin m, ∑ k : Fin m, (Λ j k : ℂ) * star (z.ofLp j) * z.ofLp k) =
      -μ₁ + μ₀ * ‖complexCoordSum z‖ ^ 2 := by
  dsimp only
  have hterm : ∀ j k : Fin m,
      (((if j = k then -μ₁ else 0) + μ₀ : ℝ) : ℂ) * star (z.ofLp j) * z.ofLp k =
        (if j = k then (-μ₁ : ℂ) * star (z.ofLp j) * z.ofLp k else 0) +
          (μ₀ : ℂ) * star (z.ofLp j) * z.ofLp k := fun j k ↦ by
    by_cases hjk : j = k
    · simp only [hjk, ↓reduceIte]; push_cast; ring
    · simp only [hjk, ↓reduceIte, zero_add]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdiag : (∑ j : Fin m, ∑ k : Fin m,
      if j = k then (-μ₁ : ℂ) * star (z.ofLp j) * z.ofLp k else 0) = (-μ₁ : ℂ) := by
    have hinner : ∀ j : Fin m,
        (∑ k : Fin m, if j = k then (-μ₁ : ℂ) * star (z.ofLp j) * z.ofLp k else 0) =
          (-μ₁ : ℂ) * ((‖z.ofLp j‖ ^ 2 : ℝ) : ℂ) := fun j ↦ by
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, mul_assoc, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
      · intro k _ hkj; simp [hkj.symm]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    simp_rw [hinner, ← Finset.mul_sum, ← Complex.ofReal_sum, sum_sq_of_norm_eq_one_complex hz,
      Complex.ofReal_one, mul_one]
  have hoff : (∑ j : Fin m, ∑ k : Fin m, (μ₀ : ℂ) * star (z.ofLp j) * z.ofLp k) =
      ((μ₀ * ‖complexCoordSum z‖ ^ 2 : ℝ) : ℂ) := by
    have hmul : (∑ j : Fin m, ∑ k : Fin m, (μ₀ : ℂ) * star (z.ofLp j) * z.ofLp k) =
        (μ₀ : ℂ) * (star (complexCoordSum z) * complexCoordSum z) := by
      simp only [complexCoordSum_eq, star_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, RCLike.star_def, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hdiag, hoff, ← Complex.ofReal_neg, ← Complex.ofReal_add, Complex.ofReal_re]

private lemma real_quad_obtuse_eval {m : ℕ} (μ₀ μ₁ : ℝ) {x : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ = 1) :
    let Λ : Matrix (Fin m) (Fin m) ℝ := fun j k ↦ (if j = k then -μ₁ else 0) + μ₀;
    (∑ j : Fin m, ∑ k : Fin m, Λ j k * x.ofLp j * x.ofLp k) =
      -μ₁ + μ₀ * (realCoordSum x) ^ 2 := by
  dsimp only
  have hterm : ∀ j k : Fin m, ((if j = k then -μ₁ else 0) + μ₀) * x.ofLp j * x.ofLp k =
      (if j = k then -μ₁ * x.ofLp j * x.ofLp k else 0) + μ₀ * x.ofLp j * x.ofLp k :=
    fun j k ↦ by split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdiag : (∑ j : Fin m, ∑ k : Fin m,
      if j = k then -μ₁ * x.ofLp j * x.ofLp k else 0) = -μ₁ := by
    have hinner : ∀ j : Fin m, (∑ k : Fin m, if j = k then -μ₁ * x.ofLp j * x.ofLp k else 0) =
        -μ₁ * (x.ofLp j) ^ 2 := fun j ↦ by
      rw [Finset.sum_eq_single j]
      · simp [sq, mul_assoc]
      · intro k _ hkj; simp [hkj.symm]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    simp_rw [hinner, ← Finset.mul_sum, sum_sq_of_norm_eq_one_real hx, mul_one]
  have hoff : (∑ j : Fin m, ∑ k : Fin m, μ₀ * x.ofLp j * x.ofLp k) =
      μ₀ * (realCoordSum x) ^ 2 := by
    simp only [realCoordSum_eq, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiag, hoff]

private lemma same_sign_of_sq_eq_obtuseModelVec {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) {u v : EuclideanSpace ℝ (Fin m)}
    (hu : IsUpToPermNeg u (obtuseModelVec m (by omega) p))
    (hv : IsUpToPermNeg v (obtuseModelVec m (by omega) p))
    (hsq : ∀ j : Fin m, (u.ofLp j) ^ 2 = (v.ofLp j) ^ 2) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ j : Fin m, v.ofLp j = s * u.ofLp j := by
  have hp0 : 0 < p := p_pos_of_gt hm hpm
  have hqp : qParam m p < p := qParam_lt_p_of_gt hm hpm hp1
  have hq0 : 0 < qParam m p := qParam_pos_of_lt hm hp1
  obtain ⟨σ₁, s₁, hs₁, hu_eq⟩ := isUpToPermNeg_iff.1 hu
  obtain ⟨σ₂, s₂, hs₂, hv_eq⟩ := isUpToPermNeg_iff.1 hv
  have hs₁2 : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs₂2 : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  let i₀ : Fin m := σ₁.symm ⟨m - 1, by omega⟩
  have hσ₂_i₀ : σ₂ i₀ = ⟨m - 1, by omega⟩ := by
    by_contra hne
    have hval_u : (u.ofLp i₀) ^ 2 = p := by
      rw [hu_eq i₀, Equiv.apply_symm_apply, obtuseModelVec_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_pow, hs₁2, one_mul, Real.sq_sqrt hp0.le]
    have hval_v : (v.ofLp i₀) ^ 2 = qParam m p := by
      rw [hv_eq i₀, obtuseModelVec_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) hne), mul_pow, hs₂2, one_mul, neg_sq,
        Real.sq_sqrt hq0.le]
    linarith [hsq i₀]
  refine ⟨s₁ * s₂, by rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp,
    fun j ↦ ?_⟩
  by_cases hj : j = i₀
  · subst hj; rw [hu_eq i₀, hv_eq i₀, Equiv.apply_symm_apply, hσ₂_i₀, obtuseModelVec_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    linear_combination -(s₂ * Real.sqrt p) * hs₁2
  · have h1 : σ₁ j ≠ ⟨m - 1, by omega⟩ := fun h ↦ hj ((Equiv.symm_apply_eq σ₁).2 h.symm).symm
    have h2 : σ₂ j ≠ ⟨m - 1, by omega⟩ := fun h ↦ hj (σ₂.injective (h.trans hσ₂_i₀.symm))
    rw [hu_eq j, hv_eq j, obtuseModelVec_apply, obtuseModelVec_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) h2)]
    linear_combination (s₂ * Real.sqrt (qParam m p)) * hs₁2

private lemma same_sign_of_sq_eq_pairDiffVec {m : ℕ} (hm : 3 ≤ m)
    {u v : EuclideanSpace ℝ (Fin m)}
    (hu : IsUpToPermNeg u (pairDiffVec m (by omega)))
    (hv : IsUpToPermNeg v (pairDiffVec m (by omega)))
    (hsq : ∀ j : Fin m, (u.ofLp j) ^ 2 = (v.ofLp j) ^ 2) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ j : Fin m, v.ofLp j = s * u.ofLp j := by
  obtain ⟨σ₁, s₁, _, hu_eq⟩ := isUpToPermNeg_iff.1 hu
  let i₀ : Fin m := σ₁.symm ⟨0, by omega⟩
  let i₁ : Fin m := σ₁.symm ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have := congr_arg (fun j ↦ (σ₁ j).1) h
    simp only [i₀, i₁, Equiv.apply_symm_apply] at this; omega
  have hu_rest : ∀ j : Fin m, j ≠ i₀ → j ≠ i₁ → u.ofLp j = 0 := fun j hj0 hj1 ↦ by
    have hσ0 : (σ₁ j).1 ≠ 0 := fun h ↦ hj0 ((Equiv.symm_apply_eq σ₁).2 (Fin.ext h.symm)).symm
    have hσ1 : (σ₁ j).1 ≠ 1 := fun h ↦ hj1 ((Equiv.symm_apply_eq σ₁).2 (Fin.ext h.symm)).symm
    rw [hu_eq j, pairDiffVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hσ0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hσ1), mul_zero]
  have hv_rest : ∀ j : Fin m, j ≠ i₀ → j ≠ i₁ → v.ofLp j = 0 := fun j hj0 hj1 ↦ by
    have h0 := hsq j; rw [hu_rest j hj0 hj1, zero_pow two_ne_zero] at h0
    exact sq_eq_zero_iff.mp h0.symm
  have sum_two : ∀ {w : EuclideanSpace ℝ (Fin m)}, IsUpToPermNeg w (pairDiffVec m (by omega)) →
      (∀ j : Fin m, j ≠ i₀ → j ≠ i₁ → w.ofLp j = 0) → w.ofLp i₀ + w.ofLp i₁ = 0 := by
    intro w hw hw_rest
    have hsum_sq := hw.sq_realCoordSum_eq
    rw [realCoordSum_pairDiffVec, zero_pow two_ne_zero, sq_eq_zero_iff] at hsum_sq
    rw [realCoordSum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i₁⟩)] at hsum_sq
    have hzero : ∑ j ∈ (Finset.univ.erase i₀).erase i₁, w.ofLp j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hw_rest j
        (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1 (Finset.mem_erase.1 hj).1
    linarith
  have hu_sum : u.ofLp i₀ + u.ofLp i₁ = 0 := sum_two hu hu_rest
  have hv_sum : v.ofLp i₀ + v.ofLp i₁ = 0 := sum_two hv hv_rest
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hsq i₀).symm with hv0 | hv0
  · refine ⟨1, Or.inl rfl, fun j ↦ ?_⟩; rw [one_mul]
    by_cases hj0 : j = i₀; · rw [hj0, hv0]
    · by_cases hj1 : j = i₁; · rw [hj1]; linarith
      · rw [hu_rest j hj0 hj1, hv_rest j hj0 hj1]
  · refine ⟨-1, Or.inr rfl, fun j ↦ ?_⟩
    by_cases hj0 : j = i₀; · rw [hj0, hv0]; ring
    · by_cases hj1 : j = i₁; · rw [hj1]; linarith
      · rw [hu_rest j hj0 hj1, hv_rest j hj0 hj1, mul_zero]

private lemma isUpToPermPhase_of_real_im_scaled {m : ℕ} {z : EuclideanSpace ℂ (Fin m)}
    (hz : ‖z‖ = 1) {u v : EuclideanSpace ℝ (Fin m)}
    (hre : ‖complexReVec z‖ ≠ 0) (him : ‖complexImVec z‖ ≠ 0)
    (hu : u = ‖complexReVec z‖⁻¹ • complexReVec z)
    (hv : v = ‖complexImVec z‖⁻¹ • complexImVec z)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hsv : ∀ j : Fin m, v.ofLp j = s * u.ofLp j) :
    IsUpToPermPhase z u := by
  let ω : ℂ := (‖complexReVec z‖ : ℂ) + ((s * ‖complexImVec z‖ : ℝ) : ℂ) * Complex.I
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hω : ‖ω‖ = 1 := by
    have hsq : ‖ω‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [ω]
      calc (Complex.re ((‖complexReVec z‖ : ℂ) + ((s * ‖complexImVec z‖ : ℝ) : ℂ) * Complex.I))
              * (Complex.re ((‖complexReVec z‖ : ℂ) +
                ((s * ‖complexImVec z‖ : ℝ) : ℂ) * Complex.I)) +
            (Complex.im ((‖complexReVec z‖ : ℂ) + ((s * ‖complexImVec z‖ : ℝ) : ℂ) * Complex.I))
              * (Complex.im ((‖complexReVec z‖ : ℂ) +
                ((s * ‖complexImVec z‖ : ℝ) : ℂ) * Complex.I))
          = ‖complexReVec z‖ ^ 2 + s ^ 2 * ‖complexImVec z‖ ^ 2 := by simp; ring
        _ = ‖complexReVec z‖ ^ 2 + ‖complexImVec z‖ ^ 2 := by rw [hs2, one_mul]
        _ = 1 := by simpa [hz] using norm_sq_complexReVec_add_complexImVec z
    nlinarith [norm_nonneg ω]
  refine isUpToPermPhase_iff.2 ⟨Equiv.refl _, ω, hω, fun j ↦ ?_⟩
  have hux : (complexReVec z).ofLp j = ‖complexReVec z‖ * u.ofLp j := by
    rw [hu, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hre, one_mul]
  have hvy : (complexImVec z).ofLp j = ‖complexImVec z‖ * v.ofLp j := by
    rw [hv, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ him, one_mul]
  apply Complex.ext
  · rw [← complexReVec_apply, hux]; simp [ω]
  · rw [← complexImVec_apply, hvy, hsv j]; simp [ω]; ring

private lemma obtuse_complex_eq_of_isUpToPermPhase_real {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) (hnu1 : obtuseNu1 m p ≤ Real.log 2)
    {z : EuclideanSpace ℂ (Fin m)} {w : EuclideanSpace ℝ (Fin m)}
    (hw : ‖w‖ = 1) (hzw : IsUpToPermPhase z w)
    (heq : complexCoordEntropyLog2 z = obtuseMu0 m p * ‖complexCoordSum z‖ ^ 2 - obtuseMu1 m p) :
    IsUpToPermPhase z (obtuseModelVec m (by omega) p) ∨
      (obtuseNu1 m p = Real.log 2 ∧ IsUpToPermPhase z (pairDiffVec m (by omega))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [hzw.complexCoordEntropyLog2_eq, hzw.norm_complexCoordSum_sq_eq] at heq
  have hmul := congr_arg (· * Real.log 2) heq; rw [div_mul_cancel₀ _ hlog2.ne'] at hmul
  have hw_obj : obtuseObj (obtuseNu0 m p) w = obtuseNu1 m p := by
    rw [obtuseObj_eq, obtuseNu0_eq, obtuseNu1_eq]; linarith
  rcases (obtuse_real_ineq_of_nu1_le_log_two hm hpm hp1 hnu1 hw).2.1 hw_obj with
    hm_w | ⟨hlog, hp_w⟩
  · exact Or.inl (hzw.of_isUpToPermNeg hm_w)
  · exact Or.inr ⟨hlog, hzw.of_isUpToPermNeg hp_w⟩

private lemma real_sum_logb_eq_neg_div {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) :
    (∑ j : Fin m, (w.ofLp j) ^ 2 * Real.logb 2 ((w.ofLp j) ^ 2)) =
      -(realCoordEntropy w / Real.log 2) := by
  rw [realCoordEntropy_eq, neg_div, neg_neg, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.logb, mul_div_assoc]

private theorem obtuse_complex_ineq_of_nu1_le_log_two {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) (hnu1 : obtuseNu1 m p ≤ Real.log 2)
    (z : EuclideanSpace ℂ (Fin m)) (hz : ‖z‖ = 1) :
    obtuseMu0 m p * ‖complexCoordSum z‖ ^ 2 - obtuseMu1 m p ≤ complexCoordEntropyLog2 z ∧
      (complexCoordEntropyLog2 z = obtuseMu0 m p * ‖complexCoordSum z‖ ^ 2 - obtuseMu1 m p ↔
        IsUpToPermPhase z (obtuseModelVec m (by omega) p) ∨
          (obtuseNu1 m p = Real.log 2 ∧ IsUpToPermPhase z (pairDiffVec m (by omega)))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Λ : Matrix (Fin m) (Fin m) ℝ :=
    fun j k ↦ (if j = k then -obtuseMu1 m p else 0) + obtuseMu0 m p
  have hR : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ = 1 →
      (∑ j : Fin m, (x.ofLp j) ^ 2 * Real.logb 2 ((x.ofLp j) ^ 2)) +
        (∑ j : Fin m, ∑ k : Fin m, Λ j k * x.ofLp j * x.ofLp k) ≤ 0 := fun x hx ↦ by
    rw [real_quad_obtuse_eval (obtuseMu0 m p) (obtuseMu1 m p) hx, real_sum_logb_eq_neg_div x]
    have hreal := (obtuse_real_ineq_of_nu1_le_log_two hm hpm hp1 hnu1 hx).1
    rw [obtuseObj_eq, obtuseNu0_eq, obtuseNu1_eq] at hreal
    have hdiv := div_nonpos_of_nonpos_of_nonneg (show -realCoordEntropy x +
      (-obtuseMu1 m p + obtuseMu0 m p * (realCoordSum x) ^ 2) * Real.log 2 ≤ 0 by linarith)
      hlog2.le
    rwa [add_div, neg_div, mul_div_cancel_right₀ _ hlog2.ne'] at hdiv
  have hC := complex_to_real_entropy_quad Λ hR z hz
  rw [re_quad_obtuse_eval (obtuseMu0 m p) (obtuseMu1 m p) hz] at hC
  have hent_z : (∑ j : Fin m, ‖z.ofLp j‖ ^ 2 * Real.logb 2 (‖z.ofLp j‖ ^ 2)) =
      -complexCoordEntropyLog2 z := by rw [complexCoordEntropyLog2_eq, neg_neg]
  rw [hent_z] at hC
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hor ↦ ?_⟩⟩
  · have heq_quad : (∑ j : Fin m, ‖z.ofLp j‖ ^ 2 * Real.logb 2 (‖z.ofLp j‖ ^ 2)) +
        Complex.re (∑ j : Fin m, ∑ k : Fin m, (Λ j k : ℂ) * star (z.ofLp j) * z.ofLp k) = 0 := by
      rw [re_quad_obtuse_eval (obtuseMu0 m p) (obtuseMu1 m p) hz, hent_z]; linarith
    by_cases him0 : complexImVec z = 0
    · let u : EuclideanSpace ℝ (Fin m) := complexReVec z
      have hu_norm : ‖u‖ = 1 := by
        have hsq : ‖u‖ ^ 2 = 1 := by
          simpa [u, him0, hz] using norm_sq_complexReVec_add_complexImVec z
        nlinarith [norm_nonneg u]
      have hz_u : IsUpToPermPhase z u := isUpToPermPhase_iff.2
        ⟨Equiv.refl _, 1, norm_one, fun j ↦ by
          apply Complex.ext <;> simp [u]
          simpa using congr_arg (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp j) him0⟩
      exact obtuse_complex_eq_of_isUpToPermPhase_real hm hpm hp1 hnu1 hu_norm hz_u heq
    · by_cases hre0 : complexReVec z = 0
      · let v : EuclideanSpace ℝ (Fin m) := complexImVec z
        have hv_norm : ‖v‖ = 1 := by
          have hsq : ‖v‖ ^ 2 = 1 := by
            simpa [v, hre0, hz] using norm_sq_complexReVec_add_complexImVec z
          nlinarith [norm_nonneg v]
        have hz_v : IsUpToPermPhase z v := isUpToPermPhase_iff.2
          ⟨Equiv.refl _, Complex.I, Complex.norm_I, fun j ↦ by
            apply Complex.ext
            · simpa using congr_arg (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp j) hre0
            · simp [v]⟩
        exact obtuse_complex_eq_of_isUpToPermPhase_real hm hpm hp1 hnu1 hv_norm hz_v heq
      · obtain ⟨hueq, hveq, hsq⟩ :=
          complex_to_real_entropy_quad_eq_of_re_im_ne_zero Λ hR hz hre0 him0 heq_quad
        have hre_nz : ‖complexReVec z‖ ≠ 0 := norm_ne_zero_iff.2 hre0
        have him_nz : ‖complexImVec z‖ ≠ 0 := norm_ne_zero_iff.2 him0
        let u : EuclideanSpace ℝ (Fin m) := ‖complexReVec z‖⁻¹ • complexReVec z
        let v : EuclideanSpace ℝ (Fin m) := ‖complexImVec z‖⁻¹ • complexImVec z
        have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hre_nz]
        have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ him_nz]
        have hreal_eq_of : ∀ {w : EuclideanSpace ℝ (Fin m)}, ‖w‖ = 1 →
            (∑ j : Fin m, (w.ofLp j) ^ 2 * Real.logb 2 ((w.ofLp j) ^ 2)) +
              (∑ j : Fin m, ∑ k : Fin m, Λ j k * w.ofLp j * w.ofLp k) = 0 →
            obtuseObj (obtuseNu0 m p) w = obtuseNu1 m p := fun {w} hw hweq ↦ by
          rw [real_quad_obtuse_eval (obtuseMu0 m p) (obtuseMu1 m p) hw,
            real_sum_logb_eq_neg_div w] at hweq
          have hmul := congr_arg (· * Real.log 2) hweq
          rw [add_mul, neg_mul, div_mul_cancel₀ _ hlog2.ne', zero_mul] at hmul
          rw [obtuseObj_eq, obtuseNu0_eq, obtuseNu1_eq]; linarith
        have hu_char := (obtuse_real_ineq_of_nu1_le_log_two hm hpm hp1 hnu1 hu_norm).2.1
          (hreal_eq_of hu_norm hueq)
        have hv_char := (obtuse_real_ineq_of_nu1_le_log_two hm hpm hp1 hnu1 hv_norm).2.1
          (hreal_eq_of hv_norm hveq)
        have hp0 : 0 < p := p_pos_of_gt hm hpm
        have hq0 : 0 < qParam m p := qParam_pos_of_lt hm hp1
        have hmodel_nz : ∀ j : Fin m, (obtuseModelVec m (by omega) p).ofLp j ≠ 0 := fun j ↦ by
          rw [obtuseModelVec_apply]; split_ifs
          · exact (Real.sqrt_pos.2 hp0).ne'
          · exact neg_ne_zero.2 (Real.sqrt_pos.2 hq0).ne'
        have hpair_zero : (pairDiffVec m (by omega)).ofLp ⟨2, by omega⟩ = 0 := by
          rw [pairDiffVec_apply]; simp
        have hnot_mix : ∀ {a b : EuclideanSpace ℝ (Fin m)},
            IsUpToPermNeg a (obtuseModelVec m (by omega) p) →
            IsUpToPermNeg b (pairDiffVec m (by omega)) →
            (∀ j : Fin m, (a.ofLp j) ^ 2 = (b.ofLp j) ^ 2) → False := by
          intro a b ha hb hsq_ab
          obtain ⟨σ, _, _, hb_eq⟩ := isUpToPermNeg_iff.1 hb
          have hbk : b.ofLp (σ.symm ⟨2, by omega⟩) = 0 := by
            rw [hb_eq _, Equiv.apply_symm_apply, hpair_zero, mul_zero]
          have hak := hsq_ab (σ.symm ⟨2, by omega⟩)
          rw [hbk, zero_pow two_ne_zero, sq_eq_zero_iff] at hak
          exact ((ha.no_zero_coord_iff).2 hmodel_nz) _ hak
        rcases hu_char with hm_u | ⟨hlog_u, hp_u⟩ <;> rcases hv_char with hm_v | ⟨_, hp_v⟩
        · obtain ⟨s, hs, hsv⟩ := same_sign_of_sq_eq_obtuseModelVec hm hpm hp1 hm_u hm_v hsq
          exact Or.inl
            ((isUpToPermPhase_of_real_im_scaled hz hre_nz him_nz rfl rfl hs hsv).of_isUpToPermNeg
              hm_u)
        · exact False.elim (hnot_mix hm_u hp_v hsq)
        · exact False.elim (hnot_mix hm_v hp_u (fun j ↦ (hsq j).symm))
        · obtain ⟨s, hs, hsv⟩ := same_sign_of_sq_eq_pairDiffVec hm hp_u hp_v hsq
          exact Or.inr ⟨hlog_u,
            (isUpToPermPhase_of_real_im_scaled hz hre_nz him_nz rfl rfl hs hsv).of_isUpToPermNeg
              hp_u⟩
  · rcases hor with hm_z | ⟨hlog, hp_z⟩
    · have hobj := obtuseObj_obtuseModelVec hm hpm hp1
      rw [obtuseObj_eq, obtuseNu0_eq, obtuseNu1_eq] at hobj
      rw [hm_z.complexCoordEntropyLog2_eq, hm_z.norm_complexCoordSum_sq_eq]
      have hmul : realCoordEntropy (obtuseModelVec m (by omega) p) =
          (obtuseMu0 m p * (realCoordSum (obtuseModelVec m (by omega) p)) ^ 2 -
            obtuseMu1 m p) * Real.log 2 := by linarith
      rw [hmul, mul_div_cancel_right₀ _ hlog2.ne']
    · have hmu1 : obtuseMu1 m p = -1 := by
        rw [obtuseNu1_eq] at hlog
        linarith [(mul_eq_zero.1 (show (-obtuseMu1 m p - 1) * Real.log 2 = 0 by
          linarith)).resolve_right hlog2.ne']
      rw [hp_z.complexCoordEntropyLog2_eq, hp_z.norm_complexCoordSum_sq_eq,
        realCoordEntropy_pairDiffVec, realCoordSum_pairDiffVec, div_self hlog2.ne',
        zero_pow two_ne_zero, mul_zero, zero_sub, hmu1, neg_neg]

/-- Theorem 3 (`\label{thm:obtuse-59-67}`, Eq. (59), `main.tex:161-173`) for $m \ge 7$ and
$p \in ((m - 1) / m, 1)$. -/
theorem obtuse_entropy_ineq_ge_seven {m : ℕ} (hm7 : 7 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1)
    (z : EuclideanSpace ℂ (Fin m)) (hz : ‖z‖ = 1) :
    (obtuseMu0 m p * ‖complexCoordSum z‖ ^ 2 - obtuseMu1 m p ≤ complexCoordEntropyLog2 z) ∧
      (complexCoordEntropyLog2 z = obtuseMu0 m p * ‖complexCoordSum z‖ ^ 2 - obtuseMu1 m p ↔
        IsUpToPermPhase z (obtuseModelVec m (by omega) p)) := by
  have hlt := obtuseNu1_lt_log_two_of_ge_seven hm7 hpm hp1
  obtain ⟨hineq, heq⟩ := obtuse_complex_ineq_of_nu1_le_log_two (by omega) hpm hp1 hlt.le z hz
  refine ⟨hineq, heq.trans ⟨fun h ↦ h.resolve_right fun hpair ↦ hlt.ne hpair.1, Or.inl⟩⟩

/-- Theorem 3 (`\label{thm:obtuse-59-67}`, Eq. (59), `main.tex:173-181`) for $3 \le m \le 6$ and
$p \in [p(m), 1)$, with equality characterization for $p > p(m)$ and $p = p(m)$. -/
theorem obtuse_entropy_ineq_le_six {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) {p : ℝ}
    (hp_ge : obtuseThresholdP m ≤ p) (hp1 : p < 1)
    (z : EuclideanSpace ℂ (Fin m)) (hz : ‖z‖ = 1) :
    (obtuseMu0 m p * ‖complexCoordSum z‖ ^ 2 - obtuseMu1 m p ≤ complexCoordEntropyLog2 z) ∧
      (obtuseThresholdP m < p →
        (complexCoordEntropyLog2 z = obtuseMu0 m p * ‖complexCoordSum z‖ ^ 2 - obtuseMu1 m p ↔
          IsUpToPermPhase z (obtuseModelVec m (by omega) p))) ∧
      (p = obtuseThresholdP m →
        (complexCoordEntropyLog2 z = obtuseMu0 m p * ‖complexCoordSum z‖ ^ 2 - obtuseMu1 m p ↔
          IsUpToPermPhase z (obtuseModelVec m (by omega) p) ∨
            IsUpToPermPhase z (pairDiffVec m (by omega)))) := by
  have hp_mem := obtuseThresholdP_mem_Ioo hm3 hm6
  have hpm : ((m : ℝ) - 1) / m < p := hp_mem.1.trans_le hp_ge
  have hnu1_le : obtuseNu1 m p ≤ Real.log 2 :=
    obtuseNu1_le_log_two_of_ge_thresholdP hm3 hm6 hp_ge hp1
  obtain ⟨hineq, heq⟩ := obtuse_complex_ineq_of_nu1_le_log_two hm3 hpm hp1 hnu1_le z hz
  refine ⟨hineq, fun hgt ↦ ?_, fun hpeq ↦ ?_⟩
  · have hlt := obtuseNu1_lt_log_two_of_gt_thresholdP hm3 hm6 hgt hp1
    exact heq.trans ⟨fun h ↦ h.resolve_right fun hpair ↦ hlt.ne hpair.1, Or.inl⟩
  · subst hpeq
    have hlog := obtuseNu1_obtuseThresholdP hm3 hm6
    exact heq.trans ⟨fun h ↦ h.imp_right (·.2), fun h ↦ h.imp_right fun hp ↦ ⟨hlog, hp⟩⟩

/-- Theorem 3 (`\label{thm:obtuse-59-67}`, Eq. (67), `main.tex:182-186`) for $3 \le m \le 6$:
fixed-threshold obtuse entropy inequality with explicit $\tau_o(m)$ coefficient. -/
theorem obtuse_entropy_ineq_fixed {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6)
    (z : EuclideanSpace ℂ (Fin m)) (hz : ‖z‖ = 1) :
    ((((obtuseTau m)⁻¹ - 1) / (m : ℝ) *
      Real.logb 2 (2 * (obtuseTau m - 1) ^ 2 /
        ((m : ℝ) * ((m : ℝ) - 1 + (obtuseTau m) ^ 2)))) *
        ‖complexCoordSum z‖ ^ 2 + 1 ≤ complexCoordEntropyLog2 z) ∧
      (complexCoordEntropyLog2 z =
        (((obtuseTau m)⁻¹ - 1) / (m : ℝ) *
          Real.logb 2 (2 * (obtuseTau m - 1) ^ 2 /
            ((m : ℝ) * ((m : ℝ) - 1 + (obtuseTau m) ^ 2)))) *
            ‖complexCoordSum z‖ ^ 2 + 1 ↔
          IsUpToPermPhase z (pairDiffVec m (by omega)) ∨
            IsUpToPermPhase z (obtuseModelVec m (by omega) (obtuseThresholdP m))) := by
  have hp_mem := obtuseThresholdP_mem_Ioo hm3 hm6
  obtain ⟨hineq, _, heq⟩ := obtuse_entropy_ineq_le_six hm3 hm6 le_rfl hp_mem.2 z hz
  have hchar := heq rfl
  rw [obtuseMu0_obtuseThresholdP hm3 hm6, obtuseMu1_obtuseThresholdP hm3 hm6,
    sub_neg_eq_add] at hineq hchar
  exact ⟨hineq, hchar.trans or_comm⟩

end TheoremThree

end Papers.arxiv_2606_14698

end

end
