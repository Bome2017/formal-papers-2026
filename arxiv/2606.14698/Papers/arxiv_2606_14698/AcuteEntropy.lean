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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Acute Pyramid Entropy Inequality (Theorem 1)

This module proves Theorem 1 (`\label{thm:acute-ineq}`, Theorem 2 of Holevo--Utkin) of
`arXiv:2606.14698v1` (*Resolving the Edge of a Quantum Pyramid* by Alvan Arulandu) under standard
Lean axioms, for all dimensions $m \ge 3$ and parameters $p \in [(m - 1) / m, 1)$, together with
equality attainment for $(\sqrt{q}, \dots, \sqrt{q}, \sqrt{p})$ and (at the boundary
$p = (m - 1) / m$) the symmetric pyramid axis vector `pyramidAxisVec`.

## Main declarations

- `Papers.arxiv_2606_14698.acuteModelVec`: canonical real acute saturation vector
  $(\sqrt{q}, \dots, \sqrt{q}, \sqrt{p}) \in \mathbb{R}^m$.
- `Papers.arxiv_2606_14698.acuteMu0_pos`: positivity of $\mu_0(p)$ for $m \ge 3$ and
  $p \in [(m - 1) / m, 1)$.
- `Papers.arxiv_2606_14698.acute_entropy_ineq_real`: nonnegative real vector version of
  Theorem 1.
- `Papers.arxiv_2606_14698.acute_entropy_ineq_of_le`,
  `Papers.arxiv_2606_14698.acute_entropy_ineq`: Theorem 1 on
  `EuclideanSpace ℂ (Fin m)` for $p \in [(m - 1) / m, 1)$ and $p \in ((m - 1) / m, 1)$.
- `Papers.arxiv_2606_14698.acute_entropy_eq_of_isUpToPermPhase_acuteModelVec`,
  `Papers.arxiv_2606_14698.pyramidStateAB_attains_acute_entropy`,
  `Papers.arxiv_2606_14698.pyramidAxisVec_attains_acute_entropy_boundary`: equality attainment.

## Source correspondence

- `main.tex`: Theorem 1 (`\label{thm:acute-ineq}`,
  lines 105--124) and closed left endpoint $p = (m - 1) / m$ (line 135).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_14698

open Filter Real Set
open scoped InnerProductSpace Topology

/-! ### Part 1: Acute Model Vector and Parameter Reduction -/

/-- Canonical acute saturation vector $(\sqrt{q}, \dots, \sqrt{q}, \sqrt{p}) \in \mathbb{R}^m$. -/
def acuteModelVec (m : ℕ) (_hm : 2 ≤ m) (p : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ if j.1 = m - 1 then Real.sqrt p else Real.sqrt (qParam m p)

theorem acuteModelVec_def (m : ℕ) (hm : 2 ≤ m) (p : ℝ) : acuteModelVec m hm p =
    WithLp.toLp 2 fun j : Fin m ↦
      if j.1 = m - 1 then Real.sqrt p else Real.sqrt (qParam m p) := by rfl

theorem acuteModelVec_apply (m : ℕ) (hm : 2 ≤ m) (p : ℝ) (j : Fin m) :
    (acuteModelVec m hm p).ofLp j =
      if j.1 = m - 1 then Real.sqrt p else Real.sqrt (qParam m p) := by rfl

private lemma sum_single_const {n : ℕ} (hn : 1 ≤ n) (i₀ : Fin n) (a b : ℝ) (f : Fin n → ℝ)
    (hi₀ : f i₀ = a) (hrest : ∀ i, i ≠ i₀ → f i = b) :
    (∑ i : Fin n, f i) = a + ((n : ℝ) - 1) * b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀,
    Finset.sum_congr rfl fun i hi ↦ hrest i (Finset.mem_erase.1 hi).1, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
    Nat.cast_sub hn, Nat.cast_one]

theorem norm_acuteModelVec (m : ℕ) (hm : 2 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖acuteModelVec m hm p‖ = 1 := by
  have hm1 : 0 < (m : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  rw [EuclideanSpace.norm_eq, sum_single_const (by omega) ⟨m - 1, by omega⟩ (Real.sqrt p ^ 2)
    (Real.sqrt (qParam m p) ^ 2) (fun j ↦ ‖(acuteModelVec m hm p).ofLp j‖ ^ 2)
    (by simp only [acuteModelVec_apply, ↓reduceIte, Real.norm_eq_abs, sq_abs])
    (fun j hj ↦ by
      simp only [acuteModelVec_apply, show j.1 ≠ m - 1 from fun h ↦ hj (Fin.ext h),
        ↓reduceIte, Real.norm_eq_abs, sq_abs]),
    qParam_eq, Real.sq_sqrt hp0, Real.sq_sqrt (div_nonneg (by linarith) hm1.le),
    mul_div_cancel₀ _ hm1.ne', add_sub_cancel, Real.sqrt_one]

theorem realCoordSum_acuteModelVec (m : ℕ) (hm : 2 ≤ m) (p : ℝ) :
    realCoordSum (acuteModelVec m hm p) =
      Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p) := by
  rw [realCoordSum_eq, sum_single_const (by omega) ⟨m - 1, by omega⟩ (Real.sqrt p)
    (Real.sqrt (qParam m p)) (fun j ↦ (acuteModelVec m hm p).ofLp j)
    (by simp [acuteModelVec_apply])
    (fun j hj ↦ by simp [acuteModelVec_apply, show j.1 ≠ m - 1 from fun h ↦ hj (Fin.ext h)])]

theorem pyramidStateAB_isUpToPermPhase_acuteModelVec {m : ℕ} (hm : 2 ≤ m) (p : ℝ) (j : Fin m) :
    IsUpToPermPhase (pyramidStateAB m (Real.sqrt p) (Real.sqrt (qParam m p)) j)
      (acuteModelVec m hm p) := by
  rw [isUpToPermPhase_iff]
  let i₀ : Fin m := ⟨m - 1, by omega⟩
  refine ⟨Equiv.swap j i₀, 1, norm_one, fun k ↦ ?_⟩
  rw [one_mul, pyramidStateAB_apply, acuteModelVec_apply]
  by_cases hkj : k = j
  · subst hkj; simp [i₀]
  · have hneq : (Equiv.swap j i₀ k).1 ≠ m - 1 := fun h ↦ by
      have heq : Equiv.swap j i₀ k = i₀ := Fin.ext h
      exact hkj (by simpa using congr_arg (Equiv.swap j i₀) heq)
    simp [hkj, hneq]

private def acuteH (m : ℕ) (t : ℝ) : ℝ :=
  Real.log (t ^ 2 + (m : ℝ) - 1) - 2 * t ^ 2 * Real.log t / (t ^ 2 + (m : ℝ) - 1)

private def acuteR (m : ℕ) (t : ℝ) : ℝ :=
  (t + (m : ℝ) - 1) ^ 2 / (t ^ 2 + (m : ℝ) - 1)

private def acutePhi (m : ℕ) (t : ℝ) : ℝ :=
  2 * t * Real.log t / ((t - 1) * (t + (m : ℝ) - 1))

private def acutePhiExt (m : ℕ) (t : ℝ) : ℝ :=
  if t = 1 then 2 / (m : ℝ) else acutePhi m t

private def acutePsi (m : ℕ) (t : ℝ) : ℝ :=
  (t - 1) * (t + (m : ℝ) - 1) - (t ^ 2 + (m : ℝ) - 1) * Real.log t

private def acutePsi' (m : ℕ) (t : ℝ) : ℝ :=
  t + (m : ℝ) - 2 - ((m : ℝ) - 1) / t - 2 * t * Real.log t

private def acutePsi'' (m : ℕ) (t : ℝ) : ℝ :=
  ((m : ℝ) - 1) / t ^ 2 - 2 * Real.log t - 1

private def acuteD (m : ℕ) (r t : ℝ) : ℝ :=
  acuteH m t - acutePhi m r * acuteR m t

private def acuteBoundaryDiff (m : ℕ) (r : ℝ) : ℝ :=
  Real.log (m : ℝ) - (m : ℝ) * acutePhi m r - (acuteH m r - acutePhi m r * acuteR m r)

private lemma acutePhiExt_one (m : ℕ) : acutePhiExt m 1 = 2 / (m : ℝ) := by
  simp [acutePhiExt]

private lemma acutePhiExt_of_ne {m : ℕ} {t : ℝ} (ht : t ≠ 1) :
    acutePhiExt m t = acutePhi m t := by
  rw [acutePhiExt, ite_eq_right_iff]; exact fun h ↦ absurd h ht

private lemma p_pos_of_le {m : ℕ} (hm : 3 ≤ m) {p : ℝ} (hpm : ((m : ℝ) - 1) / m ≤ p) :
    0 < p := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have : (0 : ℝ) < ((m : ℝ) - 1) / m := div_pos (by linarith) (by linarith)
  linarith

private lemma qParam_pos_of_lt {m : ℕ} (hm : 3 ≤ m) {p : ℝ} (hp1 : p < 1) :
    0 < qParam m p := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [qParam_eq]
  exact div_pos (sub_pos.2 hp1) (by linarith)

private lemma rParam_ge_sub_one {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m ≤ p) (hp1 : p < 1) :
    let r := Real.sqrt p / Real.sqrt (qParam m p);
    (m : ℝ) - 1 ≤ r ∧
      qParam m p = (r ^ 2 + (m : ℝ) - 1)⁻¹ ∧
      p = r ^ 2 / (r ^ 2 + (m : ℝ) - 1) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hp0 : 0 < p := p_pos_of_le hm hpm
  have hq0 : 0 < qParam m p := qParam_pos_of_lt hm hp1
  let r : ℝ := Real.sqrt p / Real.sqrt (qParam m p)
  have hr_pos : 0 < r := div_pos (Real.sqrt_pos.2 hp0) (Real.sqrt_pos.2 hq0)
  have hr_sq : r ^ 2 = p / qParam m p := by
    rw [div_pow, Real.sq_sqrt hp0.le, Real.sq_sqrt hq0.le]
  have hq_mul : ((m : ℝ) - 1) * qParam m p = 1 - p := by
    rw [qParam_eq, mul_div_cancel₀ _ (by linarith : (m : ℝ) - 1 ≠ 0)]
  have hqp : r ^ 2 * qParam m p = p := by rw [hr_sq, div_mul_cancel₀ _ hq0.ne']
  have hq_inv : qParam m p = (r ^ 2 + (m : ℝ) - 1)⁻¹ := by
    have h1 : (r ^ 2 + (m : ℝ) - 1) * qParam m p = 1 := by linear_combination hqp + hq_mul
    exact eq_inv_of_mul_eq_one_right h1
  have hp_eq : p = r ^ 2 / (r ^ 2 + (m : ℝ) - 1) := by
    rw [div_eq_mul_inv, ← hq_inv, hqp]
  have hdiff : (m : ℝ) * p - ((m : ℝ) - 1) =
      qParam m p * (r ^ 2 - ((m : ℝ) - 1) ^ 2) := by
    rw [mul_sub, mul_comm (qParam m p) (r ^ 2), hqp,
      show qParam m p * ((m : ℝ) - 1) ^ 2 = ((m : ℝ) - 1) * (((m : ℝ) - 1) * qParam m p) by ring,
      hq_mul]
    ring
  have hmp : (m : ℝ) - 1 ≤ (m : ℝ) * p := by
    have := mul_le_mul_of_nonneg_left hpm (by linarith : (0 : ℝ) ≤ m)
    rwa [mul_div_cancel₀ _ (by linarith : (m : ℝ) ≠ 0)] at this
  have hr2_ge : ((m : ℝ) - 1) ^ 2 ≤ r ^ 2 := by nlinarith
  have hr_ge : (m : ℝ) - 1 ≤ r := by nlinarith
  exact ⟨hr_ge, hq_inv, hp_eq⟩

private lemma acuteMu0_mul_log_two {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m ≤ p) (hp1 : p < 1) :
    let r := Real.sqrt p / Real.sqrt (qParam m p);
    acuteMu0 m p * Real.log 2 = acutePhi m r := by
  dsimp only
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hp0 : 0 < p := p_pos_of_le hm hpm
  have hq0 : 0 < qParam m p := qParam_pos_of_lt hm hp1
  have hsq : 0 < Real.sqrt (qParam m p) := Real.sqrt_pos.2 hq0
  obtain ⟨hr_ge, _, _⟩ := rParam_ge_sub_one hm hpm hp1
  set r := Real.sqrt p / Real.sqrt (qParam m p)
  have hr1 : 1 < r := by linarith
  have hsp : Real.sqrt p = r * Real.sqrt (qParam m p) := by
    dsimp [r]; rw [div_mul_cancel₀ _ hsq.ne']
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hpq_log : Real.log p - Real.log (qParam m p) = 2 * Real.log r := by
    rw [← Real.log_div hp0.ne' hq0.ne',
      show p / qParam m p = r ^ 2 by
        dsimp [r]; rw [div_pow, Real.sq_sqrt hp0.le, Real.sq_sqrt hq0.le],
      Real.log_pow]; ring
  rw [acuteMu0_eq, acutePhi, Real.logb, Real.logb, Real.sqrt_mul hp0.le, hsp]
  have hne1 : r - 1 ≠ 0 := (sub_pos.2 hr1).ne'
  have hne2 : r + (m : ℝ) - 1 ≠ 0 := by linarith
  have hden : (r * Real.sqrt (qParam m p) + ((m : ℝ) - 1) * Real.sqrt (qParam m p)) *
      (r * Real.sqrt (qParam m p) - Real.sqrt (qParam m p)) =
      (r - 1) * (r + (m : ℝ) - 1) * qParam m p := by
    calc
      (r * Real.sqrt (qParam m p) + ((m : ℝ) - 1) * Real.sqrt (qParam m p)) *
          (r * Real.sqrt (qParam m p) - Real.sqrt (qParam m p)) =
          (r - 1) * (r + (m : ℝ) - 1) * (Real.sqrt (qParam m p) ^ 2) := by ring
      _ = (r - 1) * (r + (m : ℝ) - 1) * qParam m p := by rw [Real.sq_sqrt hq0.le]
  rw [hden]
  have hnum : r * Real.sqrt (qParam m p) * Real.sqrt (qParam m p) *
      (Real.log p / Real.log 2 - Real.log (qParam m p) / Real.log 2) * Real.log 2 =
      2 * r * Real.log r * qParam m p := by
    calc
      r * Real.sqrt (qParam m p) * Real.sqrt (qParam m p) *
          (Real.log p / Real.log 2 - Real.log (qParam m p) / Real.log 2) * Real.log 2 =
          r * (Real.sqrt (qParam m p) ^ 2) * (Real.log p - Real.log (qParam m p)) := by
        field_simp [hlog2]
      _ = r * qParam m p * (2 * Real.log r) := by rw [Real.sq_sqrt hq0.le, hpq_log]
      _ = 2 * r * Real.log r * qParam m p := by ring
  rw [div_mul_eq_mul_div, hnum]
  field_simp [hq0.ne', hne1, hne2]

private lemma neg_acuteMu1_mul_log_two {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m ≤ p) (hp1 : p < 1) :
    let r := Real.sqrt p / Real.sqrt (qParam m p);
    (-acuteMu1 m p) * Real.log 2 = acuteD m r r := by
  dsimp only
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hp0 : 0 < p := p_pos_of_le hm hpm
  have hq0 : 0 < qParam m p := qParam_pos_of_lt hm hp1
  have hsq : 0 < Real.sqrt (qParam m p) := Real.sqrt_pos.2 hq0
  obtain ⟨hr_ge, hq_inv, hp_eq⟩ := rParam_ge_sub_one hm hpm hp1
  set r := Real.sqrt p / Real.sqrt (qParam m p)
  have hr1 : 1 < r := by linarith
  have hr_pos : 0 < r := by linarith
  have hsp : Real.sqrt p = r * Real.sqrt (qParam m p) := by
    dsimp [r]; rw [div_mul_cancel₀ _ hsq.ne']
  have hA : 0 < r ^ 2 + (m : ℝ) - 1 := by nlinarith
  have hlog_p : Real.log p = 2 * Real.log r - Real.log (r ^ 2 + (m : ℝ) - 1) := by
    rw [hp_eq, Real.log_div (pow_ne_zero 2 hr_pos.ne') hA.ne', Real.log_pow]; ring
  have hlog_q : Real.log (qParam m p) = -Real.log (r ^ 2 + (m : ℝ) - 1) := by
    rw [hq_inv, Real.log_inv]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hne1 : r - 1 ≠ 0 := (sub_pos.2 hr1).ne'
  have hne2 : r + (m : ℝ) - 1 ≠ 0 := by linarith
  rw [acuteMu1_eq, acuteD, acuteH, acutePhi, acuteR, Real.logb, Real.logb, hsp, hlog_p, hlog_q]
  field_simp [hlog2, hsq.ne', hne1, hne2, hA.ne']
  ring

theorem acuteMu0_pos {m : ℕ} (hm : 3 ≤ m) {p : ℝ} (hpm : ((m : ℝ) - 1) / m ≤ p) (hp1 : p < 1) :
    0 < acuteMu0 m p := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hr_ge, _, _⟩ := rParam_ge_sub_one hm hpm hp1
  set r := Real.sqrt p / Real.sqrt (qParam m p)
  have hr1 : 1 < r := by linarith
  have hphi_pos : 0 < acutePhi m r := by
    rw [acutePhi]
    exact div_pos (mul_pos (mul_pos two_pos (by linarith)) (Real.log_pos hr1))
      (mul_pos (sub_pos.2 hr1) (by linarith))
  have hmul : 0 < acuteMu0 m p * Real.log 2 := by
    rw [acuteMu0_mul_log_two hm hpm hp1]; exact hphi_pos
  exact pos_of_mul_pos_left hmul (Real.log_pos one_lt_two).le

/-! ### Part 2: One-Dimensional Scalar Optimization `acuteD m r r'` -/

private lemma exists_hasDerivAt_zero {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (heq : f a = f b) : ∃ c ∈ Ioo a b, f' c = 0 := by
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_zero hab hcont heq
  exact ⟨c, hc, by rw [← (hderiv c hc).deriv, hcd]⟩

private lemma acutePsi_one (m : ℕ) : acutePsi m 1 = 0 := by
  simp [acutePsi]

private lemma acutePsi'_one (m : ℕ) : acutePsi' m 1 = 0 := by
  simp [acutePsi']; ring

private lemma acutePsi''_one (m : ℕ) : acutePsi'' m 1 = (m : ℝ) - 2 := by
  simp [acutePsi'']; ring

private lemma hasDerivAt_acutePsi (m : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (acutePsi m) (acutePsi' m t) t := by
  change HasDerivAt (fun x : ℝ ↦
    (x - 1) * (x + (m : ℝ) - 1) - (x ^ 2 + (m : ℝ) - 1) * Real.log x) (acutePsi' m t) t
  have hd1 := ((hasDerivAt_id' t).sub_const 1).fun_mul
    (((hasDerivAt_id' t).add_const (m : ℝ)).sub_const 1)
  have hd2 := ((((hasDerivAt_id' t).fun_pow 2).add_const (m : ℝ)).sub_const 1).fun_mul
    (Real.hasDerivAt_log ht.ne')
  convert hd1.fun_sub hd2 using 1
  simp only [acutePsi']
  field_simp [ht.ne']
  ring

private lemma hasDerivAt_acutePsi' (m : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (acutePsi' m) (acutePsi'' m t) t := by
  change HasDerivAt (fun x : ℝ ↦
    x + (m : ℝ) - 2 - ((m : ℝ) - 1) / x - 2 * x * Real.log x) (acutePsi'' m t) t
  have hd1 := ((hasDerivAt_id' t).add_const (m : ℝ)).sub_const 2
  have hd2 := (hasDerivAt_const t ((m : ℝ) - 1)).div (hasDerivAt_id' t) ht.ne'
  have hd3 := ((hasDerivAt_id' t).const_mul 2).fun_mul (Real.hasDerivAt_log ht.ne')
  convert (hd1.fun_sub hd2).fun_sub hd3 using 1
  simp only [acutePsi'']
  field_simp [ht.ne']
  ring

private lemma strictAntiOn_acutePsi'' {m : ℕ} (hm : 3 ≤ m) :
    StrictAntiOn (acutePsi'' m) (Ioi 0) := by
  intro a ha b hb hab
  have hm1 : 0 < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h1 : ((m : ℝ) - 1) / b ^ 2 < ((m : ℝ) - 1) / a ^ 2 :=
    div_lt_div_of_pos_left hm1 (sq_pos_of_pos ha) (by nlinarith [ha.out])
  have h2 : Real.log a < Real.log b := Real.strictMonoOn_log ha hb hab
  simp only [acutePsi'']
  linarith

private lemma exp_one_lt_272 : Real.exp 1 < (2.72 : ℝ) :=
  Real.exp_one_lt_d9.trans (by norm_num)

private lemma acutePsi_sub_one_lt_zero {m : ℕ} (hm : 3 ≤ m) :
    acutePsi m ((m : ℝ) - 1) < 0 := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hlog : 2 * ((m : ℝ) - 2) < (m : ℝ) * Real.log ((m : ℝ) - 1) := by
    by_cases hm9 : 9 ≤ m
    · have hm9' : (9 : ℝ) ≤ m := by exact_mod_cast hm9
      have hexp2 : Real.exp 2 < (m : ℝ) - 1 := by
        calc
          Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ < (2.72 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1, exp_one_lt_272]
          _ < (m : ℝ) - 1 := by linarith
      have h2_lt : 2 < Real.log ((m : ℝ) - 1) := (Real.lt_log_iff_exp_lt hm1_pos).2 hexp2
      nlinarith
    · have hpow_lt : Real.exp (2 * ((m : ℝ) - 2)) < ((m : ℝ) - 1) ^ m := by
        have h_exp : Real.exp (2 * ((m : ℝ) - 2)) = (Real.exp 1) ^ (2 * (m - 2)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ m)]
          norm_num
        rw [h_exp]
        have hlt272 : (Real.exp 1) ^ (2 * (m - 2)) < (2.72 : ℝ) ^ (2 * (m - 2)) :=
          pow_lt_pow_left₀ exp_one_lt_272 (Real.exp_pos 1).le (by omega)
        have hnum : (2.72 : ℝ) ^ (2 * (m - 2)) < ((m : ℝ) - 1) ^ m := by
          interval_cases m <;> norm_num
        exact hlt272.trans hnum
      have hlog_pow : 2 * ((m : ℝ) - 2) < Real.log (((m : ℝ) - 1) ^ m) :=
        (Real.lt_log_iff_exp_lt (pow_pos hm1_pos m)).2 hpow_lt
      rwa [Real.log_pow] at hlog_pow
  rw [acutePsi, show (((m : ℝ) - 1) - 1) * (((m : ℝ) - 1) + (m : ℝ) - 1) -
      (((m : ℝ) - 1) ^ 2 + (m : ℝ) - 1) * Real.log ((m : ℝ) - 1) =
      ((m : ℝ) - 1) * (2 * ((m : ℝ) - 2) - (m : ℝ) * Real.log ((m : ℝ) - 1)) by ring]
  exact mul_neg_of_pos_of_neg hm1_pos (sub_neg.2 hlog)

private lemma exists_unique_root_acutePsi {m : ℕ} (hm : 3 ≤ m) :
    ∃ rstar ∈ Ioo 1 ((m : ℝ) - 1),
      acutePsi m rstar = 0 ∧
      (∀ t ∈ Ioo 1 rstar, 0 < acutePsi m t) ∧
      (∀ t ∈ Ioi rstar, acutePsi m t < 0) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hcont_psi : ContinuousOn (acutePsi m) (Ici 1) := fun t ht ↦
    ((((continuousAt_id.sub continuousAt_const).mul
      ((continuousAt_id.add continuousAt_const).sub continuousAt_const)).sub
      ((((continuousAt_id.pow 2).add continuousAt_const).sub continuousAt_const).mul
      (Real.continuousAt_log (by linarith [mem_Ici.1 ht] : t ≠ 0))))).continuousWithinAt
  have hcont_psi'' : ContinuousAt (acutePsi'' m) 1 :=
    (((continuousAt_const.div (continuousAt_id.pow 2) (by norm_num)).sub
      (continuousAt_const.mul (Real.continuousAt_log one_ne_zero))).sub continuousAt_const)
  have hpsi''_1 : 0 < acutePsi'' m 1 := by rw [acutePsi''_one]; linarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.continuousAt_iff.1 hcont_psi''
    ((acutePsi'' m 1) / 2) (by linarith)
  let δ : ℝ := 1 + min (δ₀ / 2) (((m : ℝ) - 2) / 2)
  have hδ_gt : 1 < δ := by
    dsimp [δ]; linarith [lt_min (half_pos hδ₀_pos) (by linarith : 0 < ((m : ℝ) - 2) / 2)]
  have hδ_lt : δ < (m : ℝ) - 1 := by
    dsimp [δ]; linarith [min_le_right (δ₀ / 2) (((m : ℝ) - 2) / 2)]
  have hpsi_pos_loc : ∀ t ∈ Ioc 1 δ, 0 < acutePsi m t := fun t ht ↦ by
    have hpsi''_pos : ∀ x ∈ Ioo 1 δ, 0 < acutePsi'' m x := fun x hx ↦ by
      have hdist : dist x 1 < δ₀ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hx.1)]
        have : δ - 1 ≤ δ₀ / 2 := by
          dsimp [δ]; linarith [min_le_left (δ₀ / 2) (((m : ℝ) - 2) / 2)]
        linarith [hx.2]
      have hval := hδ₀_ball hdist
      rw [Real.dist_eq, abs_lt] at hval
      linarith
    have hcont'_δ : ContinuousOn (acutePsi' m) (Icc 1 δ) := fun x hx ↦
      (hasDerivAt_acutePsi' m (by linarith [hx.1])).continuousAt.continuousWithinAt
    have hmono' : StrictMonoOn (acutePsi' m) (Icc 1 δ) :=
      strictMonoOn_of_deriv_pos (convex_Icc 1 δ) hcont'_δ fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hasDerivAt_acutePsi' m (by linarith [hx.1])).deriv]
        exact hpsi''_pos x hx
    have hpsi'_pos : ∀ x ∈ Ioo 1 t, 0 < acutePsi' m x := fun x hx ↦ by
      rw [← acutePsi'_one m]
      exact hmono' ⟨le_rfl, hδ_gt.le⟩ ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩ hx.1
    have hmono : StrictMonoOn (acutePsi m) (Icc 1 t) :=
      strictMonoOn_of_deriv_pos (convex_Icc 1 t)
        (hcont_psi.mono fun x hx ↦ mem_Ici.2 (by linarith [hx.1])) fun x hx ↦ by
          rw [interior_Icc] at hx
          rw [(hasDerivAt_acutePsi m (by linarith [hx.1])).deriv]
          exact hpsi'_pos x hx
    rw [← acutePsi_one m]
    exact hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
  have hδ_pos_val : 0 < acutePsi m δ := hpsi_pos_loc δ ⟨hδ_gt, le_rfl⟩
  have hm1_neg_val : acutePsi m ((m : ℝ) - 1) < 0 := acutePsi_sub_one_lt_zero hm
  obtain ⟨rstar, hrstar_oo, hrstar_zero⟩ := intermediate_value_Ioo' hδ_lt.le
    (hcont_psi.mono fun x hx ↦ mem_Ici.2 (by linarith [hδ_gt, hx.1]))
    ⟨hm1_neg_val, hδ_pos_val⟩
  have huniq : ∀ u ∈ Ioi 1, ∀ v ∈ Ioi 1,
      acutePsi m u = 0 → acutePsi m v = 0 → u = v := by
    intro u hu v hv hfu hfv
    by_contra huv
    wlog huv_lt : u < v generalizing u v
    · exact this v hv u hu hfv hfu (Ne.symm huv) ((ne_iff_lt_or_gt.1 huv).resolve_left huv_lt)
    have hdiff_psi : ∀ x ∈ Ioo 1 v, HasDerivAt (acutePsi m) (acutePsi' m x) x :=
      fun x hx ↦ hasDerivAt_acutePsi m (by linarith [hx.1])
    obtain ⟨c₁, hc₁, hc₁'⟩ := exists_hasDerivAt_zero hu (hcont_psi.mono fun x hx ↦ hx.1)
      (fun x hx ↦ hdiff_psi x ⟨hx.1, hx.2.trans huv_lt⟩) ((acutePsi_one m).trans hfu.symm)
    obtain ⟨c₂, hc₂, hc₂'⟩ := exists_hasDerivAt_zero huv_lt
      (hcont_psi.mono fun x hx ↦ mem_Ici.2 (by linarith [hu.out, hx.1]))
      (fun x hx ↦ hdiff_psi x ⟨hu.out.trans hx.1, hx.2⟩) (hfu.trans hfv.symm)
    have hcont'_v : ContinuousOn (acutePsi' m) (Ici 1) := fun x hx ↦
      (hasDerivAt_acutePsi' m (by linarith [mem_Ici.1 hx])).continuousAt.continuousWithinAt
    have hdiff_psi' : ∀ x ∈ Ioo 1 c₂, HasDerivAt (acutePsi' m) (acutePsi'' m x) x :=
      fun x hx ↦ hasDerivAt_acutePsi' m (by linarith [hx.1])
    obtain ⟨w₁, hw₁, hw₁''⟩ := exists_hasDerivAt_zero (by linarith [hc₁.1] : 1 < c₁)
      (hcont'_v.mono fun x hx ↦ hx.1)
      (fun x hx ↦ hdiff_psi' x ⟨hx.1, hx.2.trans (hc₁.2.trans hc₂.1)⟩)
      ((acutePsi'_one m).trans hc₁'.symm)
    obtain ⟨w₂, hw₂, hw₂''⟩ := exists_hasDerivAt_zero (hc₁.2.trans hc₂.1)
      (hcont'_v.mono fun x hx ↦ mem_Ici.2 (by linarith [hc₁.1, hx.1]))
      (fun x hx ↦ hdiff_psi' x ⟨hc₁.1.trans hx.1, hx.2⟩) (hc₁'.trans hc₂'.symm)
    have hw_anti := strictAntiOn_acutePsi'' hm (mem_Ioi.2 (by linarith [hw₁.1]))
      (mem_Ioi.2 (by linarith [hw₁.1, hw₁.2, hw₂.1])) (hw₁.2.trans hw₂.1)
    linarith
  refine ⟨rstar, ⟨hδ_gt.trans hrstar_oo.1, hrstar_oo.2⟩, hrstar_zero, ?_, ?_⟩
  · intro t ht
    by_contra hle; push Not at hle
    rcases le_or_gt t δ with htδ | hδt
    · exact (hpsi_pos_loc t ⟨ht.1, htδ⟩).not_ge hle
    · rcases eq_or_lt_of_le hle with ht0 | ht_neg
      · exact ht.2.ne (huniq t ht.1 rstar (hδ_gt.trans hrstar_oo.1) ht0 hrstar_zero)
      · obtain ⟨s, hs_oo, hs0⟩ := intermediate_value_Ioo' hδt.le
          (hcont_psi.mono fun x hx ↦ mem_Ici.2 (by linarith [hδ_gt, hx.1]))
          ⟨ht_neg, hδ_pos_val⟩
        have hsr : s ≠ rstar := (hs_oo.2.trans ht.2).ne
        exact hsr (huniq s (mem_Ioi.2 (hδ_gt.trans hs_oo.1))
          rstar (mem_Ioi.2 (hδ_gt.trans hrstar_oo.1)) hs0 hrstar_zero)
  · intro t ht
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with ht0 | ht_pos
    · exact ht.out.ne' (huniq t (mem_Ioi.2 (by linarith [hδ_gt, hrstar_oo.1, ht.out]))
        rstar (mem_Ioi.2 (hδ_gt.trans hrstar_oo.1)) ht0.symm hrstar_zero)
    · rcases lt_trichotomy t ((m : ℝ) - 1) with htm | rfl | hmt
      · obtain ⟨s, hs_oo, hs0⟩ := intermediate_value_Ioo' htm.le
          (hcont_psi.mono fun x hx ↦ mem_Ici.2 (by linarith [hδ_gt, hrstar_oo.1, ht.out, hx.1]))
          ⟨hm1_neg_val, ht_pos⟩
        have hsr : s ≠ rstar := (ht.out.trans hs_oo.1).ne'
        exact hsr (huniq s (mem_Ioi.2 (by linarith [hδ_gt, hrstar_oo.1, ht.out, hs_oo.1]))
          rstar (mem_Ioi.2 (hδ_gt.trans hrstar_oo.1)) hs0 hrstar_zero)
      · linarith
      · obtain ⟨s, hs_oo, hs0⟩ := intermediate_value_Ioo hmt.le
          (hcont_psi.mono fun x hx ↦ mem_Ici.2 (by linarith [hm3, hx.1]))
          ⟨hm1_neg_val, ht_pos⟩
        have hsr : s ≠ rstar := (hrstar_oo.2.trans hs_oo.1).ne'
        exact hsr (huniq s (mem_Ioi.2 (by linarith [hm3, hs_oo.1]))
          rstar (mem_Ioi.2 (hδ_gt.trans hrstar_oo.1)) hs0 hrstar_zero)

private lemma tendsto_acutePhi_one {m : ℕ} (hm : 3 ≤ m) :
    Tendsto (acutePhi m) (𝓝[≠] 1) (𝓝 (2 / (m : ℝ))) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : Tendsto (fun t : ℝ ↦ 2 * t / (t + (m : ℝ) - 1)) (𝓝[≠] 1) (𝓝 (2 / (m : ℝ))) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ 2 * t / (t + (m : ℝ) - 1)) 1 :=
      (continuousAt_const.mul continuousAt_id).div
        ((continuousAt_id.add continuousAt_const).sub continuousAt_const) (by linarith)
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
    ring
  have h2 : Tendsto (slope Real.log 1) (𝓝[≠] 1) (𝓝 1) := by
    have hd := (Real.hasDerivAt_log one_ne_zero).tendsto_slope
    simpa only [inv_one] using hd
  have hmul := h1.mul h2
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  have hgt : ∀ᶠ t : ℝ in 𝓝[≠] 1, (0 : ℝ) < t :=
    nhdsWithin_le_nhds (eventually_gt_nhds one_pos)
  filter_upwards [self_mem_nhdsWithin, hgt] with t ht ht0
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.2 ht
  have hm1 : t + (m : ℝ) - 1 ≠ 0 := by linarith
  rw [acutePhi, slope_def_field, Real.log_one, sub_zero]
  field_simp [ht1, hm1]

private lemma continuousOn_acutePhiExt {m : ℕ} (hm : 3 ≤ m) :
    ContinuousOn (acutePhiExt m) (Ici 1) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | ht1
  · have h_tend : Tendsto (acutePhiExt m) (𝓝[≠] 1) (𝓝 (acutePhiExt m 1)) := by
      rw [acutePhiExt_one]
      refine (tendsto_acutePhi_one hm).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (acutePhiExt_of_ne (mem_compl_singleton_iff.1 hx)).symm
    exact (continuousWithinAt_compl_self.1 h_tend).continuousWithinAt
  · have hcont_phi : ContinuousAt (acutePhi m) t := by
      have hden : (t - 1) * (t + (m : ℝ) - 1) ≠ 0 :=
        mul_ne_zero (sub_pos.2 ht1).ne' (by linarith)
      exact ((continuousAt_const.mul continuousAt_id).mul
        (Real.continuousAt_log (by linarith))).div
        ((continuousAt_id.sub continuousAt_const).mul
          ((continuousAt_id.add continuousAt_const).sub continuousAt_const)) hden
    have hev : acutePhi m =ᶠ[𝓝 t] acutePhiExt m := by
      filter_upwards [eventually_ne_nhds ht1.ne'] with x hx
      exact (acutePhiExt_of_ne hx).symm
    exact (hcont_phi.congr hev).continuousWithinAt

private lemma hasDerivAt_acutePhi {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (acutePhi m)
      (2 * acutePsi m t / ((t - 1) * (t + (m : ℝ) - 1)) ^ 2) t := by
  change HasDerivAt (fun x : ℝ ↦
    2 * x * Real.log x / ((x - 1) * (x + (m : ℝ) - 1)))
    (2 * acutePsi m t / ((t - 1) * (t + (m : ℝ) - 1)) ^ 2) t
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have ht0 : 0 < t := by linarith
  have hden : (t - 1) * (t + (m : ℝ) - 1) ≠ 0 := mul_ne_zero (sub_pos.2 ht).ne' (by linarith)
  have hnum := ((hasDerivAt_id' t).const_mul 2).fun_mul (Real.hasDerivAt_log ht0.ne')
  have hden_d := ((hasDerivAt_id' t).sub_const 1).fun_mul
    (((hasDerivAt_id' t).add_const (m : ℝ)).sub_const 1)
  convert hnum.div hden_d hden using 1
  simp only [acutePsi]
  field_simp [ht0.ne', hden]
  ring

private lemma hasDerivAt_acutePhiExt {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (acutePhiExt m)
      (2 * acutePsi m t / ((t - 1) * (t + (m : ℝ) - 1)) ^ 2) t := by
  refine (hasDerivAt_acutePhi hm ht).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds ht.ne'] with x hx
  exact acutePhiExt_of_ne hx

private lemma hasDerivAt_acuteH {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (acuteH m)
      (-4 * t * ((m : ℝ) - 1) * Real.log t / (t ^ 2 + (m : ℝ) - 1) ^ 2) t := by
  change HasDerivAt (fun x : ℝ ↦
    Real.log (x ^ 2 + (m : ℝ) - 1) - 2 * x ^ 2 * Real.log x / (x ^ 2 + (m : ℝ) - 1))
    (-4 * t * ((m : ℝ) - 1) * Real.log t / (t ^ 2 + (m : ℝ) - 1) ^ 2) t
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hA : 0 < t ^ 2 + (m : ℝ) - 1 := by nlinarith
  have hdA := (((hasDerivAt_id' t).fun_pow 2).add_const (m : ℝ)).sub_const 1
  have hlogA := hdA.log hA.ne'
  have hnum := (((hasDerivAt_id' t).fun_pow 2).const_mul 2).fun_mul (Real.hasDerivAt_log ht.ne')
  convert hlogA.fun_sub (hnum.div hdA hA.ne') using 1
  field_simp [ht.ne', hA.ne']
  ring

private lemma hasDerivAt_acuteR {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (_ht : 0 < t) :
    HasDerivAt (acuteR m)
      (2 * (t + (m : ℝ) - 1) * ((m : ℝ) - 1) * (1 - t) / (t ^ 2 + (m : ℝ) - 1) ^ 2) t := by
  change HasDerivAt (fun x : ℝ ↦ (x + (m : ℝ) - 1) ^ 2 / (x ^ 2 + (m : ℝ) - 1))
    (2 * (t + (m : ℝ) - 1) * ((m : ℝ) - 1) * (1 - t) / (t ^ 2 + (m : ℝ) - 1) ^ 2) t
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hA : 0 < t ^ 2 + (m : ℝ) - 1 := by nlinarith
  have hnum := (((hasDerivAt_id' t).add_const (m : ℝ)).sub_const 1).fun_pow 2
  have hdA := (((hasDerivAt_id' t).fun_pow 2).add_const (m : ℝ)).sub_const 1
  convert hnum.div hdA hA.ne' using 1
  field_simp [hA.ne']
  ring

private lemma continuousOn_acuteD {m : ℕ} (hm : 3 ≤ m) (r : ℝ) :
    ContinuousOn (acuteD m r) (Ici 1) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  intro t ht
  have ht0 : 0 < t := by linarith [mem_Ici.1 ht]
  have hA : t ^ 2 + (m : ℝ) - 1 ≠ 0 := by nlinarith
  have hH : ContinuousAt (acuteH m) t := by
    have hd1 : ContinuousAt (fun x : ℝ ↦ Real.log (x ^ 2 + (m : ℝ) - 1)) t :=
      (((continuousAt_id.pow 2).add continuousAt_const).sub continuousAt_const).log hA
    have hd2 : ContinuousAt (fun x : ℝ ↦ 2 * x ^ 2 * Real.log x / (x ^ 2 + (m : ℝ) - 1)) t :=
      ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
        (Real.continuousAt_log ht0.ne')).div
        (((continuousAt_id.pow 2).add continuousAt_const).sub continuousAt_const) hA
    exact hd1.sub hd2
  have hR : ContinuousAt (acuteR m) t :=
    (((continuousAt_id.add continuousAt_const).sub continuousAt_const).pow 2).div
      (((continuousAt_id.pow 2).add continuousAt_const).sub continuousAt_const) hA
  exact (hH.sub (continuousAt_const.mul hR)).continuousWithinAt

private lemma hasDerivAt_acuteD {m : ℕ} (hm : 3 ≤ m) {r t : ℝ} (hr : 1 < r) (ht : 1 < t) :
    HasDerivAt (acuteD m r)
      ((2 * (t + (m : ℝ) - 1) * ((m : ℝ) - 1) * (1 - t) / (t ^ 2 + (m : ℝ) - 1) ^ 2) *
        (acutePhiExt m t - acutePhiExt m r)) t := by
  change HasDerivAt (fun x : ℝ ↦ acuteH m x - acutePhi m r * acuteR m x) _ t
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have ht0 : 0 < t := by linarith
  have hd := (hasDerivAt_acuteH hm ht0).sub ((hasDerivAt_acuteR hm ht0).const_mul (acutePhi m r))
  convert hd using 1
  rw [acutePhiExt_of_ne ht.ne', acutePhiExt_of_ne hr.ne', acutePhi]
  have hA : t ^ 2 + (m : ℝ) - 1 ≠ 0 := by nlinarith
  have h1 : t - 1 ≠ 0 := (sub_pos.2 ht).ne'
  have h2 : t + (m : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hA, h1, h2]
  ring

private lemma acuteH_one (m : ℕ) : acuteH m 1 = Real.log (m : ℝ) := by
  simp [acuteH]

private lemma acuteR_one {m : ℕ} (hm : 3 ≤ m) : acuteR m 1 = (m : ℝ) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [acuteR]
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  field_simp [hm0]; ring

private lemma acuteBoundaryDiff_sub_one {m : ℕ} (hm : 3 ≤ m) :
    acuteBoundaryDiff m ((m : ℝ) - 1) = 0 := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have hsq : ((m : ℝ) - 1) ^ 2 + (m : ℝ) - 1 = (m : ℝ) * ((m : ℝ) - 1) := by ring
  have hlog : Real.log (((m : ℝ) - 1) ^ 2 + (m : ℝ) - 1) =
      Real.log (m : ℝ) + Real.log ((m : ℝ) - 1) := by
    rw [hsq, Real.log_mul hm0.ne' hm1.ne']
  rw [acuteBoundaryDiff, acutePhi, acuteH, acuteR, hlog]
  field_simp [hm0.ne', hm1.ne', hm2.ne',
    show (((m : ℝ) - 1) - 1) ≠ 0 by linarith,
    show (((m : ℝ) - 1) + (m : ℝ) - 1) ≠ 0 by linarith,
    show (((m : ℝ) - 1) ^ 2 + (m : ℝ) - 1) ≠ 0 by nlinarith]
  ring

private lemma hasDerivAt_acuteBoundaryDiff {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (acuteBoundaryDiff m)
      (-(2 * acutePsi m t / ((t - 1) * (t + (m : ℝ) - 1)) ^ 2) * ((m : ℝ) - acuteR m t)) t := by
  change HasDerivAt (fun x : ℝ ↦
    Real.log (m : ℝ) - (m : ℝ) * acutePhi m x - (acuteH m x - acutePhi m x * acuteR m x)) _ t
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have ht0 : 0 < t := by linarith
  have hd_phi := hasDerivAt_acutePhi hm ht
  have hd_H := hasDerivAt_acuteH hm ht0
  have hd_R := hasDerivAt_acuteR hm ht0
  have hd := ((hasDerivAt_const t (Real.log (m : ℝ))).sub (hd_phi.const_mul (m : ℝ))).sub
    (hd_H.sub (hd_phi.mul hd_R))
  convert hd using 1
  simp only [acutePhi, acuteR, acutePsi]
  have hA : t ^ 2 + (m : ℝ) - 1 ≠ 0 := by nlinarith
  have h1 : t - 1 ≠ 0 := (sub_pos.2 ht).ne'
  have h2 : t + (m : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hA, h1, h2]
  ring

private lemma acuteD_ge_self {m : ℕ} (hm : 3 ≤ m) {r t : ℝ} (hr : (m : ℝ) - 1 ≤ r) (ht : 1 ≤ t) :
    acuteD m r r ≤ acuteD m r t := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hr1 : 1 < r := by linarith
  obtain ⟨rstar, hrstar_oo, _, hpsi_pos, hpsi_neg⟩ := exists_unique_root_acutePsi hm
  have hphi_mono : StrictMonoOn (acutePhiExt m) (Icc 1 rstar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 rstar)
      ((continuousOn_acutePhiExt hm).mono (fun x hx ↦ hx.1)) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_acutePhiExt hm hx.1).deriv]
    exact div_pos (mul_pos two_pos (hpsi_pos x hx))
      (sq_pos_of_pos (mul_pos (sub_pos.2 hx.1) (by linarith [hx.1])))
  have hphi_anti : StrictAntiOn (acutePhiExt m) (Ici rstar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici rstar)
      ((continuousOn_acutePhiExt hm).mono (Ici_subset_Ici.2 hrstar_oo.1.le))
      fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx1 : 1 < x := hrstar_oo.1.trans hx
    rw [(hasDerivAt_acutePhiExt hm hx1).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos (hpsi_neg x hx))
      (sq_pos_of_pos (mul_pos (sub_pos.2 hx1) (by linarith)))
  have hbound_diff : 0 ≤ acuteBoundaryDiff m r := by
    have hcont_b : ContinuousOn (acuteBoundaryDiff m) (Ici ((m : ℝ) - 1)) := fun x hx ↦
      (hasDerivAt_acuteBoundaryDiff hm (by linarith [mem_Ici.1 hx])).continuousAt.continuousWithinAt
    have hmono_b : StrictMonoOn (acuteBoundaryDiff m) (Ici ((m : ℝ) - 1)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici ((m : ℝ) - 1)) hcont_b fun x hx ↦ ?_
      rw [interior_Ici] at hx
      have hx1 : 1 < x := by linarith [hx.out]
      have hpsi_x : acutePsi m x < 0 := hpsi_neg x (hrstar_oo.2.trans hx)
      rw [(hasDerivAt_acuteBoundaryDiff hm hx1).deriv]
      have hphi'_neg : 2 * acutePsi m x / ((x - 1) * (x + (m : ℝ) - 1)) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hpsi_x)
          (sq_pos_of_pos (mul_pos (sub_pos.2 hx1) (by linarith)))
      have hmR_pos : 0 < (m : ℝ) - acuteR m x := by
        rw [acuteR]
        have hA : 0 < x ^ 2 + (m : ℝ) - 1 := by nlinarith
        have hid : (m : ℝ) - (x + (m : ℝ) - 1) ^ 2 / (x ^ 2 + (m : ℝ) - 1) =
            ((m : ℝ) - 1) * (x - 1) ^ 2 / (x ^ 2 + (m : ℝ) - 1) := by
          field_simp [hA.ne']; ring
        rw [hid]
        exact div_pos (mul_pos (by linarith) (sq_pos_of_pos (sub_pos.2 hx1))) hA
      exact mul_pos (neg_pos.2 hphi'_neg) hmR_pos
    rw [← acuteBoundaryDiff_sub_one hm]
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact le_rfl
    · exact (hmono_b le_rfl hr hlt).le
  have h1_ge : acuteD m r r ≤ acuteD m r 1 := by
    have hdiff_eq : acuteD m r 1 - acuteD m r r = acuteBoundaryDiff m r := by
      rw [acuteD, acuteD, acuteH_one, acuteR_one hm, acuteBoundaryDiff]; ring
    linarith
  rcases lt_trichotomy t r with htr | rfl | hrt
  · have hpers : ∀ x ∈ Ioo 1 r, deriv (acuteD m r) x ≤ 0 →
        ∀ y ∈ Ioo x r, deriv (acuteD m r) y < 0 := fun x hx hdx y hy ↦ by
      have hx1 : 1 < x := hx.1
      have hy1 : 1 < y := hx1.trans hy.1
      have hAx : 0 < x ^ 2 + (m : ℝ) - 1 := by nlinarith
      have hAy : 0 < y ^ 2 + (m : ℝ) - 1 := by nlinarith
      have hRx : 2 * (x + (m : ℝ) - 1) * ((m : ℝ) - 1) * (1 - x) /
          (x ^ 2 + (m : ℝ) - 1) ^ 2 < 0 :=
        div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (mul_pos (mul_pos two_pos (by linarith)) (by linarith))
            (sub_neg.2 hx1)) (sq_pos_of_pos hAx)
      have hRy : 2 * (y + (m : ℝ) - 1) * ((m : ℝ) - 1) * (1 - y) /
          (y ^ 2 + (m : ℝ) - 1) ^ 2 < 0 :=
        div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (mul_pos (mul_pos two_pos (by linarith)) (by linarith))
            (sub_neg.2 hy1)) (sq_pos_of_pos hAy)
      rw [(hasDerivAt_acuteD hm hr1 hx1).deriv] at hdx
      have hphix : acutePhiExt m r ≤ acutePhiExt m x := by
        by_contra hlt; push Not at hlt
        linarith [mul_pos_of_neg_of_neg hRx (sub_neg.2 hlt)]
      have hphiy : acutePhiExt m r < acutePhiExt m y := by
        rcases le_or_gt y rstar with hy_le | hy_gt
        · have hx_lt : acutePhiExt m x < acutePhiExt m y :=
            hphi_mono ⟨hx1.le, hy.1.le.trans hy_le⟩ ⟨hy1.le, hy_le⟩ hy.1
          exact hphix.trans_lt hx_lt
        · exact hphi_anti hy_gt.le (hrstar_oo.2.le.trans hr) hy.2
      rw [(hasDerivAt_acuteD hm hr1 hy1).deriv]
      exact mul_neg_of_neg_of_pos hRy (sub_pos.2 hphiy)
    have hmin := (min_le_of_deriv_nonpos_persistent hr1
      ((continuousOn_acuteD hm r).mono (fun x hx ↦ hx.1)) hpers).1 t ⟨ht, htr.le⟩
    exact (le_min h1_ge le_rfl).trans hmin
  · exact le_rfl
  · have hmono_r : StrictMonoOn (acuteD m r) (Ici r) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici r)
        ((continuousOn_acuteD hm r).mono (Ici_subset_Ici.2 hr1.le))
        fun x hx ↦ ?_
      rw [interior_Ici] at hx
      have hx1 : 1 < x := hr1.trans hx
      have hAx : 0 < x ^ 2 + (m : ℝ) - 1 := by nlinarith
      have hRx : 2 * (x + (m : ℝ) - 1) * ((m : ℝ) - 1) * (1 - x) /
          (x ^ 2 + (m : ℝ) - 1) ^ 2 < 0 :=
        div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (mul_pos (mul_pos two_pos (by linarith)) (by linarith))
            (sub_neg.2 hx1)) (sq_pos_of_pos hAx)
      have hphix : acutePhiExt m x < acutePhiExt m r :=
        hphi_anti (hrstar_oo.2.le.trans hr) (hrstar_oo.2.le.trans (hr.trans hx.out.le)) hx
      rw [(hasDerivAt_acuteD hm hr1 hx1).deriv]
      exact mul_pos_of_neg_of_neg hRx (sub_neg.2 hphix)
    exact (hmono_r le_rfl hrt.le hrt).le

/-! ### Part 3: Compactness, Minimizer Positivity, Two-Value Reduction, and Theorem 1 -/

private def unitSphereNonneg (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ‖x‖ = 1 ∧ ∀ j : Fin m, 0 ≤ x.ofLp j}

private lemma isCompact_unitSphereNonneg (m : ℕ) : IsCompact (unitSphereNonneg m) := by
  have heq : unitSphereNonneg m =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ∩
        ⋂ j : Fin m, {x : EuclideanSpace ℝ (Fin m) | 0 ≤ x.ofLp j} := by
    ext x
    simp [unitSphereNonneg]
  rw [heq]
  exact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).inter_right
    (isClosed_iInter fun j ↦
      isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j))

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_obtuseObj (ν₀ : ℝ) (m : ℕ) :
    Continuous (obtuseObj ν₀ (m := m)) := by
  have heq : obtuseObj ν₀ (m := m) = fun x ↦
      -(∑ j : Fin m, (x.ofLp j) ^ 2 * Real.log ((x.ofLp j) ^ 2)) +
        ν₀ * (∑ j : Fin m, x.ofLp j) ^ 2 := by
    ext x; rw [obtuseObj_eq, realCoordEntropy_eq, realCoordSum_eq]
  rw [heq]
  refine (continuous_sum_finset Finset.univ fun j _ ↦
    Real.continuous_mul_log.comp ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).pow 2)).neg.add
    (continuous_const.mul
      ((continuous_sum_finset Finset.univ fun j _ ↦
        PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).pow 2))

private lemma hasDerivAt_sq_mul_log_sq (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 * Real.log (t ^ 2)) (2 * u * (Real.log (u ^ 2) + 1)) u := by
  by_cases hu : u = 0
  · subst hu; simp only [mul_zero, zero_mul]
    rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Continuous (fun t : ℝ ↦ 2 * ‖|t| * Real.log |t|‖) :=
      continuous_const.mul (continuous_norm.comp (Real.continuous_mul_log.comp continuous_abs))
    have ht0 : Tendsto (fun t : ℝ ↦ 2 * ‖|t| * Real.log |t|‖) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (𝓝 0) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ht0.congr' (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun t ht ↦ ?_))
    have ht' : t ≠ 0 := mem_compl_singleton_iff.1 ht
    dsimp only; rw [slope_def_field, sub_zero, zero_pow two_ne_zero, zero_mul, sub_zero,
      show t ^ 2 * Real.log (t ^ 2) / t = 2 * (t * Real.log |t|) by
        rw [← sq_abs t, Real.log_pow, sq_abs]; push_cast; field_simp [ht']]
    simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (zero_lt_two' ℝ)]
  · have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
      convert (hasDerivAt_id' u).fun_pow 2 using 1; ring
    convert hsq.fun_mul (hsq.log (pow_ne_zero 2 hu)) using 1; field_simp [hu]

private lemma sum_sq_of_norm_eq_one {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    ∑ i : Fin n, (x.ofLp i) ^ 2 = 1 := by
  rw [← one_pow 2, ← hx, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma realCoordSum_ge_one_of_mem {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ unitSphereNonneg m) : 1 ≤ realCoordSum x := by
  rw [realCoordSum_eq, ← sum_sq_of_norm_eq_one hx.1]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq_le : (x.ofLp i) ^ 2 ≤ 1 := by
    rw [← sum_sq_of_norm_eq_one hx.1]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x.ofLp j)) (Finset.mem_univ i)
  have hle1 : x.ofLp i ≤ 1 := by nlinarith [hx.2 i]
  nlinarith [hx.2 i]

private lemma minimizer_pos_of_mem {m : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {xstar : EuclideanSpace ℝ (Fin m)} (hx : xstar ∈ unitSphereNonneg m)
    (hmin : IsMinOn (obtuseObj (-κ)) (unitSphereNonneg m) xstar) :
    ∀ j : Fin m, 0 < xstar.ofLp j := by
  intro k
  by_contra hk; push Not at hk
  have hxk : xstar.ofLp k = 0 := le_antisymm hk (hx.2 k)
  have hsum1 := sum_sq_of_norm_eq_one hx.1
  have hex_j : ∃ j : Fin m, xstar.ofLp j ≠ 0 := by
    by_contra h0; push Not at h0
    simp [h0] at hsum1
  obtain ⟨j, hj⟩ := hex_j
  have hxj : 0 < xstar.ofLp j := lt_of_le_of_ne (hx.2 j) hj.symm
  have hjk : j ≠ k := by rintro rfl; linarith
  let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ WithLp.toLp 2 fun i : Fin m ↦
    if i = j then Real.cos t * xstar.ofLp j
    else if i = k then Real.sin t * xstar.ofLp j
    else xstar.ofLp i
  have hγ0 : γ 0 = xstar := by
    ext i
    dsimp [γ]
    by_cases hij : i = j
    · simp [hij]
    · by_cases hik : i = k
      · subst hik; simp [hjk.symm, hxk]
      · simp [hij, hik]
  have hγ_mem : ∀ t ∈ Icc 0 (Real.pi / 2), γ t ∈ unitSphereNonneg m := fun t ht ↦ by
    have hcos : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hsin : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [EuclideanSpace.norm_eq]
      have hk_er : k ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩
      have hsum_x : ∑ i : Fin m, (xstar.ofLp i) ^ 2 = (xstar.ofLp j) ^ 2 +
          ((xstar.ofLp k) ^ 2 + ∑ i ∈ (Finset.univ.erase j).erase k, (xstar.ofLp i) ^ 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hk_er]
      have hsq : ∑ i : Fin m, ‖(γ t).ofLp i‖ ^ 2 = ∑ i : Fin m, (xstar.ofLp i) ^ 2 := by
        simp only [Real.norm_eq_abs, sq_abs]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ hk_er, hsum_x]
        have hrest : ∑ i ∈ (Finset.univ.erase j).erase k, ((γ t).ofLp i) ^ 2 =
            ∑ i ∈ (Finset.univ.erase j).erase k, (xstar.ofLp i) ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hik : i ≠ k := (Finset.mem_erase.1 hi).1
            have hij : i ≠ j := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
            simp [γ, hij, hik]
        rw [hrest]
        simp only [γ, ↓reduceIte, hjk.symm, hxk, zero_pow two_ne_zero]
        linear_combination (xstar.ofLp j) ^ 2 * Real.cos_sq_add_sin_sq t
      rw [hsq, hsum1, Real.sqrt_one]
    · dsimp [γ]
      by_cases hij : i = j
      · simp [hij, mul_nonneg hcos hxj.le]
      · by_cases hik : i = k
        · subst hik; simp [hjk.symm, mul_nonneg hsin hxj.le]
        · simp [hij, hik, hx.2 i]
  have hd_ent : HasDerivAt (fun t ↦ realCoordEntropy (γ t)) 0 0 := by
    have hd_each : ∀ i : Fin m,
        HasDerivAt (fun t ↦ ((γ t).ofLp i) ^ 2 * Real.log (((γ t).ofLp i) ^ 2)) 0 0 := by
      intro i
      by_cases hij : i = j
      · subst hij
        have hcoord : HasDerivAt (fun t ↦ (γ t).ofLp i) 0 0 := by
          simpa [γ] using (Real.hasDerivAt_cos 0).mul_const (xstar.ofLp i)
        have hcomp := (hasDerivAt_sq_mul_log_sq (xstar.ofLp i)).comp_of_eq 0 hcoord
          (by simp [γ])
        convert hcomp using 1 <;> [rfl; ring]
      · by_cases hik : i = k
        · subst hik
          have hcoord : HasDerivAt (fun t ↦ (γ t).ofLp i) (xstar.ofLp j) 0 := by
            simpa [γ, hij] using (Real.hasDerivAt_sin 0).mul_const (xstar.ofLp j)
          have hcomp := (hasDerivAt_sq_mul_log_sq 0).comp_of_eq 0 hcoord (by simp [γ, hij])
          convert hcomp using 1 <;> [rfl; ring]
        · have hcoord : HasDerivAt (fun t ↦ (γ t).ofLp i) 0 0 := by
            simpa [γ, hij, hik] using hasDerivAt_const 0 (xstar.ofLp i)
          have hcomp := (hasDerivAt_sq_mul_log_sq (xstar.ofLp i)).comp_of_eq 0 hcoord
            (by simp [γ, hij, hik])
          convert hcomp using 1 <;> [rfl; ring]
    rw [show (fun t ↦ realCoordEntropy (γ t)) =
      fun t ↦ -∑ i : Fin m, ((γ t).ofLp i) ^ 2 * Real.log (((γ t).ofLp i) ^ 2) from
      by ext t; rw [realCoordEntropy_eq]]
    convert (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hd_each i).neg using 1
    simp
  have hd_sum : HasDerivAt (fun t ↦ realCoordSum (γ t)) (xstar.ofLp j) 0 := by
    have hd_each : ∀ i : Fin m,
        HasDerivAt (fun t ↦ (γ t).ofLp i) (if i = k then xstar.ofLp j else 0) 0 := by
      intro i
      by_cases hij : i = j
      · subst hij
        simpa [γ, hjk] using (Real.hasDerivAt_cos 0).mul_const (xstar.ofLp i)
      · by_cases hik : i = k
        · subst hik
          simpa [γ, hij] using (Real.hasDerivAt_sin 0).mul_const (xstar.ofLp j)
        · simpa [γ, hij, hik] using hasDerivAt_const 0 (xstar.ofLp i)
    rw [show (fun t ↦ realCoordSum (γ t)) = fun t ↦ ∑ i : Fin m, (γ t).ofLp i from
      by ext t; rw [realCoordSum_eq]]
    convert HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hd_each i using 1
    simp
  have hd_obj : HasDerivAt (fun t ↦ obtuseObj (-κ) (γ t))
      (-2 * κ * realCoordSum xstar * xstar.ofLp j) 0 := by
    rw [show (fun t ↦ obtuseObj (-κ) (γ t)) =
      fun t ↦ realCoordEntropy (γ t) + -κ * (realCoordSum (γ t)) ^ 2 from
      by ext t; rw [obtuseObj_eq]]
    convert hd_ent.fun_add ((hd_sum.fun_pow 2).const_mul (-κ)) using 1
    rw [hγ0]; ring
  have hderiv_neg : -2 * κ * realCoordSum xstar * xstar.ofLp j < 0 := by
    have hS1 : 1 ≤ realCoordSum xstar := realCoordSum_ge_one_of_mem hx
    have hpos : 0 < κ * realCoordSum xstar * xstar.ofLp j :=
      mul_pos (mul_pos hκ (by linarith)) hxj
    linarith
  have hsl : ∀ᶠ t in 𝓝[≠] 0, slope (fun s ↦ obtuseObj (-κ) (γ s)) 0 t < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 hd_obj).eventually (gt_mem_nhds hderiv_neg)
  obtain ⟨a, b, hab0, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 (eventually_nhdsWithin_iff.1 hsl)
  let t : ℝ := min (b / 2) (Real.pi / 4)
  have ht_pos : 0 < t := lt_min (half_pos hab0.2) (by linarith [Real.pi_pos])
  have ht_lt_pi : t ≤ Real.pi / 2 := (min_le_right _ _).trans (by linarith [Real.pi_pos])
  have ht_mem : t ∈ Ioo a b :=
    ⟨by linarith [hab0.1], by linarith [min_le_left (b / 2) (Real.pi / 4), hab0.2]⟩
  have hslope := hab ht_mem ht_pos.ne'
  rw [slope_def_field, sub_zero, hγ0, div_neg_iff] at hslope
  have hlt : obtuseObj (-κ) (γ t) < obtuseObj (-κ) xstar := by
    rcases hslope with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
  exact hlt.not_ge (hmin (hγ_mem t ⟨ht_pos.le, ht_lt_pi⟩))

private lemma exists_deriv_zero_of_three_roots {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioi 0))
    (hf_deriv : ∀ x ∈ Ioi 0, HasDerivAt f (f' x) x)
    (hf'_mono : StrictMonoOn f' (Ioi 0))
    {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hfa : f a = 0) (hfb : f b = 0) (hfc : f c = 0) : False := by
  obtain ⟨u, hu, hfu⟩ := exists_hasDerivAt_zero hab
    (hf_cont.mono fun x hx ↦ ha.trans_le hx.1)
    (fun x hx ↦ hf_deriv x (ha.trans hx.1)) (hfa.trans hfb.symm)
  obtain ⟨v, hv, hfv⟩ := exists_hasDerivAt_zero hbc
    (hf_cont.mono fun x hx ↦ ha.trans (hab.trans_le hx.1))
    (fun x hx ↦ hf_deriv x (ha.trans (hab.trans hx.1))) (hfb.trans hfc.symm)
  have hlt := hf'_mono (ha.trans hu.1) (ha.trans (hab.trans hv.1)) (hu.2.trans hv.1)
  linarith

private lemma atMostTwo_roots_of_strictMonoOn_deriv {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioi 0))
    (hf_deriv : ∀ x ∈ Ioi 0, HasDerivAt f (f' x) x)
    (hf'_mono : StrictMonoOn f' (Ioi 0))
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfa : f a = 0) (hfb : f b = 0) (hfc : f c = 0) : False := by
  wlog h_ab : a < b generalizing a b
  · exact this hb ha hab.symm hbc hac hfb hfa (lt_of_le_of_ne (le_of_not_gt h_ab) hab.symm)
  rcases lt_trichotomy c a with hca | rfl | hac_lt
  · exact exists_deriv_zero_of_three_roots hf_cont hf_deriv hf'_mono hc hca h_ab hfc hfa hfb
  · exact hac rfl
  · rcases lt_trichotomy c b with hcb | rfl | hbc_lt
    · exact exists_deriv_zero_of_three_roots hf_cont hf_deriv hf'_mono ha hac_lt hcb hfa hfc hfb
    · exact hbc rfl
    · exact exists_deriv_zero_of_three_roots hf_cont hf_deriv hf'_mono ha h_ab hbc_lt hfa hfb hfc

/-- Nonnegative real vector version of Theorem 1. -/
theorem acute_entropy_ineq_real {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m ≤ p) (hp1 : p < 1) {x : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ = 1) (hx0 : ∀ j : Fin m, 0 ≤ x.ofLp j) :
    acuteMu0 m p * (realCoordSum x) ^ 2 - acuteMu1 m p ≤
      realCoordEntropy x / Real.log 2 := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hr_ge, _, _⟩ := rParam_ge_sub_one hm hpm hp1
  set r := Real.sqrt p / Real.sqrt (qParam m p)
  let κ : ℝ := acuteMu0 m p * Real.log 2
  have hκ_eq : κ = acutePhi m r := acuteMu0_mul_log_two hm hpm hp1
  have hκ_pos : 0 < κ := mul_pos (acuteMu0_pos hm hpm hp1) hlog2_pos
  have hne_set : (unitSphereNonneg m).Nonempty := by
    let x₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ : Fin m ↦ (Real.sqrt m)⁻¹
    refine ⟨x₀, ?_, fun _ ↦ inv_nonneg.2 (Real.sqrt_nonneg _)⟩
    rw [EuclideanSpace.norm_eq]
    simp [x₀, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hm0.le, mul_inv_cancel₀ hm0.ne']
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ := (isCompact_unitSphereNonneg m).exists_isMinOn hne_set
    (continuous_obtuseObj (-κ) m).continuousOn
  have hxstar_pos : ∀ j : Fin m, 0 < xstar.ofLp j :=
    minimizer_pos_of_mem hκ_pos hxstar_mem hxstar_min
  have hxstar_ne : ∀ j : Fin m, xstar.ofLp j ≠ 0 := fun j ↦ (hxstar_pos j).ne'
  have hloc_min : IsLocalMinOn (obtuseObj (-κ)) {w | ‖w‖ = 1} xstar := by
    let U : Set (EuclideanSpace ℝ (Fin m)) := {w | ∀ j : Fin m, 0 < w.ofLp j}
    have hU_eq : U = ⋂ j : Fin m,
        (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp j) ⁻¹' Ioi 0 := by
      ext w; simp [U]
    have hU_open : IsOpen U := hU_eq ▸ isOpen_iInter_of_finite fun j ↦
      isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j)
    have hmem_nhds : {w : EuclideanSpace ℝ (Fin m) | ‖w‖ = 1} ∩ U ∈
        𝓝[{w : EuclideanSpace ℝ (Fin m) | ‖w‖ = 1}] xstar :=
      inter_mem_nhdsWithin _ (hU_open.mem_nhds hxstar_pos)
    refine Filter.Eventually.mono hmem_nhds fun w hw ↦ ?_
    exact hxstar_min ⟨hw.1, fun j ↦ (hw.2 j).le⟩
  obtain ⟨l, hl_grad, hl_hess⟩ :=
    obtuse_localMin_lagrange (-κ) hxstar_mem.1 hxstar_ne hloc_min
  let g : ℝ → ℝ := fun t ↦ t * (2 * Real.log t + 1 + l) + κ * realCoordSum xstar
  let g' : ℝ → ℝ := fun t ↦ 2 * Real.log t + 3 + l
  have hg_root : ∀ j : Fin m, g (xstar.ofLp j) = 0 := fun j ↦ by
    have hj := hl_grad j
    rw [obtuseLagrangeGrad_apply] at hj
    have hlog_sq : Real.log ((xstar.ofLp j) ^ 2) = 2 * Real.log (xstar.ofLp j) := by
      rw [Real.log_pow]; norm_num
    rw [hlog_sq] at hj
    dsimp [g]
    linear_combination -(1 / 2 : ℝ) * hj
  have hg_cont : ContinuousOn g (Ioi 0) := fun t ht ↦
    ((continuousAt_id.mul (((continuousAt_const.mul
      (Real.continuousAt_log ht.out.ne')).add continuousAt_const).add continuousAt_const)).add
      continuousAt_const).continuousWithinAt
  have hg_deriv : ∀ t ∈ Ioi 0, HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.log s + 1 + l) (2 * t⁻¹) t := by
      convert (((Real.hasDerivAt_log ht.out.ne').const_mul 2).add_const 1).add_const l using 1
    have h2 := ((hasDerivAt_id' t).fun_mul h1).add_const (κ * realCoordSum xstar)
    convert h2 using 1
    dsimp [g']
    field_simp [ht.out.ne']
    ring
  have hg'_mono : StrictMonoOn g' (Ioi 0) := fun a ha b hb hab ↦ by
    dsimp [g']; linarith [Real.strictMonoOn_log ha hb hab]
  have hhess_le : ∀ i k : Fin m, i ≠ k → xstar.ofLp i = xstar.ofLp k →
      g' (xstar.ofLp i) ≤ 0 := fun i k hik h_eq ↦ by
    let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun a : Fin m ↦
      if a = i then 1 else if a = k then -1 else 0
    have hk_er : k ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩
    have hxy : ⟪xstar, y⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hk_er]
      have hrest : ∑ a ∈ (Finset.univ.erase i).erase k, ⟪xstar.ofLp a, y.ofLp a⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by
          have hak : a ≠ k := (Finset.mem_erase.1 ha).1
          have hai : a ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
          simp [y, hai, hak]
      rw [hrest, add_zero]
      simp [y, hik.symm, h_eq, RCLike.inner_apply, conj_trivial]
    have hy_sum : ∑ a : Fin m, y.ofLp a = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hk_er]
      have hrest : ∑ a ∈ (Finset.univ.erase i).erase k, y.ofLp a = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by
          have hak : a ≠ k := (Finset.mem_erase.1 ha).1
          have hai : a ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
          simp [y, hai, hak]
      rw [hrest, add_zero]
      simp [y, hik.symm]
    have hquad := hl_hess y hxy
    have hquad_eval : (∑ a : Fin m, ∑ b : Fin m,
        obtuseLagrangeHess (-κ) xstar l a b * y.ofLp a * y.ofLp b) =
        -4 * g' (xstar.ofLp i) := by
      simp_rw [obtuseLagrangeHess_apply]
      have hdiag : (∑ a : Fin m,
          -2 * (Real.log ((xstar.ofLp a) ^ 2) + 3 + l) * (y.ofLp a) ^ 2) =
          -4 * g' (xstar.ofLp i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hk_er]
        have hrest : ∑ a ∈ (Finset.univ.erase i).erase k,
            -2 * (Real.log ((xstar.ofLp a) ^ 2) + 3 + l) * (y.ofLp a) ^ 2 = 0 :=
          Finset.sum_eq_zero fun a ha ↦ by
            have hak : a ≠ k := (Finset.mem_erase.1 ha).1
            have hai : a ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
            simp [y, hai, hak]
        rw [hrest, add_zero]
        have hlog_sq : Real.log ((xstar.ofLp k) ^ 2) = 2 * Real.log (xstar.ofLp k) := by
          rw [Real.log_pow]; norm_num
        simp only [y, ↓reduceIte, hik.symm, h_eq, hlog_sq, g']
        ring
      have hoff : (∑ a : Fin m, ∑ b : Fin m, 2 * (-κ) * y.ofLp a * y.ofLp b) = 0 := by
        calc
          (∑ a : Fin m, ∑ b : Fin m, 2 * (-κ) * y.ofLp a * y.ofLp b) =
              2 * (-κ) * (∑ a : Fin m, y.ofLp a) * (∑ b : Fin m, y.ofLp b) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [hy_sum, mul_zero]
      have hdiag_sum : (∑ a : Fin m, ∑ b : Fin m,
          (-2 * (Real.log ((xstar.ofLp b) ^ 2) + 3 + l) * (if a = b then 1 else 0)) *
            y.ofLp a * y.ofLp b) =
          ∑ a : Fin m, -2 * (Real.log ((xstar.ofLp a) ^ 2) + 3 + l) * (y.ofLp a) ^ 2 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp; ring
        · intro b _ hba; simp [hba.symm]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      calc
        (∑ a : Fin m, ∑ b : Fin m, (-2 * (Real.log ((xstar.ofLp b) ^ 2) + 3 + l) *
            (if a = b then 1 else 0) + 2 * (-κ)) * y.ofLp a * y.ofLp b) =
            (∑ a : Fin m, ∑ b : Fin m, (-2 * (Real.log ((xstar.ofLp b) ^ 2) + 3 + l) *
              (if a = b then 1 else 0)) * y.ofLp a * y.ofLp b) +
              (∑ a : Fin m, ∑ b : Fin m, 2 * (-κ) * y.ofLp a * y.ofLp b) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
        _ = -4 * g' (xstar.ofLp i) := by rw [hdiag_sum, hoff, add_zero, hdiag]
    linarith
  let vals : Finset ℝ := Finset.univ.image (fun j : Fin m ↦ xstar.ofLp j)
  have hvals_ne : vals.Nonempty := ⟨xstar.ofLp ⟨0, by omega⟩, Finset.mem_image.2
    ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  have hvals_pos : ∀ s ∈ vals, 0 < s := fun s hs ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hs; exact hxstar_pos j
  have hvals_root : ∀ s ∈ vals, g s = 0 := fun s hs ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hs; exact hg_root j
  have hvals_card : vals.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hgt
    exact atMostTwo_roots_of_strictMonoOn_deriv hg_cont hg_deriv hg'_mono
      (hvals_pos a ha) (hvals_pos b hb) (hvals_pos c hc) hab hac hbc
      (hvals_root a ha) (hvals_root b hb) (hvals_root c hc)
  have hex_r' : ∃ t ≥ (1 : ℝ), obtuseObj (-κ) xstar = acuteD m r t := by
    have hcard_pos : 1 ≤ vals.card := Finset.one_le_card.2 hvals_ne
    have hcases : vals.card = 1 ∨ vals.card = 2 := by omega
    rcases hcases with h1 | h2
    · obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h1
      have hx_eq : ∀ j : Fin m, xstar.ofLp j = s := fun j ↦ by
        have hmem : xstar.ofLp j ∈ vals := Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
        rw [hs, Finset.mem_singleton] at hmem
        exact hmem
      have hs_sq : s ^ 2 = (m : ℝ)⁻¹ := by
        have h1sum := sum_sq_of_norm_eq_one hxstar_mem.1
        simp_rw [hx_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1sum
        exact eq_inv_of_mul_eq_one_right (by linarith)
      have hent : realCoordEntropy xstar = acuteH m 1 := by
        rw [realCoordEntropy_eq, acuteH_one]
        simp_rw [hx_eq, hs_sq, Real.log_inv, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hm0.ne']
      have hsum : (realCoordSum xstar) ^ 2 = acuteR m 1 := by
        rw [realCoordSum_eq, acuteR_one hm]
        simp_rw [hx_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [mul_pow, hs_sq]
        field_simp [hm0.ne']
      refine ⟨1, le_rfl, ?_⟩
      rw [obtuseObj_eq, hent, hsum, acuteD, hκ_eq]
      ring
    · obtain ⟨a, b, hab_ne, hvals_eq⟩ := Finset.card_eq_two.1 h2
      have hordered : ∃ s₁ s₂ : ℝ, s₁ < s₂ ∧ vals = {s₁, s₂} := by
        rcases lt_or_gt_of_ne hab_ne with hlt | hgt
        · exact ⟨a, b, hlt, hvals_eq⟩
        · exact ⟨b, a, hgt, by rw [hvals_eq, Finset.pair_comm]⟩
      obtain ⟨s₁, s₂, hs_lt, hvals_pair⟩ := hordered
      have hs₁_mem : s₁ ∈ vals := by rw [hvals_pair]; simp
      have hs₂_mem : s₂ ∈ vals := by rw [hvals_pair]; simp
      have hs₁_pos : 0 < s₁ := hvals_pos s₁ hs₁_mem
      have hs₂_pos : 0 < s₂ := hvals_pos s₂ hs₂_mem
      obtain ⟨u, hu_oo, hu_deriv⟩ := exists_hasDerivAt_zero hs_lt
        (hg_cont.mono fun t ht ↦ hs₁_pos.trans_le ht.1)
        (fun t ht ↦ hg_deriv t (hs₁_pos.trans ht.1))
        ((hvals_root s₁ hs₁_mem).trans (hvals_root s₂ hs₂_mem).symm)
      have hs₂_deriv : 0 < g' s₂ := by
        have hlt := hg'_mono (hs₁_pos.trans hu_oo.1) hs₂_pos hu_oo.2
        linarith
      obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.1 hs₂_mem
      have hrest : ∀ j : Fin m, j ≠ i₀ → xstar.ofLp j = s₁ := fun j hj ↦ by
        have hj_mem : xstar.ofLp j ∈ vals := Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
        rw [hvals_pair, Finset.mem_insert, Finset.mem_singleton] at hj_mem
        rcases hj_mem with h_s1 | h_s2
        · exact h_s1
        · exfalso
          have hle := hhess_le j i₀ hj (h_s2.trans hi₀.symm)
          rw [h_s2] at hle
          linarith
      let r' : ℝ := s₂ / s₁
      have hr'_gt : 1 < r' := (one_lt_div hs₁_pos).2 hs_lt
      have hs₂_eq : s₂ = r' * s₁ := (div_mul_cancel₀ s₂ hs₁_pos.ne').symm
      have hA_pos : 0 < r' ^ 2 + (m : ℝ) - 1 := by nlinarith
      have hsum1 : 1 = (r' ^ 2 + (m : ℝ) - 1) * s₁ ^ 2 := by
        nth_rw 1 [← sum_sq_of_norm_eq_one hxstar_mem.1]
        rw [sum_single_const (by omega) i₀ (s₂ ^ 2) (s₁ ^ 2) (fun j ↦ (xstar.ofLp j) ^ 2)
            (by rw [hi₀]) (fun j hj ↦ by rw [hrest j hj]), hs₂_eq]
        ring
      have hs₁_sq : s₁ ^ 2 = (r' ^ 2 + (m : ℝ) - 1)⁻¹ :=
        eq_inv_of_mul_eq_one_right hsum1.symm
      have hs₂_sq : s₂ ^ 2 = r' ^ 2 / (r' ^ 2 + (m : ℝ) - 1) := by
        rw [hs₂_eq, mul_pow, hs₁_sq, div_eq_mul_inv]
      have hent : realCoordEntropy xstar = acuteH m r' := by
        rw [realCoordEntropy_eq,
          sum_single_const (by omega) i₀ (s₂ ^ 2 * Real.log (s₂ ^ 2))
            (s₁ ^ 2 * Real.log (s₁ ^ 2))
            (fun j ↦ (xstar.ofLp j) ^ 2 * Real.log ((xstar.ofLp j) ^ 2))
            (by rw [hi₀]) (fun j hj ↦ by rw [hrest j hj]),
          hs₂_sq, hs₁_sq,
          Real.log_div (pow_ne_zero 2 (by linarith : r' ≠ 0)) hA_pos.ne', Real.log_inv,
          Real.log_pow, acuteH]
        push_cast
        field_simp [hA_pos.ne']
        ring
      have hsum_sq : (realCoordSum xstar) ^ 2 = acuteR m r' := by
        rw [realCoordSum_eq, sum_single_const (by omega) i₀ s₂ s₁ (fun j ↦ xstar.ofLp j)
          hi₀ hrest, hs₂_eq, show r' * s₁ + ((m : ℝ) - 1) * s₁ = (r' + (m : ℝ) - 1) * s₁ by ring,
          mul_pow, hs₁_sq, acuteR, div_eq_mul_inv]
      refine ⟨r', hr'_gt.le, ?_⟩
      rw [obtuseObj_eq, hent, hsum_sq, acuteD, hκ_eq]
      ring
  obtain ⟨t, ht1, ht_eq⟩ := hex_r'
  have hD_le : acuteD m r r ≤ obtuseObj (-κ) x := by
    calc
      acuteD m r r ≤ acuteD m r t := acuteD_ge_self hm hr_ge ht1
      _ = obtuseObj (-κ) xstar := ht_eq.symm
      _ ≤ obtuseObj (-κ) x := hxstar_min ⟨hx, hx0⟩
  have hmu1 := neg_acuteMu1_mul_log_two hm hpm hp1
  dsimp only at hmu1
  rw [← hmu1, obtuseObj_eq] at hD_le
  have hmul : acuteMu0 m p * (realCoordSum x) ^ 2 * Real.log 2 - acuteMu1 m p * Real.log 2 ≤
      realCoordEntropy x := by
    dsimp [κ] at hD_le
    linarith
  rw [le_div_iff₀ hlog2_pos]
  linarith

/-- Closed left-endpoint version of Theorem 1 for
$p \in [(m - 1) / m, 1)$. -/
theorem acute_entropy_ineq_of_le {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m ≤ p) (hp1 : p < 1)
    (z : EuclideanSpace ℂ (Fin m)) (hz : ‖z‖ = 1) :
    acuteMu0 m p * ‖complexCoordSum z‖ ^ 2 - acuteMu1 m p ≤ complexCoordEntropyLog2 z := by
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j : Fin m ↦ ‖z.ofLp j‖
  have hx_norm : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hzn : ‖z‖ = Real.sqrt (∑ j : Fin m, ‖z.ofLp j‖ ^ 2) := by rw [EuclideanSpace.norm_eq]
    simpa [x, Real.norm_eq_abs, sq_abs, ← hzn] using hz
  have hx_nonneg : ∀ j : Fin m, 0 ≤ x.ofLp j := fun j ↦ norm_nonneg (z.ofLp j)
  have hreal := acute_entropy_ineq_real hm hpm hp1 hx_norm hx_nonneg
  have hent_eq : realCoordEntropy x / Real.log 2 = complexCoordEntropyLog2 z := by
    rw [realCoordEntropy_eq, complexCoordEntropyLog2_eq, neg_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [x, Real.logb, mul_div_assoc]
  have hsum_le : ‖complexCoordSum z‖ ^ 2 ≤ (realCoordSum x) ^ 2 := by
    have htri : ‖complexCoordSum z‖ ≤ realCoordSum x := by
      rw [complexCoordSum_eq, realCoordSum_eq]
      exact norm_sum_le Finset.univ (fun j ↦ z.ofLp j)
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hmu0_pos : 0 ≤ acuteMu0 m p := (acuteMu0_pos hm hpm hp1).le
  linarith [mul_le_mul_of_nonneg_left hsum_le hmu0_pos]

/-- Theorem 1 (`\label{thm:acute-ineq}`, `main.tex:105--117`, Theorem 2 of Holevo--Utkin):
for $m \ge 3$, $p \in ((m - 1) / m, 1)$, and $\|z\|_2 = 1$,
$-\sum_{j=1}^m |z_j|^2 \log_2 |z_j|^2 \ge \mu_0(p) |\sum_{j=1}^m z_j|^2 - \mu_1(p)$. -/
theorem acute_entropy_ineq {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1)
    (z : EuclideanSpace ℂ (Fin m)) (hz : ‖z‖ = 1) :
    acuteMu0 m p * ‖complexCoordSum z‖ ^ 2 - acuteMu1 m p ≤ complexCoordEntropyLog2 z :=
  acute_entropy_ineq_of_le hm hpm.le hp1 z hz

/-- Equality attainment in Theorem 1 for any $z \in \mathbb{C}^m$ equivalent up to coordinate
permutation and global phase to `acuteModelVec m hm p` $= (\sqrt{q}, \dots, \sqrt{q}, \sqrt{p})$. -/
theorem acute_entropy_eq_of_isUpToPermPhase_acuteModelVec {m : ℕ} (hm : 3 ≤ m)
    {p : ℝ} (hpm : ((m : ℝ) - 1) / m ≤ p) (hp1 : p < 1)
    {z : EuclideanSpace ℂ (Fin m)} (hz : IsUpToPermPhase z (acuteModelVec m (by omega) p)) :
    complexCoordEntropyLog2 z = acuteMu0 m p * ‖complexCoordSum z‖ ^ 2 - acuteMu1 m p := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨_, hq_inv, hp_eq⟩ := rParam_ge_sub_one hm hpm hp1
  set r := Real.sqrt p / Real.sqrt (qParam m p)
  have hp0 : 0 < p := p_pos_of_le hm hpm
  have hq0 : 0 < qParam m p := qParam_pos_of_lt hm hp1
  have hsq : 0 < Real.sqrt (qParam m p) := Real.sqrt_pos.2 hq0
  have hsp : Real.sqrt p = r * Real.sqrt (qParam m p) := by
    dsimp [r]; rw [div_mul_cancel₀ _ hsq.ne']
  have hA : 0 < r ^ 2 + (m : ℝ) - 1 := by nlinarith [sq_nonneg r]
  have hr_pos : 0 < r := div_pos (Real.sqrt_pos.2 hp0) hsq
  have hent_real : realCoordEntropy (acuteModelVec m (by omega) p) = acuteH m r := by
    rw [realCoordEntropy_eq, sum_single_const (by omega) ⟨m - 1, by omega⟩
      (Real.sqrt p ^ 2 * Real.log (Real.sqrt p ^ 2))
      (Real.sqrt (qParam m p) ^ 2 * Real.log (Real.sqrt (qParam m p) ^ 2))
      (fun j ↦ ((acuteModelVec m (by omega) p).ofLp j) ^ 2 *
        Real.log (((acuteModelVec m (by omega) p).ofLp j) ^ 2))
      (by simp [acuteModelVec_apply])
      (fun j hj ↦ by simp [acuteModelVec_apply, show j.1 ≠ m - 1 from fun h ↦ hj (Fin.ext h)]),
      Real.sq_sqrt hp0.le, Real.sq_sqrt hq0.le, hq_inv, hp_eq,
      Real.log_div (pow_ne_zero 2 hr_pos.ne') hA.ne', Real.log_inv, Real.log_pow, acuteH]
    push_cast
    field_simp [hA.ne']
    ring
  have hsum_real : (realCoordSum (acuteModelVec m (by omega) p)) ^ 2 = acuteR m r := by
    rw [realCoordSum_acuteModelVec, hsp,
      show r * Real.sqrt (qParam m p) + ((m : ℝ) - 1) * Real.sqrt (qParam m p) =
        (r + (m : ℝ) - 1) * Real.sqrt (qParam m p) by ring,
      mul_pow, Real.sq_sqrt hq0.le, hq_inv, acuteR, div_eq_mul_inv]
  rw [hz.complexCoordEntropyLog2_eq, hz.norm_complexCoordSum_sq_eq, hent_real, hsum_real]
  have hmul : acuteH m r =
      acuteMu0 m p * Real.log 2 * acuteR m r - acuteMu1 m p * Real.log 2 := by
    have h0 : acuteMu0 m p * Real.log 2 = acutePhi m r := acuteMu0_mul_log_two hm hpm hp1
    have h1 : (-acuteMu1 m p) * Real.log 2 = acuteD m r r := neg_acuteMu1_mul_log_two hm hpm hp1
    rw [acuteD, ← h0] at h1
    linarith
  rw [hmul, sub_div, mul_assoc, mul_comm (Real.log 2) (acuteR m r), ← mul_assoc,
    mul_div_cancel_right₀ _ hlog2_pos.ne', mul_div_cancel_right₀ _ hlog2_pos.ne']

/-- Every acute pyramid pure state `pyramidStateAB m (Real.sqrt p) (Real.sqrt (qParam m p)) j`
attains equality in Theorem 1 for $m \ge 3$ and $p \in [(m - 1) / m, 1)$. -/
theorem pyramidStateAB_attains_acute_entropy {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m ≤ p) (hp1 : p < 1) (j : Fin m) :
    complexCoordEntropyLog2 (pyramidStateAB m (Real.sqrt p) (Real.sqrt (qParam m p)) j) =
      acuteMu0 m p * ‖complexCoordSum
        (pyramidStateAB m (Real.sqrt p) (Real.sqrt (qParam m p)) j)‖ ^ 2 - acuteMu1 m p :=
  acute_entropy_eq_of_isUpToPermPhase_acuteModelVec hm hpm hp1
    (pyramidStateAB_isUpToPermPhase_acuteModelVec (by omega) p j)

/-- At the boundary $p = (m - 1) / m$, the symmetric pyramid axis vector `pyramidAxisVec m`
also attains equality in Theorem 1. -/
theorem pyramidAxisVec_attains_acute_entropy_boundary {m : ℕ} (hm : 3 ≤ m) :
    complexCoordEntropyLog2 (pyramidAxisVec m) =
      acuteMu0 m (((m : ℝ) - 1) / m) * ‖complexCoordSum (pyramidAxisVec m)‖ ^ 2 -
        acuteMu1 m (((m : ℝ) - 1) / m) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let p : ℝ := ((m : ℝ) - 1) / m
  have hp1 : p < 1 := by dsimp [p]; rw [div_lt_one hm0]; linarith
  have hp_ge : ((m : ℝ) - 1) / m ≤ p := le_rfl
  set r := Real.sqrt p / Real.sqrt (qParam m p)
  have hr_eq : r = (m : ℝ) - 1 := by
    have hq_val : qParam m p = ((m : ℝ) * ((m : ℝ) - 1))⁻¹ := by
      rw [qParam_eq]
      dsimp [p]
      field_simp [hm0.ne', hm1.ne']
      ring
    have hp_pos : 0 < p := p_pos_of_le hm hp_ge
    have hq_pos : 0 < qParam m p := qParam_pos_of_lt hm hp1
    have hsq_eq : r ^ 2 = ((m : ℝ) - 1) ^ 2 := by
      dsimp [r]
      rw [div_pow, Real.sq_sqrt hp_pos.le, Real.sq_sqrt hq_pos.le, hq_val]
      dsimp [p]
      field_simp [hm0.ne', hm1.ne']
    have hr_pos : 0 < r := div_pos (Real.sqrt_pos.2 hp_pos) (Real.sqrt_pos.2 hq_pos)
    nlinarith
  have hent : complexCoordEntropyLog2 (pyramidAxisVec m) = Real.log (m : ℝ) / Real.log 2 := by
    rw [complexCoordEntropyLog2_eq]
    have hterm : ∀ j : Fin m,
        ‖(pyramidAxisVec m).ofLp j‖ ^ 2 * Real.logb 2 (‖(pyramidAxisVec m).ofLp j‖ ^ 2) =
          -((m : ℝ)⁻¹ * (Real.log (m : ℝ) / Real.log 2)) := fun j ↦ by
      rw [pyramidAxisVec_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hm0.le,
        Real.logb, Real.log_inv]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hm0.ne', hlog2_pos.ne']
  have hsum : ‖complexCoordSum (pyramidAxisVec m)‖ ^ 2 = (m : ℝ) := by
    rw [complexCoordSum_eq]
    simp_rw [pyramidAxisVec_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [show (m : ℂ) * (((Real.sqrt m : ℝ)⁻¹ : ℝ) : ℂ) =
      (((m : ℝ) * (Real.sqrt m)⁻¹ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg hm0.le (inv_nonneg.2 (Real.sqrt_nonneg _))),
      mul_pow, inv_pow, Real.sq_sqrt hm0.le]
    field_simp [hm0.ne']
  have hbd := acuteBoundaryDiff_sub_one hm
  rw [acuteBoundaryDiff, ← hr_eq] at hbd
  have hmu0 : acuteMu0 m p * Real.log 2 = acutePhi m r :=
    acuteMu0_mul_log_two hm hp_ge hp1
  have hmu1 : (-acuteMu1 m p) * Real.log 2 = acuteD m r r :=
    neg_acuteMu1_mul_log_two hm hp_ge hp1
  rw [acuteD] at hmu1
  have hmul : Real.log (m : ℝ) =
      acuteMu0 m p * Real.log 2 * (m : ℝ) - acuteMu1 m p * Real.log 2 := by
    rw [← hmu0] at hbd hmu1
    linarith
  rw [hent, hsum, hmul, sub_div, mul_assoc, mul_comm (Real.log 2) (m : ℝ), ← mul_assoc,
    mul_div_cancel_right₀ _ hlog2_pos.ne', mul_div_cancel_right₀ _ hlog2_pos.ne']

end Papers.arxiv_2606_14698

end

end
