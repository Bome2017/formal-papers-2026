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

public import Papers.arxiv_2609_08794.NegThetaRecur
public import Papers.arxiv_2609_08794.QShiftedResidues

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Section 4 Parameters, Quotient Denominator, and Summation Helpers

Defines the Section 4 parameters $\gamma = (1 - \xi) / \xi$, $u = -\sqrt{\xi(1 - \xi)}$,
$\lambda = -u / \arctan_{-\theta}(\gamma^{-1/2})$, $z_0 = \lambda^{-1}$, the denominator
$g(z) = \cos_{-\theta}(uz) + \gamma^{1/2}\sin_{-\theta}(uz)$, and the quotient
`negR1Quot θ ξ z` extending $R^1(z) / ((1 - \xi)z)$ analytically across $z = 0$, together
with coefficient bounds and Fubini/antidiagonal summation helpers for Sections 4.1 and 4.2 of
`arXiv:2609.08794`.

## Main declarations

- `negGamma`, `negU`, `negLambda`, `negZ0`: Section 4 parameters $\gamma$, $u$, $\lambda$, and
  $z_0 = \lambda^{-1}$.
- `negG`, `negR1Quot`: denominator $g(z)$ and quotient
  $(\cos_{-\theta}(uz) - \gamma^{-1/2}\sin_{-\theta}(uz)) / g(z)$.
- `analyticAt_negG_zero`, `analyticAt_negR1Quot_zero`, `exists_pos_negG_ne_zero`: local
  analyticity and nonvanishing around $z = 0$.
- `abs_negR_le_of_pos`, `abs_negS_le_of_pos`, `tsum_antidiagonal_eq_tsum_comm`,
  `sum_Icc_one_succ_eq_sum_antidiagonal`, `norm_negR_antidiag_le`: absolute convergence and
  antidiagonal summation helpers.

## Source correspondence

Corresponds to Section 4 preamble (lines 1208--1214) and equations around Section 4.1--4.2
(lines 1244--1294 and 1408--1419) of `arXiv:2609.08794`.

-/

public section

namespace Papers.arxiv_2609_08794

open Filter Set Topology Complex
open scoped Topology

/-! ### Section 4 parameters: `negGamma`, `negU`, `negLambda`, `negZ0` -/

/-- Parameter $\gamma = (1 - \xi) / \xi > 0$ for $\xi \in (0, 1)$. -/
noncomputable def negGamma (ξ : ℝ) : ℝ := (1 - ξ) / ξ

/-- Parameter $u = -\sqrt{\xi(1 - \xi)} = (\xi - 1)\gamma^{-1/2} = -\xi\gamma^{1/2}$. -/
noncomputable def negU (ξ : ℝ) : ℝ := -Real.sqrt (ξ * (1 - ξ))

/-- Decay parameter $\lambda = -u / \arctan_{-\theta}(\gamma^{-1/2})$. -/
noncomputable def negLambda (θ ξ : ℝ) : ℝ :=
  Real.sqrt (ξ * (1 - ξ)) / qArctan (-θ) (Real.sqrt (ξ / (1 - ξ)))

/-- Dominant singularity $z_0 = \lambda^{-1}$. -/
noncomputable def negZ0 (θ ξ : ℝ) : ℝ := (negLambda θ ξ)⁻¹

lemma negGamma_def (ξ : ℝ) : negGamma ξ = (1 - ξ) / ξ := by
  unfold negGamma; rfl

lemma negU_def (ξ : ℝ) : negU ξ = -Real.sqrt (ξ * (1 - ξ)) := by
  unfold negU; rfl

lemma negLambda_def (θ ξ : ℝ) :
    negLambda θ ξ = Real.sqrt (ξ * (1 - ξ)) / qArctan (-θ) (Real.sqrt (ξ / (1 - ξ))) := by
  unfold negLambda; rfl

lemma negZ0_def (θ ξ : ℝ) : negZ0 θ ξ = (negLambda θ ξ)⁻¹ := by
  unfold negZ0; rfl

lemma negGamma_pos {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) : 0 < negGamma ξ :=
  div_pos (sub_pos.mpr hξ1) hξ0

lemma negU_neg {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) : negU ξ < 0 := by
  rw [negU_def, neg_lt_zero]
  exact Real.sqrt_pos.mpr (mul_pos hξ0 (sub_pos.mpr hξ1))

lemma negU_sq {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) : negU ξ ^ 2 = ξ * (1 - ξ) := by
  rw [negU_def, neg_sq, Real.sq_sqrt (mul_nonneg hξ0 (sub_nonneg.mpr hξ1))]

lemma negU_abs_le_half {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) : |negU ξ| ≤ 1 / 2 := by
  have hsq : |negU ξ| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [sq_abs, negU_sq hξ0 hξ1]
    nlinarith [sq_nonneg (ξ - 1 / 2)]
  nlinarith [abs_nonneg (negU ξ)]

lemma inv_sqrt_negGamma_eq (ξ : ℝ) :
    (Real.sqrt (negGamma ξ))⁻¹ = Real.sqrt (ξ / (1 - ξ)) := by
  rw [negGamma_def, ← Real.sqrt_inv ((1 - ξ) / ξ), inv_div]

lemma negU_eq_neg_xi_mul_sqrt_negGamma {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    negU ξ = -ξ * Real.sqrt (negGamma ξ) := by
  rw [negU_def, negGamma_def]
  have h : ξ * (1 - ξ) = ξ ^ 2 * ((1 - ξ) / ξ) := by field_simp [hξ0.ne']
  rw [h, Real.sqrt_mul (sq_nonneg ξ), Real.sqrt_sq hξ0.le]
  ring

lemma negU_eq_xi_sub_one_mul_inv_sqrt_negGamma {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    negU ξ = (ξ - 1) * (Real.sqrt (negGamma ξ))⁻¹ := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ1
  rw [negU_def, inv_sqrt_negGamma_eq ξ]
  have h : ξ * (1 - ξ) = (1 - ξ) ^ 2 * (ξ / (1 - ξ)) := by field_simp [h1ξ.ne']
  rw [h, Real.sqrt_mul (sq_nonneg (1 - ξ)), Real.sqrt_sq h1ξ.le]
  ring

lemma negLambda_eq_neg_u_div_qArctan (θ ξ : ℝ) :
    negLambda θ ξ = -negU ξ / qArctan (-θ) ((Real.sqrt (negGamma ξ))⁻¹) := by
  rw [negLambda_def, negU_def, neg_neg, inv_sqrt_negGamma_eq ξ]

lemma negLambda_pos (θ : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) : 0 < negLambda θ ξ := by
  rw [negLambda_def]
  refine div_pos (Real.sqrt_pos.mpr (mul_pos hξ0 (sub_pos.mpr hξ1))) ?_
  rw [qArctan_pos_iff]
  exact Real.sqrt_pos.mpr (div_pos hξ0 (sub_pos.mpr hξ1))

lemma negZ0_pos (θ : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) : 0 < negZ0 θ ξ :=
  inv_pos.mpr (negLambda_pos θ hξ0 hξ1)

lemma negLambda_inv {θ : ℝ} (hθ : θ < 0) (ξ : ℝ) : negLambda θ⁻¹ ξ = negLambda θ ξ := by
  rw [negLambda_def, negLambda_def, show -(θ⁻¹) = (-θ)⁻¹ by ring, qArctan_inv (neg_pos.mpr hθ)]

lemma negZ0_inv {θ : ℝ} (hθ : θ < 0) (ξ : ℝ) : negZ0 θ⁻¹ ξ = negZ0 θ ξ := by
  rw [negZ0_def, negZ0_def, negLambda_inv hθ]

lemma negU_mul_negZ0 (θ : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    negU ξ * negZ0 θ ξ = -qArctan (-θ) (Real.sqrt (ξ / (1 - ξ))) := by
  have hs : 0 < Real.sqrt (ξ * (1 - ξ)) := Real.sqrt_pos.mpr (mul_pos hξ0 (sub_pos.mpr hξ1))
  rw [negZ0_def, negLambda_def, negU_def, inv_div]
  field_simp [hs.ne']

lemma neg_negU_mul_negZ0 (θ : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    -negU ξ * negZ0 θ ξ = qArctan (-θ) (Real.sqrt (ξ / (1 - ξ))) := by
  rw [neg_mul, negU_mul_negZ0 θ hξ0 hξ1, neg_neg]

lemma negLambda_gt_neg_u_div_qCosFirstZero (θ : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    -negU ξ / qCosFirstZero (-θ) < negLambda θ ξ := by
  have hs : 0 < Real.sqrt (ξ * (1 - ξ)) := Real.sqrt_pos.mpr (mul_pos hξ0 (sub_pos.mpr hξ1))
  have ha_pos : 0 < qArctan (-θ) (Real.sqrt (ξ / (1 - ξ))) :=
    (qArctan_pos_iff (-θ)).mpr (Real.sqrt_pos.mpr (div_pos hξ0 (sub_pos.mpr hξ1)))
  rw [negLambda_def, negU_def, neg_neg]
  exact div_lt_div_of_pos_left hs ha_pos (qArctan_lt_qCosFirstZero (-θ) _)

lemma neg_negU_mul_negZ0_lt_qCosFirstZero (θ : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    -negU ξ * negZ0 θ ξ < qCosFirstZero (-θ) := by
  rw [neg_negU_mul_negZ0 θ hξ0 hξ1]
  exact qArctan_lt_qCosFirstZero (-θ) _

/-! ### Denominator `negG` and quotient function `negR1Quot` -/

/-- Denominator $g(z) = \cos_{-\theta}(uz) + \gamma^{1/2}\sin_{-\theta}(uz)$ appearing in the
negative-$\theta$ generating functions. -/
noncomputable def negG (θ ξ : ℝ) (z : ℂ) : ℂ :=
  qCos (-θ) ((negU ξ : ℂ) * z) + (Real.sqrt (negGamma ξ) : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z)

/-- Analytic extension of $R^1(z) / ((1 - \xi)z)$ given by
$(\cos_{-\theta}(uz) - \gamma^{-1/2}\sin_{-\theta}(uz)) / g(z)$. -/
noncomputable def negR1Quot (θ ξ : ℝ) (z : ℂ) : ℂ :=
  (qCos (-θ) ((negU ξ : ℂ) * z) -
    ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z)) / negG θ ξ z

lemma negG_def (θ ξ : ℝ) (z : ℂ) :
    negG θ ξ z =
      qCos (-θ) ((negU ξ : ℂ) * z) +
        (Real.sqrt (negGamma ξ) : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z) := by
  unfold negG; rfl

lemma negR1Quot_def (θ ξ : ℝ) (z : ℂ) :
    negR1Quot θ ξ z =
      (qCos (-θ) ((negU ξ : ℂ) * z) -
        ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z)) / negG θ ξ z := by
  unfold negR1Quot; rfl

@[simp]
lemma negG_zero (θ ξ : ℝ) : negG θ ξ 0 = 1 := by
  simp [negG_def]

@[simp]
lemma negR1Quot_zero (θ ξ : ℝ) : negR1Quot θ ξ 0 = 1 := by
  simp [negR1Quot_def]

lemma negG_eq_neg_u (θ ξ : ℝ) (z : ℂ) :
    negG θ ξ z =
      qCos (-θ) (-(negU ξ : ℂ) * z) -
        (Real.sqrt (negGamma ξ) : ℂ) * qSin (-θ) (-(negU ξ : ℂ) * z) := by
  rw [negG_def, show -(negU ξ : ℂ) * z = -((negU ξ : ℂ) * z) by ring, qCos_neg, qSin_neg]
  ring

lemma negR1Quot_eq_neg_u (θ ξ : ℝ) (z : ℂ) :
    negR1Quot θ ξ z =
      (qCos (-θ) (-(negU ξ : ℂ) * z) +
        ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSin (-θ) (-(negU ξ : ℂ) * z)) /
      (qCos (-θ) (-(negU ξ : ℂ) * z) -
        (Real.sqrt (negGamma ξ) : ℂ) * qSin (-θ) (-(negU ξ : ℂ) * z)) := by
  rw [negR1Quot_def, negG_eq_neg_u,
    show -(negU ξ : ℂ) * z = -((negU ξ : ℂ) * z) by ring, qCos_neg, qSin_neg]
  ring

lemma negG_theta_neg_one (ξ : ℝ) (z : ℂ) :
    negG (-1) ξ z =
      Complex.cos ((negU ξ : ℂ) * z) +
        (Real.sqrt (negGamma ξ) : ℂ) * Complex.sin ((negU ξ : ℂ) * z) := by
  rw [negG_def, neg_neg, qCos_one, qSin_one]

lemma negR1Quot_eq_of_theta_neg_one (ξ : ℝ) (z : ℂ) :
    negR1Quot (-1) ξ z =
      (Complex.cos ((negU ξ : ℂ) * z) -
        ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * Complex.sin ((negU ξ : ℂ) * z)) /
      (Complex.cos ((negU ξ : ℂ) * z) +
        (Real.sqrt (negGamma ξ) : ℂ) * Complex.sin ((negU ξ : ℂ) * z)) := by
  rw [negR1Quot_def, negG_theta_neg_one, neg_neg, qCos_one, qSin_one]

lemma norm_negU_mul_lt_inv_of_lt_two {θ ξ : ℝ} (hθ0 : -1 < θ) (hθ : θ < 0)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) {z : ℂ} (hz : ‖z‖ < 2) :
    ‖(negU ξ : ℂ) * z‖ < (1 - (-θ))⁻¹ := by
  have h1q : 0 < 1 - (-θ) := by linarith
  have h1q_lt : 1 - (-θ) < 1 := by linarith
  have hinv_gt : 1 < (1 - (-θ))⁻¹ := (one_lt_inv₀ h1q).mpr h1q_lt
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hle : |negU ξ| * ‖z‖ ≤ (1 / 2) * ‖z‖ :=
    mul_le_mul_of_nonneg_right (negU_abs_le_half hξ0 hξ1) (norm_nonneg z)
  linarith

lemma analyticAt_qCos_of_pos {q : ℝ} (hq : 0 < q) {w : ℂ}
    (hw : q < 1 → w ∉ qPoleSet q) : AnalyticAt ℂ (qCos q) w := by
  rcases lt_or_ge q 1 with hlt | hge
  · exact analyticAt_qCos_of_notMem_qPoleSet hq hlt (hw hlt)
  · exact (differentiable_qCos_of_one_le hge).analyticAt w

lemma analyticAt_qSin_of_pos {q : ℝ} (hq : 0 < q) {w : ℂ}
    (hw : q < 1 → w ∉ qPoleSet q) : AnalyticAt ℂ (qSin q) w := by
  rcases lt_or_ge q 1 with hlt | hge
  · exact analyticAt_qSin_of_notMem_qPoleSet hq hlt (hw hlt)
  · exact (differentiable_qSin_of_one_le hge).analyticAt w

lemma analyticAt_negG_zero {θ : ℝ} (hθ : θ < 0) (ξ : ℝ) :
    AnalyticAt ℂ (negG θ ξ) 0 := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  have hlin : AnalyticAt ℂ (fun z : ℂ ↦ (negU ξ : ℂ) * z) 0 :=
    analyticAt_const.mul analyticAt_id
  have h0 : ∀ hlt : -θ < 1, (0 : ℂ) ∉ qPoleSet (-θ) := fun hlt ↦
    notMem_qPoleSet_of_norm_lt hq hlt (by simpa using inv_pos.mpr (sub_pos.mpr hlt))
  have hc : AnalyticAt ℂ (fun z : ℂ ↦ qCos (-θ) ((negU ξ : ℂ) * z)) 0 :=
    (analyticAt_qCos_of_pos hq (fun hlt ↦ by simpa using h0 hlt)).comp hlin
  have hs : AnalyticAt ℂ (fun z : ℂ ↦ qSin (-θ) ((negU ξ : ℂ) * z)) 0 :=
    (analyticAt_qSin_of_pos hq (fun hlt ↦ by simpa using h0 hlt)).comp hlin
  have heq : negG θ ξ = fun z : ℂ ↦
      qCos (-θ) ((negU ξ : ℂ) * z) +
        (Real.sqrt (negGamma ξ) : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z) :=
    funext (negG_def θ ξ)
  rw [heq]
  exact hc.add (analyticAt_const.mul hs)

lemma analyticAt_negR1Quot_zero {θ : ℝ} (hθ : θ < 0) (ξ : ℝ) :
    AnalyticAt ℂ (negR1Quot θ ξ) 0 := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  have hlin : AnalyticAt ℂ (fun z : ℂ ↦ (negU ξ : ℂ) * z) 0 :=
    analyticAt_const.mul analyticAt_id
  have h0 : ∀ hlt : -θ < 1, (0 : ℂ) ∉ qPoleSet (-θ) := fun hlt ↦
    notMem_qPoleSet_of_norm_lt hq hlt (by simpa using inv_pos.mpr (sub_pos.mpr hlt))
  have hc : AnalyticAt ℂ (fun z : ℂ ↦ qCos (-θ) ((negU ξ : ℂ) * z)) 0 :=
    (analyticAt_qCos_of_pos hq (fun hlt ↦ by simpa using h0 hlt)).comp hlin
  have hs : AnalyticAt ℂ (fun z : ℂ ↦ qSin (-θ) ((negU ξ : ℂ) * z)) 0 :=
    (analyticAt_qSin_of_pos hq (fun hlt ↦ by simpa using h0 hlt)).comp hlin
  have hg : AnalyticAt ℂ (negG θ ξ) 0 := analyticAt_negG_zero hθ ξ
  have hg0 : negG θ ξ 0 ≠ 0 := by simp
  have heq : negR1Quot θ ξ = fun z : ℂ ↦
      (qCos (-θ) ((negU ξ : ℂ) * z) -
        ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z)) / negG θ ξ z :=
    funext (negR1Quot_def θ ξ)
  rw [heq]
  exact (hc.sub (analyticAt_const.mul hs)).div hg hg0

lemma exists_pos_negG_ne_zero {θ : ℝ} (hθ : θ < 0) (ξ : ℝ) :
    ∃ r₀ > (0 : ℝ), r₀ ≤ 1 / 2 ∧
      (∀ z : ℂ, ‖z‖ < r₀ → negG θ ξ z ≠ 0) ∧
      AnalyticOnNhd ℂ (negG θ ξ) (Metric.ball 0 r₀) ∧
      AnalyticOnNhd ℂ (negR1Quot θ ξ) (Metric.ball 0 r₀) := by
  have hg_an := analyticAt_negG_zero hθ ξ
  have hr_an := analyticAt_negR1Quot_zero hθ ξ
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), negG θ ξ z ≠ 0 :=
    hg_an.continuousAt.eventually_ne (by simp)
  have hev := (hne.and hg_an.eventually_analyticAt).and hr_an.eventually_analyticAt
  obtain ⟨r, hr_pos, hr_mem⟩ := Metric.mem_nhds_iff.mp hev
  let r₀ : ℝ := min r (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_min hr_pos (by norm_num)
  refine ⟨r₀, hr₀_pos, min_le_right _ _, ?_, ?_, ?_⟩
  · intro z hz
    have hzb : z ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hz.trans_le (min_le_left _ _)
    exact (hr_mem hzb).1.1
  · intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hzb : z ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hz.trans_le (min_le_left _ _)
    exact (hr_mem hzb).1.2
  · intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hzb : z ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hz.trans_le (min_le_left _ _)
    exact (hr_mem hzb).2

/-! ### Reusable bounds and summation helpers for Section 4.1 -/

lemma ofReal_qFactorial (q : ℝ) (n : ℕ) :
    ((QAnalogue.qFactorial q n : ℝ) : ℂ) = QAnalogue.qFactorial (q : ℂ) n := by
  simpa using QAnalogue.map_qFactorial Complex.ofRealHom q n

lemma abs_negR_le_of_pos {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {j : ℕ} (_hj : 1 ≤ j) (m : ℕ) :
    |negR θ ξ (m + j) (m + 1)| ≤
      (negGamma ξ) ^ (-(((j - 1) / 2 : ℕ) : ℤ)) * (2 : ℝ) ^ (m + 1) := by
  have hγ_pos : 0 < negGamma ξ := negGamma_pos hξ0 hξ1
  have hdiag : |negR θ ξ (m + 1) (m + 1)| ≤ (2 : ℝ) ^ (m + 1) :=
    abs_negR_diag_le_two_pow hθ hξ0 hξ1 (m + 1) (Nat.succ_pos m)
  have hSdiag : |negS θ ξ (m + 1) (m + 1)| ≤ (2 : ℝ) ^ (m + 1) := by
    cases m with
    | zero => rw [zero_add, negS_one_one, abs_of_pos hξ0, pow_one]; linarith
    | succ k => rw [negS_diag θ ξ (by omega), abs_zero]; positivity
  rw [show m + j = (m + 1) + (j - 1) by omega]
  rcases Nat.even_or_odd (j - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2k : j - 1 = 2 * k := by omega
    have hdiv : (j - 1) / 2 = k := by omega
    rw [hdiv, h2k, negR_add_two_mul θ hξ0 hξ1 (Nat.succ_pos m) k, abs_mul, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_zpow,
      abs_of_pos (div_pos (sub_pos.mpr hξ1) hξ0), negGamma_def]
    exact mul_le_mul_of_nonneg_left hdiag (zpow_nonneg hγ_pos.le _)
  · have hdiv : (j - 1) / 2 = k := by omega
    rw [hdiv, hk, negR_add_two_mul_add_one θ hξ0 hξ1 (Nat.succ_pos m) k, abs_mul,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_zpow,
      abs_of_pos (div_pos (sub_pos.mpr hξ1) hξ0), negGamma_def]
    exact mul_le_mul_of_nonneg_left hSdiag (zpow_nonneg hγ_pos.le _)

lemma abs_negS_le_of_pos {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {j : ℕ} (_hj : 1 ≤ j) (m : ℕ) :
    |negS θ ξ (m + j) (m + 1)| ≤ (negGamma ξ) ^ ((j - 1) / 2) * (2 : ℝ) ^ (m + 1) := by
  have hγ_pos : 0 < negGamma ξ := negGamma_pos hξ0 hξ1
  have hdiag : |negR θ ξ (m + 1) (m + 1)| ≤ (2 : ℝ) ^ (m + 1) :=
    abs_negR_diag_le_two_pow hθ hξ0 hξ1 (m + 1) (Nat.succ_pos m)
  have hSdiag : |negS θ ξ (m + 1) (m + 1)| ≤ (2 : ℝ) ^ (m + 1) := by
    cases m with
    | zero => rw [zero_add, negS_one_one, abs_of_pos hξ0, pow_one]; linarith
    | succ k => rw [negS_diag θ ξ (by omega), abs_zero]; positivity
  rw [show m + j = (m + 1) + (j - 1) by omega]
  rcases Nat.even_or_odd (j - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2k : j - 1 = 2 * k := by omega
    have hdiv : (j - 1) / 2 = k := by omega
    rw [hdiv, h2k, negS_add_two_mul θ hξ0 hξ1 (Nat.succ_pos m) k, abs_mul, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
      abs_of_pos (div_pos (sub_pos.mpr hξ1) hξ0), negGamma_def]
    exact mul_le_mul_of_nonneg_left hSdiag (pow_nonneg hγ_pos.le _)
  · have hdiv : (j - 1) / 2 = k := by omega
    rw [hdiv, hk, negS_add_two_mul_add_one θ hξ0 hξ1 (Nat.succ_pos m) k, abs_mul,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
      abs_of_pos (div_pos (sub_pos.mpr hξ1) hξ0), negGamma_def]
    exact mul_le_mul_of_nonneg_left hdiag (pow_nonneg hγ_pos.le _)

lemma summable_norm_prod_of_geom_bound {f : ℕ → ℕ → ℂ} {C r₁ r₂ : ℝ}
    (hC : 0 ≤ C) (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ < 1)
    (hbound : ∀ m i : ℕ, ‖f m i‖ ≤ C * r₁ ^ m * r₂ ^ i) :
    Summable fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖ := by
  let u : ℕ → ℝ := fun m ↦ C * r₁ ^ m
  let v : ℕ → ℝ := fun i ↦ r₂ ^ i
  have hu : Summable u := (summable_geometric_of_lt_one hr₁0 hr₁1).mul_left C
  have hv : Summable v := summable_geometric_of_lt_one hr₂0 hr₂1
  have huv : Summable fun p : ℕ × ℕ ↦ u p.1 * v p.2 := by
    refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (mul_nonneg hC (pow_nonneg hr₁0 _))
      (pow_nonneg hr₂0 _)).mpr ⟨fun m ↦ hv.mul_left (u m), ?_⟩
    simpa only [tsum_mul_left] using hu.mul_right (∑' i : ℕ, v i)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) huv
  simpa only [u, v, mul_assoc] using hbound p.1 p.2

lemma tsum_antidiagonal_eq_tsum_comm {f : ℕ → ℕ → ℂ}
    (hnorm : Summable fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖) :
    Summable (fun k : ℕ ↦ ∑ p ∈ Finset.antidiagonal k, f p.1 p.2) ∧
    (∀ i : ℕ, Summable fun m : ℕ ↦ f m i) ∧
    Summable (fun i : ℕ ↦ ∑' m : ℕ, f m i) ∧
    (∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 p.2) = ∑' i : ℕ, ∑' m : ℕ, f m i := by
  let e : (Σ k : ℕ, Finset.antidiagonal k) ≃ ℕ × ℕ :=
    { toFun := fun x ↦ x.2.1
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨k, ⟨⟨m, i⟩, hp⟩⟩ ↦ by
        simp only [Finset.mem_antidiagonal] at hp; subst hp; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hf : Summable (Function.uncurry f) := hnorm.of_norm
  have hsig : Summable fun x : Σ k : ℕ, Finset.antidiagonal k ↦ f x.2.1.1 x.2.1.2 :=
    e.summable_iff.mpr hf
  have houter : Summable fun k : ℕ ↦ ∑ p ∈ Finset.antidiagonal k, f p.1 p.2 :=
    hsig.sigma.congr fun k ↦ by
      rw [tsum_fintype, ← Finset.sum_coe_sort (Finset.antidiagonal k) fun p ↦ f p.1 p.2]
  have hcol : ∀ i : ℕ, Summable fun m : ℕ ↦ f m i := fun i ↦
    hf.comp_injective (i := fun m ↦ (m, i)) fun _ _ h ↦ (Prod.mk.inj h).1
  have hsig_col : Summable fun p : Σ _ : ℕ, ℕ ↦ f p.2 p.1 :=
    (Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hf.prod_symm
  have hcol_outer : Summable fun i : ℕ ↦ ∑' m : ℕ, f m i :=
    hsig_col.sigma
  have heq_anti : (∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 p.2) =
      ∑' p : ℕ × ℕ, f p.1 p.2 := by
    have h1 : (∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 p.2) =
        ∑' k : ℕ, ∑' p : Finset.antidiagonal k, f p.1.1 p.1.2 :=
      tsum_congr fun k ↦ by
        rw [tsum_fintype, ← Finset.sum_coe_sort (Finset.antidiagonal k) fun p ↦ f p.1 p.2]
    rw [h1, ← hsig.tsum_sigma' (fun _ ↦ Summable.of_finite)]
    exact e.tsum_eq (Function.uncurry f)
  have heq_col : (∑' i : ℕ, ∑' m : ℕ, f m i) = ∑' p : ℕ × ℕ, f p.1 p.2 := by
    rw [← hsig_col.tsum_sigma' hcol]
    change (∑' x : Σ _ : ℕ, ℕ, (Function.uncurry fun i m ↦ f m i) (Equiv.sigmaEquivProd ℕ ℕ x)) = _
    rw [(Equiv.sigmaEquivProd ℕ ℕ).tsum_eq (Function.uncurry fun i m ↦ f m i)]
    exact (Equiv.prodComm ℕ ℕ).tsum_eq (Function.uncurry f)
  exact ⟨houter, hcol, hcol_outer, heq_anti.trans heq_col.symm⟩

lemma sum_Icc_one_succ_eq_sum_antidiagonal (f : ℕ → ℕ → ℂ) (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 (k + 1), f (k + 1 - j) (j - 1)) =
      ∑ p ∈ Finset.antidiagonal k, f p.1 p.2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  refine Finset.sum_bij (fun j _ ↦ k + 1 - j)
    (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have h₁ := Finset.mem_Icc.mp hj₁
      have h₂ := Finset.mem_Icc.mp hj₂
      omega)
    (fun m hm ↦ ⟨k + 1 - m, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hm; omega), by
      rw [Finset.mem_range] at hm; omega⟩)
    fun j hj ↦ ?_
  have hj' := Finset.mem_Icc.mp hj
  rw [show k - (k + 1 - j) = j - 1 by omega]

lemma one_sub_pow_mul_inv_negGamma_pow_le {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (i : ℕ) :
    (1 - ξ) ^ i * (negGamma ξ) ^ (-((i / 2 : ℕ) : ℤ)) ≤ 2 * (1 / 2 : ℝ) ^ i := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ1
  have hprod : ξ * (1 - ξ) ≤ 1 / 4 := by nlinarith [sq_nonneg (ξ - 1 / 2)]
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv, ← two_mul, zpow_neg, zpow_natCast, negGamma_def, ← inv_pow, inv_div, div_pow]
    have hmul : (1 - ξ) ^ (2 * k) * (ξ ^ k / (1 - ξ) ^ k) = (ξ * (1 - ξ)) ^ k := by
      have hne : (1 - ξ) ^ k ≠ 0 := pow_ne_zero k h1ξ.ne'
      rw [two_mul, pow_add, mul_pow]
      field_simp [hne]
    rw [hmul]
    calc (ξ * (1 - ξ)) ^ k ≤ (1 / 4 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hprod k
      _ = (1 / 2 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
      _ ≤ 2 * (1 / 2 : ℝ) ^ (2 * k) := by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (2 * k)]
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv, pow_succ, zpow_neg, zpow_natCast, negGamma_def, ← inv_pow, inv_div, div_pow]
    have hmul : (1 - ξ) ^ (2 * k) * (1 - ξ) * (ξ ^ k / (1 - ξ) ^ k) =
        (1 - ξ) * (ξ * (1 - ξ)) ^ k := by
      have hne : (1 - ξ) ^ k ≠ 0 := pow_ne_zero k h1ξ.ne'
      rw [two_mul, pow_add, mul_pow]
      field_simp [hne]
    rw [hmul]
    calc (1 - ξ) * (ξ * (1 - ξ)) ^ k ≤ 1 * (1 / 4 : ℝ) ^ k :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hprod k) (by positivity)
          zero_le_one
      _ = 2 * (1 / 2 : ℝ) ^ (2 * k + 1) := by rw [pow_succ, pow_mul]; norm_num; ring

lemma xi_pow_mul_negGamma_pow_le {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (i : ℕ) :
    ξ ^ i * (negGamma ξ) ^ (i / 2) ≤ 2 * (1 / 2 : ℝ) ^ i := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ1
  have hprod : ξ * (1 - ξ) ≤ 1 / 4 := by nlinarith [sq_nonneg (ξ - 1 / 2)]
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv, ← two_mul, pow_mul, negGamma_def, div_pow,
      show (ξ ^ 2) ^ k * ((1 - ξ) ^ k / ξ ^ k) = (ξ * (1 - ξ)) ^ k by
        have hne : ξ ^ k ≠ 0 := pow_ne_zero k hξ0.ne'
        calc (ξ ^ 2) ^ k * ((1 - ξ) ^ k / ξ ^ k)
            = ξ ^ k * ξ ^ k * ((1 - ξ) ^ k / ξ ^ k) := by rw [← mul_pow]; ring
          _ = (ξ * (1 - ξ)) ^ k := by field_simp [hne]; rw [mul_pow]]
    calc (ξ * (1 - ξ)) ^ k ≤ (1 / 4 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hprod k
      _ = (1 / 2 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
      _ ≤ 2 * (1 / 2 : ℝ) ^ (2 * k) := by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (2 * k)]
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv, pow_succ, pow_mul, negGamma_def, div_pow,
      show (ξ ^ 2) ^ k * ξ * ((1 - ξ) ^ k / ξ ^ k) = ξ * (ξ * (1 - ξ)) ^ k by
        have hne : ξ ^ k ≠ 0 := pow_ne_zero k hξ0.ne'
        calc (ξ ^ 2) ^ k * ξ * ((1 - ξ) ^ k / ξ ^ k)
            = ξ * (ξ ^ k * ξ ^ k * ((1 - ξ) ^ k / ξ ^ k)) := by rw [← mul_pow]; ring
          _ = ξ * (ξ * (1 - ξ)) ^ k := by field_simp [hne]; rw [mul_pow]]
    calc ξ * (ξ * (1 - ξ)) ^ k ≤ 1 * (1 / 4 : ℝ) ^ k :=
        mul_le_mul hξ1.le (pow_le_pow_left₀ (by positivity) hprod k) (by positivity) zero_le_one
      _ = 2 * (1 / 2 : ℝ) ^ (2 * k + 1) := by rw [pow_succ, pow_mul]; norm_num; ring

lemma norm_negR_antidiag_le {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (z : ℂ) (m i : ℕ) :
    ‖((ξ - 1 : ℂ) ^ i * (negR θ ξ (m + (i + 1)) (m + 1) : ℂ) /
        QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (i + 1)) * z ^ (m + i + 1)‖ ≤
      4 * ‖z‖ * (2 * ‖z‖) ^ m * ((1 / 2) * ‖z‖) ^ i := by
  have hfac : 1 ≤ QAnalogue.qFactorial (-θ) (i + 1) := one_le_qFactorial_neg hθ (i + 1)
  have hR := abs_negR_le_of_pos hθ hξ0 hξ1 (Nat.succ_pos i) m
  have hpow := one_sub_pow_mul_inv_negGamma_pow_le hξ0 hξ1 i
  have h1ξ : |ξ - 1| = 1 - ξ := by rw [abs_of_neg (by linarith)]; ring
  rw [show (ξ - 1 : ℂ) = ((ξ - 1 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_qFactorial,
    norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_of_nonneg (qFactorial_neg_pos hθ (i + 1)).le, norm_pow, h1ξ]
  have hdiv1 :
      (1 - ξ) ^ i * |negR θ ξ (m + (i + 1)) (m + 1)| / QAnalogue.qFactorial (-θ) (i + 1) ≤
        (1 - ξ) ^ i * |negR θ ξ (m + (i + 1)) (m + 1)| :=
    div_le_self (by positivity) hfac
  have hmul2 :
      (1 - ξ) ^ i * |negR θ ξ (m + (i + 1)) (m + 1)| ≤
        (1 - ξ) ^ i * ((negGamma ξ) ^ (-((i / 2 : ℕ) : ℤ)) * (2 : ℝ) ^ (m + 1)) :=
    mul_le_mul_of_nonneg_left (by simpa using hR) (pow_nonneg (sub_pos.mpr hξ1).le i)
  have hmul3 :
      (1 - ξ) ^ i * ((negGamma ξ) ^ (-((i / 2 : ℕ) : ℤ)) * (2 : ℝ) ^ (m + 1)) ≤
        (2 * (1 / 2 : ℝ) ^ i) * (2 : ℝ) ^ (m + 1) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  refine (mul_le_mul_of_nonneg_right (hdiv1.trans (hmul2.trans hmul3))
    (pow_nonneg (norm_nonneg z) _)).trans_eq ?_
  rw [pow_succ (2 : ℝ) m, show m + i + 1 = 1 + m + i by omega, pow_add, pow_add, pow_one,
    mul_pow, mul_pow]
  ring

lemma hasSum_qCos_neg_theta_mul {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    HasSum
      (fun j : ℕ ↦
        (-1 : ℂ) ^ j * ((negU ξ : ℂ) * z) ^ (2 * j) /
          QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * j))
      (qCos (-θ) ((negU ξ : ℂ) * z)) := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  rcases lt_or_ge (-θ) 1 with hlt | hge
  · refine hasSum_qCos_of_lt_one hq hlt ?_
    exact norm_negU_mul_lt_inv_of_lt_two (by linarith) hθ hξ0 hξ1 (by linarith)
  · exact hasSum_qCos_of_one_le hge _

lemma hasSum_qSin_neg_theta_mul {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    HasSum
      (fun j : ℕ ↦
        (-1 : ℂ) ^ j * ((negU ξ : ℂ) * z) ^ (2 * j + 1) /
          QAnalogue.qFactorial ((-θ : ℝ) : ℂ) (2 * j + 1))
      (qSin (-θ) ((negU ξ : ℂ) * z)) := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  rcases lt_or_ge (-θ) 1 with hlt | hge
  · refine hasSum_qSin_of_lt_one hq hlt ?_
    exact norm_negU_mul_lt_inv_of_lt_two (by linarith) hθ hξ0 hξ1 (by linarith)
  · exact hasSum_qSin_of_one_le hge _

end Papers.arxiv_2609_08794
