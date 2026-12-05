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

public import Papers.arxiv_2609_08794.NegThetaSingularities

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Eigenfunction Positivity and Radius of Convergence for Negative $\theta$

Formalizes the remainder of Section 4.2 of `arXiv:2609.08794` for $\theta < 0$ and $\xi \in (0, 1)$,
constructing the limiting eigenfunction $h_{\theta, \xi}$, proving analyticity of the pole
numerator `negThetaPF θ ξ y`, extending the generating-function identity across $|z| < z_0$, and
proving Lemmas 4.10 (`roc_hatP_theta_le-1`) and 4.11 (`h_pos_thetale-1`).

## Main declarations

- `analytic_powerSeries_extension`: analytic extension of power-series convergence from a small
  disk to the full disk of analyticity of $f$.
- `hNeg`, `continuous_hNeg`, `tendsto_hNeg_atTop`, `hNeg_eq_arctan`: negative-$\theta$ limiting
  eigenfunction $h_{\theta, \xi}$, its continuity on $\mathbb{R}$, $\lim_{y \to +\infty} h(y) = 1$,
  and agreement with the $\arctan_{-\theta}$ formula in Theorem 1.1(iii).
- `negThetaPF`, `exists_analyticOnNhd_negThetaPF`, `hasSum_gf_neg_theta`: holomorphic numerator
  $(z_0 - z)\,\hat{P}_{\xi, y, \theta}(z)$ on a disk $|z| < z_1$ with $z_1 > z_0$, and generating
  function convergence on all of $|z| < z_0$.
- `tendsto_persistenceProbStarted_mul_pow_neg`, `hNeg_pos`, `exists_bound_hNeg`: strict
  positivity and boundedness of $h_{\theta, \xi}$ and simple-pole limit $p_n^{\xi, y} z_0^n \to
  c\, h_{\theta, \xi}(y) / z_0$.
- `roc_hatP_theta_le_negZ0`, `simple_pole_negThetaPExt_and_hNeg_pos`: Lemma 4.10
  (`roc_hatP_theta_le-1`) and Lemma 4.11 (`h_pos_thetale-1`).

## Source correspondence

Corresponds to Section 4.2 (Lemmas 4.10 and 4.11, `\label{roc_hatP_theta_le-1}`,
`\eqref{def_eigenfunction_neg_theta}`, and `\label{h_pos_thetale-1}`, lines 1524--1567) of
`arXiv:2609.08794`.

-/

public section

namespace Papers.arxiv_2609_08794

open Filter Set Topology Complex
open scoped ENNReal Topology

/-! ### 1. Power-series disk extension helper -/

private lemma hasFPowerSeriesAt_of_summable_ball {a : ℕ → ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsumm : ∀ z : ℂ, ‖z‖ < r₀ → Summable fun n : ℕ ↦ ‖a n‖ * ‖z‖ ^ n) :
    HasFPowerSeriesAt (fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
  let r : NNReal := ⟨r₀ / 2, by positivity⟩
  have hr_pos : (0 : NNReal) < r := by change (0 : ℝ) < r₀ / 2; linarith
  have hr_lt : (r : ℝ) < r₀ := by change r₀ / 2 < r₀; linarith
  have hs_r : Summable fun n : ℕ ↦ ‖a n‖ * (r : ℝ) ^ n := by
    simpa [Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg] using hsumm (r : ℂ) (by
      simpa [Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg] using hr_lt)
  have hle_rad : (r : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ (∑' k : ℕ, ‖a k‖ * (r : ℝ) ^ k) fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact hs_r.le_tsum n fun k _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg k)
  refine HasFPowerSeriesOnBall.hasFPowerSeriesAt
    ⟨hle_rad, ENNReal.coe_pos.mpr hr_pos, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
  have hy' : ‖y‖ < (r : ℝ) := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hy)
  have hy_summ : Summable fun n : ℕ ↦ a n * y ^ n :=
    Summable.of_norm_bounded (hsumm y (lt_trans hy' hr_lt)) fun n ↦ by rw [norm_mul, norm_pow]
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
    hy_summ.hasSum

/-- Analytic power-series extension: if $\sum a_n z^n = f(z)$ on $|z| < r_0$ and $f$ is analytic
on $|z| < r$, then $\sum a_n z^n = f(z)$ with absolute convergence on all of $|z| < r$. -/
lemma analytic_powerSeries_extension {a : ℕ → ℂ} {f : ℂ → ℂ} {r r₀ : ℝ}
    (_hr : 0 < r) (hr₀ : 0 < r₀)
    (hsumm : ∀ z : ℂ, ‖z‖ < r₀ → Summable fun n : ℕ ↦ ‖a n‖ * ‖z‖ ^ n)
    (heq_small : ∀ z : ℂ, ‖z‖ < r₀ → (∑' n : ℕ, a n * z ^ n) = f z)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r)) {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) ∧ Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) := by
  let ρ₁ : ℝ := (‖z‖ + r) / 2
  let ρ₂ : ℝ := (ρ₁ + r) / 2
  have hρ₁_gt : ‖z‖ < ρ₁ := by dsimp [ρ₁]; linarith
  have hρ₂_gt : ρ₁ < ρ₂ := by dsimp [ρ₁, ρ₂]; linarith
  have hρ₂_lt : ρ₂ < r := by dsimp [ρ₁, ρ₂]; linarith
  have hρ₁_pos : 0 < ρ₁ := lt_of_le_of_lt (norm_nonneg z) hρ₁_gt
  let ρ₂_nn : NNReal := ⟨ρ₂, (lt_trans hρ₁_pos hρ₂_gt).le⟩
  have hps_f :=
    (hf.differentiableOn.mono (Metric.closedBall_subset_ball hρ₂_lt)).hasFPowerSeriesOnBall
      (show (0 : NNReal) < ρ₂_nn from NNReal.coe_lt_coe.mp (lt_trans hρ₁_pos hρ₂_gt))
  have hev : (fun w : ℂ ↦ ∑' n : ℕ, a n * w ^ n) =ᶠ[𝓝 0] f := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with w hw
    exact heq_small w (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  rw [hps_f.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    (hasFPowerSeriesAt_of_summable_ball hr₀ hsumm) hev.symm] at hps_f
  have hz_eb : z ∈ Metric.eball (0 : ℂ) (ρ₂_nn : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < ρ₂_nn by
      rw [← NNReal.coe_lt_coe, coe_nnNorm]; exact lt_trans hρ₁_gt hρ₂_gt)
  have hρ₁_eb : (ρ₁ : ℂ) ∈ Metric.eball (0 : ℂ) (ρ₂_nn : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (show ‖(ρ₁ : ℂ)‖ < ρ₂ by
      simpa [Complex.norm_real, Real.norm_of_nonneg hρ₁_pos.le] using hρ₂_gt))
  have hsum_z : HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, sub_zero] using
      hps_f.hasSum_sub hz_eb
  have hsum_ρ₁ : HasSum (fun n : ℕ ↦ a n * (ρ₁ : ℂ) ^ n) (f ρ₁) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, sub_zero] using
      hps_f.hasSum_sub hρ₁_eb
  have hnorm_sum : Summable fun n : ℕ ↦ ‖a n * z ^ n‖ := by
    have hzero := hsum_ρ₁.summable.tendsto_atTop_zero.norm
    simp only [norm_zero] at hzero
    refine Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one
      (div_nonneg (norm_nonneg z) hρ₁_pos.le) ((div_lt_one hρ₁_pos).mpr hρ₁_gt)) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hzero.eventually (gt_mem_nhds one_pos)] with n hn
    rw [norm_norm]
    have heq_n : ‖a n * z ^ n‖ = ‖a n * (ρ₁ : ℂ) ^ n‖ * (‖z‖ / ρ₁) ^ n := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hρ₁_pos.le, div_pow ‖z‖ ρ₁ n]
      field_simp [(pow_pos hρ₁_pos n).ne']
    rw [heq_n]
    exact mul_le_of_le_one_left (pow_nonneg (div_nonneg (norm_nonneg z) hρ₁_pos.le) n) hn.le
  exact ⟨hsum_z, hnorm_sum⟩

/-! ### 2. The eigenfunction `hNeg` for $\theta < 0$ and $\xi \in (0, 1)$ -/

/-- Limiting eigenfunction $h_{\theta, \xi}(y)$ for $\theta < 0$ and $\xi \in (0, 1)$:
$\cos_{-\theta}(u z_0, -y)$ ($y > 0$) and $-\gamma^{1/2}\sin_{-\theta}(u z_0, y)$ ($y \le 0$). -/
noncomputable def hNeg (θ ξ y : ℝ) : ℝ :=
  if 0 < y then (qCosShift (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) (-y)).re
  else -Real.sqrt (negGamma ξ) * (qSinShift (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) y).re

lemma hNeg_def (θ ξ y : ℝ) :
    hNeg θ ξ y =
      if 0 < y then (qCosShift (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) (-y)).re
      else -Real.sqrt (negGamma ξ) * (qSinShift (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) y).re := by
  unfold hNeg; rfl

lemma hNeg_pos_y {θ ξ y : ℝ} (hy : 0 < y) :
    hNeg θ ξ y = (qCosShift (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) (-y)).re := by
  rw [hNeg_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

lemma hNeg_nonpos_y {θ ξ y : ℝ} (hy : y ≤ 0) :
    hNeg θ ξ y =
      -Real.sqrt (negGamma ξ) * (qSinShift (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) y).re := by
  rw [hNeg_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy)]

lemma hNeg_eq_arctan (θ ξ : ℝ) {hξ0 : 0 < ξ} {hξ1 : ξ < 1} (y : ℝ) :
    hNeg θ ξ y =
      if 0 < y then
        (qCosShift (-θ) ((qArctan (-θ) (Real.sqrt (ξ / (1 - ξ))) : ℝ) : ℂ) (-y)).re
      else
        Real.sqrt (1 - ξ) / Real.sqrt ξ *
          (qSinShift (-θ) ((qArctan (-θ) (Real.sqrt (ξ / (1 - ξ))) : ℝ) : ℂ) y).re := by
  have ha : ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) =
      -((qArctan (-θ) (Real.sqrt (ξ / (1 - ξ))) : ℝ) : ℂ) := by
    rw [← neg_negU_mul_negZ0 θ hξ0 hξ1]; push_cast; ring
  have hsqrt : Real.sqrt (negGamma ξ) = Real.sqrt (1 - ξ) / Real.sqrt ξ := by
    rw [negGamma_def, Real.sqrt_div (sub_pos.mpr hξ1).le]
  rw [hNeg_def, ha, qCosShift_neg, qSinShift_neg, Complex.neg_re, hsqrt]
  split_ifs <;> ring

lemma hNeg_zero_eq_cos {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    hNeg θ ξ 0 = (qCos (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ)).re := by
  have hg := congr_arg Complex.re (negG_negZ0 hθ hξ0 hξ1)
  rw [negG_def, ← Complex.ofReal_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hg
  rw [hNeg_nonpos_y le_rfl, qSinShift_zero]
  linarith

lemma hNeg_zero_pos {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    0 < hNeg θ ξ 0 := by
  rw [hNeg_zero_eq_cos hθ hξ0 hξ1]
  have hneg : ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) = -((-negU ξ * negZ0 θ ξ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hneg, qCos_neg]
  exact qCos_ofReal_re_pos_of_mem_Ico (neg_pos.mpr hθ)
    ⟨(mul_pos (neg_pos.mpr (negU_neg hξ0 hξ1)) (negZ0_pos θ hξ0 hξ1)).le,
      neg_negU_mul_negZ0_lt_qCosFirstZero θ hξ0 hξ1⟩

/-- Continuity of `hNeg θ ξ` on $\mathbb{R}$ for $\theta < 0$ and $\xi \in (0, 1)$. -/
theorem continuous_hNeg {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    Continuous (hNeg θ ξ) := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  let z : ℂ := ((negU ξ * negZ0 θ ξ : ℝ) : ℂ)
  have hc_pos : ContinuousOn (fun y : ℝ ↦ (qCosShift (-θ) z (-y)).re) (Set.Ici 0) :=
    Complex.continuous_re.continuousOn.comp
      ((continuousOn_qCosShift_snd hq z).comp continuous_neg.continuousOn
        fun _ hy ↦ neg_nonpos.mpr hy)
      (Set.mapsTo_univ _ _)
  have hc_neg : ContinuousOn (fun y : ℝ ↦ -Real.sqrt (negGamma ξ) * (qSinShift (-θ) z y).re)
      (Set.Iic 0) :=
    continuousOn_const.mul
      (Complex.continuous_re.continuousOn.comp (continuousOn_qSinShift_snd hq z)
        (Set.mapsTo_univ _ _))
  have h_ici : ContinuousOn (hNeg θ ξ) (Set.Ici 0) := by
    refine hc_pos.congr fun y hy ↦ ?_
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with h0 | hgt
    · rw [← h0, hNeg_zero_eq_cos hθ hξ0 hξ1]
      simp [z]
    · exact hNeg_pos_y hgt
  have h_iic : ContinuousOn (hNeg θ ξ) (Set.Iic 0) :=
    hc_neg.congr fun y hy ↦ hNeg_nonpos_y (Set.mem_Iic.mp hy)
  rw [← continuousOn_univ, ← Set.Ici_union_Iic (a := (0 : ℝ))]
  exact h_ici.union_of_isClosed h_iic isClosed_Ici isClosed_Iic

/-- Convergence $\lim_{y \to +\infty} h_{\theta, \xi}(y) = 1$ for $\theta < 0$ and
$\xi \in (0, 1)$. -/
theorem tendsto_hNeg_atTop {θ ξ : ℝ} (hθ : θ < 0) :
    Tendsto (hNeg θ ξ) atTop (𝓝 1) := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_qCosShift_neg_atTop hq (z := ((negU ξ * negZ0 θ ξ : ℝ) : ℂ)) fun hlt ↦
      ofReal_notMem_qPoleSet hq hlt _)
  rw [Complex.one_re] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  exact (hNeg_pos_y hy).symm

/-! ### 3. Holomorphic pole numerator `negThetaPF` and full-disk expansion -/

/-- Holomorphic numerator $(z_0 - z)\,\hat{P}_{\xi, y, \theta}(z)$ extending analytically across
$z_0 = \lambda^{-1}$ and all removable $q$-trigonometric poles. -/
noncomputable def negThetaPF (θ ξ y : ℝ) (z : ℂ) : ℂ :=
  if z = (negZ0 θ ξ : ℂ) then ((negC θ ξ * hNeg θ ξ y : ℝ) : ℂ)
  else ((negZ0 θ ξ : ℂ) - z) * negThetaPExt θ ξ y z

lemma negThetaPF_def (θ ξ y : ℝ) (z : ℂ) :
    negThetaPF θ ξ y z =
      if z = (negZ0 θ ξ : ℂ) then ((negC θ ξ * hNeg θ ξ y : ℝ) : ℂ)
      else ((negZ0 θ ξ : ℂ) - z) * negThetaPExt θ ξ y z := by
  unfold negThetaPF; rfl

@[simp]
lemma negThetaPF_at_pole (θ ξ y : ℝ) :
    negThetaPF θ ξ y (negZ0 θ ξ : ℂ) = ((negC θ ξ * hNeg θ ξ y : ℝ) : ℂ) := by
  simp [negThetaPF_def]

lemma negThetaPF_div_sub_eq {θ ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (y : ℝ)
    {z : ℂ} (hz : ‖z‖ < negZ0 θ ξ) :
    negThetaPF θ ξ y z / ((negZ0 θ ξ : ℂ) - z) = negThetaPExt θ ξ y z := by
  have hz_ne : z ≠ (negZ0 θ ξ : ℂ) := fun h ↦ by
    rw [h, Complex.norm_real, Real.norm_of_nonneg (negZ0_pos θ hξ0 hξ1).le] at hz
    exact lt_irrefl _ hz
  have hsub_ne : (negZ0 θ ξ : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
  rw [negThetaPF_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz_ne, mul_div_cancel_left₀ _ hsub_ne]

/-- Analyticity of `negThetaPF θ ξ y` on a strictly larger open disk $|z| < z_1$ with
$z_1 > z_0$. -/
theorem exists_analyticOnNhd_negThetaPF {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (y : ℝ) :
    ∃ z₁ : ℝ, negZ0 θ ξ < z₁ ∧ AnalyticOnNhd ℂ (negThetaPF θ ξ y) (Metric.ball 0 z₁) := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  have hz₀_pos : 0 < negZ0 θ ξ := negZ0_pos θ hξ0 hξ1
  let z₀ : ℂ := (negZ0 θ ξ : ℂ)
  obtain ⟨r₁, hr₁_gt, hRPF_an⟩ := exists_analyticOnNhd_negR1QuotPF hθ hξ0 hξ1
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) r₁ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hz₀_pos.le]
    exact hr₁_gt
  have hRPF_at : AnalyticAt ℂ (negR1QuotPF θ ξ) z₀ := hRPF_an z₀ hz₀_mem
  have hnot_z₀ : -θ < 1 → (negU ξ : ℂ) * z₀ ∉ qPoleSet (-θ) := fun hlt ↦ by
    dsimp only [z₀]; rw [← Complex.ofReal_mul]; exact ofReal_notMem_qPoleSet hq hlt _
  have hlin_at : AnalyticAt ℂ (fun w : ℂ ↦ (negU ξ : ℂ) * w) z₀ :=
    analyticAt_const.mul analyticAt_id
  have hcos0_at : AnalyticAt ℂ (fun w : ℂ ↦ qCos (-θ) ((negU ξ : ℂ) * w)) z₀ :=
    (analyticAt_qCos_of_pos hq hnot_z₀).comp hlin_at
  have hsin0_at : AnalyticAt ℂ (fun w : ℂ ↦ qSin (-θ) ((negU ξ : ℂ) * w)) z₀ :=
    (analyticAt_qSin_of_pos hq hnot_z₀).comp hlin_at
  let s : ℝ := if 0 < y then -y else y
  have hs_le : s ≤ 0 := by dsimp only [s]; split_ifs with hy <;> linarith
  have hss_at : AnalyticAt ℂ (fun w : ℂ ↦ qSinShift (-θ) ((negU ξ : ℂ) * w) s) z₀ :=
    (analyticAt_qSinShift_of_pos hq hs_le hnot_z₀).comp hlin_at
  have hcs_at : AnalyticAt ℂ (fun w : ℂ ↦ qCosShift (-θ) ((negU ξ : ℂ) * w) s) z₀ :=
    (analyticAt_qCosShift_of_pos hq hs_le hnot_z₀).comp hlin_at
  let ψ : ℂ → ℂ := dslope (negG θ ξ) z₀
  have hψ_an : AnalyticAt ℂ ψ z₀ := (analyticAt_negG_negZ0 hθ ξ).dslope z₀
  have hψ_ne : ψ z₀ ≠ 0 := by
    dsimp only [ψ]; rw [dslope_same]; exact deriv_negG_negZ0_ne_zero hθ hξ0 hξ1
  have hψ_ev : ∀ᶠ w in 𝓝 z₀, ψ w ≠ 0 := hψ_an.continuousAt.eventually_ne hψ_ne
  refine exists_ball_analyticOnNhd_of_closedBall hz₀_pos.le fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  by_cases hz0 : z = z₀
  · subst hz0
    let φP : ℂ → ℂ :=
      if 0 < y then
        fun w ↦
          (z₀ - w) *
              (((Real.sqrt (negGamma ξ))⁻¹ : ℂ) *
                qSinShift (-θ) ((negU ξ : ℂ) * w) (-y)) +
            negR1QuotPF θ ξ w * qCosShift (-θ) ((negU ξ : ℂ) * w) (-y)
      else
        fun w ↦
          (z₀ - w) * qCosShift (-θ) ((negU ξ : ℂ) * w) y -
            (Real.sqrt (negGamma ξ) : ℂ) * negR1QuotPF θ ξ w *
              qSinShift (-θ) ((negU ξ : ℂ) * w) y
    have hφP_an : AnalyticAt ℂ φP z₀ := by
      rcases lt_or_ge 0 y with hy | hy
      · have hs_eq : s = -y := ite_eq_left_iff.mpr fun h ↦ absurd hy h
        have hφ_eq : φP = fun w ↦
            (z₀ - w) *
                (((Real.sqrt (negGamma ξ))⁻¹ : ℂ) *
                  qSinShift (-θ) ((negU ξ : ℂ) * w) (-y)) +
              negR1QuotPF θ ξ w * qCosShift (-θ) ((negU ξ : ℂ) * w) (-y) := by
          dsimp only [φP]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
        rw [hφ_eq, ← hs_eq]
        exact ((analyticAt_const.sub analyticAt_id).mul (analyticAt_const.mul hss_at)).add
          (hRPF_at.mul hcs_at)
      · have hs_eq : s = y := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy)
        have hφ_eq : φP = fun w ↦
            (z₀ - w) * qCosShift (-θ) ((negU ξ : ℂ) * w) y -
              (Real.sqrt (negGamma ξ) : ℂ) * negR1QuotPF θ ξ w *
                qSinShift (-θ) ((negU ξ : ℂ) * w) y := by
          dsimp only [φP]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy)]
        rw [hφ_eq, ← hs_eq]
        exact ((analyticAt_const.sub analyticAt_id).mul hcs_at).sub
          ((analyticAt_const.mul hRPF_at).mul hss_at)
    have hφP_z₀ : φP z₀ = ((negC θ ξ * hNeg θ ξ y : ℝ) : ℂ) := by
      have him_cos : (qCosShift (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) (-y)).im = 0 :=
        qCosShift_real_im_zero hq _ _
      have him_sin : (qSinShift (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) y).im = 0 :=
        qSinShift_real_im_zero hq _ _
      rcases lt_or_ge 0 y with hy | hy
      · have hcos_eq : qCosShift (-θ) ((negU ξ : ℂ) * z₀) (-y) =
            ((qCosShift (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) (-y)).re : ℂ) := by
          dsimp only [z₀]; rw [← Complex.ofReal_mul]; exact Complex.ext rfl him_cos
        dsimp only [φP]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, sub_self, zero_mul, zero_add,
          negR1QuotPF_at_pole, hNeg_pos_y hy, hcos_eq]
        push_cast; rfl
      · dsimp only [φP]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy), sub_self, zero_mul, zero_sub,
          negR1QuotPF_at_pole, hNeg_nonpos_y hy]
        have hsin_eq : qSinShift (-θ) ((negU ξ : ℂ) * z₀) y =
            ((qSinShift (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) y).re : ℂ) := by
          dsimp only [z₀]; rw [← Complex.ofReal_mul]; exact Complex.ext rfl him_sin
        rw [hsin_eq]
        push_cast; ring
    refine hφP_an.congr ?_
    have hev_all : ∀ᶠ w in 𝓝 z₀,
        AnalyticAt ℂ (fun u ↦ qCos (-θ) ((negU ξ : ℂ) * u)) w ∧
        AnalyticAt ℂ (fun u ↦ qSin (-θ) ((negU ξ : ℂ) * u)) w ∧
        AnalyticAt ℂ (fun u ↦ qSinShift (-θ) ((negU ξ : ℂ) * u) s) w ∧
        AnalyticAt ℂ (fun u ↦ qCosShift (-θ) ((negU ξ : ℂ) * u) s) w ∧
        ψ w ≠ 0 :=
      hcos0_at.eventually_analyticAt.and (hsin0_at.eventually_analyticAt.and
        (hss_at.eventually_analyticAt.and (hcs_at.eventually_analyticAt.and hψ_ev)))
    filter_upwards [hev_all] with w ⟨hcos_w, hsin_w, hss_w, hcs_w, hψ_w⟩
    by_cases hw0 : w = z₀
    · rw [hw0, negThetaPF_at_pole, hφP_z₀]
    · have hsub_ne : w - z₀ ≠ 0 := sub_ne_zero.mpr hw0
      have hg_an : AnalyticAt ℂ (negG θ ξ) w := by
        have heq : negG θ ξ = fun u : ℂ ↦
            qCos (-θ) ((negU ξ : ℂ) * u) +
              (Real.sqrt (negGamma ξ) : ℂ) * qSin (-θ) ((negU ξ : ℂ) * u) :=
          funext (negG_def θ ξ)
        rw [heq]
        exact hcos_w.add (analyticAt_const.mul hsin_w)
      have hg_ne : negG θ ξ w ≠ 0 := by
        have hd := sub_smul_dslope (negG θ ξ) z₀ w
        rw [show negG θ ξ z₀ = 0 from negG_negZ0 hθ hξ0 hξ1, sub_zero, smul_eq_mul] at hd
        rw [← hd]
        exact mul_ne_zero hsub_ne hψ_w
      have hR_an : AnalyticAt ℂ (negR1Quot θ ξ) w := by
        have heq : negR1Quot θ ξ = fun u : ℂ ↦
            (qCos (-θ) ((negU ξ : ℂ) * u) -
              ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSin (-θ) ((negU ξ : ℂ) * u)) /
              negG θ ξ u :=
          funext (negR1Quot_def θ ξ)
        rw [heq]
        exact (hcos_w.sub (analyticAt_const.mul hsin_w)).div hg_an hg_ne
      have hP_an : AnalyticAt ℂ (negThetaP θ ξ y) w := by
        rcases lt_or_ge 0 y with hy | hy
        · have hs_eq : s = -y := ite_eq_left_iff.mpr fun h ↦ absurd hy h
          have heq : negThetaP θ ξ y = fun u : ℂ ↦
              ((Real.sqrt (negGamma ξ))⁻¹ : ℂ) * qSinShift (-θ) ((negU ξ : ℂ) * u) (-y) +
                negR1Quot θ ξ u * qCosShift (-θ) ((negU ξ : ℂ) * u) (-y) :=
            funext (negThetaP_pos_y hy)
          rw [heq, ← hs_eq]
          exact (analyticAt_const.mul hss_w).add (hR_an.mul hcs_w)
        · have hs_eq : s = y := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy)
          have heq : negThetaP θ ξ y = fun u : ℂ ↦
              qCosShift (-θ) ((negU ξ : ℂ) * u) y -
                (Real.sqrt (negGamma ξ) : ℂ) * negR1Quot θ ξ u *
                  qSinShift (-θ) ((negU ξ : ℂ) * u) y :=
            funext (negThetaP_nonpos_y hy)
          rw [heq, ← hs_eq]
          exact hcs_w.sub ((analyticAt_const.mul hR_an).mul hss_w)
      rw [negThetaPF_def, ite_eq_right_iff.mpr fun h ↦ absurd h hw0,
        negThetaPExt_eq_of_continuousAt hP_an.continuousAt]
      have hR_eq : negR1QuotPF θ ξ w = (z₀ - w) * negR1Quot θ ξ w := by
        rw [negR1QuotPF_def, ite_eq_right_iff.mpr fun h ↦ absurd h hw0,
          negR1QuotExt_eq_of_continuousAt hR_an.continuousAt]
      rcases lt_or_ge 0 y with hy | hy
      · dsimp only [φP]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, negThetaP_pos_y hy, hR_eq]
        ring
      · dsimp only [φP]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy), negThetaP_nonpos_y hy, hR_eq]
        ring
  · have hg_ne : negG θ ξ z ≠ 0 := fun hg0 ↦ hz0 ((zeros_g_neg_theta hθ hξ0 hξ1 hz).mp hg0)
    have hprod : AnalyticAt ℂ (fun w : ℂ ↦ (z₀ - w) * negThetaPExt θ ξ y w) z :=
      (analyticAt_const.sub analyticAt_id).mul
        (analyticAt_negThetaPExt_of_negG_ne_zero hθ hξ0 hξ1 y hg_ne)
    refine hprod.congr ?_
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hz0] with w hw
    have hw' : w ≠ z₀ := hw
    rw [negThetaPF_def, ite_eq_right_iff.mpr fun h ↦ absurd h hw']

/-- Convergence of the generating-function power series $\sum_{n=0}^\infty p_n^{\xi, y}(\theta) z^n
= \mathrm{negThetaPF}_{\theta, \xi, y}(z) / (z_0 - z)$ on the entire open disk $|z| < z_0$. -/
theorem hasSum_gf_neg_theta {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (y : ℝ)
    {z : ℂ} (hz : ‖z‖ < negZ0 θ ξ) :
    HasSum (fun n : ℕ ↦ (persistenceProbStarted ξ θ y n : ℂ) * z ^ n)
        (negThetaPF θ ξ y z / ((negZ0 θ ξ : ℂ) - z)) ∧
      Summable (fun n : ℕ ↦ ‖(persistenceProbStarted ξ θ y n : ℂ) * z ^ n‖) := by
  have hz₀_pos : 0 < negZ0 θ ξ := negZ0_pos θ hξ0 hξ1
  obtain ⟨z₁, hz₀₁, hPF_an⟩ := exists_analyticOnNhd_negThetaPF hθ hξ0 hξ1 y
  obtain ⟨ε, hε_pos, hgf⟩ := persistenceGF_eq_negThetaP hθ hξ0 hξ1 y
  let r₀ : ℝ := min (min ε (negZ0 θ ξ)) 2
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hε_pos hz₀_pos) two_pos
  let f : ℂ → ℂ := fun w ↦ negThetaPF θ ξ y w / ((negZ0 θ ξ : ℂ) - w)
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 (negZ0 θ ξ)) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw_ne : w ≠ (negZ0 θ ξ : ℂ) := fun h ↦ by
      rw [h, Complex.norm_real, Real.norm_of_nonneg hz₀_pos.le] at hw; exact lt_irrefl _ hw
    exact (hPF_an w (by
      rw [Metric.mem_ball, dist_zero_right]; exact hw.trans hz₀₁)).div
      (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr hw_ne.symm)
  have hsumm_r₀ : ∀ w : ℂ, ‖w‖ < r₀ →
      Summable fun n : ℕ ↦ ‖(persistenceProbStarted ξ θ y n : ℂ)‖ * ‖w‖ ^ n := fun w hw ↦ by
    refine (hgf w (lt_of_lt_of_le hw ((min_le_left _ _).trans (min_le_left _ _)))).1.congr
      fun n ↦ ?_
    rw [norm_mul, norm_pow]
  have heq_r₀ : ∀ w : ℂ, ‖w‖ < r₀ →
      (∑' n : ℕ, (persistenceProbStarted ξ θ y n : ℂ) * w ^ n) = f w := fun w hw ↦ by
    have hw_ε : ‖w‖ < ε := lt_of_lt_of_le hw ((min_le_left _ _).trans (min_le_left _ _))
    have hw_z₀ : ‖w‖ < negZ0 θ ξ := lt_of_lt_of_le hw ((min_le_left _ _).trans (min_le_right _ _))
    have hw_two : ‖w‖ < 2 := lt_of_lt_of_le hw (min_le_right _ _)
    have hw_ne : w ≠ (negZ0 θ ξ : ℂ) := fun h ↦ by
      rw [h, Complex.norm_real, Real.norm_of_nonneg hz₀_pos.le] at hw_z₀; exact lt_irrefl _ hw_z₀
    have hg_ne : negG θ ξ w ≠ 0 := fun hg0 ↦
      hw_ne ((zeros_g_neg_theta hθ hξ0 hξ1 hw_z₀.le).mp hg0)
    rw [← persistenceGF_def, (hgf w hw_ε).2, ← negThetaPExt_eq_of_norm_lt hθ hξ0 hξ1 y hg_ne hw_two]
    exact (negThetaPF_div_sub_eq hξ0 hξ1 y hw_z₀).symm
  exact analytic_powerSeries_extension hz₀_pos hr₀_pos hsumm_r₀ heq_r₀ hf_an hz

/-! ### 4. Positivity of `hNeg` (Lemma 4.11) and radius of convergence (Lemma 4.10) -/

/-- Simple-pole limit $p_n^{\xi, y}(\theta)\, z_0^n \to c\, h_{\theta, \xi}(y) / z_0$ for
$\theta < 0$, $\xi \in (0, 1)$, and $y \in \mathbb{R}$. -/
theorem tendsto_persistenceProbStarted_mul_pow_neg {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ persistenceProbStarted ξ θ y n * negZ0 θ ξ ^ n) atTop
      (𝓝 (negC θ ξ * hNeg θ ξ y / negZ0 θ ξ)) := by
  obtain ⟨z₁, hz₀₁, hPF_an⟩ := exists_analyticOnNhd_negThetaPF hθ hξ0 hξ1 y
  exact tendsto_real_mul_pow_of_powerSeries_simple_pole (negZ0_pos θ hξ0 hξ1) hz₀₁ hPF_an
    (negThetaPF_at_pole θ ξ y) fun _ hz ↦ (hasSum_gf_neg_theta hθ hξ0 hξ1 y hz).1

lemma hNeg_zero_le_of_pos {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {y : ℝ} (hy : 0 < y) :
    hNeg θ ξ 0 ≤ hNeg θ ξ y := by
  have h1 := tendsto_persistenceProbStarted_mul_pow_neg hθ hξ0 hξ1 0
  have h2 := tendsto_persistenceProbStarted_mul_pow_neg hθ hξ0 hξ1 y
  have hz₀ : 0 < negZ0 θ ξ := negZ0_pos θ hξ0 hξ1
  have hc : 0 < negC θ ξ := negC_pos hθ hξ0 hξ1
  have hle : negC θ ξ * hNeg θ ξ 0 / negZ0 θ ξ ≤ negC θ ξ * hNeg θ ξ y / negZ0 θ ξ :=
    le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_right (persistenceProbStarted_zero_le_of_pos hθ hξ0 hξ1 hy n)
        (pow_nonneg hz₀.le n))
  have hmul := (div_le_div_iff_of_pos_right hz₀).mp hle
  exact (mul_le_mul_iff_right₀ hc).mp hmul

lemma hNeg_le_zero_of_nonpos {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {y : ℝ} (hy : y ≤ 0) :
    hNeg θ ξ y ≤ hNeg θ ξ 0 := by
  have h1 := tendsto_persistenceProbStarted_mul_pow_neg hθ hξ0 hξ1 y
  have h2 := tendsto_persistenceProbStarted_mul_pow_neg hθ hξ0 hξ1 0
  have hz₀ : 0 < negZ0 θ ξ := negZ0_pos θ hξ0 hξ1
  have hc : 0 < negC θ ξ := negC_pos hθ hξ0 hξ1
  have hle : negC θ ξ * hNeg θ ξ y / negZ0 θ ξ ≤ negC θ ξ * hNeg θ ξ 0 / negZ0 θ ξ :=
    le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_right (persistenceProbStarted_le_zero_of_nonpos hθ hξ0 hξ1 hy n)
        (pow_nonneg hz₀.le n))
  have hmul := (div_le_div_iff_of_pos_right hz₀).mp hle
  exact (mul_le_mul_iff_right₀ hc).mp hmul

lemma hNeg_ge_mul_zero_of_nonpos {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {y : ℝ} (hy : y ≤ 0) :
    (1 - ξ) * Real.exp (-θ * y) * negZ0 θ ξ * hNeg θ ξ 0 ≤ hNeg θ ξ y := by
  have hz₀ : 0 < negZ0 θ ξ := negZ0_pos θ hξ0 hξ1
  have hc : 0 < negC θ ξ := negC_pos hθ hξ0 hξ1
  let K : ℝ := (1 - ξ) * Real.exp (-θ * y) * negZ0 θ ξ
  have hL : Tendsto (fun n : ℕ ↦ K * (persistenceProbStarted ξ θ 0 n * negZ0 θ ξ ^ n))
      atTop (𝓝 (K * (negC θ ξ * hNeg θ ξ 0 / negZ0 θ ξ))) :=
    (tendsto_persistenceProbStarted_mul_pow_neg hθ hξ0 hξ1 0).const_mul K
  have hR : Tendsto (fun n : ℕ ↦ persistenceProbStarted ξ θ y (n + 1) * negZ0 θ ξ ^ (n + 1))
      atTop (𝓝 (negC θ ξ * hNeg θ ξ y / negZ0 θ ξ)) :=
    (tendsto_persistenceProbStarted_mul_pow_neg hθ hξ0 hξ1 y).comp (tendsto_add_atTop_nat 1)
  have hle : K * (negC θ ξ * hNeg θ ξ 0 / negZ0 θ ξ) ≤ negC θ ξ * hNeg θ ξ y / negZ0 θ ξ := by
    refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n ↦ ?_)
    calc K * (persistenceProbStarted ξ θ 0 n * negZ0 θ ξ ^ n)
        = (1 - ξ) * Real.exp (-θ * y) * persistenceProbStarted ξ θ 0 n * negZ0 θ ξ ^ (n + 1) := by
          dsimp only [K]; rw [pow_succ]; ring
      _ ≤ persistenceProbStarted ξ θ y (n + 1) * negZ0 θ ξ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right
            (persistenceProbStarted_succ_ge_of_nonpos hθ hξ0 hξ1 hy n)
            (pow_nonneg hz₀.le (n + 1))
  have hmul : negC θ ξ * (K * hNeg θ ξ 0) / negZ0 θ ξ ≤ negC θ ξ * hNeg θ ξ y / negZ0 θ ξ := by
    simpa only [mul_div_assoc', mul_left_comm K (negC θ ξ) (hNeg θ ξ 0)] using hle
  exact (mul_le_mul_iff_right₀ hc).mp ((div_le_div_iff_of_pos_right hz₀).mp hmul)

/-- Strict positivity $h_{\theta, \xi}(y) > 0$ for all $y \in \mathbb{R}$, $\theta < 0$, and
$\xi \in (0, 1)$. -/
theorem hNeg_pos {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (y : ℝ) :
    0 < hNeg θ ξ y := by
  have hz₀ : 0 < negZ0 θ ξ := negZ0_pos θ hξ0 hξ1
  have h0 : 0 < hNeg θ ξ 0 := hNeg_zero_pos hθ hξ0 hξ1
  rcases le_or_gt y 0 with hy | hy
  · have hpos : 0 < (1 - ξ) * Real.exp (-θ * y) * negZ0 θ ξ * hNeg θ ξ 0 :=
      mul_pos (mul_pos (mul_pos (sub_pos.mpr hξ1) (Real.exp_pos _)) hz₀) h0
    exact hpos.trans_le (hNeg_ge_mul_zero_of_nonpos hθ hξ0 hξ1 hy)
  · exact h0.trans_le (hNeg_zero_le_of_pos hθ hξ0 hξ1 hy)

/-- Global upper bound on $h_{\theta, \xi}$ over $\mathbb{R}$ for $\theta < 0$ and
$\xi \in (0, 1)$. -/
theorem exists_bound_hNeg {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ M > (0 : ℝ), ∀ y : ℝ, hNeg θ ξ y ≤ M := by
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    ((tendsto_hNeg_atTop hθ (ξ := ξ)).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  let Y₀ : ℝ := max Y 0
  have hY₀ : 0 ≤ Y₀ := le_max_right Y 0
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hY₀)
    (continuous_hNeg hθ hξ0 hξ1).continuousOn
  let M : ℝ := max (max 2 (hNeg θ ξ 0)) (hNeg θ ξ y₀)
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
    ((le_max_left 2 _).trans (le_max_left _ _))
  refine ⟨M, hM_pos, fun y ↦ ?_⟩
  rcases le_or_gt y 0 with hy | hy
  · exact (hNeg_le_zero_of_nonpos hθ hξ0 hξ1 hy).trans
      ((le_max_right 2 _).trans (le_max_left _ _))
  · rcases le_or_gt y Y₀ with hyY | hyY
    · exact (hy₀ ⟨hy.le, hyY⟩).trans (le_max_right _ _)
    · have hY_le : Y ≤ y := (le_max_left Y 0).trans hyY.le
      exact (hY y hY_le).le.trans ((le_max_left 2 _).trans (le_max_left _ _))

/-- Lemma 4.10 (`roc_hatP_theta_le-1`): for $\theta < 0$, $\xi \in (0, 1)$, and $y \in \mathbb{R}$,
the generating function $\hat{P}_{\xi, y, \theta}(z)$ has exact radius of convergence
$z_0 = \lambda^{-1}$. -/
theorem roc_hatP_theta_le_negZ0 {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (y : ℝ) (z : ℂ) :
    Summable (fun n : ℕ ↦ (persistenceProbStarted ξ θ y n : ℂ) * z ^ n) ↔ ‖z‖ < negZ0 θ ξ := by
  constructor
  · intro hs
    by_contra hlt
    rw [not_lt] at hlt
    have hz₀ : 0 < negZ0 θ ξ := negZ0_pos θ hξ0 hξ1
    have hc : 0 < negC θ ξ := negC_pos hθ hξ0 hξ1
    have hh : 0 < hNeg θ ξ y := hNeg_pos hθ hξ0 hξ1 y
    have hzero : Tendsto (fun n : ℕ ↦ persistenceProbStarted ξ θ y n * negZ0 θ ξ ^ n) atTop
        (𝓝 0) := by
      have hnorm : Tendsto (fun n : ℕ ↦ ‖(persistenceProbStarted ξ θ y n : ℂ) * z ^ n‖) atTop
          (𝓝 0) := by
        simpa only [norm_zero] using hs.tendsto_atTop_zero.norm
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
        (fun n ↦ mul_nonneg (persistenceProbStarted_nonneg _ _ _ _) (pow_nonneg hz₀.le n))
        fun n ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (persistenceProbStarted_nonneg _ _ _ _),
        norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₀.le hlt n)
        (persistenceProbStarted_nonneg _ _ _ _)
    have hlim := tendsto_persistenceProbStarted_mul_pow_neg hθ hξ0 hξ1 y
    have heq := tendsto_nhds_unique hlim hzero
    exact (div_pos (mul_pos hc hh) hz₀).ne' heq
  · intro hz
    exact (hasSum_gf_neg_theta hθ hξ0 hξ1 y hz).1.summable

/-- Lemma 4.11 (`h_pos_thetale-1`): for $\theta < 0$, $\xi \in (0, 1)$, and every
$y \in \mathbb{R}$, $z_0 = \lambda^{-1}$ is the unique non-removable singularity of
`negThetaPExt θ ξ y` in $|z| \le z_0$ and is a simple pole, $c = \mathrm{negC}_{\theta, \xi} > 0$,
and $h_{\theta, \xi}(y) > 0$. -/
theorem simple_pole_negThetaPExt_and_hNeg_pos {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (y : ℝ) :
    (∀ z : ℂ, ‖z‖ ≤ negZ0 θ ξ → z ≠ (negZ0 θ ξ : ℂ) → AnalyticAt ℂ (negThetaPExt θ ξ y) z) ∧
      Tendsto (fun z : ℂ ↦ ((negZ0 θ ξ : ℂ) - z) * negThetaPExt θ ξ y z)
        (𝓝[≠] (negZ0 θ ξ : ℂ)) (𝓝 ((negC θ ξ * hNeg θ ξ y : ℝ) : ℂ)) ∧
      meromorphicOrderAt (negThetaPExt θ ξ y) (negZ0 θ ξ : ℂ) = -1 ∧
      0 < negC θ ξ ∧
      0 < hNeg θ ξ y := by
  have hz₀ : 0 < negZ0 θ ξ := negZ0_pos θ hξ0 hξ1
  have hc_pos : 0 < negC θ ξ := negC_pos hθ hξ0 hξ1
  have hh_pos : 0 < hNeg θ ξ y := hNeg_pos hθ hξ0 hξ1 y
  let z₀ : ℂ := (negZ0 θ ξ : ℂ)
  obtain ⟨z₁, hz₀₁, hPF_an⟩ := exists_analyticOnNhd_negThetaPF hθ hξ0 hξ1 y
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) z₁ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hz₀.le]
    exact hz₀₁
  have hPF_z₀ : AnalyticAt ℂ (negThetaPF θ ξ y) z₀ := hPF_an z₀ hz₀_mem
  have hev_punct : (fun z : ℂ ↦ (z₀ - z) * negThetaPExt θ ξ y z) =ᶠ[𝓝[≠] z₀]
      negThetaPF θ ξ y := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ z₀ := hz
    rw [negThetaPF_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz']
  have htend : Tendsto (fun z : ℂ ↦ (z₀ - z) * negThetaPExt θ ξ y z) (𝓝[≠] z₀)
      (𝓝 ((negC θ ξ * hNeg θ ξ y : ℝ) : ℂ)) := by
    have ht : Tendsto (negThetaPF θ ξ y) (𝓝[≠] z₀) (𝓝 (negThetaPF θ ξ y z₀)) :=
      hPF_z₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [negThetaPF_at_pole] at ht
    exact ht.congr' hev_punct.symm
  have hsmul : negThetaPExt θ ξ y =ᶠ[𝓝[≠] z₀]
      fun z : ℂ ↦ (z - z₀) ^ (-1 : ℤ) • (-negThetaPF θ ξ y z) := by
    filter_upwards [hev_punct, self_mem_nhdsWithin] with z hz hz0
    have hz0' : z ≠ z₀ := hz0
    have hsub_ne : z₀ - z ≠ 0 := sub_ne_zero.mpr hz0'.symm
    rw [smul_eq_mul, zpow_neg_one, ← hz]
    field_simp [hsub_ne]
    ring
  have hm_at : MeromorphicAt (negThetaPExt θ ξ y) z₀ := by
    have h1 : MeromorphicAt (fun z : ℂ ↦ (z - z₀) ^ (-1 : ℤ) • (-negThetaPF θ ξ y z)) z₀ :=
      ((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow (-1)).smul
        hPF_z₀.neg.meromorphicAt
    exact h1.congr hsmul.symm
  have hPF_ne : -negThetaPF θ ξ y z₀ ≠ 0 := by
    rw [negThetaPF_at_pole, neg_ne_zero, Complex.ofReal_ne_zero]
    exact (mul_pos hc_pos hh_pos).ne'
  have hord : meromorphicOrderAt (negThetaPExt θ ξ y) z₀ = -1 :=
    (meromorphicOrderAt_eq_int_iff hm_at).mpr ⟨_, hPF_z₀.neg, hPF_ne, hsmul⟩
  refine ⟨fun z hz hz_ne ↦ ?_, htend, hord, hc_pos, hh_pos⟩
  exact analyticAt_negThetaPExt_of_negG_ne_zero hθ hξ0 hξ1 y
    (fun hg0 ↦ hz_ne ((zeros_g_neg_theta hθ hξ0 hξ1 hz).mp hg0))

end Papers.arxiv_2609_08794
