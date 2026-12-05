module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.SectorCauchy
public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.StokesConnection

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Papers.arxiv_2611_12688.CoeffBounds
import Papers.arxiv_2611_12688.ExactDiscreteSolutions
import Papers.arxiv_2611_12688.ExactSolutions
import Papers.arxiv_2611_12688.HyperterminantKernels
import Papers.arxiv_2611_12688.HyperterminantsAndStokes
import Papers.arxiv_2611_12688.RemainderAndStokes
import Papers.arxiv_2611_12688.StokesMonodromy

/-!
# Asymptotic Sectors of Validity (`\eqref{sectors}`)

This module formalizes §1.2 asymptotic sector validity `\eqref{sectors}`:
* `ySolE_isBigO_remainder`: $y_E(z) \sim \sum c_n q^{-\binom{n}{2}} (-qz)^n$ on any proper
  sector $|\arg z| < \theta < \pi$,
* `ySolTheta_isBigO_remainder`: $y_\theta(z) \sim \sum c_n q^{-\binom{n}{2}} (-qz)^n$ on any
  proper sector $|\arg z| < \theta < \pi$,
* `ySolDiscrete_isBigO_remainder`: $y_\lambda(z) \sim \sum c_n q^{-\binom{n}{2}} (-qz)^n$
  ($\lambda \in \mathbb{C} \setminus (\{0\} \cup -q^{\mathbb{Z}})$) on any proper sector
  $|\arg(z/\lambda)| < \theta < \pi$,
* `ySolRotE_remainder_bound_strip` and `ySolRotTheta_remainder_bound_strip`: remainder bounds
  on the rotated-ray strip $\alpha - \pi + \delta < \mathrm{Im}(w) < \pi + \alpha - \delta$ for
  $|\alpha| < \pi$, extending asymptotic validity across both branch cuts up to $|\arg z| < 2\pi$.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

/-! ### §1.2 Asymptotic Sectors of Validity (`\eqref{sectors}`) -/

section AsymptoticSectors

private lemma exp_mem_openSector_of_im_lt_as {θ : ℝ} {w : ℂ} (hw : |w.im| < θ) :
    Complex.exp w ∈ Complex.openSector θ := by
  have hsplit : Complex.exp w =
      ((Real.exp w.re : ℝ) : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [Complex.exp_add, Complex.ofReal_exp]
  rw [hsplit]
  exact (Complex.ofReal_mul_mem_openSector_iff (Real.exp_pos w.re)).mpr
    (Complex.exp_mul_I_mem_openSector hw)

private lemma remainder_isBigO_of_bound {q M D θ : ℝ} (C_q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) (hθ : θ < Real.pi) (N : ℕ) (rem : ℂ → ℂ)
    (h_half : ∀ {z : ℂ}, z ≠ 0 → |z.arg| ≤ Real.pi / 2 → ‖z‖ < q / D →
      ‖rem z‖ ≤ M * ‖z‖ ^ N *
        (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
          (D / q) ^ N / (1 - ‖z‖ * D / q)))
    (h_sec : ∀ {z : ℂ}, z ∈ Complex.slitPlane → Real.pi / 2 < |z.arg| → |z.arg| < θ →
      ‖z‖ < q / D →
      ∃ C_z : ℝ, C_z ≤ C_q ∧
        ‖rem z‖ ≤ C_z * M * ‖z‖ ^ N *
          (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
              TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
            (D / q) ^ N / (1 - ‖z‖ * D / q)))
    (hCq1 : 1 ≤ C_q) :
    rem =O[𝓝[Complex.openSector θ] 0] (fun z : ℂ ↦ z ^ N) := by
  have hCq : 0 ≤ C_q := zero_le_one.trans hCq1
  let R : ℝ := q / (2 * D)
  have hR0 : 0 < R := by positivity
  have hR_lt : R < q / D := by
    dsimp [R]; rw [div_lt_div_iff_of_pos_left hq0 (by positivity) hD]; linarith
  let C_N : ℝ :=
    C_q * M *
      (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
          TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
        (D / q) ^ N * 2)
  refine Asymptotics.IsBigO.of_bound C_N ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hR0),
    self_mem_nhdsWithin] with z hz_ball hz_sec
  have hz_R : ‖z‖ < q / (2 * D) := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
  have hz_rad : ‖z‖ < q / D := hz_R.trans hR_lt
  have hden_ge : 1 / 2 ≤ 1 - ‖z‖ * D / q := by
    have : ‖z‖ * D / q < 1 / 2 := by
      calc ‖z‖ * D / q < (q / (2 * D)) * D / q := by gcongr
        _ = 1 / 2 := by field_simp [hq0.ne', hD.ne']
    linarith
  have hinv_le : (1 - ‖z‖ * D / q)⁻¹ ≤ 2 := by
    simpa using inv_anti₀ (by positivity) hden_ge
  have hqp_pos : 0 ≤ TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q := by
    have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
    have hmul := TauCeti.multipliable_one_sub_pow_mul hq_norm (-D * q ^ (-2 : ℤ))
    have h2nn : 0 ≤ ∏' k : ℕ, (1 - q ^ (k + 1) * (-D * q ^ (-2 : ℤ))) := by
      refine ge_of_tendsto hmul.hasProd.tendsto_prod_nat (Eventually.of_forall fun K ↦ ?_)
      refine Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr ?_
      have hneg : q ^ (k + 1) * (-D * q ^ (-2 : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq0.le _)
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le) (zpow_nonneg hq0.le _))
      linarith
    rw [TauCeti.qPochhammerInf_def]
    have h1 : 0 ≤ 1 - (-D * q ^ (-2 : ℤ)) := by
      have : (-D * q ^ (-2 : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le) (zpow_nonneg hq0.le _)
      linarith
    exact mul_nonneg h1 h2nn
  have htail_le :
      q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
          TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
        (D / q) ^ N / (1 - ‖z‖ * D / q) ≤
        q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
          (D / q) ^ N * 2 := by
    rw [div_eq_mul_inv]; gcongr
  have hinner_nn : 0 ≤ q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
      TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q + (D / q) ^ N / (1 - ‖z‖ * D / q) := by
    have : 0 < 1 - ‖z‖ * D / q := by linarith
    positivity
  have hz_slit : z ∈ Complex.slitPlane := Complex.openSector_subset_slitPlane hθ.le hz_sec
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz_slit
  have harg_sec : |z.arg| < θ := (Complex.mem_openSector_iff.mp hz_sec).2
  rw [norm_pow]
  have hbd : ‖rem z‖ ≤ C_q * M * ‖z‖ ^ N *
      (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
          TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
        (D / q) ^ N / (1 - ‖z‖ * D / q)) := by
    rcases le_or_gt |z.arg| (Real.pi / 2) with hhalf | hsec
    · exact (h_half hz0 hhalf hz_rad).trans
        (by have hCM : M ≤ C_q * M := by simpa using mul_le_mul_of_nonneg_right hCq1 hM
            gcongr)
    · obtain ⟨C_z, hCz, hrem_z⟩ := h_sec hz_slit hsec harg_sec hz_rad
      exact hrem_z.trans (by gcongr)
  calc ‖rem z‖
      ≤ C_q * M * ‖z‖ ^ N *
          (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
              TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
            (D / q) ^ N / (1 - ‖z‖ * D / q)) := hbd
    _ ≤ C_q * M * ‖z‖ ^ N *
          (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
              TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
            (D / q) ^ N * 2) := by gcongr
    _ = C_N * ‖z‖ ^ N := by dsimp [C_N]; ring

/-- Asymptotic expansion `\eqref{sectors}` for $y_E(z)$ on any proper sector
$|\arg z| < \theta < \pi$:
$$y_E(z) - \sum_{n=0}^{N-1} c_n q^{-\binom{n}{2}} (-qz)^n = O(z^N) \quad (z \to 0).$$ -/
theorem ySolE_isBigO_remainder {q M D θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) (_hθ0 : 0 < θ) (hθ : θ < Real.pi) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (N : ℕ) :
    remainderE q a b N =O[𝓝[Complex.openSector θ] 0] (fun z : ℂ ↦ z ^ N) := by
  let C_q : ℝ := max 1 (Real.exp (-((max 0 (θ - Real.pi / 2)) ^ 2) / (2 * Real.log q)))
  refine remainder_isBigO_of_bound C_q hq0 hq1 hM hD hθ N (remainderE q a b N)
    (fun hz0 hhalf hz_rad ↦
      remainderE_bound_halfplane hq0 hq1 hM hD ha0 hb0 hsum hz0 hhalf hz_rad N)
    (fun {z} hz_slit hsec _harg_sec hz_rad ↦ ?_) (le_max_left _ _)
  have hlog_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  have hsq : (|z.arg| - Real.pi / 2) ^ 2 ≤ (max 0 (θ - Real.pi / 2)) ^ 2 := by
    have hpos1 : 0 ≤ |z.arg| - Real.pi / 2 := sub_nonneg.mpr hsec.le
    have hle1 : |z.arg| - Real.pi / 2 ≤ max 0 (θ - Real.pi / 2) :=
      le_trans (by linarith) (le_max_right _ _)
    exact pow_le_pow_left₀ hpos1 hle1 2
  have harg_le : -((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q) ≤
      -((max 0 (θ - Real.pi / 2)) ^ 2) / (2 * Real.log q) := by
    rw [neg_div, neg_div, neg_le_neg_iff, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right hsq (inv_nonpos.mpr (by linarith))
  exact ⟨_, (Real.exp_le_exp.mpr harg_le).trans (le_max_right _ _),
    remainderE_bound_sector hq0 hq1 hM hD ha0 hb0 hsum hz_slit hsec hz_rad N⟩

/-- Asymptotic expansion `\eqref{sectors}` for $y_\theta(z)$ on any proper sector
$|\arg z| < \theta < \pi$:
$$y_\theta(z) - \sum_{n=0}^{N-1} c_n q^{-\binom{n}{2}} (-qz)^n = O(z^N) \quad (z \to 0).$$ -/
theorem ySolTheta_isBigO_remainder {q M D θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) (_hθ0 : 0 < θ) (hθ : θ < Real.pi) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (N : ℕ) :
    remainderTheta q a b N =O[𝓝[Complex.openSector θ] 0] (fun z : ℂ ↦ z ^ N) := by
  have hqh0 : 0 < qHat q := by rw [qHat_def]; exact Real.exp_pos _
  have hqh1 : qHat q < 1 := by
    rw [qHat_def, Real.exp_lt_one_iff]
    exact div_neg_of_pos_of_neg (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) (Real.log_neg hq0 hq1)
  have hsq1 : Real.sqrt (qHat q) < 1 := Real.sqrt_lt' one_pos |>.mpr (by simpa using hqh1)
  have hqp_pos : 0 < TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) :=
    qPochhammerInf_self_pos (sq_nonneg _) (pow_lt_one₀ hqh0.le hqh1 two_ne_zero)
  let C_θ : ℝ :=
    (Real.exp (-((max 0 (θ - Real.pi / 2)) ^ 2) / (2 * Real.log q)) /
        TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) ^ 3) *
      ((1 + Real.sqrt (qHat q)) / (1 - Real.sqrt (qHat q)))
  let C_q : ℝ := max 1 C_θ
  refine remainder_isBigO_of_bound C_q hq0 hq1 hM hD hθ N (remainderTheta q a b N)
    (fun hz0 hhalf hz_rad ↦
      remainderTheta_bound_halfplane hq0 hq1 hM hD ha0 hb0 hsum hz0 hhalf hz_rad N)
    (fun {z} hz_slit hsec _harg_sec hz_rad ↦ ?_) (le_max_left _ _)
  have hlog_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  have hsq : (|z.arg| - Real.pi / 2) ^ 2 ≤ (max 0 (θ - Real.pi / 2)) ^ 2 := by
    have hpos1 : 0 ≤ |z.arg| - Real.pi / 2 := sub_nonneg.mpr hsec.le
    have hle1 : |z.arg| - Real.pi / 2 ≤ max 0 (θ - Real.pi / 2) :=
      le_trans (by linarith) (le_max_right _ _)
    exact pow_le_pow_left₀ hpos1 hle1 2
  have harg_le : -((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q) ≤
      -((max 0 (θ - Real.pi / 2)) ^ 2) / (2 * Real.log q) := by
    rw [neg_div, neg_div, neg_le_neg_iff, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right hsq (inv_nonpos.mpr (by linarith))
  have hC_le :
      (Real.exp (-((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q)) /
          TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) ^ 3) *
        ((1 + Real.sqrt (qHat q)) / (1 - Real.sqrt (qHat q))) ≤ C_q := by
    refine le_trans ?_ (le_max_right 1 C_θ)
    dsimp [C_θ]
    gcongr
  exact ⟨_, hC_le,
    remainderTheta_bound_sector hq0 hq1 hM hD ha0 hb0 hsum hz_slit hsec hz_rad N⟩

/-- Asymptotic expansion `\eqref{sectors}` for $y_\lambda(z)$
($\lambda \in \mathbb{C} \setminus (\{0\} \cup -q^{\mathbb{Z}})$) on any proper sector
$|\arg(z / \lambda)| < \theta < \pi$:
$$y_\lambda(z) - \sum_{n=0}^{N-1} c_n q^{-\binom{n}{2}} (-qz)^n = O(z^N) \quad (z \to 0).$$ -/
theorem ySolDiscrete_isBigO_remainder {q M D θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam : ℂ} (hlam0 : lam ≠ 0) (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k))
    (hM : 0 ≤ M) (hD : 0 < D) (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (N : ℕ) :
    remainderDiscrete q lam a b N =O[𝓝[(fun z : ℂ ↦ z / lam) ⁻¹' Complex.openSector θ] 0]
      (fun z : ℂ ↦ z ^ N) := by
  have hsin_θ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ
  let C_lam : ℝ :=
    ‖qThetaFn (q : ℂ) (lam * (q : ℂ))‖⁻¹ * (qThetaFn (q : ℂ) (‖lam * (q : ℂ)‖ : ℂ)).re
  have hClam_pos : 0 < C_lam :=
    norm_inv_qThetaFn_mul_qThetaFn_norm_re_pos hq0 hq1 hlam0 hlam_pole
  let C_q : ℝ := C_lam * max 1 (Real.sin θ)⁻¹
  have hCq_nn : 0 ≤ C_q := mul_nonneg hClam_pos.le (zero_le_one.trans (le_max_left _ _))
  let R : ℝ := q / (2 * D)
  have hR0 : 0 < R := by positivity
  have hR_lt : R < q / D := by
    dsimp [R]; rw [div_lt_div_iff_of_pos_left hq0 (by positivity) hD]; linarith
  let C_N : ℝ :=
    C_q * M *
      (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
          TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
        (D / q) ^ N * 2)
  refine Asymptotics.IsBigO.of_bound C_N ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hR0),
    self_mem_nhdsWithin] with z hz_ball hz_sec
  have hz_R : ‖z‖ < q / (2 * D) := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
  have hz_rad : ‖z‖ < q / D := hz_R.trans hR_lt
  have hden_ge : 1 / 2 ≤ 1 - ‖z‖ * D / q := by
    have : ‖z‖ * D / q < 1 / 2 := by
      calc ‖z‖ * D / q < (q / (2 * D)) * D / q := by gcongr
        _ = 1 / 2 := by field_simp [hq0.ne', hD.ne']
    linarith
  have hinv_le : (1 - ‖z‖ * D / q)⁻¹ ≤ 2 := by
    simpa using inv_anti₀ (by positivity) hden_ge
  have hqp_pos : 0 ≤ TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q := by
    have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
    have hmul := TauCeti.multipliable_one_sub_pow_mul hq_norm (-D * q ^ (-2 : ℤ))
    have h2nn : 0 ≤ ∏' k : ℕ, (1 - q ^ (k + 1) * (-D * q ^ (-2 : ℤ))) := by
      refine ge_of_tendsto hmul.hasProd.tendsto_prod_nat (Eventually.of_forall fun K ↦ ?_)
      refine Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr ?_
      have hneg : q ^ (k + 1) * (-D * q ^ (-2 : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq0.le _)
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le) (zpow_nonneg hq0.le _))
      linarith
    rw [TauCeti.qPochhammerInf_def]
    have h1 : 0 ≤ 1 - (-D * q ^ (-2 : ℤ)) := by
      have : (-D * q ^ (-2 : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le) (zpow_nonneg hq0.le _)
      linarith
    exact mul_nonneg h1 h2nn
  have htail_le :
      q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
          TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
        (D / q) ^ N / (1 - ‖z‖ * D / q) ≤
        q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
          (D / q) ^ N * 2 := by
    rw [div_eq_mul_inv]; gcongr
  have hinner_nn : 0 ≤ q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
      TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q + (D / q) ^ N / (1 - ‖z‖ * D / q) := by
    have : 0 < 1 - ‖z‖ * D / q := by linarith
    positivity
  set w : ℂ := z / lam
  have hw_sec : w ∈ Complex.openSector θ := hz_sec
  have hw_slit : w ∈ Complex.slitPlane := Complex.openSector_subset_slitPlane hθ.le hw_sec
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw_slit
  have hz0 : z ≠ 0 := fun h ↦ hw0 (by simp [w, h])
  have hw_arg : |w.arg| < θ := (Complex.mem_openSector_iff.mp hw_sec).2
  rw [norm_pow]
  have hbd : ‖remainderDiscrete q lam a b N z‖ ≤ C_q * M * ‖z‖ ^ N *
      (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
          TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
        (D / q) ^ N / (1 - ‖z‖ * D / q)) := by
    rcases le_or_gt |w.arg| (Real.pi / 2) with hhalf | hsec
    · have hw_re : 0 ≤ w.re := by
        rw [← Complex.norm_mul_cos_arg w]
        exact mul_nonneg (norm_nonneg _)
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hhalf).1], (abs_le.mp hhalf).2⟩)
      have hrem := remainderDiscrete_bound_halfplane_complex hq0 hq1 hlam0 hlam_pole hM hD ha0 hb0
        hsum hz0 hw_re hz_rad N
      have hClam_le : C_lam ≤ C_q := le_mul_of_one_le_right hClam_pos.le (le_max_left _ _)
      exact hrem.trans (by dsimp only [C_lam] at hClam_le ⊢; gcongr)
    · have hsin_le : Real.sin θ ≤ |Real.sin w.arg| := by
        have harg_pi : |w.arg| < Real.pi := hw_arg.trans hθ
        have hsin_abs : |Real.sin w.arg| = Real.sin |w.arg| := by
          rcases le_or_gt 0 w.arg with hw_nonneg | hw_neg
          · rw [abs_of_nonneg hw_nonneg, abs_of_nonneg
              (Real.sin_nonneg_of_nonneg_of_le_pi hw_nonneg (by linarith [abs_lt.mp harg_pi]))]
          · rw [abs_of_neg hw_neg, ← abs_neg (Real.sin w.arg), ← Real.sin_neg, abs_of_nonneg
              (Real.sin_nonneg_of_nonneg_of_le_pi (neg_pos.mpr hw_neg).le
                (by linarith [abs_lt.mp harg_pi]))]
        rw [hsin_abs]
        have h1 : Real.pi - θ < Real.pi - |w.arg| := by linarith
        have h2 : Real.pi - |w.arg| ≤ Real.pi / 2 := by linarith
        have h3 : -(Real.pi / 2) ≤ Real.pi - θ := by linarith
        have hsin_eq : Real.sin θ = Real.sin (Real.pi - θ) := (Real.sin_pi_sub θ).symm
        have hsin_eq2 : Real.sin |w.arg| = Real.sin (Real.pi - |w.arg|) :=
          (Real.sin_pi_sub |w.arg|).symm
        rw [hsin_eq, hsin_eq2]
        exact Real.strictMonoOn_sin.monotoneOn ⟨h3, by linarith⟩ ⟨by linarith, h2⟩ h1.le
      have hinv_sin : |Real.sin w.arg|⁻¹ ≤ max 1 (Real.sin θ)⁻¹ :=
        (inv_anti₀ hsin_θ_pos hsin_le).trans (le_max_right _ _)
      have hC_le : C_lam * |Real.sin w.arg|⁻¹ ≤ C_q :=
        mul_le_mul_of_nonneg_left hinv_sin hClam_pos.le
      have hrem := remainderDiscrete_bound_sector_complex hq0 hq1 hlam0 hlam_pole hM hD ha0 hb0
        hsum hw_slit hsec hz_rad N
      exact hrem.trans (by dsimp only [C_lam] at hC_le ⊢; gcongr)
  calc ‖remainderDiscrete q lam a b N z‖
      ≤ C_q * M * ‖z‖ ^ N *
          (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
              TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
            (D / q) ^ N / (1 - ‖z‖ * D / q)) := hbd
    _ ≤ C_q * M * ‖z‖ ^ N *
          (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
              TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
            (D / q) ^ N * 2) := by gcongr
    _ = C_N * ‖z‖ ^ N := by dsimp [C_N]; ring

private lemma vHyperRot_succ_of_strip {q α : ℝ} (_hq0 : 0 < q) (hα : |α| < Real.pi)
    (vRot : ℕ → ℂ → ℂ) (v : ℕ → ℂ → ℂ)
    (hvRot_diff : ∀ n : ℕ, DifferentiableOn ℂ (vRot n)
      {w : ℂ | α - Real.pi < w.im ∧ w.im < Real.pi + α})
    (hv_eq_pos : 0 ≤ α → ∀ (n : ℕ) {w : ℂ}, 0 < w.im → w.im < Real.pi →
      vRot n w = v n (Complex.exp w))
    (hv_eq_neg : α < 0 → ∀ (n : ℕ) {w : ℂ}, -Real.pi < w.im → w.im < 0 →
      vRot n w = v n (Complex.exp w))
    (hv_succ : ∀ (n : ℕ) {z : ℂ}, z ∈ Complex.slitPlane →
      v (n + 1) z = (q : ℂ) ^ (-2 : ℤ) * z ^ n - (q : ℂ) ^ ((n : ℤ) - 2) * v n z)
    (n : ℕ) {w : ℂ} (hw_lo : α - Real.pi < w.im) (hw_hi : w.im < Real.pi + α) :
    vRot (n + 1) w =
      (q : ℂ) ^ (-2 : ℤ) * (Complex.exp w) ^ n - (q : ℂ) ^ ((n : ℤ) - 2) * vRot n w := by
  let S : Set ℂ := {ζ : ℂ | α - Real.pi < ζ.im ∧ ζ.im < Real.pi + α}
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hS_conv : Convex ℝ S :=
    (convex_halfSpace_im_gt (α - Real.pi)).inter (convex_halfSpace_im_lt (Real.pi + α))
  let F : ℂ → ℂ := fun ζ ↦
    vRot (n + 1) ζ -
      ((q : ℂ) ^ (-2 : ℤ) * (Complex.exp ζ) ^ n - (q : ℂ) ^ ((n : ℤ) - 2) * vRot n ζ)
  have hF_diff : DifferentiableOn ℂ F S :=
    (hvRot_diff (n + 1)).sub
      ((((Complex.differentiable_exp.pow n).const_mul _).differentiableOn).sub
        ((hvRot_diff n).const_mul _))
  have hF_an : AnalyticOnNhd ℂ F S := hF_diff.analyticOnNhd hS_open
  rcases abs_lt.mp hα with ⟨hα_lo, hα_hi⟩
  by_cases hα_nn : 0 ≤ α
  · let w₀ : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
    have hw₀_mem : w₀ ∈ S := ⟨by simp [w₀]; linarith, by simp [w₀]; linarith⟩
    have hF_ev : F =ᶠ[𝓝 w₀] 0 := by
      have hopen0 : IsOpen {ζ : ℂ | 0 < ζ.im ∧ ζ.im < Real.pi} :=
        (isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)
      have hw₀_im : w₀.im = Real.pi / 2 := by simp [w₀]
      have hw₀_in0 : w₀ ∈ {ζ : ℂ | 0 < ζ.im ∧ ζ.im < Real.pi} :=
        ⟨by rw [hw₀_im]; positivity, by rw [hw₀_im]; linarith [Real.pi_pos]⟩
      filter_upwards [hopen0.mem_nhds hw₀_in0] with ζ hζ
      have hζ_slit : Complex.exp ζ ∈ Complex.slitPlane :=
        Complex.openSector_subset_slitPlane le_rfl
          (exp_mem_openSector_of_im_lt_as (abs_lt.mpr ⟨by linarith [hζ.1, Real.pi_pos], hζ.2⟩))
      simp only [F, Pi.zero_apply, hv_eq_pos hα_nn (n + 1) hζ.1 hζ.2,
        hv_eq_pos hα_nn n hζ.1 hζ.2, hv_succ n hζ_slit, sub_self]
    have h0 := hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hS_conv.isPreconnected hw₀_mem
      hF_ev ⟨hw_lo, hw_hi⟩
    exact sub_eq_zero.mp h0
  · have hα_neg : α < 0 := lt_of_not_ge hα_nn
    let w₀ : ℂ := ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I
    have hw₀_mem : w₀ ∈ S := ⟨by simp [w₀]; linarith, by simp [w₀]; linarith⟩
    have hF_ev : F =ᶠ[𝓝 w₀] 0 := by
      have hopen0 : IsOpen {ζ : ℂ | -Real.pi < ζ.im ∧ ζ.im < 0} :=
        (isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)
      have hw₀_im : w₀.im = -Real.pi / 2 := by simp [w₀]
      have hw₀_in0 : w₀ ∈ {ζ : ℂ | -Real.pi < ζ.im ∧ ζ.im < 0} :=
        ⟨by rw [hw₀_im]; linarith [Real.pi_pos], by rw [hw₀_im]; linarith [Real.pi_pos]⟩
      filter_upwards [hopen0.mem_nhds hw₀_in0] with ζ hζ
      have hζ_slit : Complex.exp ζ ∈ Complex.slitPlane :=
        Complex.openSector_subset_slitPlane le_rfl
          (exp_mem_openSector_of_im_lt_as (abs_lt.mpr ⟨hζ.1, by linarith [hζ.2, Real.pi_pos]⟩))
      simp only [F, Pi.zero_apply, hv_eq_neg hα_neg (n + 1) hζ.1 hζ.2,
        hv_eq_neg hα_neg n hζ.1 hζ.2, hv_succ n hζ_slit, sub_self]
    have h0 := hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hS_conv.isPreconnected hw₀_mem
      hF_ev ⟨hw_lo, hw_hi⟩
    exact sub_eq_zero.mp h0

private lemma ySolRot_remainder_bound_of_strip {q M D C_rot : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) (hCrot : 0 ≤ C_rot) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {w : ℂ} (hw_rad : ‖Complex.exp w‖ < q / D) (vRot : ℕ → ℂ)
    (hv_succ : ∀ n : ℕ,
      vRot (n + 1) =
        (q : ℂ) ^ (-2 : ℤ) * (Complex.exp w) ^ n - (q : ℂ) ^ ((n : ℤ) - 2) * vRot n)
    (hv_bd : ∀ n : ℕ, ‖vRot n‖ ≤ C_rot * q ^ (-(n : ℤ)) * ‖Complex.exp w‖ ^ n) (N : ℕ) :
    ‖uSol (q : ℂ) a b (Complex.exp w) * (∑' n : ℕ, alphaCoeff (q : ℂ) a b n * vRot n) -
        ∑ n ∈ Finset.range N,
          cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) *
            (-(q : ℂ) * Complex.exp w) ^ n‖ ≤
      C_rot * M * ‖Complex.exp w‖ ^ N *
        (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
          (D / q) ^ N / (1 - ‖Complex.exp w‖ * D / q)) := by
  have hDzq : D * ‖Complex.exp w‖ / q < 1 := (div_lt_one hq0).mpr (by
    calc D * ‖Complex.exp w‖ < D * (q / D) := mul_lt_mul_of_pos_left hw_rad hD
      _ = q := mul_div_cancel₀ q hD.ne')
  have hs : Summable fun l : ℕ ↦ ∑ m ∈ Finset.range (l + 1),
      dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * (Complex.exp w) ^ m *
        vRot (l - m) := by
    refine ((summable_geometric_of_lt_one (by positivity) hDzq).mul_left
      (C_rot * M)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) |>.of_norm
    calc ‖∑ m ∈ Finset.range (l + 1),
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * (Complex.exp w) ^ m *
            vRot (l - m)‖
        ≤ ∑ m ∈ Finset.range (l + 1),
            ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * (Complex.exp w) ^ m *
              vRot (l - m)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range (l + 1),
            ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ *
              (C_rot * q ^ (-(l : ℤ)) * ‖Complex.exp w‖ ^ l) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_le : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hq_le : q ^ (-((l - m : ℕ) : ℤ)) ≤ q ^ (-(l : ℤ)) :=
            zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
          have hz_pow : ‖Complex.exp w‖ ^ m * ‖Complex.exp w‖ ^ (l - m) = ‖Complex.exp w‖ ^ l := by
            rw [← pow_add, Nat.add_sub_of_le hm_le]
          rw [norm_mul, norm_mul, norm_pow]
          calc ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ *
                ‖Complex.exp w‖ ^ m * ‖vRot (l - m)‖
              ≤ ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ * ‖Complex.exp w‖ ^ m *
                  (C_rot * q ^ (-((l - m : ℕ) : ℤ)) * ‖Complex.exp w‖ ^ (l - m)) := by
                gcongr; exact hv_bd (l - m)
            _ = ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ *
                  (C_rot * q ^ (-((l - m : ℕ) : ℤ)) *
                    (‖Complex.exp w‖ ^ m * ‖Complex.exp w‖ ^ (l - m))) := by ring
            _ ≤ ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ *
                  (C_rot * q ^ (-(l : ℤ)) * ‖Complex.exp w‖ ^ l) := by
                rw [hz_pow]; gcongr
      _ = (∑ m ∈ Finset.range (l + 1),
            ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖) *
            (C_rot * q ^ (-(l : ℤ)) * ‖Complex.exp w‖ ^ l) := (Finset.sum_mul _ _ _).symm
      _ ≤ (M * D ^ l) * (C_rot * q ^ (-(l : ℤ)) * ‖Complex.exp w‖ ^ l) := by gcongr; exact hsum l
      _ = C_rot * M * (D * ‖Complex.exp w‖ / q) ^ l := by
          rw [div_pow, mul_pow, zpow_neg, zpow_natCast]; ring
  have hy_eq := ySol_tsum_double_to_uSol_mul hq0 hq1 hM hD hCrot hsum hw_rad (fun n _ ↦ vRot n)
    hv_bd
  have hy : HasSum (fun l : ℕ ↦ ∑ m ∈ Finset.range (l + 1),
      dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * (Complex.exp w) ^ m *
        vRot (l - m))
      (uSol (q : ℂ) a b (Complex.exp w) * ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * vRot n) := by
    rw [← hy_eq]; exact hs.hasSum
  have hrem := remainder_eq_of_exact_and_recurrence hq0 hq1 ha0 hb0 vRot hy hv_succ N
  rw [hrem, add_comm]
  exact remainder_bound_of_vHyper_bound hq0 hq1 hM hD hCrot hsum hw_rad vRot hv_bd N

/-- Remainder bound on the rotated strip
$\alpha - \pi + \delta < \mathrm{Im}(w) < \pi + \alpha - \delta$ for `ySolRotE` when
$|\alpha| < \pi$, giving asymptotic validity of $y_E$ across both branch cuts on
$(-2\pi, \pi)$ and $(-\pi, 2\pi)$ ($|\arg z| < 2\pi$, part of `\eqref{sectors}`). -/
theorem ySolRotE_remainder_bound_strip {q M D α δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) (hα : |α| < Real.pi) (hδ0 : 0 < δ)
    (hδ : δ < Real.pi) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {w : ℂ} (hw_lo : α - Real.pi + δ < w.im) (hw_hi : w.im < Real.pi + α - δ)
    (hw_rad : ‖Complex.exp w‖ < q / D) (N : ℕ) :
    ‖ySolRotE q a b α w -
        ∑ n ∈ Finset.range N,
          cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) *
            (-(q : ℂ) * Complex.exp w) ^ n‖ ≤
      (Real.exp (-(α ^ 2) / (2 * Real.log q)) / Real.sin (δ / 2)) * M * ‖Complex.exp w‖ ^ N *
        (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
            TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
          (D / q) ^ N / (1 - ‖Complex.exp w‖ * D / q)) := by
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith)
  rw [ySolRotE_def]
  refine ySolRot_remainder_bound_of_strip hq0 hq1 hM hD
    (div_nonneg (Real.exp_pos _).le hsin_pos.le) ha0 hb0 hsum hw_rad
    (fun n ↦ vHyperRotE q n α w) (fun n ↦ ?_) (fun n ↦ ?_) N
  · refine vHyperRot_succ_of_strip hq0 hα (fun k ζ ↦ vHyperRotE q k α ζ) (vHyperE q)
      (fun k ↦ differentiableOn_vHyperRotE_of_abs hq0 hq1 hα k) (fun hα_nn k {ζ} h0 hpi ↦ ?_)
      (fun hα_neg k {ζ} h_pi h0 ↦
        vHyperRotE_eq_vHyperE_neg hq0 hq1 (abs_lt.mp hα).1 hα_neg k h_pi h0)
      (fun k {ζ} hζ ↦ vHyperE_succ hq0 hq1 k hζ) n (by linarith) (by linarith)
    rcases lt_or_eq_of_le hα_nn with hα_pos | rfl
    · exact vHyperRotE_eq_vHyperE hq0 hq1 hα_pos (abs_lt.mp hα).2 k h0 hpi
    · have hζ_slit : Complex.exp ζ ∈ Complex.slitPlane :=
        Complex.openSector_subset_slitPlane le_rfl
          (exp_mem_openSector_of_im_lt_as (abs_lt.mpr ⟨by linarith [h0, Real.pi_pos], hpi⟩))
      rw [vHyperRotE_def, vHyperE_def,
        zpow_mul_kappa_div_one_add_eq hq0 (differentiableOn_kappaE_slitPlane hq0 hq1)
          (fun hθ0 hθ m ↦ kappaE_superpoly_bound hq0 hq1 hθ0.le hθ m) k hζ_slit,
        ← Complex.exp_nat_mul]
      simp
  · exact norm_vHyperRotE_le_of_abs hq0 hq1 hα hδ0 hδ n hw_lo hw_hi

/-- Remainder bound on the rotated strip
$\alpha - \pi + \delta < \mathrm{Im}(w) < \pi + \alpha - \delta$ for `ySolRotTheta` when
$|\alpha| < \pi$, giving asymptotic validity of $y_\theta$ across both branch cuts on
$(-2\pi, \pi)$ and $(-\pi, 2\pi)$ ($|\arg z| < 2\pi$, part of `\eqref{sectors}`). -/
theorem ySolRotTheta_remainder_bound_strip {q M D α δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) (hα : |α| < Real.pi) (hδ0 : 0 < δ)
    (hδ : δ < Real.pi) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {w : ℂ} (hw_lo : α - Real.pi + δ < w.im) (hw_hi : w.im < Real.pi + α - δ)
    (hw_rad : ‖Complex.exp w‖ < q / D) (N : ℕ) :
    ∃ C_rot > (0 : ℝ),
      ‖ySolRotTheta q a b α w -
          ∑ n ∈ Finset.range N,
            cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) *
              (-(q : ℂ) * Complex.exp w) ^ n‖ ≤
        C_rot * M * ‖Complex.exp w‖ ^ N *
          (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
              TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
            (D / q) ^ N / (1 - ‖Complex.exp w‖ * D / q)) := by
  obtain ⟨C_rot, hCrot_pos, hCrot⟩ := norm_vHyperRotTheta_le_of_abs hq0 hq1 hα hδ0 hδ
  refine ⟨C_rot, hCrot_pos, ?_⟩
  rw [ySolRotTheta_def]
  refine ySolRot_remainder_bound_of_strip hq0 hq1 hM hD hCrot_pos.le ha0 hb0 hsum hw_rad
    (fun n ↦ vHyperRotTheta q n α w) (fun n ↦ ?_) (fun n ↦ ?_) N
  · refine vHyperRot_succ_of_strip hq0 hα (fun k ζ ↦ vHyperRotTheta q k α ζ) (vHyperTheta q)
      (fun k ↦ differentiableOn_vHyperRotTheta_of_abs hq0 hq1 hα k) (fun hα_nn k {ζ} h0 hpi ↦ ?_)
      (fun hα_neg k {ζ} h_pi h0 ↦
        vHyperRotTheta_eq_vHyperTheta_neg hq0 hq1 (abs_lt.mp hα).1 hα_neg k h_pi h0)
      (fun k {ζ} hζ ↦ vHyperTheta_succ hq0 hq1 k hζ) n (by linarith) (by linarith)
    rcases lt_or_eq_of_le hα_nn with hα_pos | rfl
    · exact vHyperRotTheta_eq_vHyperTheta hq0 hq1 hα_pos (abs_lt.mp hα).2 k h0 hpi
    · have hζ_slit : Complex.exp ζ ∈ Complex.slitPlane :=
        Complex.openSector_subset_slitPlane le_rfl
          (exp_mem_openSector_of_im_lt_as (abs_lt.mpr ⟨by linarith [h0, Real.pi_pos], hpi⟩))
      rw [vHyperRotTheta_def, vHyperTheta_def,
        zpow_mul_kappa_div_one_add_eq hq0 (differentiableOn_kappaTheta_slitPlane hq0 hq1)
          (fun hθ0 hθ m ↦ kappaTheta_superpoly_bound hq0 hq1 hθ0 hθ m) k hζ_slit,
        ← Complex.exp_nat_mul]
      simp
  · exact hCrot n hw_lo hw_hi

end AsymptoticSectors

end Papers.arxiv_2611_12688
