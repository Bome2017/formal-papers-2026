module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916 (v1), https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13916.LearningErrorBounds

/-!
# Asymptotic and Schedule-Dependent Sample-Size Rates for Trajectory KRR

This module completes Section 4 (`learning_guarantees.tex`) and Appendix D.2
(`sample_rate_proof.tex`) of Kachaiev, Brogat-Motte, Villa, and Rosasco (`arXiv:2610.13916v1`),
optimizing the finite-sample error bound `krrErrorBound` over the polynomial regularization
schedule $\lambda_T \asymp T^{-1/(2r + p)}$ ($p = 1/b \in (0, 1)$, $r \in [1/2, 1]$) to establish
the minimax-optimal excess-risk rate $T^{-2r/(2r + p)}$ (`thm:final-sample-rate`).

## Main declarations

- Exponent comparisons (`sample_rate_proof.tex:17-66`): `sampleRate_correction_num_ge`,
  `sampleRate_correction_exponent_le`, `sampleRate_inv_sqrt_exponent_le`,
  `sampleRate_stability_lead_exponent_neg`, `sampleRate_stability_rem_exponent_neg`,
  `sampleRate_stability_half_cancellation`, `one_lt_log_eight_div`.
- Explicit schedule constants and finite-sample rate bounds: `krrSampleRateNormConst`,
  `krrSampleRateConst`, `krrErrorBound_rpow_schedule_le`,
  `measureReal_norm_rpow_schedule_gt_le`, `le_measureReal_norm_rpow_schedule_le`,
  `measureReal_excessRisk_rpow_schedule_gt_le`, `le_measureReal_excessRisk_rpow_schedule_le`.
- Large-`T` admissibility and `thm:final-sample-rate`:
  `exists_threshold_krrSampleLowerBound_of_half_lt`, `exists_scale_threshold_krrSampleLowerBound`,
  `measureReal_excessRisk_rpow_schedule_eventually_gt_le_of_half_lt`,
  `exists_rpow_schedule_measureReal_excessRisk_gt_le`,
  `exists_rpow_schedule_le_measureReal_excessRisk_le`,
  `exists_rpow_schedule_measureReal_norm_gt_le`.

## Source correspondence

- `learning_guarantees.tex`:
  - `\label{thm:final-sample-rate}` (lines 123–132):
    `exists_rpow_schedule_measureReal_excessRisk_gt_le`,
    `exists_rpow_schedule_le_measureReal_excessRisk_le`,
    `measureReal_excessRisk_rpow_schedule_eventually_gt_le_of_half_lt`.
- `sample_rate_proof.tex`:
  - Lines 1–46: `sampleRate_correction_exponent_le`, `sampleRate_inv_sqrt_exponent_le`,
    `krrErrorBound_rpow_schedule_le`, `measureReal_excessRisk_rpow_schedule_gt_le`.
  - Lines 49–78: `exists_threshold_krrSampleLowerBound_of_half_lt`,
    `exists_scale_threshold_krrSampleLowerBound`,
    `exists_rpow_schedule_measureReal_excessRisk_gt_le`.
-/

public section

noncomputable section

open Filter ProbabilityTheory Set TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2610_13916

open MeasureTheory

/-! ### 1. Exponent inequalities and logarithmic lower bound -/

section ExponentLemmas

/-- Numerator inequality $(6r + 2p - 1)/4 \ge r$ (equivalently $2r + 2p \ge 1$) used in
`sample_rate_proof.tex:32`. -/
theorem sampleRate_correction_num_ge {r p : ℝ} (hr : 1 / 2 ≤ r) (hp : 0 ≤ p) :
    r ≤ (6 * r + 2 * p - 1) / 4 := by linarith

theorem sampleRate_correction_exponent_eq {r p : ℝ} (hden : 2 * r + p ≠ 0) :
    -(3 / 4 : ℝ) + (p + 1) / (4 * (2 * r + p)) = -(6 * r + 2 * p - 1) / (4 * (2 * r + p)) := by
  field_simp; ring

/-- The $T^{-3/4}$ Bernstein correction exponent $-3/4 + (p+1)/(4(2r+p))$ is dominated by the
leading rate exponent $-r/(2r+p)$ whenever $r \ge 1/2$ and $p > 0$. -/
theorem sampleRate_correction_exponent_le {r p : ℝ} (hr : 1 / 2 ≤ r) (hp : 0 < p) :
    -(3 / 4 : ℝ) + (p + 1) / (4 * (2 * r + p)) ≤ -(r / (2 * r + p)) := by
  have hden : 0 < 2 * r + p := by linarith
  rw [← sub_nonpos]
  have hsub :
      -(3 / 4 : ℝ) + (p + 1) / (4 * (2 * r + p)) - -(r / (2 * r + p)) =
        -(2 * r + 2 * p - 1) / (4 * (2 * r + p)) := by
    field_simp; ring
  rw [hsub]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- The $(\sqrt{\lambda} T)^{-1}$ lower-order exponent $-1 + 1/(2(2r+p))$ is dominated by
$-r/(2r+p)$ whenever $r + p \ge 1/2$ and $2r + p > 0$. -/
theorem sampleRate_inv_sqrt_exponent_le {r p : ℝ} (hrp : 1 / 2 ≤ r + p) (hden : 0 < 2 * r + p) :
    -1 + 1 / (2 * (2 * r + p)) ≤ -(r / (2 * r + p)) := by
  rw [← sub_nonpos]
  have hsub : -1 + 1 / (2 * (2 * r + p)) - -(r / (2 * r + p)) =
      -(2 * (r + p) - 1) / (2 * (2 * r + p)) := by
    field_simp; ring
  rw [hsub]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem sampleRate_stochastic_exponent_eq {r p : ℝ} (hden : 2 * r + p ≠ 0) :
    p / (2 * r + p) - 1 = -(2 * r / (2 * r + p)) := by field_simp; ring

theorem sampleRate_stability_lead_exponent_eq {r p : ℝ} (hden : 2 * r + p ≠ 0) :
    (p + 1) / (2 * r + p) - 1 = -(2 * r - 1) / (2 * r + p) := by field_simp; ring

theorem sampleRate_stability_lead_sqrt_exponent_eq {r p : ℝ} (hden : 2 * r + p ≠ 0) :
    (p + 1) / (2 * (2 * r + p)) - 1 / 2 = -(2 * r - 1) / (2 * (2 * r + p)) := by
  field_simp; ring

theorem sampleRate_stability_lead_exponent_neg {r p : ℝ} (hr : 1 / 2 < r) (hp : 0 < p) :
    -(2 * r - 1) / (2 * (2 * r + p)) < 0 :=
  div_neg_of_neg_of_pos (by linarith) (by positivity)

theorem sampleRate_stability_lead_div_neg {r p : ℝ} (hr : 1 / 2 < r) (hp : 0 < p) :
    -(2 * r - 1) / (2 * r + p) < 0 :=
  div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- The residual stability exponent $-1 + 1/(2r + p)$ is strictly negative for all $r \ge 1/2$
and $p > 0$. -/
theorem sampleRate_stability_rem_exponent_neg {r p : ℝ} (hr : 1 / 2 ≤ r) (hp : 0 < p) :
    -1 + 1 / (2 * r + p) < 0 := by
  have hden : 0 < 2 * r + p := by linarith
  have hsub : -1 + 1 / (2 * r + p) = -(2 * r + p - 1) / (2 * r + p) := by field_simp; ring
  rw [hsub]
  exact div_neg_of_neg_of_pos (by linarith) hden

/-- Exact cancellation at the endpoint $r = 1/2$:
$(T^{-1/(1 + p)})^{-(p + 1)} / T = 1$ (`sample_rate_proof.tex:65`). -/
theorem sampleRate_stability_half_cancellation {p T : ℝ} (hp : 0 < p) (hT : 0 < T) :
    (T ^ (-(1 / (2 * (1 / 2 : ℝ) + p)))) ^ (-(p + 1)) / T = 1 := by
  have hden : 2 * (1 / 2 : ℝ) + p = 1 + p := by ring
  rw [hden, ← Real.rpow_mul hT.le,
    show -(1 / (1 + p)) * -(p + 1) = 1 by field_simp; ring, Real.rpow_one, div_self hT.ne']

/-- For every $\delta \in (0, 1)$, $\log(8 / \delta) > 1$, so all fractional powers of
$L_\delta = \log(8 / \delta)$ are bounded above by $L_\delta$. -/
theorem one_lt_log_eight_div {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 1 < Real.log (8 / δ) := by
  have h4 : (4 : ℝ) < 8 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  exact lt_trans (by norm_num : (1 : ℝ) < 13 / 10)
    (thirteen_div_ten_lt_log_four.trans (Real.log_lt_log (by norm_num) h4))

end ExponentLemmas

/-! ### 2. Explicit schedule constants and non-asymptotic sample-rate bounds -/

section ScheduleErrorBounds

/-- Explicit $L^2(\pi)$-norm rate prefactor for $\lambda_T \in [c_{\mathrm{lo}}, c_{\mathrm{hi}}]
\cdot T^{-1/(2r + 1/b)}$. -/
def krrSampleRateNormConst (r G_star sigma kappa tau_rel M B b c_lo c_hi : ℝ) : ℝ :=
  let p := 1 / b
  let C_eff := ((2 * b - 1) / (b - 1)) * B ^ p
  2 * c_hi ^ r * G_star +
    2 * sigma * Real.sqrt (2 * C_eff * c_lo ^ (-p)) +
    4 * sigma * (kappa ^ 2 * tau_rel * C_eff * c_lo ^ (-(p + 1))) ^ (1 / 4 : ℝ) +
    4 * Real.sqrt (5 * tau_rel) * sigma * kappa / Real.sqrt c_lo +
    4 * kappa * M / (3 * Real.sqrt c_lo)

theorem krrSampleRateNormConst_def (r G_star sigma kappa tau_rel M B b c_lo c_hi : ℝ) :
    krrSampleRateNormConst r G_star sigma kappa tau_rel M B b c_lo c_hi =
      let p := 1 / b
      let C_eff := ((2 * b - 1) / (b - 1)) * B ^ p
      2 * c_hi ^ r * G_star +
        2 * sigma * Real.sqrt (2 * C_eff * c_lo ^ (-p)) +
        4 * sigma * (kappa ^ 2 * tau_rel * C_eff * c_lo ^ (-(p + 1))) ^ (1 / 4 : ℝ) +
        4 * Real.sqrt (5 * tau_rel) * sigma * kappa / Real.sqrt c_lo +
        4 * kappa * M / (3 * Real.sqrt c_lo) := by rfl

theorem krrSampleRateNormConst_nonneg {r G_star sigma kappa tau_rel M B b c_lo c_hi : ℝ}
    (hG : 0 ≤ G_star) (hsigma : 0 ≤ sigma) (hκ : 0 ≤ kappa) (hτ : 0 ≤ tau_rel) (hM : 0 ≤ M)
    (hB : 0 < B) (hb : 1 < b) (hc_lo : 0 < c_lo) (hc_hi : 0 ≤ c_hi) :
    0 ≤ krrSampleRateNormConst r G_star sigma kappa tau_rel M B b c_lo c_hi := by
  rw [krrSampleRateNormConst_def]
  have hC_eff : 0 ≤ ((2 * b - 1) / (b - 1)) * B ^ (1 / b) :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hB.le _)
  positivity

/-- Explicit squared excess-risk rate prefactor for
$\lambda_T \in [c_{\mathrm{lo}}, c_{\mathrm{hi}}] \cdot T^{-1/(2r + 1/b)}$. -/
def krrSampleRateConst (r G_star sigma kappa tau_rel M B b c_lo c_hi : ℝ) : ℝ :=
  (krrSampleRateNormConst r G_star sigma kappa tau_rel M B b c_lo c_hi) ^ 2

theorem krrSampleRateConst_def (r G_star sigma kappa tau_rel M B b c_lo c_hi : ℝ) :
    krrSampleRateConst r G_star sigma kappa tau_rel M B b c_lo c_hi =
      (krrSampleRateNormConst r G_star sigma kappa tau_rel M B b c_lo c_hi) ^ 2 := by rfl

theorem krrSampleRateConst_nonneg (r G_star sigma kappa tau_rel M B b c_lo c_hi : ℝ) :
    0 ≤ krrSampleRateConst r G_star sigma kappa tau_rel M B b c_lo c_hi :=
  sq_nonneg _

private lemma inv_sqrt_mul_cast_le {r p c_lo lam : ℝ} {T : ℕ}
    (hr : 1 / 2 ≤ r) (hp : 0 < p) (hc_lo : 0 < c_lo) (hT : 1 ≤ T)
    (hlam_lo : c_lo * (T : ℝ) ^ (-(1 / (2 * r + p))) ≤ lam) :
    1 / (Real.sqrt lam * (T : ℝ)) ≤
      (1 / Real.sqrt c_lo) * (T : ℝ) ^ (-(r / (2 * r + p))) := by
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hden : 0 < 2 * r + p := by linarith
  have hsqrt_prod :
      Real.sqrt c_lo * (T : ℝ) ^ (-(1 / (2 * (2 * r + p)))) ≤ Real.sqrt lam := by
    have h1 := Real.sqrt_le_sqrt hlam_lo
    have h2 : Real.sqrt ((T : ℝ) ^ (-(1 / (2 * r + p)))) =
        (T : ℝ) ^ (-(1 / (2 * (2 * r + p)))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]
      congr 2; field_simp
    rwa [Real.sqrt_mul hc_lo.le, h2] at h1
  have hsqrt_pos : 0 < Real.sqrt c_lo * (T : ℝ) ^ (-(1 / (2 * (2 * r + p)))) := by positivity
  have hinv_le : 1 / (Real.sqrt lam * (T : ℝ)) ≤
      1 / (Real.sqrt c_lo * (T : ℝ) ^ (-(1 / (2 * (2 * r + p)))) * (T : ℝ)) :=
    one_div_le_one_div_of_le (mul_pos hsqrt_pos hT_pos)
      (mul_le_mul_of_nonneg_right hsqrt_prod hT_pos.le)
  have hexp_eq :
      1 / (Real.sqrt c_lo * (T : ℝ) ^ (-(1 / (2 * (2 * r + p)))) * (T : ℝ)) =
        (1 / Real.sqrt c_lo) * (T : ℝ) ^ (-1 + 1 / (2 * (2 * r + p))) := by
    rw [one_div, mul_inv, mul_inv, ← Real.rpow_neg hT_pos.le, ← Real.rpow_neg_one (T : ℝ), neg_neg]
    calc (Real.sqrt c_lo)⁻¹ * (T : ℝ) ^ (1 / (2 * (2 * r + p))) * (T : ℝ) ^ (-1 : ℝ)
        = (Real.sqrt c_lo)⁻¹ * ((T : ℝ) ^ (-1 : ℝ) * (T : ℝ) ^ (1 / (2 * (2 * r + p)))) := by
          ring
      _ = (1 / Real.sqrt c_lo) * (T : ℝ) ^ (-1 + 1 / (2 * (2 * r + p))) := by
          rw [← one_div, ← Real.rpow_add hT_pos]
  have hrpow_le : (T : ℝ) ^ (-1 + 1 / (2 * (2 * r + p))) ≤ (T : ℝ) ^ (-(r / (2 * r + p))) :=
    Real.rpow_le_rpow_of_exponent_le hT_ge1
      (sampleRate_inv_sqrt_exponent_le (by linarith) hden)
  exact hinv_le.trans (hexp_eq ▸ mul_le_mul_of_nonneg_left hrpow_le (by positivity))

/-- Deterministic domination of all 5 terms in `krrErrorBound` by
`krrSampleRateNormConst * L_delta * T ^ (-(r / (2 * r + 1 / b)))` whenever
$r \ge 1/2$, $1 < b$, $\mathcal{N}(\lambda) \le C_{\mathrm{eff}} \lambda^{-1/b}$,
$1 \le L_\delta$, and $c_{\mathrm{lo}} T^{-1/(2r + 1/b)} \le \lambda \le
c_{\mathrm{hi}} T^{-1/(2r + 1/b)}$. -/
theorem krrErrorBound_rpow_schedule_le
    {r G_star sigma kappa tau_rel effDim lam M L_delta B b c_lo c_hi : ℝ} {T : ℕ}
    (hr : 1 / 2 ≤ r) (hG : 0 ≤ G_star) (hsigma : 0 ≤ sigma) (hκ : 0 ≤ kappa) (hτ : 0 ≤ tau_rel)
    (hM : 0 ≤ M) (hB : 0 < B) (hb : 1 < b) (hc_lo : 0 < c_lo) (hc_hi : 0 ≤ c_hi)
    (hT : 1 ≤ T) (hlam : 0 < lam)
    (hlam_lo : c_lo * (T : ℝ) ^ (-(1 / (2 * r + 1 / b))) ≤ lam)
    (hlam_hi : lam ≤ c_hi * (T : ℝ) ^ (-(1 / (2 * r + 1 / b))))
    (heff_nn : 0 ≤ effDim)
    (heff_le : effDim ≤ ((2 * b - 1) / (b - 1)) * B ^ (1 / b) * lam ^ (-(1 / b)))
    (hL : 1 ≤ L_delta) :
    krrErrorBound r G_star sigma kappa tau_rel effDim lam M L_delta T ≤
      krrSampleRateNormConst r G_star sigma kappa tau_rel M B b c_lo c_hi *
        L_delta * (T : ℝ) ^ (-(r / (2 * r + 1 / b))) := by
  set p : ℝ := 1 / b
  set C_eff : ℝ := ((2 * b - 1) / (b - 1)) * B ^ p
  have hp0 : 0 < p := by positivity
  have hr_pos : 0 < r := by linarith
  have hden_pos : 0 < 2 * r + p := by positivity
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hT_step_pos : 0 < (T : ℝ) ^ (-(1 / (2 * r + p))) := Real.rpow_pos_of_pos hT_pos _
  have hT_rate_nn : 0 ≤ (T : ℝ) ^ (-(r / (2 * r + p))) :=
    (Real.rpow_pos_of_pos hT_pos _).le
  have hC_eff : 0 ≤ C_eff :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hB.le _)
  have hL_nn : 0 ≤ L_delta := zero_le_one.trans hL
  have hterm1 : 2 * lam ^ r * G_star ≤
      (2 * c_hi ^ r * G_star) * L_delta * (T : ℝ) ^ (-(r / (2 * r + p))) := by
    have hlam_r : lam ^ r ≤ c_hi ^ r * (T : ℝ) ^ (-(r / (2 * r + p))) := by
      refine (Real.rpow_le_rpow hlam.le hlam_hi hr_pos.le).trans_eq ?_
      rw [Real.mul_rpow hc_hi hT_step_pos.le, ← Real.rpow_mul hT_pos.le]
      congr 2; ring
    calc 2 * lam ^ r * G_star
        ≤ 2 * (c_hi ^ r * (T : ℝ) ^ (-(r / (2 * r + p)))) * G_star := by gcongr
      _ = (2 * c_hi ^ r * G_star) * (T : ℝ) ^ (-(r / (2 * r + p))) := by ring
      _ ≤ ((2 * c_hi ^ r * G_star) * (T : ℝ) ^ (-(r / (2 * r + p)))) * L_delta :=
          le_mul_of_one_le_right (by positivity) hL
      _ = (2 * c_hi ^ r * G_star) * L_delta * (T : ℝ) ^ (-(r / (2 * r + p))) := by ring
  have hlam_neg_p : lam ^ (-p) ≤ c_lo ^ (-p) * (T : ℝ) ^ (p / (2 * r + p)) := by
    have h1 :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hc_lo hT_step_pos) hlam_lo (by linarith : -p ≤ 0)
    refine h1.trans_eq ?_
    rw [Real.mul_rpow hc_lo.le hT_step_pos.le, ← Real.rpow_mul hT_pos.le]
    congr 2; ring
  have hterm2 : 2 * sigma * Real.sqrt (2 * effDim * L_delta / T) ≤
      (2 * sigma * Real.sqrt (2 * C_eff * c_lo ^ (-p))) *
        L_delta * (T : ℝ) ^ (-(r / (2 * r + p))) := by
    have heff_div :
        effDim / (T : ℝ) ≤ C_eff * c_lo ^ (-p) * (T : ℝ) ^ (-(2 * r / (2 * r + p))) := by
      calc effDim / (T : ℝ)
          ≤ (C_eff * (c_lo ^ (-p) * (T : ℝ) ^ (p / (2 * r + p)))) / (T : ℝ) :=
            div_le_div_of_nonneg_right
              (heff_le.trans (mul_le_mul_of_nonneg_left hlam_neg_p hC_eff)) hT_pos.le
        _ = C_eff * c_lo ^ (-p) * ((T : ℝ) ^ (p / (2 * r + p)) * (T : ℝ) ^ (-1 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one (T : ℝ)]; ring
        _ = C_eff * c_lo ^ (-p) * (T : ℝ) ^ (-(2 * r / (2 * r + p))) := by
            rw [← Real.rpow_add hT_pos, ← sub_eq_add_neg,
              sampleRate_stochastic_exponent_eq hden_pos.ne']
    have hL_sq : L_delta ≤ L_delta ^ 2 := by nlinarith
    have harg_le : 2 * effDim * L_delta / (T : ℝ) ≤
        (2 * C_eff * c_lo ^ (-p)) * (L_delta ^ 2 * (T : ℝ) ^ (-(2 * r / (2 * r + p)))) := by
      calc 2 * effDim * L_delta / (T : ℝ)
          = 2 * (effDim / (T : ℝ)) * L_delta := by ring
        _ ≤ 2 * (C_eff * c_lo ^ (-p) * (T : ℝ) ^ (-(2 * r / (2 * r + p)))) * L_delta ^ 2 := by
            gcongr
        _ = (2 * C_eff * c_lo ^ (-p)) * (L_delta ^ 2 * (T : ℝ) ^ (-(2 * r / (2 * r + p)))) := by
            ring
    have hsqrt_T : Real.sqrt ((T : ℝ) ^ (-(2 * r / (2 * r + p)))) =
        (T : ℝ) ^ (-(r / (2 * r + p))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]
      congr 1; ring
    have hsqrt_le : Real.sqrt (2 * effDim * L_delta / T) ≤
        Real.sqrt (2 * C_eff * c_lo ^ (-p)) * L_delta * (T : ℝ) ^ (-(r / (2 * r + p))) := by
      refine (Real.sqrt_le_sqrt harg_le).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg L_delta),
        Real.sqrt_sq hL_nn, hsqrt_T]
      ring
    calc 2 * sigma * Real.sqrt (2 * effDim * L_delta / T)
        ≤ 2 * sigma *
            (Real.sqrt (2 * C_eff * c_lo ^ (-p)) * L_delta * (T : ℝ) ^ (-(r / (2 * r + p)))) := by
          gcongr
      _ = (2 * sigma * Real.sqrt (2 * C_eff * c_lo ^ (-p))) * L_delta *
            (T : ℝ) ^ (-(r / (2 * r + p))) := by ring
  have hterm3 :
      4 * sigma * (kappa ^ 2 * tau_rel * effDim / lam) ^ (1 / 4 : ℝ) *
          L_delta ^ (3 / 4 : ℝ) / (T : ℝ) ^ (3 / 4 : ℝ) ≤
        (4 * sigma * (kappa ^ 2 * tau_rel * C_eff * c_lo ^ (-(p + 1))) ^ (1 / 4 : ℝ)) *
          L_delta * (T : ℝ) ^ (-(r / (2 * r + p))) := by
    have heff_lam :
        effDim / lam ≤ C_eff * c_lo ^ (-(p + 1)) * (T : ℝ) ^ ((p + 1) / (2 * r + p)) := by
      have hlam_neg_p1 :
          lam ^ (-(p + 1)) ≤ c_lo ^ (-(p + 1)) * (T : ℝ) ^ ((p + 1) / (2 * r + p)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hc_lo hT_step_pos) hlam_lo
          (by linarith : -(p + 1) ≤ 0)
        refine h1.trans_eq ?_
        rw [Real.mul_rpow hc_lo.le hT_step_pos.le, ← Real.rpow_mul hT_pos.le]
        congr 2; ring
      calc effDim / lam
          ≤ (C_eff * lam ^ (-p)) * lam⁻¹ := by
            rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_right heff_le hlam.le
        _ = C_eff * (lam ^ (-p) * lam ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; ring
        _ = C_eff * lam ^ (-(p + 1)) := by
            rw [← Real.rpow_add hlam, show -p + -1 = -(p + 1) by ring]
        _ ≤ C_eff * (c_lo ^ (-(p + 1)) * (T : ℝ) ^ ((p + 1) / (2 * r + p))) :=
            mul_le_mul_of_nonneg_left hlam_neg_p1 hC_eff
        _ = C_eff * c_lo ^ (-(p + 1)) * (T : ℝ) ^ ((p + 1) / (2 * r + p)) := by ring
    have hinner_le :
        (kappa ^ 2 * tau_rel * effDim / lam) ^ (1 / 4 : ℝ) ≤
          (kappa ^ 2 * tau_rel * C_eff * c_lo ^ (-(p + 1))) ^ (1 / 4 : ℝ) *
            (T : ℝ) ^ ((p + 1) / (4 * (2 * r + p))) := by
      have harg : kappa ^ 2 * tau_rel * effDim / lam ≤
          (kappa ^ 2 * tau_rel * C_eff * c_lo ^ (-(p + 1))) *
            (T : ℝ) ^ ((p + 1) / (2 * r + p)) := by
        calc kappa ^ 2 * tau_rel * effDim / lam
            = (kappa ^ 2 * tau_rel) * (effDim / lam) := by ring
          _ ≤ (kappa ^ 2 * tau_rel) *
                (C_eff * c_lo ^ (-(p + 1)) * (T : ℝ) ^ ((p + 1) / (2 * r + p))) := by
              gcongr
          _ = _ := by ring
      have hrp := Real.rpow_le_rpow (by positivity) harg (by norm_num : (0 : ℝ) ≤ 1 / 4)
      refine hrp.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hT_pos.le _), ← Real.rpow_mul hT_pos.le]
      congr 2; field_simp
    have hL_34 : L_delta ^ (3 / 4 : ℝ) ≤ L_delta := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3 / 4 : ℝ) ≤ 1)
    have hT_34 :
        (T : ℝ) ^ ((p + 1) / (4 * (2 * r + p))) / (T : ℝ) ^ (3 / 4 : ℝ) ≤
          (T : ℝ) ^ (-(r / (2 * r + p))) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hT_pos.le, ← Real.rpow_add hT_pos, add_comm]
      exact Real.rpow_le_rpow_of_exponent_le hT_ge1
        (sampleRate_correction_exponent_le hr hp0)
    calc 4 * sigma * (kappa ^ 2 * tau_rel * effDim / lam) ^ (1 / 4 : ℝ) *
            L_delta ^ (3 / 4 : ℝ) / (T : ℝ) ^ (3 / 4 : ℝ)
        = (4 * sigma) * (kappa ^ 2 * tau_rel * effDim / lam) ^ (1 / 4 : ℝ) *
            L_delta ^ (3 / 4 : ℝ) * ((T : ℝ) ^ (3 / 4 : ℝ))⁻¹ := by ring
      _ ≤ (4 * sigma) * ((kappa ^ 2 * tau_rel * C_eff * c_lo ^ (-(p + 1))) ^ (1 / 4 : ℝ) *
              (T : ℝ) ^ ((p + 1) / (4 * (2 * r + p)))) *
            L_delta * ((T : ℝ) ^ (3 / 4 : ℝ))⁻¹ := by
          gcongr
      _ = (4 * sigma * (kappa ^ 2 * tau_rel * C_eff * c_lo ^ (-(p + 1))) ^ (1 / 4 : ℝ)) *
            L_delta * ((T : ℝ) ^ ((p + 1) / (4 * (2 * r + p))) / (T : ℝ) ^ (3 / 4 : ℝ)) := by
          ring
      _ ≤ (4 * sigma * (kappa ^ 2 * tau_rel * C_eff * c_lo ^ (-(p + 1))) ^ (1 / 4 : ℝ)) *
            L_delta * (T : ℝ) ^ (-(r / (2 * r + p))) := by
          gcongr
  have hinv_le := inv_sqrt_mul_cast_le hr hp0 hc_lo hT hlam_lo
  have hterm4 :
      4 * Real.sqrt (5 * tau_rel) * sigma * kappa * L_delta / (Real.sqrt lam * T) ≤
        (4 * Real.sqrt (5 * tau_rel) * sigma * kappa / Real.sqrt c_lo) *
          L_delta * (T : ℝ) ^ (-(r / (2 * r + p))) := by
    calc 4 * Real.sqrt (5 * tau_rel) * sigma * kappa * L_delta / (Real.sqrt lam * T)
        = (4 * Real.sqrt (5 * tau_rel) * sigma * kappa * L_delta) *
            (1 / (Real.sqrt lam * (T : ℝ))) := by ring
      _ ≤ (4 * Real.sqrt (5 * tau_rel) * sigma * kappa * L_delta) *
            ((1 / Real.sqrt c_lo) * (T : ℝ) ^ (-(r / (2 * r + p)))) := by gcongr
      _ = (4 * Real.sqrt (5 * tau_rel) * sigma * kappa / Real.sqrt c_lo) *
            L_delta * (T : ℝ) ^ (-(r / (2 * r + p))) := by ring
  have hterm5 :
      4 * kappa * M * L_delta / (3 * Real.sqrt lam * T) ≤
        (4 * kappa * M / (3 * Real.sqrt c_lo)) * L_delta * (T : ℝ) ^ (-(r / (2 * r + p))) := by
    calc 4 * kappa * M * L_delta / (3 * Real.sqrt lam * T)
        = (4 * kappa * M * L_delta / 3) * (1 / (Real.sqrt lam * (T : ℝ))) := by ring
      _ ≤ (4 * kappa * M * L_delta / 3) *
            ((1 / Real.sqrt c_lo) * (T : ℝ) ^ (-(r / (2 * r + p)))) := by gcongr
      _ = (4 * kappa * M / (3 * Real.sqrt c_lo)) * L_delta * (T : ℝ) ^ (-(r / (2 * r + p))) := by
          ring
  rw [krrErrorBound_def, krrSampleRateNormConst_def]
  dsimp only
  calc _ ≤ (2 * c_hi ^ r * G_star) * L_delta * (T : ℝ) ^ (-(r / (2 * r + p))) +
          (2 * sigma * Real.sqrt (2 * C_eff * c_lo ^ (-p))) *
            L_delta * (T : ℝ) ^ (-(r / (2 * r + p))) +
          (4 * sigma * (kappa ^ 2 * tau_rel * C_eff * c_lo ^ (-(p + 1))) ^ (1 / 4 : ℝ)) *
            L_delta * (T : ℝ) ^ (-(r / (2 * r + p))) +
          (4 * Real.sqrt (5 * tau_rel) * sigma * kappa / Real.sqrt c_lo) *
            L_delta * (T : ℝ) ^ (-(r / (2 * r + p))) +
          (4 * kappa * M / (3 * Real.sqrt c_lo)) * L_delta * (T : ℝ) ^ (-(r / (2 * r + p))) :=
        add_le_add (add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4) hterm5
    _ = _ := by ring

private lemma krrErrorBound_le_of_learn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {r B b : ℝ} {w_star g_star : H} (hlearn : KRRLearningAssumptions H P π resp r B b w_star g_star)
    {T : ℕ} (hT : 1 ≤ T) {lam δ c_lo c_hi : ℝ}
    (hc_lo : 0 < c_lo) (hc_hi : 0 ≤ c_hi)
    (hlam_pos : 0 < lam) (hlam_B : lam ≤ B)
    (hlam_lo : c_lo * (T : ℝ) ^ (-(1 / (2 * r + 1 / b))) ≤ lam)
    (hlam_hi : lam ≤ c_hi * (T : ℝ) ^ (-(1 / (2 * r + 1 / b))))
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let τ_rel := markovRelaxationTime P hmarkov.invariant
    let effDim := (RKHS.covOp H π).effectiveDim
      (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le)
      hlam_pos
    let L_δ := Real.log (8 / δ)
    krrErrorBound r ‖g_star‖ sigma κ τ_rel effDim lam M L_δ T ≤
      krrSampleRateNormConst r ‖g_star‖ sigma κ τ_rel M B b c_lo c_hi *
        L_δ * (T : ℝ) ^ (-(r / (2 * r + 1 / b))) := by
  have hcov :=
    isPositive_covOp_of_norm_le (π := π) H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  exact krrErrorBound_rpow_schedule_le hlearn.r_ge_half (norm_nonneg _) hmarkov.sigma_nonneg
    hfeat.kappa_nonneg (markovRelaxationTime_pos hmarkov.spectralGap).le hmarkov.M_nonneg
    hlearn.B_pos hlearn.b_gt_one hc_lo hc_hi hT hlam_pos hlam_lo hlam_hi
    (ContinuousLinearMap.effectiveDim_nonneg _ hcov hlam_pos)
    (effectiveDim_le_of_singularValue_decay_mul_rpow _ hcov hlam_pos hlam_B hlearn.b_gt_one
      hlearn.singularValue_le)
    (one_lt_log_eight_div hδ0 hδ1).le

section ScheduleTailTheorems

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]

/-- **Non-asymptotic $L^2(\pi)$-norm rate** for any regularization schedule `lam : ℕ → ℝ`
satisfying $c_{\mathrm{lo}} T^{-1/(2r + p)} \le \lambda_T \le c_{\mathrm{hi}} T^{-1/(2r + p)}$,
$\lambda_T \le B$, and the sample-size condition `krrSampleLowerBound ... (lam T) δ ≤ T`. -/
theorem measureReal_norm_rpow_schedule_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {r B b : ℝ} {w_star g_star : H} (hlearn : KRRLearningAssumptions H P π resp r B b w_star g_star)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    {lam : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) {δ c_lo c_hi : ℝ}
    (hc_lo : 0 < c_lo) (hc_hi : 0 ≤ c_hi) (hlam_pos : 0 < lam T) (hlam_B : lam T ≤ B)
    (hlam_lo : c_lo * (T : ℝ) ^ (-(1 / (2 * r + 1 / b))) ≤ lam T)
    (hlam_hi : lam T ≤ c_hi * (T : ℝ) ^ (-(1 / (2 * r + 1 / b))))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT_lb :
      krrSampleLowerBound κ ρ_α κ_α α (markovRelaxationTime P hmarkov.invariant)
          ((RKHS.covOp H π).effectiveDim
            (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le)
            hlam_pos)
          (lam T) δ ≤
        (T : ℝ)) :
    let p := 1 / b
    let τ_rel := markovRelaxationTime P hmarkov.invariant
    let C_norm := krrSampleRateNormConst r ‖g_star‖ sigma κ τ_rel M B b c_lo c_hi
    let hf_star := memLp_oneStepTarget hmarkov.invariant hmarkov.measurable_resp hmarkov.memLp_resp
    μ.real {ω |
      C_norm * Real.log (8 / δ) * (T : ℝ) ^ (-(r / (2 * r + p))) <
        ‖rkhsToL2 H π (trajKRREstimator H (fun n ↦ Y n ω) resp T hlam_pos) -
          hf_star.toLp (oneStepTarget P resp)‖} ≤ δ := by
  intro p τ_rel C_norm hf_star
  have hmain := measureReal_norm_trajKRREstimator_sub_gt_le H hmarkov hfeat hlearn hY hT hlam_pos
    hδ0 hδ1 hT_lb
  have hle := krrErrorBound_le_of_learn hmarkov hfeat hlearn hT hc_lo hc_hi hlam_pos hlam_B
    hlam_lo hlam_hi hδ0 hδ1
  refine (measureReal_mono fun ω hω ↦ ?_).trans hmain
  rw [Set.mem_ofPred_eq] at hω ⊢
  exact lt_of_le_of_lt hle hω

/-- Complementary high-probability form ($1 - \delta \le \mathbb{P}(\dots)$) of
`measureReal_norm_rpow_schedule_gt_le`. -/
theorem le_measureReal_norm_rpow_schedule_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {r B b : ℝ} {w_star g_star : H} (hlearn : KRRLearningAssumptions H P π resp r B b w_star g_star)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    {lam : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) {δ c_lo c_hi : ℝ}
    (hc_lo : 0 < c_lo) (hc_hi : 0 ≤ c_hi) (hlam_pos : 0 < lam T) (hlam_B : lam T ≤ B)
    (hlam_lo : c_lo * (T : ℝ) ^ (-(1 / (2 * r + 1 / b))) ≤ lam T)
    (hlam_hi : lam T ≤ c_hi * (T : ℝ) ^ (-(1 / (2 * r + 1 / b))))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT_lb :
      krrSampleLowerBound κ ρ_α κ_α α (markovRelaxationTime P hmarkov.invariant)
          ((RKHS.covOp H π).effectiveDim
            (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le)
            hlam_pos)
          (lam T) δ ≤
        (T : ℝ)) :
    let p := 1 / b
    let τ_rel := markovRelaxationTime P hmarkov.invariant
    let C_norm := krrSampleRateNormConst r ‖g_star‖ sigma κ τ_rel M B b c_lo c_hi
    let hf_star := memLp_oneStepTarget hmarkov.invariant hmarkov.measurable_resp hmarkov.memLp_resp
    1 - δ ≤ μ.real {ω |
      ‖rkhsToL2 H π (trajKRREstimator H (fun n ↦ Y n ω) resp T hlam_pos) -
          hf_star.toLp (oneStepTarget P resp)‖ ≤
        C_norm * Real.log (8 / δ) * (T : ℝ) ^ (-(r / (2 * r + p)))} := by
  intro p τ_rel C_norm hf_star
  have hmain := le_measureReal_norm_trajKRREstimator_sub_le H hmarkov hfeat hlearn hY hT hlam_pos
    hδ0 hδ1 hT_lb
  have hle := krrErrorBound_le_of_learn hmarkov hfeat hlearn hT hc_lo hc_hi hlam_pos hlam_B
    hlam_lo hlam_hi hδ0 hδ1
  refine hmain.trans (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans hle

private lemma sq_krrSampleRateNormConst_mul_rpow (r G_star sigma kappa tau_rel M B b c_lo c_hi
    L_delta : ℝ) (T : ℕ) :
    (krrSampleRateNormConst r G_star sigma kappa tau_rel M B b c_lo c_hi *
        L_delta * (T : ℝ) ^ (-(r / (2 * r + 1 / b)))) ^ 2 =
      krrSampleRateConst r G_star sigma kappa tau_rel M B b c_lo c_hi *
        L_delta ^ 2 * (T : ℝ) ^ (-(2 * r / (2 * r + 1 / b))) := by
  rw [krrSampleRateConst_def, mul_pow, mul_pow]
  congr 1
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg T), Nat.cast_two]
  congr 1; ring

/-- **Non-asymptotic excess-risk rate** (`sample_rate_proof.tex:73-77`): under the schedule
$\lambda_T \in [c_{\mathrm{lo}}, c_{\mathrm{hi}}] \cdot T^{-1/(2r + p)}$ ($p = 1/b$),
$\lambda_T \le B$, and `krrSampleLowerBound ... (lam T) δ ≤ T`, the excess risk exceeds
$\mathrm{krrSampleRateConst} \cdot \log(8/\delta)^2 \cdot T^{-2r/(2r + p)}$ with probability at
most $\delta$. -/
theorem measureReal_excessRisk_rpow_schedule_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {r B b : ℝ} {w_star g_star : H} (hlearn : KRRLearningAssumptions H P π resp r B b w_star g_star)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    {lam : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) {δ c_lo c_hi : ℝ}
    (hc_lo : 0 < c_lo) (hc_hi : 0 ≤ c_hi) (hlam_pos : 0 < lam T) (hlam_B : lam T ≤ B)
    (hlam_lo : c_lo * (T : ℝ) ^ (-(1 / (2 * r + 1 / b))) ≤ lam T)
    (hlam_hi : lam T ≤ c_hi * (T : ℝ) ^ (-(1 / (2 * r + 1 / b))))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT_lb :
      krrSampleLowerBound κ ρ_α κ_α α (markovRelaxationTime P hmarkov.invariant)
          ((RKHS.covOp H π).effectiveDim
            (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le)
            hlam_pos)
          (lam T) δ ≤
        (T : ℝ)) :
    let p := 1 / b
    let τ_rel := markovRelaxationTime P hmarkov.invariant
    let C_rate := krrSampleRateConst r ‖g_star‖ sigma κ τ_rel M B b c_lo c_hi
    μ.real {ω |
      C_rate * Real.log (8 / δ) ^ 2 * (T : ℝ) ^ (-(2 * r / (2 * r + p))) <
        populationRisk P π resp ⇑(trajKRREstimator H (fun n ↦ Y n ω) resp T hlam_pos) -
          populationRisk P π resp (oneStepTarget P resp)} ≤ δ := by
  intro p τ_rel C_rate
  have hmain := measureReal_excessRisk_trajKRREstimator_gt_le H hmarkov hfeat hlearn hY hT hlam_pos
    hδ0 hδ1 hT_lb
  have hcov :=
    isPositive_covOp_of_norm_le (π := π) H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  have hL_nn : 0 ≤ Real.log (8 / δ) := (one_lt_log_eight_div hδ0 hδ1).le.trans' zero_le_one
  have hB_nn : 0 ≤ krrErrorBound r ‖g_star‖ sigma κ τ_rel
      ((RKHS.covOp H π).effectiveDim hcov hlam_pos) (lam T) M (Real.log (8 / δ)) T :=
    krrErrorBound_nonneg (norm_nonneg _) hmarkov.sigma_nonneg hfeat.kappa_nonneg
      (markovRelaxationTime_pos hmarkov.spectralGap).le
      (ContinuousLinearMap.effectiveDim_nonneg _ hcov hlam_pos) hlam_pos hmarkov.M_nonneg hL_nn T
  have hle := krrErrorBound_le_of_learn hmarkov hfeat hlearn hT hc_lo hc_hi hlam_pos hlam_B
    hlam_lo hlam_hi hδ0 hδ1
  have hsq_le :
      krrErrorBound r ‖g_star‖ sigma κ τ_rel ((RKHS.covOp H π).effectiveDim hcov hlam_pos)
          (lam T) M (Real.log (8 / δ)) T ^ 2 ≤
        C_rate * Real.log (8 / δ) ^ 2 * (T : ℝ) ^ (-(2 * r / (2 * r + p))) := by
    rw [← sq_krrSampleRateNormConst_mul_rpow r ‖g_star‖ sigma κ τ_rel M B b c_lo c_hi
      (Real.log (8 / δ)) T]
    exact pow_le_pow_left₀ hB_nn hle 2
  refine (measureReal_mono fun ω hω ↦ ?_).trans hmain
  rw [Set.mem_ofPred_eq] at hω ⊢
  exact lt_of_le_of_lt hsq_le hω

/-- Complementary high-probability excess-risk form ($1 - \delta \le \mathbb{P}(\dots)$) of
`measureReal_excessRisk_rpow_schedule_gt_le`. -/
theorem le_measureReal_excessRisk_rpow_schedule_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {r B b : ℝ} {w_star g_star : H} (hlearn : KRRLearningAssumptions H P π resp r B b w_star g_star)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    {lam : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) {δ c_lo c_hi : ℝ}
    (hc_lo : 0 < c_lo) (hc_hi : 0 ≤ c_hi) (hlam_pos : 0 < lam T) (hlam_B : lam T ≤ B)
    (hlam_lo : c_lo * (T : ℝ) ^ (-(1 / (2 * r + 1 / b))) ≤ lam T)
    (hlam_hi : lam T ≤ c_hi * (T : ℝ) ^ (-(1 / (2 * r + 1 / b))))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT_lb :
      krrSampleLowerBound κ ρ_α κ_α α (markovRelaxationTime P hmarkov.invariant)
          ((RKHS.covOp H π).effectiveDim
            (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le)
            hlam_pos)
          (lam T) δ ≤
        (T : ℝ)) :
    let p := 1 / b
    let τ_rel := markovRelaxationTime P hmarkov.invariant
    let C_rate := krrSampleRateConst r ‖g_star‖ sigma κ τ_rel M B b c_lo c_hi
    1 - δ ≤ μ.real {ω |
      populationRisk P π resp ⇑(trajKRREstimator H (fun n ↦ Y n ω) resp T hlam_pos) -
          populationRisk P π resp (oneStepTarget P resp) ≤
        C_rate * Real.log (8 / δ) ^ 2 * (T : ℝ) ^ (-(2 * r / (2 * r + p)))} := by
  intro p τ_rel C_rate
  have hmain := le_measureReal_excessRisk_trajKRREstimator_le H hmarkov hfeat hlearn hY hT hlam_pos
    hδ0 hδ1 hT_lb
  have hcov :=
    isPositive_covOp_of_norm_le (π := π) H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  have hL_nn : 0 ≤ Real.log (8 / δ) := (one_lt_log_eight_div hδ0 hδ1).le.trans' zero_le_one
  have hB_nn : 0 ≤ krrErrorBound r ‖g_star‖ sigma κ τ_rel
      ((RKHS.covOp H π).effectiveDim hcov hlam_pos) (lam T) M (Real.log (8 / δ)) T :=
    krrErrorBound_nonneg (norm_nonneg _) hmarkov.sigma_nonneg hfeat.kappa_nonneg
      (markovRelaxationTime_pos hmarkov.spectralGap).le
      (ContinuousLinearMap.effectiveDim_nonneg _ hcov hlam_pos) hlam_pos hmarkov.M_nonneg hL_nn T
  have hle := krrErrorBound_le_of_learn hmarkov hfeat hlearn hT hc_lo hc_hi hlam_pos hlam_B
    hlam_lo hlam_hi hδ0 hδ1
  have hsq_le :
      krrErrorBound r ‖g_star‖ sigma κ τ_rel ((RKHS.covOp H π).effectiveDim hcov hlam_pos)
          (lam T) M (Real.log (8 / δ)) T ^ 2 ≤
        C_rate * Real.log (8 / δ) ^ 2 * (T : ℝ) ^ (-(2 * r / (2 * r + p))) := by
    rw [← sq_krrSampleRateNormConst_mul_rpow r ‖g_star‖ sigma κ τ_rel M B b c_lo c_hi
      (Real.log (8 / δ)) T]
    exact pow_le_pow_left₀ hB_nn hle 2
  refine hmain.trans (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans hsq_le

end ScheduleTailTheorems

end ScheduleErrorBounds

/-! ### 3. Large-`T` admissibility and `thm:final-sample-rate` -/

section AsymptoticSampleRate

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]

private lemma eventually_lam_le_and_rem_branch_le
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {r B b : ℝ} {w_star g_star : H} (hlearn : KRRLearningAssumptions H P π resp r B b w_star g_star)
    {δ c_lam : ℝ} (hc_lam : 0 < c_lam) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let p := 1 / b
    let τ_rel := markovRelaxationTime P hmarkov.invariant
    let B_α := κ ^ (2 * (1 - α)) * κ_α
    let L_δ := Real.log (8 / δ)
    ∀ᶠ T : ℕ in atTop,
      1 ≤ T ∧
        c_lam * (T : ℝ) ^ (-(1 / (2 * r + p))) ≤ B ∧
        48 * B_α * Real.sqrt τ_rel * L_δ /
            ((1 - ρ_α) * (c_lam * (T : ℝ) ^ (-(1 / (2 * r + p))))) ≤
          (T : ℝ) := by
  intro p τ_rel B_α L_δ
  have hp0 : 0 < p := div_pos zero_lt_one (zero_lt_one.trans hlearn.b_gt_one)
  have hden_pos : 0 < 2 * r + p := by linarith [hlearn.r_ge_half]
  have hrel := isUniformMMDRelaxed_precondCovFeature H hmarkov.invariant hfeat zero_lt_one
  obtain ⟨hB_α_div, _, hρ₁, _⟩ := isUniformMMDRelaxed_iff.mp hrel
  have hB_α : 0 ≤ B_α := by simpa only [div_one] using hB_α_div
  have h1ρ : 0 < 1 - ρ_α := sub_pos.mpr hρ₁
  have hL_nn : 0 ≤ L_δ := (one_lt_log_eight_div hδ0 hδ1).le.trans' zero_le_one
  have hτ_nn : 0 ≤ τ_rel := (markovRelaxationTime_pos hmarkov.spectralGap).le
  have hlam_tendsto :
      Tendsto (fun T : ℕ ↦ c_lam * (T : ℝ) ^ (-(1 / (2 * r + p)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (div_pos zero_lt_one hden_pos)).comp
        tendsto_natCast_atTop_atTop).const_mul c_lam
  have hev_B : ∀ᶠ T : ℕ in atTop, c_lam * (T : ℝ) ^ (-(1 / (2 * r + p))) ≤ B :=
    (hlam_tendsto.eventually (Iio_mem_nhds hlearn.B_pos)).mono fun _ h ↦ h.le
  let C_rem : ℝ := 48 * B_α * Real.sqrt τ_rel * L_δ / ((1 - ρ_α) * c_lam)
  have hrem_exp : 0 < (2 * r + p - 1) / (2 * r + p) :=
    div_pos (by linarith [hlearn.r_ge_half]) hden_pos
  have hrem_tendsto :
      Tendsto (fun T : ℕ ↦ C_rem * (T : ℝ) ^ (-((2 * r + p - 1) / (2 * r + p)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hrem_exp).comp tendsto_natCast_atTop_atTop).const_mul C_rem
  have hev_rem_ratio :
      ∀ᶠ T : ℕ in atTop, C_rem * (T : ℝ) ^ (-((2 * r + p - 1) / (2 * r + p))) ≤ 1 :=
    (hrem_tendsto.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hev_ge1 : ∀ᶠ T : ℕ in atTop, 1 ≤ T := eventually_ge_atTop 1
  filter_upwards [hev_ge1, hev_B, hev_rem_ratio] with T hT1 hTB hratio
  refine ⟨hT1, hTB, ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hT_rpow_ne : (T : ℝ) ^ (-(1 / (2 * r + p))) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
  have hexp_eq : -((2 * r + p - 1) / (2 * r + p)) + 1 = 1 / (2 * r + p) := by
    field_simp [hden_pos.ne']; ring
  calc 48 * B_α * Real.sqrt τ_rel * L_δ /
          ((1 - ρ_α) * (c_lam * (T : ℝ) ^ (-(1 / (2 * r + p)))))
      = C_rem * ((T : ℝ) ^ (-(1 / (2 * r + p))))⁻¹ := by
        dsimp only [C_rem]
        field_simp [h1ρ.ne', hc_lam.ne', hT_rpow_ne]
    _ = C_rem * (T : ℝ) ^ (1 / (2 * r + p)) := by
        rw [← Real.rpow_neg hT_pos.le, neg_neg]
    _ = C_rem * (T : ℝ) ^ (-((2 * r + p - 1) / (2 * r + p))) * (T : ℝ) := by
        rw [← hexp_eq, Real.rpow_add hT_pos, Real.rpow_one]; ring
    _ ≤ 1 * (T : ℝ) := mul_le_mul_of_nonneg_right hratio hT_pos.le
    _ = (T : ℝ) := one_mul _

/-- **Large-`T` admissibility for `1 / 2 < r` (`sample_rate_proof.tex:57-65`)**: when $1/2 < r$,
every choice of scale $c_\lambda > 0$ satisfies $\lambda_T \le B$ and
`krrSampleLowerBound ... (lam T) δ ≤ T` for all sufficiently large $T \ge T_0$. -/
theorem exists_threshold_krrSampleLowerBound_of_half_lt
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {r B b : ℝ} {w_star g_star : H} (hlearn : KRRLearningAssumptions H P π resp r B b w_star g_star)
    (hr_gt : 1 / 2 < r) {δ c_lam : ℝ} (hc_lam : 0 < c_lam) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ (T : ℕ), T₀ ≤ T →
      let p := 1 / b
      let lam := c_lam * (T : ℝ) ^ (-(1 / (2 * r + p)))
      ∀ hlam : 0 < lam,
        let τ_rel := markovRelaxationTime P hmarkov.invariant
        let effDim := (RKHS.covOp H π).effectiveDim
          (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le)
          hlam
        lam ≤ B ∧ krrSampleLowerBound κ ρ_α κ_α α τ_rel effDim lam δ ≤ (T : ℝ) := by
  have hp0 : 0 < 1 / b := div_pos zero_lt_one (zero_lt_one.trans hlearn.b_gt_one)
  have hden_pos : 0 < 2 * r + 1 / b := by linarith
  have hcov :=
    isPositive_covOp_of_norm_le (π := π) H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  have hτ_nn : 0 ≤ markovRelaxationTime P hmarkov.invariant :=
    (markovRelaxationTime_pos hmarkov.spectralGap).le
  have hL_nn : 0 ≤ Real.log (8 / δ) := (one_lt_log_eight_div hδ0 hδ1).le.trans' zero_le_one
  let C_eff : ℝ := ((2 * b - 1) / (b - 1)) * B ^ (1 / b)
  let C_lead : ℝ := 64 * κ ^ 2 * markovRelaxationTime P hmarkov.invariant * C_eff *
    Real.log (8 / δ) * c_lam ^ (-(1 / b + 1))
  have hlead_exp : 0 < (2 * r - 1) / (2 * r + 1 / b) :=
    div_pos (by linarith) hden_pos
  have hlead_tendsto :
      Tendsto (fun T : ℕ ↦ C_lead * (T : ℝ) ^ (-((2 * r - 1) / (2 * r + 1 / b)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hlead_exp).comp tendsto_natCast_atTop_atTop).const_mul C_lead
  have hev_lead_ratio :
      ∀ᶠ T : ℕ in atTop, C_lead * (T : ℝ) ^ (-((2 * r - 1) / (2 * r + 1 / b))) ≤ 1 :=
    (hlead_tendsto.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hev_base := eventually_lam_le_and_rem_branch_le H hmarkov hfeat hlearn hc_lam hδ0 hδ1
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hev_base.and hev_lead_ratio)
  refine ⟨max 1 T₁, le_max_left 1 T₁, fun T hT hlam ↦ ?_⟩
  obtain ⟨⟨hT1, hlam_B, hrem_le⟩, hlead_ratio⟩ := hT₁ T ((le_max_right 1 T₁).trans hT)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  set lam : ℝ := c_lam * (T : ℝ) ^ (-(1 / (2 * r + 1 / b)))
  refine ⟨hlam_B, ?_⟩
  rw [krrSampleLowerBound_def]
  refine max_le ?_ hrem_le
  have heff_le := effectiveDim_le_of_singularValue_decay_mul_rpow _ hcov hlam hlam_B
    hlearn.b_gt_one hlearn.singularValue_le
  have hbr1 :
      64 * κ ^ 2 * markovRelaxationTime P hmarkov.invariant *
          ((RKHS.covOp H π).effectiveDim hcov hlam) * Real.log (8 / δ) / lam ≤
        C_lead * (T : ℝ) ^ ((1 / b + 1) / (2 * r + 1 / b)) := by
    have h1 :
        64 * κ ^ 2 * markovRelaxationTime P hmarkov.invariant *
            ((RKHS.covOp H π).effectiveDim hcov hlam) * Real.log (8 / δ) / lam ≤
          64 * κ ^ 2 * markovRelaxationTime P hmarkov.invariant *
            (C_eff * lam ^ (-(1 / b))) * Real.log (8 / δ) / lam := by
      gcongr
    refine h1.trans_eq ?_
    have hlam_p1 : lam ^ (-(1 / b + 1)) =
        c_lam ^ (-(1 / b + 1)) * (T : ℝ) ^ ((1 / b + 1) / (2 * r + 1 / b)) := by
      dsimp only [lam]
      rw [Real.mul_rpow hc_lam.le (Real.rpow_nonneg hT_pos.le _), ← Real.rpow_mul hT_pos.le]
      congr 2; ring
    calc 64 * κ ^ 2 * markovRelaxationTime P hmarkov.invariant *
          (C_eff * lam ^ (-(1 / b))) * Real.log (8 / δ) / lam
        = 64 * κ ^ 2 * markovRelaxationTime P hmarkov.invariant * C_eff * Real.log (8 / δ) *
            (lam ^ (-(1 / b)) * lam ^ (-1 : ℝ)) := by
          rw [div_eq_mul_inv, Real.rpow_neg_one]; ring
      _ = 64 * κ ^ 2 * markovRelaxationTime P hmarkov.invariant * C_eff * Real.log (8 / δ) *
            lam ^ (-(1 / b + 1)) := by
          rw [← Real.rpow_add hlam, show -(1 / b) + -1 = -(1 / b + 1) by ring]
      _ = C_lead * (T : ℝ) ^ ((1 / b + 1) / (2 * r + 1 / b)) := by
          rw [hlam_p1]; dsimp only [C_lead]; ring
  calc 64 * κ ^ 2 * markovRelaxationTime P hmarkov.invariant *
        ((RKHS.covOp H π).effectiveDim hcov hlam) * Real.log (8 / δ) / lam
      ≤ C_lead * (T : ℝ) ^ ((1 / b + 1) / (2 * r + 1 / b)) := hbr1
    _ = C_lead * (T : ℝ) ^ (-((2 * r - 1) / (2 * r + 1 / b))) * (T : ℝ) := by
        have hexp_eq :
            (1 / b + 1) / (2 * r + 1 / b) = -((2 * r - 1) / (2 * r + 1 / b)) + 1 := by
          field_simp [hden_pos.ne']; ring
        rw [hexp_eq, Real.rpow_add hT_pos, Real.rpow_one]; ring
    _ ≤ 1 * (T : ℝ) := mul_le_mul_of_nonneg_right hlead_ratio hT_pos.le
    _ = (T : ℝ) := one_mul _

/-- **Large-`T` admissibility for all $r \in [1/2, 1]$ (`sample_rate_proof.tex:57-65`)**:
choosing the scale $c_\lambda \ge \max(1, 64 \kappa^2 \tau_{\mathrm{rel}} C_{\mathrm{eff}}
\log(8/\delta) + 1)$ covers both $r > 1/2$ and the endpoint $r = 1/2$, ensuring $\lambda_T \le B$
and `krrSampleLowerBound ... (lam T) δ ≤ T` for all sufficiently large $T \ge T_0$. -/
theorem exists_scale_threshold_krrSampleLowerBound
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {r B b : ℝ} {w_star g_star : H} (hlearn : KRRLearningAssumptions H P π resp r B b w_star g_star)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c_lam : ℝ, 0 < c_lam ∧ ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ (T : ℕ), T₀ ≤ T →
      let p := 1 / b
      let lam := c_lam * (T : ℝ) ^ (-(1 / (2 * r + p)))
      ∀ hlam : 0 < lam,
        let τ_rel := markovRelaxationTime P hmarkov.invariant
        let effDim := (RKHS.covOp H π).effectiveDim
          (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le)
          hlam
        lam ≤ B ∧ krrSampleLowerBound κ ρ_α κ_α α τ_rel effDim lam δ ≤ (T : ℝ) := by
  have hp0 : 0 < 1 / b := div_pos zero_lt_one (zero_lt_one.trans hlearn.b_gt_one)
  have hden_pos : 0 < 2 * r + 1 / b := by linarith [hlearn.r_ge_half]
  have hcov :=
    isPositive_covOp_of_norm_le (π := π) H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  let τ_rel : ℝ := markovRelaxationTime P hmarkov.invariant
  have hτ_nn : 0 ≤ τ_rel := (markovRelaxationTime_pos hmarkov.spectralGap).le
  have hL_nn : 0 ≤ Real.log (8 / δ) := (one_lt_log_eight_div hδ0 hδ1).le.trans' zero_le_one
  let C_eff : ℝ := ((2 * b - 1) / (b - 1)) * B ^ (1 / b)
  have hC_eff : 0 ≤ C_eff :=
    mul_nonneg (div_nonneg (by linarith [hlearn.b_gt_one]) (by linarith [hlearn.b_gt_one]))
      (Real.rpow_nonneg hlearn.B_pos.le _)
  let A_const : ℝ := 64 * κ ^ 2 * τ_rel * C_eff * Real.log (8 / δ)
  let c_lam : ℝ := max 1 (A_const + 1)
  have hc1 : 1 ≤ c_lam := le_max_left _ _
  have hc_pos : 0 < c_lam := zero_lt_one.trans_le hc1
  have hAc : A_const ≤ c_lam := (by linarith : A_const ≤ A_const + 1).trans (le_max_right _ _)
  have hev_base := eventually_lam_le_and_rem_branch_le H hmarkov hfeat hlearn hc_pos hδ0 hδ1
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hev_base
  refine ⟨c_lam, hc_pos, max 1 T₁, le_max_left 1 T₁, fun T hT hlam ↦ ?_⟩
  obtain ⟨hT1, hlam_B, hrem_le⟩ := hT₁ T ((le_max_right 1 T₁).trans hT)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  set lam : ℝ := c_lam * (T : ℝ) ^ (-(1 / (2 * r + 1 / b)))
  refine ⟨hlam_B, ?_⟩
  rw [krrSampleLowerBound_def]
  refine max_le ?_ hrem_le
  have heff_le := effectiveDim_le_of_singularValue_decay_mul_rpow _ hcov hlam hlam_B
    hlearn.b_gt_one hlearn.singularValue_le
  have hc_pow : c_lam ^ (-(1 / b + 1)) ≤ c_lam⁻¹ := by
    simpa only [Real.rpow_neg_one] using
      Real.rpow_le_rpow_of_exponent_le hc1 (by linarith : -(1 / b + 1) ≤ -1)
  have hA_c : A_const * c_lam ^ (-(1 / b + 1)) ≤ 1 := by
    have h1 : A_const * c_lam ^ (-(1 / b + 1)) ≤ A_const * c_lam⁻¹ :=
      mul_le_mul_of_nonneg_left hc_pow (by dsimp only [A_const]; positivity)
    exact h1.trans ((div_le_one hc_pos).mpr hAc |>.trans_eq' (div_eq_mul_inv A_const c_lam))
  have hT_exp_le : (1 / b + 1) / (2 * r + 1 / b) ≤ 1 := by
    rw [div_le_one hden_pos]
    linarith [hlearn.r_ge_half]
  have hT_pow_le : (T : ℝ) ^ ((1 / b + 1) / (2 * r + 1 / b)) ≤ (T : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT_ge1 hT_exp_le
  have hlam_p1 : lam ^ (-(1 / b + 1)) =
      c_lam ^ (-(1 / b + 1)) * (T : ℝ) ^ ((1 / b + 1) / (2 * r + 1 / b)) := by
    dsimp only [lam]
    rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hT_pos.le _), ← Real.rpow_mul hT_pos.le]
    congr 2; ring
  calc 64 * κ ^ 2 * τ_rel * ((RKHS.covOp H π).effectiveDim hcov hlam) * Real.log (8 / δ) / lam
      ≤ 64 * κ ^ 2 * τ_rel * (C_eff * lam ^ (-(1 / b))) * Real.log (8 / δ) / lam := by
        gcongr
    _ = A_const * (lam ^ (-(1 / b)) * lam ^ (-1 : ℝ)) := by
        rw [div_eq_mul_inv, Real.rpow_neg_one]; dsimp only [A_const]; ring
    _ = (A_const * c_lam ^ (-(1 / b + 1))) * (T : ℝ) ^ ((1 / b + 1) / (2 * r + 1 / b)) := by
        rw [← Real.rpow_add hlam, show -(1 / b) + -1 = -(1 / b + 1) by ring, hlam_p1]; ring
    _ ≤ 1 * (T : ℝ) := mul_le_mul hA_c hT_pow_le (Real.rpow_nonneg hT_pos.le _) zero_le_one
    _ = (T : ℝ) := one_mul _

/-- **Main asymptotic rate (`thm:final-sample-rate`) for $r > 1/2$**: for any fixed scale
$c_\lambda > 0$ and $\delta \in (0, 1)$, all sufficiently large horizons $T \ge T_0$ satisfy the
sample-size lower bound with $\lambda_T = c_\lambda T^{-1/(2r + p)}$ ($p = 1/b$) and achieve
the excess-risk rate $C_{\mathrm{rate}} \log(8/\delta)^2 T^{-2r/(2r + p)}$ with $C_{\mathrm{rate}}$
independent of $\delta$ and $T$. -/
theorem measureReal_excessRisk_rpow_schedule_eventually_gt_le_of_half_lt
    {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {r B b : ℝ} {w_star g_star : H} (hlearn : KRRLearningAssumptions H P π resp r B b w_star g_star)
    (hr_gt : 1 / 2 < r)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    {δ c_lam : ℝ} (hc_lam : 0 < c_lam) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ (T : ℕ) (_hT : T₀ ≤ T),
      let p := 1 / b
      let lam : ℝ := c_lam * (T : ℝ) ^ (-(1 / (2 * r + p)))
      ∀ hlam : 0 < lam,
        let τ_rel := markovRelaxationTime P hmarkov.invariant
        let C_rate := krrSampleRateConst r ‖g_star‖ sigma κ τ_rel M B b c_lam c_lam
        μ.real {ω |
          C_rate * Real.log (8 / δ) ^ 2 * (T : ℝ) ^ (-(2 * r / (2 * r + p))) <
            populationRisk P π resp ⇑(trajKRREstimator H (fun n ↦ Y n ω) resp T hlam) -
              populationRisk P π resp (oneStepTarget P resp)} ≤ δ := by
  obtain ⟨T₀, hT₀, hbound⟩ :=
    exists_threshold_krrSampleLowerBound_of_half_lt H hmarkov hfeat hlearn hr_gt hc_lam hδ0 hδ1
  refine ⟨T₀, hT₀, fun T hT hlam ↦ ?_⟩
  obtain ⟨hlam_B, hT_lb⟩ := hbound T hT hlam
  exact measureReal_excessRisk_rpow_schedule_gt_le H hmarkov hfeat hlearn hY
    (lam := fun n ↦ c_lam * (n : ℝ) ^ (-(1 / (2 * r + 1 / b)))) (hT₀.trans hT)
    hc_lam hc_lam.le hlam hlam_B le_rfl le_rfl hδ0 hδ1 hT_lb

/-- **Theorem 4.4 (`thm:final-sample-rate`) — main excess-risk rate**: under
`KRRMarkovAssumptions`, `KRRFeatureAssumptions`, and `KRRLearningAssumptions` ($r \in [1/2, 1]$,
$p = 1/b \in (0, 1)$), for every $\delta \in (0, 1)$, there exist $c_\lambda > 0$ and $T_0 \ge 1$
such that for all $T \ge T_0$ with $\lambda_T = c_\lambda T^{-1/(2r + p)}$, the excess risk of the
trajectory KRR estimator satisfies
$\mathcal{E}(\hat{f}_{\lambda_T}, f_\star) \le C_{\mathrm{rate}} \log(8/\delta)^2
T^{-2r/(2r + p)}$ except on an event of probability at most $\delta$. -/
theorem exists_rpow_schedule_measureReal_excessRisk_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {r B b : ℝ} {w_star g_star : H} (hlearn : KRRLearningAssumptions H P π resp r B b w_star g_star)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c_lam : ℝ, 0 < c_lam ∧ ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ (T : ℕ) (_hT : T₀ ≤ T),
      let p := 1 / b
      let lam : ℝ := c_lam * (T : ℝ) ^ (-(1 / (2 * r + p)))
      ∀ hlam : 0 < lam,
        let τ_rel := markovRelaxationTime P hmarkov.invariant
        let C_rate := krrSampleRateConst r ‖g_star‖ sigma κ τ_rel M B b c_lam c_lam
        μ.real {ω |
          C_rate * Real.log (8 / δ) ^ 2 * (T : ℝ) ^ (-(2 * r / (2 * r + p))) <
            populationRisk P π resp ⇑(trajKRREstimator H (fun n ↦ Y n ω) resp T hlam) -
              populationRisk P π resp (oneStepTarget P resp)} ≤ δ := by
  obtain ⟨c_lam, hc_lam, T₀, hT₀, hbound⟩ :=
    exists_scale_threshold_krrSampleLowerBound H hmarkov hfeat hlearn hδ0 hδ1
  refine ⟨c_lam, hc_lam, T₀, hT₀, fun T hT hlam ↦ ?_⟩
  obtain ⟨hlam_B, hT_lb⟩ := hbound T hT hlam
  exact measureReal_excessRisk_rpow_schedule_gt_le H hmarkov hfeat hlearn hY
    (lam := fun n ↦ c_lam * (n : ℝ) ^ (-(1 / (2 * r + 1 / b)))) (hT₀.trans hT)
    hc_lam hc_lam.le hlam hlam_B le_rfl le_rfl hδ0 hδ1 hT_lb

/-- Complementary high-probability form ($1 - \delta \le \mathbb{P}(\dots)$) of
`exists_rpow_schedule_measureReal_excessRisk_gt_le` (`thm:final-sample-rate`). -/
theorem exists_rpow_schedule_le_measureReal_excessRisk_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {r B b : ℝ} {w_star g_star : H} (hlearn : KRRLearningAssumptions H P π resp r B b w_star g_star)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c_lam : ℝ, 0 < c_lam ∧ ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ (T : ℕ) (_hT : T₀ ≤ T),
      let p := 1 / b
      let lam : ℝ := c_lam * (T : ℝ) ^ (-(1 / (2 * r + p)))
      ∀ hlam : 0 < lam,
        let τ_rel := markovRelaxationTime P hmarkov.invariant
        let C_rate := krrSampleRateConst r ‖g_star‖ sigma κ τ_rel M B b c_lam c_lam
        1 - δ ≤ μ.real {ω |
          populationRisk P π resp ⇑(trajKRREstimator H (fun n ↦ Y n ω) resp T hlam) -
              populationRisk P π resp (oneStepTarget P resp) ≤
            C_rate * Real.log (8 / δ) ^ 2 * (T : ℝ) ^ (-(2 * r / (2 * r + p)))} := by
  obtain ⟨c_lam, hc_lam, T₀, hT₀, hbound⟩ :=
    exists_scale_threshold_krrSampleLowerBound H hmarkov hfeat hlearn hδ0 hδ1
  refine ⟨c_lam, hc_lam, T₀, hT₀, fun T hT hlam ↦ ?_⟩
  obtain ⟨hlam_B, hT_lb⟩ := hbound T hT hlam
  exact le_measureReal_excessRisk_rpow_schedule_le H hmarkov hfeat hlearn hY
    (lam := fun n ↦ c_lam * (n : ℝ) ^ (-(1 / (2 * r + 1 / b)))) (hT₀.trans hT)
    hc_lam hc_lam.le hlam hlam_B le_rfl le_rfl hδ0 hδ1 hT_lb

/-- Asymptotic $L^2(\pi)$-norm rate form of `thm:final-sample-rate`. -/
theorem exists_rpow_schedule_measureReal_norm_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {r B b : ℝ} {w_star g_star : H} (hlearn : KRRLearningAssumptions H P π resp r B b w_star g_star)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c_lam : ℝ, 0 < c_lam ∧ ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ (T : ℕ) (_hT : T₀ ≤ T),
      let p := 1 / b
      let lam : ℝ := c_lam * (T : ℝ) ^ (-(1 / (2 * r + p)))
      ∀ hlam : 0 < lam,
        let τ_rel := markovRelaxationTime P hmarkov.invariant
        let C_norm := krrSampleRateNormConst r ‖g_star‖ sigma κ τ_rel M B b c_lam c_lam
        let hf_star :=
          memLp_oneStepTarget hmarkov.invariant hmarkov.measurable_resp hmarkov.memLp_resp
        μ.real {ω |
          C_norm * Real.log (8 / δ) * (T : ℝ) ^ (-(r / (2 * r + p))) <
            ‖rkhsToL2 H π (trajKRREstimator H (fun n ↦ Y n ω) resp T hlam) -
              hf_star.toLp (oneStepTarget P resp)‖} ≤ δ := by
  obtain ⟨c_lam, hc_lam, T₀, hT₀, hbound⟩ :=
    exists_scale_threshold_krrSampleLowerBound H hmarkov hfeat hlearn hδ0 hδ1
  refine ⟨c_lam, hc_lam, T₀, hT₀, fun T hT hlam ↦ ?_⟩
  obtain ⟨hlam_B, hT_lb⟩ := hbound T hT hlam
  exact measureReal_norm_rpow_schedule_gt_le H hmarkov hfeat hlearn hY
    (lam := fun n ↦ c_lam * (n : ℝ) ^ (-(1 / (2 * r + 1 / b)))) (hT₀.trans hT)
    hc_lam hc_lam.le hlam hlam_B le_rfl le_rfl hδ0 hδ1 hT_lb

end AsymptoticSampleRate

end Papers.arxiv_2610_13916
