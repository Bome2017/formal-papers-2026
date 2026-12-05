module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingchen Xia, Kewei Zhang, "A
   counterexample to the bounded mass property", arXiv:2608.21053,
   https://arxiv.org/abs/2608.21053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21053.TransportSetup

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pointwise `Q`-Estimates, Positivity on `[b_η, x_η^*]`, and Negative Slope Bounds

Pointwise estimates on `[Q[W_η]]_-` on `[a_η⁻¹, b_η]` (both `t ≤ 1` and `t ≥ 1`), strict
positivity `0 < Q[W_η]` on `[b_η, x_η^*]`, and the uniform negative slope bound
`\eqref{eq:direct-negative-slope}` across all regions from §4 (Step 2) of Mingchen Xia and
Kewei Zhang, *"A counterexample to the bounded mass property"* (`arXiv:2608.21053`).

## Main declarations

- `negPart_QOp_WTransport_le_on_Icc_inv_a_bParam_of_t_le_one`: bound on `[Q[W_η]]_-` on
  `[a_η⁻¹, b_η]` when `t ≤ 1`.
- `exists_negPart_QOp_WTransport_le_on_Icc_inv_a_bParam_of_one_le_t`: bound on `[Q[W_η]]_-` on
  `[a_η⁻¹, b_η]` when `1 ≤ t`.
- `exists_QOp_WTransport_pos_on_Icc_bParam_xStar`: strict positivity `0 < Q[W_η]` on
  `[b_η, x_η^*]`.
- `exists_negPart_deriv_WTransport_le`: uniform negative slope bound
  `\eqref{eq:direct-negative-slope}` across all `x : ℝ`, `w : EllipticFiber`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2608.21053`), §4 Step 2:
  `\eqref{eq:direct-negative-slope}`, `[Q[W_η]]_-` bounds, and `Q[W_η] > 0` on `[b_η, x_η^*]`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2608_21053

/-! ### 1. Exact Transport Identities and Bounds on `[(aParam η)⁻¹, ∞)` -/

/-- Affine transport coordinate `q_lin(x) = q₀ + 1/2 - a_η x`, matching `qTransport` on
`[(aParam η)⁻¹, ∞)`. -/
def qLin (η x : ℝ) : ℝ := qZeroParam η + 1 / 2 - aParam η * x

/-- Affine heat time `t_lin(x) = η⁻¹ exp(-q_lin(x)²)`, matching `tTransport` on
`[(aParam η)⁻¹, ∞)`. -/
def tLin (η x : ℝ) : ℝ := η⁻¹ * Real.exp (-(qLin η x) ^ 2)

@[simp, grind =] theorem qLin_def (η x : ℝ) :
    qLin η x = qZeroParam η + 1 / 2 - aParam η * x := by rw [qLin]

@[simp, grind =] theorem tLin_def (η x : ℝ) :
    tLin η x = η⁻¹ * Real.exp (-(qLin η x) ^ 2) := by rw [tLin]

theorem contDiff_qLin (η : ℝ) : ContDiff ℝ ∞ (qLin η) :=
  contDiff_const.sub (contDiff_const.mul contDiff_id)

theorem hasDerivAt_qLin (η x : ℝ) : HasDerivAt (qLin η) (-aParam η) x := by
  have h := ((hasDerivAt_id x).const_mul (aParam η)).neg.const_add (qZeroParam η + 1 / 2)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv (by ring)
  simp [qLin_def, sub_eq_add_neg]

theorem tLin_pos {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 < tLin η x :=
  mul_pos (inv_pos.mpr hη) (Real.exp_pos _)

theorem contDiff_tLin (η : ℝ) : ContDiff ℝ ∞ (tLin η) :=
  contDiff_const.mul (((contDiff_qLin η).pow 2).neg.exp)

theorem hasDerivAt_tLin (η x : ℝ) :
    HasDerivAt (tLin η) (2 * aParam η * qLin η x * tLin η x) x := by
  have h := (((hasDerivAt_qLin η x).pow 2).neg.exp.const_mul η⁻¹).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (tLin_def η s).symm)
  refine h.congr_deriv ?_
  rw [tLin_def]
  simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem qTransport_eq_qLin {η x : ℝ} (hη : 0 < η) (hx : (aParam η)⁻¹ ≤ x) :
    qTransport η x = qLin η x :=
  (qTransport_eq_of_ge_inv hη hx).trans (qLin_def η x).symm

theorem tTransport_eq_tLin {η x : ℝ} (hη : 0 < η) (hx : (aParam η)⁻¹ ≤ x) :
    tTransport η x = tLin η x := by
  rw [tTransport_def, tLin_def, qTransport_eq_qLin hη hx]

theorem sigmaTransport_eq_of_ge_inv {η x : ℝ} (hη : 0 < η) (hx : (aParam η)⁻¹ ≤ x) :
    sigmaTransport η x = 2 * aParam η * qTransport η x := by
  have hax : 1 ≤ aParam η * x := (inv_le_iff_one_le_mul₀' (aParam_pos hη)).mp hx
  rw [sigmaTransport_def, chiCutoff_eq_one_of_one_le hax, mul_one]

theorem sq_sigmaTransport_eq_of_ge_inv {η x : ℝ} (hη : 0 < η) (hx : (aParam η)⁻¹ ≤ x) :
    sigmaTransport η x ^ 2 = 2 * kappaTransport / η * qTransport η x ^ 2 := by
  rw [sigmaTransport_eq_of_ge_inv hη hx, mul_pow, mul_pow, sq_aParam hη]; ring

theorem deriv_sigmaTransport_eq_of_ge_inv {η x : ℝ} (hη : 0 < η) (hx : (aParam η)⁻¹ ≤ x) :
    deriv (sigmaTransport η) x = -(kappaTransport / η) := by
  have hax : 1 ≤ aParam η * x := (inv_le_iff_one_le_mul₀' (aParam_pos hη)).mp hx
  have hchi := chiCutoff_eq_one_of_one_le hax
  rw [(hasDerivAt_sigmaTransport hη x).deriv, hchi, deriv_chiCutoff_eq_zero_of_eq_one hchi]
  ring

theorem qTransport_ge_one_of_le_bParam {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ≤ bParam η) : 1 ≤ qTransport η x := by
  rw [← qTransport_bParam hη0 hη1]; exact antitone_qTransport hη0 hx

theorem qTransport_le_one_of_ge_bParam {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : bParam η ≤ x) : qTransport η x ≤ 1 := by
  rw [← qTransport_bParam hη0 hη1]; exact antitone_qTransport hη0 hx

theorem qTransport_nonneg_of_le_xStar {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ≤ xStarParam η) : 0 ≤ qTransport η x := by
  rw [← qTransport_xStarParam hη0 hη1]; exact antitone_qTransport hη0 hx

theorem tTransport_le_inv_exp_one_of_le_bParam {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ≤ bParam η) : tTransport η x ≤ (Real.exp 1 * η)⁻¹ := by
  have hq : 1 ≤ qTransport η x := qTransport_ge_one_of_le_bParam hη0 hη1 hx
  have hq2 : 1 ≤ qTransport η x ^ 2 := by nlinarith
  have hexp : Real.exp (-(qTransport η x ^ 2)) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [tTransport_def]
  calc η⁻¹ * Real.exp (-(qTransport η x ^ 2))
      ≤ η⁻¹ * Real.exp (-1) := mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hη0.le)
    _ = (Real.exp 1 * η)⁻¹ := by rw [Real.exp_neg, mul_inv_rev]

theorem tTransport_mem_Icc_of_mem_Icc_bParam_xStar {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ∈ Set.Icc (bParam η) (xStarParam η)) :
    (Real.exp 1 * η)⁻¹ ≤ tTransport η x ∧ tTransport η x ≤ η⁻¹ ∧ 1 ≤ tTransport η x := by
  have hq0 : 0 ≤ qTransport η x := qTransport_nonneg_of_le_xStar hη0 hη1 hx.2
  have hq1 : qTransport η x ≤ 1 := qTransport_le_one_of_ge_bParam hη0 hη1 hx.1
  have hq2_nn : 0 ≤ qTransport η x ^ 2 := sq_nonneg _
  have hq2_le : qTransport η x ^ 2 ≤ 1 := by nlinarith
  have hexp_lo : Real.exp (-1) ≤ Real.exp (-(qTransport η x ^ 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_hi : Real.exp (-(qTransport η x ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hlo : (Real.exp 1 * η)⁻¹ ≤ tTransport η x := by
    rw [tTransport_def, show (Real.exp 1 * η)⁻¹ = η⁻¹ * Real.exp (-1) by
      rw [mul_inv_rev, Real.exp_neg]]
    exact mul_le_mul_of_nonneg_left hexp_lo (inv_nonneg.mpr hη0.le)
  have hhi : tTransport η x ≤ η⁻¹ := by
    rw [tTransport_def]
    exact (mul_le_mul_of_nonneg_left hexp_hi (inv_nonneg.mpr hη0.le)).trans_eq (mul_one _)
  have h1 : 1 ≤ (Real.exp 1 * η)⁻¹ := by
    rw [one_le_inv₀ (mul_pos (Real.exp_pos 1) hη0)]
    nlinarith [Real.exp_one_lt_three]
  exact ⟨hlo, hhi, h1.trans hlo⟩

theorem sq_qTransport_le_log_inv_of_one_le_tTransport {η x : ℝ} (hη0 : 0 < η)
    (ht : 1 ≤ tTransport η x) : qTransport η x ^ 2 ≤ Real.log (1 / η) := by
  rw [tTransport_def] at ht
  have hexp : Real.exp (qTransport η x ^ 2) ≤ 1 / η := by
    rw [Real.exp_neg] at ht
    have hmul := mul_le_mul_of_nonneg_left ht (Real.exp_pos (qTransport η x ^ 2)).le
    have hmul' :
        Real.exp (qTransport η x ^ 2) * (η⁻¹ * (Real.exp (qTransport η x ^ 2))⁻¹) = η⁻¹ := by
      have : Real.exp (qTransport η x ^ 2) ≠ 0 := (Real.exp_pos _).ne'
      field_simp
    rw [mul_one, hmul', ← one_div] at hmul
    exact hmul
  exact (Real.le_log_iff_exp_le (one_div_pos.mpr hη0)).mpr hexp

theorem sq_qTransport_eq_log_inv_mul_tTransport {η x : ℝ} (hη0 : 0 < η) :
    qTransport η x ^ 2 = Real.log (1 / (η * tTransport η x)) := by
  rw [tTransport_def, ← mul_assoc, mul_inv_cancel₀ hη0.ne', one_mul, one_div, ← Real.exp_neg,
    neg_neg, Real.log_exp]

/-! ### 2. Region `[a_η⁻¹, b_η]` Bound When `t ≤ 1` -/

/-- Pointwise bound on `[Q[W_η]]_-` on `[a_η⁻¹, b_η]` when `tTransport η x ≤ 1`. -/
theorem negPart_QOp_WTransport_le_on_Icc_inv_a_bParam_of_t_le_one {η x : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ∈ Set.Icc (aParam η)⁻¹ (bParam η)) (ht1 : tTransport η x ≤ 1) (w : EllipticFiber) :
    max (-(QOp (WTransport η) x w)) 0 ≤
      2 * η + 2 * kappaTransport * qTransport η x ^ 2 * tTransport η x +
        heatTransConstOut * kappaTransport *
          Real.exp (-η / (2 * heatTransConstOut * kappaTransport *
            qTransport η x ^ 2 * tTransport η x)) := by
  set t := tTransport η x
  set q := qTransport η x
  set σ := sigmaTransport η x
  set μ := muCoord x
  set h := η * heatKernel t w
  set L := fiberLaplacian (fun u ↦ Real.log (heatKernel t u)) w
  set ζ := (σ / μ : ℂ) * ((t : ℂ) * fiberDelBar (fun u ↦ Real.log (heatKernel t u)) w)
  have ht_pos : 0 < t := tTransport_pos hη0 x
  have hq1 : 1 ≤ q := qTransport_ge_one_of_le_bParam hη0 hη1 hx.2
  have hx_pos : 0 < x := lt_of_lt_of_le (inv_pos.mpr (aParam_pos hη0)) hx.1
  have hμ_ge : 1 / 2 ≤ μ := by
    dsimp only [μ]
    rw [muCoord_def, le_div_iff₀ (by positivity)]
    linarith [Real.one_le_exp hx_pos.le]
  have hμ_le : μ ≤ 1 := (muCoord_lt_one x).le
  have hσ_eq_prod : σ = 2 * aParam η * q := sigmaTransport_eq_of_ge_inv hη0 hx.1
  have hσ_nn : 0 ≤ σ := by rw [hσ_eq_prod]; positivity [aParam_pos hη0]
  have hσ_sq : σ ^ 2 = 2 * kappaTransport / η * q ^ 2 := sq_sigmaTransport_eq_of_ge_inv hη0 hx.1
  have hq_sq_log : q ^ 2 = Real.log (1 / (η * t)) := sq_qTransport_eq_log_inv_mul_tTransport hη0
  have hσ_sqrt : σ = Real.sqrt (2 * kappaTransport / η * Real.log (1 / (η * t))) := by
    rw [← hq_sq_log, ← hσ_sq, Real.sqrt_sq hσ_nn]
  have hdσ : deriv (sigmaTransport η) x = -(kappaTransport / η) :=
    deriv_sigmaTransport_eq_of_ge_inv hη0 hx.1
  have htrans := heatTransition_le_with_const kappaTransport η t μ σ kappaTransport_pos
    kappaTransport_lt hη0 hη1 ht_pos ht1 hμ_ge hμ_le hσ_sqrt w
  have hlog_k := neg_inv_le_fiberLaplacian_log_heatKernel ht_pos w
  have h1tL : 0 ≤ 1 + t * L := by
    have : -1 ≤ t * L := by
      calc -1 = t * (-(1 / t)) := by field_simp
        _ ≤ t * L := mul_le_mul_of_nonneg_left hlog_k ht_pos.le
    linarith
  have hterm1 : -(2 * kappaTransport * q ^ 2 * t) ≤ σ ^ 2 * t * (h * (1 + t * L) - η) := by
    have hh_nn : 0 ≤ h * (1 + t * L) :=
      mul_nonneg (mul_nonneg hη0.le (heatKernel_pos ht_pos w).le) h1tL
    have hdiff : -η ≤ h * (1 + t * L) - η := by linarith
    have hmul : σ ^ 2 * t * (-η) ≤ σ ^ 2 * t * (h * (1 + t * L) - η) :=
      mul_le_mul_of_nonneg_left hdiff (mul_nonneg (sq_nonneg σ) ht_pos.le)
    have heq : σ ^ 2 * t * (-η) = -(2 * kappaTransport * q ^ 2 * t) := by
      rw [hσ_sq]; field_simp
    linarith
  have hterm2 : -(kappaTransport * t * heatKernel t w) ≤
      deriv (sigmaTransport η) x * t * (h - η) := by
    rw [hdσ]
    have heq : -(kappaTransport / η) * t * (h - η) =
        -(kappaTransport * t * heatKernel t w) + kappaTransport * t := by
      dsimp only [h]; field_simp; ring
    rw [heq]
    linarith [mul_pos kappaTransport_pos ht_pos]
  have hterm_μ : -(2 * η) ≤ μ * (1 - μ) - μ ^ 2 * η / (1 - η) := by
    have h1 : 0 ≤ μ * (1 - μ) := mul_nonneg (muCoord_pos x).le (sub_nonneg.mpr hμ_le)
    have h2 : μ ^ 2 * η / (1 - η) ≤ 2 * η := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [muCoord_pos x, hμ_le]
    linarith
  have hexp_eq : -1 / (heatTransConstOut * σ ^ 2 * t) =
      -η / (2 * heatTransConstOut * kappaTransport * q ^ 2 * t) := by
    have hC_ne : heatTransConstOut ≠ 0 := heatTransConstOut_pos.ne'
    have hκ_ne : kappaTransport ≠ 0 := kappaTransport_pos.ne'
    have hq_ne : q ≠ 0 := by linarith
    rw [hσ_sq]
    field_simp
  have hQ_ge : -(2 * η + 2 * kappaTransport * q ^ 2 * t +
        heatTransConstOut * kappaTransport *
          Real.exp (-η / (2 * heatTransConstOut * kappaTransport * q ^ 2 * t))) ≤
      QOp (WTransport η) x w := by
    rw [QOp_WTransport_eq_on_Iic hη0 hη1 hx.2 w]
    change -(2 * η + 2 * kappaTransport * q ^ 2 * t +
        heatTransConstOut * kappaTransport *
          Real.exp (-η / (2 * heatTransConstOut * kappaTransport * q ^ 2 * t))) ≤
      σ ^ 2 * t * (h * (1 + t * L) - η) + deriv (sigmaTransport η) x * t * (h - η) +
        μ * (1 - μ) - μ ^ 2 * η / (1 - η) +
        (μ ^ 2 * (1 - η) * h / (1 - η + h)) * ‖ζ - ((1 - η : ℂ)⁻¹)‖ ^ 2
    rw [← hexp_eq]
    linarith [htrans, hterm1, hterm2, hterm_μ]
  exact max_le (by linarith) (by positivity [kappaTransport_pos, heatTransConstOut_pos])

/-! ### 3. Algebraic Decomposition of `QOp` and Smooth Derivatives on `[(aParam η)⁻¹, ∞)` -/

private lemma QOp_sub_mu_mul_one_sub_mu (V : ℝ → EllipticFiber → ℝ) (x : ℝ) (w : EllipticFiber)
    (hden : 1 + fiberLaplacian (V x) w ≠ 0) :
    QOp V x w - muCoord x * (1 - muCoord x) =
      deriv (fun s ↦ deriv (fun r ↦ V r w) s) x +
        (muCoord x ^ 2 * fiberLaplacian (V x) w -
          2 * muCoord x * (deriv (fun s ↦ fiberDelBar (V s) w) x).re -
          ‖deriv (fun s ↦ fiberDelBar (V s) w) x‖ ^ 2) /
        (1 + fiberLaplacian (V x) w) := by
  set μ := muCoord x
  set z := deriv (fun s ↦ fiberDelBar (V s) w) x
  have hnorm : ‖(μ : ℂ) + z‖ ^ 2 = μ ^ 2 + 2 * μ * z.re + ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [QOp_def]
  change deriv (fun s ↦ deriv (fun r ↦ V r w) s) x + μ -
      ‖(μ : ℂ) + z‖ ^ 2 / (1 + fiberLaplacian (V x) w) - μ * (1 - μ) = _
  rw [hnorm]
  field_simp
  ring

private lemma abs_QOp_sub_mu_mul_one_sub_mu_le {V : ℝ → EllipticFiber → ℝ} {η x : ℝ}
    {w : EllipticFiber} (hη : η < 1) (hden : 1 - η < 1 + fiberLaplacian (V x) w) :
    |QOp V x w - muCoord x * (1 - muCoord x)| ≤
      |deriv (fun s ↦ deriv (fun r ↦ V r w) s) x| +
        (|fiberLaplacian (V x) w| + 2 * ‖deriv (fun s ↦ fiberDelBar (V s) w) x‖ +
          ‖deriv (fun s ↦ fiberDelBar (V s) w) x‖ ^ 2) / (1 - η) := by
  have h1m : 0 < 1 - η := sub_pos.mpr hη
  have hd_pos : 0 < 1 + fiberLaplacian (V x) w := lt_trans h1m hden
  rw [QOp_sub_mu_mul_one_sub_mu V x w hd_pos.ne']
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_div, abs_of_pos hd_pos]
  have hnum : |muCoord x ^ 2 * fiberLaplacian (V x) w -
        2 * muCoord x * (deriv (fun s ↦ fiberDelBar (V s) w) x).re -
        ‖deriv (fun s ↦ fiberDelBar (V s) w) x‖ ^ 2| ≤
      |fiberLaplacian (V x) w| + 2 * ‖deriv (fun s ↦ fiberDelBar (V s) w) x‖ +
        ‖deriv (fun s ↦ fiberDelBar (V s) w) x‖ ^ 2 := by
    have hμ0 : 0 ≤ muCoord x := (muCoord_pos x).le
    have hμ1 : muCoord x ≤ 1 := (muCoord_lt_one x).le
    have hμ2 : muCoord x ^ 2 ≤ 1 := by nlinarith
    have h1 : |muCoord x ^ 2 * fiberLaplacian (V x) w| ≤ |fiberLaplacian (V x) w| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) hμ2
    have h2 : |2 * muCoord x * (deriv (fun s ↦ fiberDelBar (V s) w) x).re| ≤
        2 * ‖deriv (fun s ↦ fiberDelBar (V s) w) x‖ := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hμ0]
      calc 2 * muCoord x * |(deriv (fun s ↦ fiberDelBar (V s) w) x).re|
          ≤ 2 * 1 * ‖deriv (fun s ↦ fiberDelBar (V s) w) x‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hμ1 zero_le_two)
              (Complex.abs_re_le_norm _) (abs_nonneg _) (by norm_num)
        _ = 2 * ‖deriv (fun s ↦ fiberDelBar (V s) w) x‖ := by ring
    have h3 : |‖deriv (fun s ↦ fiberDelBar (V s) w) x‖ ^ 2| =
        ‖deriv (fun s ↦ fiberDelBar (V s) w) x‖ ^ 2 := abs_of_nonneg (sq_nonneg _)
    calc |muCoord x ^ 2 * fiberLaplacian (V x) w -
            2 * muCoord x * (deriv (fun s ↦ fiberDelBar (V s) w) x).re -
            ‖deriv (fun s ↦ fiberDelBar (V s) w) x‖ ^ 2|
        ≤ |muCoord x ^ 2 * fiberLaplacian (V x) w -
            2 * muCoord x * (deriv (fun s ↦ fiberDelBar (V s) w) x).re| +
          |‖deriv (fun s ↦ fiberDelBar (V s) w) x‖ ^ 2| := abs_sub _ _
      _ ≤ |muCoord x ^ 2 * fiberLaplacian (V x) w| +
            |2 * muCoord x * (deriv (fun s ↦ fiberDelBar (V s) w) x).re| +
            |‖deriv (fun s ↦ fiberDelBar (V s) w) x‖ ^ 2| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ _ := by linarith
  exact (div_le_div_of_nonneg_right hnum hd_pos.le).trans
    (div_le_div_of_nonneg_left (by positivity) h1m hden.le)

private lemma neg_QOp_le_of_one_sub_eta {V : ℝ → EllipticFiber → ℝ} {η x : ℝ}
    {w : EllipticFiber} (hη : η < 1) (hden : 1 - η < 1 + fiberLaplacian (V x) w) :
    -(QOp V x w) ≤
      |deriv (fun s ↦ deriv (fun r ↦ V r w) s) x| +
        (|fiberLaplacian (V x) w| + 2 * ‖deriv (fun s ↦ fiberDelBar (V s) w) x‖ +
          ‖deriv (fun s ↦ fiberDelBar (V s) w) x‖ ^ 2) / (1 - η) := by
  have hμ_nn : 0 ≤ muCoord x * (1 - muCoord x) :=
    mul_nonneg (muCoord_pos x).le (sub_nonneg.mpr (muCoord_lt_one x).le)
  have hdiff := (neg_le_abs (QOp V x w - muCoord x * (1 - muCoord x))).trans
    (abs_QOp_sub_mu_mul_one_sub_mu_le hη hden)
  linarith

private lemma deriv_eqOn_Ici_est {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a x : ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (heq : Set.EqOn f g (Set.Ici a)) (hx : x ∈ Set.Ici a) : deriv f x = deriv g x := by
  have hd1 : HasDerivWithinAt f (deriv f x) (Set.Ici a) x := hf.hasDerivAt.hasDerivWithinAt
  have hd2 : HasDerivWithinAt g (deriv g x) (Set.Ici a) x := hg.hasDerivAt.hasDerivWithinAt
  rw [← hd1.derivWithin (uniqueDiffOn_Ici a x hx),
    ← hd2.derivWithin (uniqueDiffOn_Ici a x hx)]
  exact derivWithin_congr heq (heq hx)

private lemma contDiff_WTransport_slice {η : ℝ} (hη : 0 < η) (w : EllipticFiber) :
    ContDiff ℝ ∞ (fun s ↦ WTransport η s w) := by
  have hmd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s ↦ WTransport η s w) :=
    (contMDiff_WTransport hη).comp (contMDiff_id.prodMk contMDiff_const)
  exact contMDiff_iff_contDiff.mp hmd

private lemma differentiableAt_WTransport_slice {η : ℝ} (hη : 0 < η) (x : ℝ)
    (w : EllipticFiber) : DifferentiableAt ℝ (fun s ↦ WTransport η s w) x :=
  ((contDiff_WTransport_slice hη w).differentiable (by simp)) x

private lemma differentiableAt_deriv_WTransport_slice {η : ℝ} (hη : 0 < η) (x : ℝ)
    (w : EllipticFiber) :
    DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ WTransport η r w) s) x :=
  (((contDiff_succ_iff_deriv (n := 1)).mp
    ((contDiff_WTransport_slice hη w).of_le (by simp))).2.2.differentiable one_ne_zero) x

private lemma contDiff_fiberDelBar_WTransport_slice {η : ℝ} (hη : 0 < η) (w : EllipticFiber) :
    ContDiff ℝ ∞ (fun s ↦ fiberDelBar (WTransport η s) w) := by
  induction w using Quotient.inductionOn with | h z =>
  have hW : ContDiff ℝ ∞ (fun p : ℝ × ℂ ↦ WTransport η p.1 (ellipticProj p.2)) := by
    rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (contMDiff_WTransport hη).comp
      (contMDiff_fst.prodMk ((isLocalDiffeomorph_ellipticProj.restrictScalars ℝ).contMDiff.comp
        contMDiff_snd))
  have h1 : ContDiff ℝ ∞ (fun s : ℝ ↦
      fderiv ℝ (fun p : ℝ × ℂ ↦ WTransport η p.1 (ellipticProj p.2)) (s, z) (0, 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℂ))).contDiff.comp
      ((hW.fderiv_right (m := ∞) le_rfl).comp (contDiff_id.prodMk contDiff_const))
  have hI : ContDiff ℝ ∞ (fun s : ℝ ↦
      fderiv ℝ (fun p : ℝ × ℂ ↦ WTransport η p.1 (ellipticProj p.2)) (s, z) (0, Complex.I)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Complex.I)).contDiff.comp
      ((hW.fderiv_right (m := ∞) le_rfl).comp (contDiff_id.prodMk contDiff_const))
  have heq : (fun s ↦ fiberDelBar (WTransport η s) (ellipticProj z)) = fun s ↦
      (2⁻¹ : ℂ) * ((fderiv ℝ (fun p : ℝ × ℂ ↦ WTransport η p.1 (ellipticProj p.2))
          (s, z) (0, 1) : ℂ) + Complex.I *
        (fderiv ℝ (fun p : ℝ × ℂ ↦ WTransport η p.1 (ellipticProj p.2))
          (s, z) (0, Complex.I) : ℂ)) := funext fun s ↦ by
    have hs := (hW.differentiable (by simp) (s, z)).hasFDerivAt
    have hd (v : ℂ) : fderiv ℝ (fun u : ℂ ↦ WTransport η s (ellipticProj u)) z v =
        fderiv ℝ (fun p : ℝ × ℂ ↦ WTransport η p.1 (ellipticProj p.2)) (s, z) (0, v) := by
      have happ := congrArg (fun L ↦ L v)
        (hs.comp z ((hasFDerivAt_const s z).prodMk (hasFDerivAt_id z))).fderiv
      exact happ
    rw [fiberDelBar_def, fiberDerivRe_ellipticProj, fiberDerivIm_ellipticProj, hd 1, hd Complex.I]
  rw [heq]
  exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp h1).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hI)))

private lemma differentiableAt_fiberDelBar_WTransport_slice {η : ℝ} (hη : 0 < η) (x : ℝ)
    (w : EllipticFiber) :
    DifferentiableAt ℝ (fun s ↦ fiberDelBar (WTransport η s) w) x :=
  ((contDiff_fiberDelBar_WTransport_slice hη w).differentiable (by simp)) x

private lemma contDiff_deriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  refine contDiff_all_iff_nat.2 (fun n ↦ ?_) (⊤ : ℕ∞)
  exact ((contDiff_succ_iff_deriv (n := n)).mp (hf.of_le (by simp))).2.2

private def WLin (η x : ℝ) (w : EllipticFiber) : ℝ :=
  thetaCutoff (qLin η x) * fiberPotential η (tLin η x) w

private lemma WTransport_eq_WLin {η s : ℝ} (hη : 0 < η) (hs : (aParam η)⁻¹ ≤ s)
    (w : EllipticFiber) : WTransport η s w = WLin η s w := by
  rw [WTransport_def, WLin, qTransport_eq_qLin hη hs, tTransport_eq_tLin hη hs]

private lemma fiberDelBar_WTransport_eq_theta_mul {η s : ℝ} (hη : 0 < η) (hs : (aParam η)⁻¹ ≤ s)
    (w : EllipticFiber) :
    fiberDelBar (WTransport η s) w =
      (thetaCutoff (qLin η s) : ℂ) * fiberDelBar (fiberPotential η (tLin η s)) w := by
  rw [fiberDelBar_WTransport hη s w, qTransport_eq_qLin hη hs, tTransport_eq_tLin hη hs]

private lemma hasDerivAt_WLin {η x : ℝ} (hη : 0 < η) (w : EllipticFiber) :
    HasDerivAt (fun s ↦ WLin η s w)
      (deriv thetaCutoff (qLin η x) * (-aParam η) * fiberPotential η (tLin η x) w +
        thetaCutoff (qLin η x) * (2 * aParam η * qLin η x * tLin η x *
          deriv (fun r ↦ fiberPotential η r w) (tLin η x))) x := by
  have hθ := ((contDiff_thetaCutoff.differentiable (by simp) _).hasDerivAt).comp x
    (hasDerivAt_qLin η x)
  have hF := ((hasDerivAt_fiberPotential η (tLin_pos hη x) w).congr_deriv
    (deriv_fiberPotential η (tLin_pos hη x) w).symm).comp x (hasDerivAt_tLin η x)
  exact (hθ.mul hF).congr_deriv (by dsimp only [Function.comp_apply]; ring)

private lemma deriv_WTransport_eq_of_ge_inv {η x : ℝ} (hη : 0 < η) (hx : (aParam η)⁻¹ ≤ x)
    (w : EllipticFiber) :
    deriv (fun s ↦ WTransport η s w) x =
      deriv thetaCutoff (qTransport η x) * (-aParam η) *
          fiberPotential η (tTransport η x) w +
        thetaCutoff (qTransport η x) * (2 * aParam η * qTransport η x * tTransport η x *
          deriv (fun r ↦ fiberPotential η r w) (tTransport η x)) := by
  have hW := hasDerivAt_WLin hη (x := x) w
  have heq : Set.EqOn (fun s ↦ WTransport η s w) (fun s ↦ WLin η s w) (Set.Ici (aParam η)⁻¹) :=
    fun s hs ↦ WTransport_eq_WLin hη hs w
  rw [deriv_eqOn_Ici_est (differentiableAt_WTransport_slice hη x w) hW.differentiableAt heq hx,
    hW.deriv, qTransport_eq_qLin hη hx, tTransport_eq_tLin hη hx]

private lemma deriv_deriv_WTransport_eq_of_ge_inv {η x : ℝ} (hη : 0 < η) (hx : (aParam η)⁻¹ ≤ x)
    (w : EllipticFiber) :
    deriv (fun s ↦ deriv (fun r ↦ WTransport η r w) s) x =
      deriv (deriv thetaCutoff) (qTransport η x) * aParam η ^ 2 *
          fiberPotential η (tTransport η x) w -
        4 * aParam η ^ 2 * qTransport η x * deriv thetaCutoff (qTransport η x) *
          tTransport η x * deriv (fun r ↦ fiberPotential η r w) (tTransport η x) +
        thetaCutoff (qTransport η x) *
          ((-(kappaTransport / η) + (2 * aParam η * qTransport η x) ^ 2) * tTransport η x *
              deriv (fun r ↦ fiberPotential η r w) (tTransport η x) +
            (2 * aParam η * qTransport η x) ^ 2 * tTransport η x ^ 2 *
              deriv (fun r ↦ deriv (fun u ↦ fiberPotential η u w) r) (tTransport η x)) := by
  let dθ : ℝ → ℝ := fun s ↦ deriv thetaCutoff (qLin η s)
  let θq : ℝ → ℝ := fun s ↦ thetaCutoff (qLin η s)
  let F₀ : ℝ → ℝ := fun s ↦ fiberPotential η (tLin η s) w
  let F₁ : ℝ → ℝ := fun s ↦ deriv (fun r ↦ fiberPotential η r w) (tLin η s)
  let σL : ℝ → ℝ := fun s ↦ 2 * aParam η * qLin η s
  let g₁ : ℝ → ℝ := fun s ↦
    dθ s * (-aParam η) * F₀ s + θq s * (σL s * tLin η s * F₁ s)
  have hdθ_cd : ContDiff ℝ ∞ (deriv thetaCutoff) := contDiff_deriv_top contDiff_thetaCutoff
  have hd_dθ : HasDerivAt dθ (deriv (deriv thetaCutoff) (qLin η x) * (-aParam η)) x :=
    ((hdθ_cd.differentiable (by simp) _).hasDerivAt).comp x (hasDerivAt_qLin η x)
  have hd_θq : HasDerivAt θq (deriv thetaCutoff (qLin η x) * (-aParam η)) x :=
    ((contDiff_thetaCutoff.differentiable (by simp) _).hasDerivAt).comp x (hasDerivAt_qLin η x)
  have hd_F₀ : HasDerivAt F₀ (σL x * tLin η x * F₁ x) x :=
    (((hasDerivAt_fiberPotential η (tLin_pos hη x) w).congr_deriv
      (deriv_fiberPotential η (tLin_pos hη x) w).symm).comp x (hasDerivAt_tLin η x)).congr_deriv
      (by dsimp [σL]; ring)
  have hd_F₁ : HasDerivAt F₁ (σL x * tLin η x *
      deriv (fun r ↦ deriv (fun u ↦ fiberPotential η u w) r) (tLin η x)) x :=
    (((hasDerivAt_deriv_fiberPotential η (tLin_pos hη x) w).congr_deriv
      (deriv_deriv_fiberPotential η (tLin_pos hη x) w).symm).comp x
        (hasDerivAt_tLin η x)).congr_deriv (by dsimp [σL]; ring)
  have hd_σL : HasDerivAt σL (-(kappaTransport / η)) x := by
    have h1 := (hasDerivAt_qLin η x).const_mul (2 * aParam η)
    refine h1.congr_deriv ?_
    have h2a : 2 * aParam η ^ 2 = kappaTransport / η := by rw [sq_aParam hη]; field_simp
    linarith
  have hd_tL : HasDerivAt (tLin η) (σL x * tLin η x) x :=
    (hasDerivAt_tLin η x).congr_deriv (by dsimp [σL])
  have hd_g₁ : HasDerivAt g₁
      ((deriv (deriv thetaCutoff) (qLin η x) * (-aParam η)) * (-aParam η) * F₀ x +
          dθ x * (-aParam η) * (σL x * tLin η x * F₁ x) +
        ((deriv thetaCutoff (qLin η x) * (-aParam η)) * (σL x * tLin η x * F₁ x) +
          θq x * (((-(kappaTransport / η) * tLin η x + σL x * (σL x * tLin η x)) * F₁ x) +
            σL x * tLin η x * (σL x * tLin η x *
              deriv (fun r ↦ deriv (fun u ↦ fiberPotential η u w) r) (tLin η x))))) x := by
    have hp1 := (hd_dθ.const_mul (-aParam η)).mul hd_F₀
    have hp2 := hd_θq.mul ((hd_σL.mul hd_tL).mul hd_F₁)
    exact (hp1.add hp2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      dsimp only [g₁, dθ, θq, F₀, F₁, σL, Pi.add_apply, Pi.mul_apply]; ring) |>.congr_deriv (by
      dsimp only [dθ, θq, F₀, F₁, σL, Pi.mul_apply]; ring)
  have heq : Set.EqOn (fun s ↦ deriv (fun r ↦ WTransport η r w) s) g₁ (Set.Ici (aParam η)⁻¹) :=
    fun s hs ↦ by
      dsimp only [g₁, dθ, θq, F₀, F₁, σL]
      rw [deriv_WTransport_eq_of_ge_inv hη hs w, qTransport_eq_qLin hη hs,
        tTransport_eq_tLin hη hs]
  rw [deriv_eqOn_Ici_est (differentiableAt_deriv_WTransport_slice hη x w) hd_g₁.differentiableAt
    heq hx, hd_g₁.deriv, qTransport_eq_qLin hη hx, tTransport_eq_tLin hη hx]
  dsimp only [dθ, θq, F₀, F₁, σL]
  ring

private lemma deriv_fiberDelBar_WTransport_eq_of_ge_inv {η x : ℝ} (hη : 0 < η)
    (hx : (aParam η)⁻¹ ≤ x) (w : EllipticFiber) :
    deriv (fun s ↦ fiberDelBar (WTransport η s) w) x =
      ((deriv thetaCutoff (qTransport η x) * (-aParam η) : ℝ) : ℂ) *
          fiberDelBar (fiberPotential η (tTransport η x)) w +
        (thetaCutoff (qTransport η x) : ℂ) *
          ((2 * aParam η * qTransport η x * tTransport η x : ℝ) : ℂ) *
            deriv (fun r ↦ fiberDelBar (fiberPotential η r) w) (tTransport η x) := by
  let g₂ : ℝ → ℂ := fun s ↦
    (thetaCutoff (qLin η s) : ℂ) * fiberDelBar (fiberPotential η (tLin η s)) w
  have hθ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    (((contDiff_thetaCutoff.differentiable (by simp) _).hasDerivAt).comp x (hasDerivAt_qLin η x))
  have hF := ((hasDerivAt_fiberDelBar_fiberPotential η (tLin_pos hη x) w).congr_deriv
    (deriv_fiberDelBar_fiberPotential η (tLin_pos hη x) w).symm).scomp x (hasDerivAt_tLin η x)
  have hd_g₂ := (hθ.mul hF).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ rfl)
  have heq : Set.EqOn (fun s ↦ fiberDelBar (WTransport η s) w) g₂ (Set.Ici (aParam η)⁻¹) :=
    fun s hs ↦ fiberDelBar_WTransport_eq_theta_mul hη hs w
  rw [deriv_eqOn_Ici_est (differentiableAt_fiberDelBar_WTransport_slice hη x w)
    hd_g₂.differentiableAt heq hx, hd_g₂.deriv, qTransport_eq_qLin hη hx,
    tTransport_eq_tLin hη hx]
  dsimp only [Function.comp_apply]
  simp only [Complex.ofRealCLM_apply, Complex.real_smul, Complex.ofReal_mul]
  ring

private lemma exists_bound_deriv_thetaCutoff' :
    ∃ M > 0, ∀ s : ℝ, |deriv thetaCutoff s| ≤ M := by
  rw [thetaCutoff_def, ← chiCutoff_def]
  exact exists_bound_deriv_chiCutoff

private lemma exists_bound_deriv_deriv_thetaCutoff' :
    ∃ M > 0, ∀ s : ℝ, |deriv (deriv thetaCutoff) s| ≤ M := by
  have hdθ_cd : ContDiff ℝ ∞ (deriv thetaCutoff) := contDiff_deriv_top contDiff_thetaCutoff
  have hd2 : Continuous (deriv (deriv thetaCutoff)) := hdθ_cd.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hd2.continuousOn
  refine ⟨max M 1, by positivity, fun s ↦ ?_⟩
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · exact le_trans (by simpa only [Real.norm_eq_abs] using hM s hs) (le_max_left M 1)
  · have htc : thetaCutoff = chiCutoff := thetaCutoff_def.trans chiCutoff_def.symm
    by_cases hs0 : s < 0
    · have hev : deriv thetaCutoff =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        Eventually.mono (isOpen_Iio.mem_nhds hs0) fun y hy ↦ by
          rw [htc]; exact deriv_chiCutoff_eq_zero_of_eq_zero (chiCutoff_eq_zero_of_nonpos hy.le)
      rw [hev.deriv_eq, deriv_const, abs_zero]; positivity
    · have hs1 : 1 < s := lt_of_not_ge fun hle ↦ hs ⟨not_lt.mp hs0, hle⟩
      have hev : deriv thetaCutoff =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        Eventually.mono (isOpen_Ioi.mem_nhds hs1) fun y hy ↦ by
          rw [htc]; exact deriv_chiCutoff_eq_zero_of_eq_one (chiCutoff_eq_one_of_one_le hy.le)
      rw [hev.deriv_eq, deriv_const, abs_zero]; positivity

/-! ### 4. Region `[a_η⁻¹, b_η]` Bound When `1 ≤ t` -/

/-- Uniform exponential decay bound on `[Q[W_η]]_-` on `[a_η⁻¹, b_η]` when `1 ≤ tTransport η x`. -/
theorem exists_negPart_QOp_WTransport_le_on_Icc_inv_a_bParam_of_one_le_t :
    ∃ C₁ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) (1 / 10),
      ∀ x ∈ Set.Icc (aParam η)⁻¹ (bParam η), 1 ≤ tTransport η x → ∀ w : EllipticFiber,
        max (-(QOp (WTransport η) x w)) 0 ≤
          C₁ * qTransport η x ^ 2 * tTransport η x ^ 2 * Real.exp (-(tTransport η x) / 4) := by
  obtain ⟨C_t, hC_t, hbd_t⟩ := exists_abs_deriv_fiberPotential_le_exp
  obtain ⟨C_tt, hC_tt, hbd_tt⟩ := exists_abs_deriv_deriv_fiberPotential_le_exp
  obtain ⟨C_dw, hC_dw, hbd_dw⟩ := exists_norm_deriv_fiberDelBar_fiberPotential_le_exp
  obtain ⟨C_L, hC_L, hbd_L⟩ := exists_abs_fiberLaplacian_fiberPotential_le_exp
  let A_dw := Real.sqrt (2 * kappaTransport) * C_dw
  let K_tot := (3 * kappaTransport * C_t + 2 * kappaTransport * C_tt) +
    (C_L + 2 * A_dw + A_dw ^ 2) * (10 / 9)
  refine ⟨K_tot, by positivity [kappaTransport_pos],
    fun η ⟨hη0, hη1⟩ x hx ht1 w ↦ ?_⟩
  set t := tTransport η x
  set q := qTransport η x
  have hq1 : 1 ≤ q := qTransport_ge_one_of_le_bParam hη0 hη1 hx.2
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have hθ : thetaCutoff q = 1 := thetaCutoff_eq_one_of_one_le hq1
  have htc : thetaCutoff = chiCutoff := thetaCutoff_def.trans chiCutoff_def.symm
  have hdθ : deriv thetaCutoff q = 0 := by
    rw [htc]; exact deriv_chiCutoff_eq_zero_of_eq_one (htc ▸ hθ)
  have hdθ_fn : Set.EqOn (deriv thetaCutoff) (fun _ ↦ (0 : ℝ)) (Set.Ici 1) :=
    fun s hs ↦ by rw [htc]; exact deriv_chiCutoff_eq_zero_of_eq_one (chiCutoff_eq_one_of_one_le hs)
  have hddθ : deriv (deriv thetaCutoff) q = 0 := by
    have hdθ_cd : ContDiff ℝ ∞ (deriv thetaCutoff) := contDiff_deriv_top contDiff_thetaCutoff
    rw [deriv_eqOn_Ici_est (hdθ_cd.differentiable (by simp) q) (differentiableAt_const _)
      hdθ_fn hq1, deriv_const]
  have hexp_le1 : Real.exp (-t / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_sq : Real.exp (-t / 4) ^ 2 ≤ Real.exp (-t / 4) := by
    nlinarith [Real.exp_pos (-t / 4)]
  have h2a_sq : (2 * aParam η * q) ^ 2 = 2 * kappaTransport / η * q ^ 2 := by
    rw [mul_pow, mul_pow, sq_aParam hη0]; ring
  have h2a_η : 2 * aParam η * η ≤ Real.sqrt (2 * kappaTransport) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity [kappaTransport_pos]), mul_pow, mul_pow, sq_aParam hη0]
    have heq : 2 ^ 2 * (kappaTransport / (2 * η)) * η ^ 2 = 2 * kappaTransport * η := by
      field_simp
    rw [heq]; nlinarith [kappaTransport_pos]
  have hWxx_eq : deriv (fun s ↦ deriv (fun r ↦ WTransport η r w) s) x =
      (-(kappaTransport / η) + 2 * kappaTransport / η * q ^ 2) * t *
          deriv (fun r ↦ fiberPotential η r w) t +
        (2 * kappaTransport / η * q ^ 2) * t ^ 2 *
          deriv (fun r ↦ deriv (fun u ↦ fiberPotential η u w) r) t := by
    rw [deriv_deriv_WTransport_eq_of_ge_inv hη0 hx.1 w, hddθ, hdθ, hθ, h2a_sq]; ring
  have hWxx : |deriv (fun s ↦ deriv (fun r ↦ WTransport η r w) s) x| ≤
      (3 * kappaTransport * C_t + 2 * kappaTransport * C_tt) *
        q ^ 2 * t ^ 2 * Real.exp (-t / 4) := by
    rw [hWxx_eq]
    have hc1 : |-(kappaTransport / η) + 2 * kappaTransport / η * q ^ 2| ≤
        3 * kappaTransport * q ^ 2 / η := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (by positivity [kappaTransport_pos]),
        abs_of_nonneg (by positivity [kappaTransport_pos])]
      have hdiv : kappaTransport / η ≤ kappaTransport / η * q ^ 2 :=
        le_mul_of_one_le_right (by positivity [kappaTransport_pos]) hq2
      linarith [show kappaTransport / η * q ^ 2 + 2 * kappaTransport / η * q ^ 2 =
        3 * kappaTransport * q ^ 2 / η by ring]
    have ht_le_t2 : t ≤ t ^ 2 := by nlinarith
    have h1 : |(-(kappaTransport / η) + 2 * kappaTransport / η * q ^ 2) * t *
          deriv (fun r ↦ fiberPotential η r w) t| ≤
        3 * kappaTransport * C_t * q ^ 2 * t ^ 2 * Real.exp (-t / 4) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ t)]
      calc _ ≤ (3 * kappaTransport * q ^ 2 / η) * t * (C_t * η * Real.exp (-t / 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hc1 (by linarith))
              (hbd_t η hη0 t ht1 w) (abs_nonneg _) (by positivity [kappaTransport_pos])
        _ = (3 * kappaTransport * C_t * q ^ 2 * Real.exp (-t / 4)) * t := by field_simp
        _ ≤ (3 * kappaTransport * C_t * q ^ 2 * Real.exp (-t / 4)) * t ^ 2 :=
            mul_le_mul_of_nonneg_left ht_le_t2 (by positivity [kappaTransport_pos])
        _ = 3 * kappaTransport * C_t * q ^ 2 * t ^ 2 * Real.exp (-t / 4) := by ring
    have h2 : |(2 * kappaTransport / η * q ^ 2) * t ^ 2 *
          deriv (fun r ↦ deriv (fun u ↦ fiberPotential η u w) r) t| ≤
        2 * kappaTransport * C_tt * q ^ 2 * t ^ 2 * Real.exp (-t / 4) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity [kappaTransport_pos]),
        abs_of_nonneg (sq_nonneg t)]
      calc _ ≤ (2 * kappaTransport / η * q ^ 2) * t ^ 2 * (C_tt * η * Real.exp (-t / 4)) :=
            mul_le_mul_of_nonneg_left (hbd_tt η hη0 t ht1 w)
              (by positivity [kappaTransport_pos])
        _ = 2 * kappaTransport * C_tt * q ^ 2 * t ^ 2 * Real.exp (-t / 4) := by field_simp
    exact (abs_add_le _ _).trans (by linarith)
  have hWL : |fiberLaplacian (WTransport η x) w| ≤
      C_L * q ^ 2 * t ^ 2 * Real.exp (-t / 4) := by
    rw [fiberLaplacian_WTransport hη0 x w, hθ, one_mul]
    calc |fiberLaplacian (fiberPotential η t) w| ≤ C_L * η * Real.exp (-t / 4) :=
          hbd_L η hη0 t ht1 w
      _ ≤ C_L * 1 * Real.exp (-t / 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC_L.le)
            (Real.exp_pos _).le
      _ ≤ C_L * (q ^ 2 * t ^ 2) * Real.exp (-t / 4) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hq2 ht2) hC_L.le)
            (Real.exp_pos _).le
      _ = C_L * q ^ 2 * t ^ 2 * Real.exp (-t / 4) := by ring
  have hWdw : ‖deriv (fun s ↦ fiberDelBar (WTransport η s) w) x‖ ≤
      A_dw * q * t * Real.exp (-t / 4) := by
    rw [deriv_fiberDelBar_WTransport_eq_of_ge_inv hη0 hx.1 w, hdθ, hθ]
    simp only [zero_mul, Complex.ofReal_zero, zero_add, Complex.ofReal_one, one_mul]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity [aParam_pos hη0] :
      0 ≤ 2 * aParam η * q * t)]
    calc 2 * aParam η * q * t * ‖deriv (fun r ↦ fiberDelBar (fiberPotential η r) w) t‖
        ≤ 2 * aParam η * q * t * (C_dw * η * Real.exp (-t / 4)) :=
          mul_le_mul_of_nonneg_left (hbd_dw η hη0 t ht1 w) (by positivity [aParam_pos hη0])
      _ = (2 * aParam η * η) * C_dw * q * t * Real.exp (-t / 4) := by ring
      _ ≤ Real.sqrt (2 * kappaTransport) * C_dw * q * t * Real.exp (-t / 4) := by gcongr
      _ = A_dw * q * t * Real.exp (-t / 4) := by ring
  have hWdw1 : ‖deriv (fun s ↦ fiberDelBar (WTransport η s) w) x‖ ≤
      A_dw * q ^ 2 * t ^ 2 * Real.exp (-t / 4) := by
    have hqt : q * t ≤ q ^ 2 * t ^ 2 := by
      have : q ≤ q ^ 2 := by nlinarith
      have : t ≤ t ^ 2 := by nlinarith
      nlinarith
    calc _ ≤ A_dw * (q * t) * Real.exp (-t / 4) := hWdw.trans_eq (by ring)
      _ ≤ A_dw * (q ^ 2 * t ^ 2) * Real.exp (-t / 4) := by gcongr
      _ = A_dw * q ^ 2 * t ^ 2 * Real.exp (-t / 4) := by ring
  have hWdw2 : ‖deriv (fun s ↦ fiberDelBar (WTransport η s) w) x‖ ^ 2 ≤
      A_dw ^ 2 * q ^ 2 * t ^ 2 * Real.exp (-t / 4) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hWdw 2
    calc _ ≤ (A_dw * q * t * Real.exp (-t / 4)) ^ 2 := hsq
      _ = A_dw ^ 2 * q ^ 2 * t ^ 2 * Real.exp (-t / 4) ^ 2 := by ring
      _ ≤ A_dw ^ 2 * q ^ 2 * t ^ 2 * Real.exp (-t / 4) := by gcongr
  have hden := one_sub_lt_one_add_fiberLaplacian_WTransport hη0 x w
  have hQ_neg := neg_QOp_le_of_one_sub_eta (lt_trans hη1 (by norm_num)) hden
  have hinv_eta : (1 - η)⁻¹ ≤ 10 / 9 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  have hfrac : (|fiberLaplacian (WTransport η x) w| +
        2 * ‖deriv (fun s ↦ fiberDelBar (WTransport η s) w) x‖ +
        ‖deriv (fun s ↦ fiberDelBar (WTransport η s) w) x‖ ^ 2) / (1 - η) ≤
      (C_L + 2 * A_dw + A_dw ^ 2) * (10 / 9) * q ^ 2 * t ^ 2 * Real.exp (-t / 4) := by
    rw [div_eq_mul_inv]
    calc _ ≤ (C_L * q ^ 2 * t ^ 2 * Real.exp (-t / 4) +
            2 * (A_dw * q ^ 2 * t ^ 2 * Real.exp (-t / 4)) +
            A_dw ^ 2 * q ^ 2 * t ^ 2 * Real.exp (-t / 4)) * (10 / 9) :=
          mul_le_mul (add_le_add (add_le_add hWL (mul_le_mul_of_nonneg_left hWdw1 zero_le_two))
            hWdw2) hinv_eta (inv_nonneg.mpr (by linarith)) (by positivity [kappaTransport_pos])
      _ = (C_L + 2 * A_dw + A_dw ^ 2) * (10 / 9) * q ^ 2 * t ^ 2 * Real.exp (-t / 4) := by ring
  dsimp only [K_tot]
  exact max_le (by linarith) (by positivity [kappaTransport_pos])

/-! ### 5. Region `[b_η, x_η^*]` Derivatives and Strict Positivity -/

private lemma eta_mul_log_inv_le_two_sqrt {η : ℝ} (hη0 : 0 < η) :
    η * Real.log (1 / η) ≤ 2 * Real.sqrt η := by
  let s := Real.sqrt (1 / η)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (one_div_pos.mpr hη0)
  have hs_sq : s ^ 2 = 1 / η := Real.sq_sqrt (one_div_pos.mpr hη0).le
  have hlog : Real.log (1 / η) = 2 * Real.log s := by
    rw [← hs_sq, Real.log_pow]; norm_num
  have hlog_le : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
  have hηs : η * s = Real.sqrt η := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, hs_sq, Real.sq_sqrt hη0.le]; field_simp
  calc η * Real.log (1 / η) = 2 * (η * Real.log s) := by rw [hlog]; ring
    _ ≤ 2 * (η * s) := by gcongr
    _ = 2 * Real.sqrt η := by rw [hηs]

private lemma deriv_and_QOp_bounds_on_Icc_bParam_xStar :
    ∃ K_wx > 0, ∃ K_Q > 0, ∀ η ∈ Set.Ioo (0 : ℝ) (1 / 10),
      ∀ x ∈ Set.Icc (bParam η) (xStarParam η), ∀ w : EllipticFiber,
        |deriv (fun s ↦ WTransport η s w) x| ≤
            K_wx * tTransport η x * Real.exp (-(tTransport η x) / 4) ∧
          |QOp (WTransport η) x w - muCoord x * (1 - muCoord x)| ≤
            K_Q * tTransport η x ^ 2 * Real.exp (-(tTransport η x) / 4) := by
  obtain ⟨M₁, hM₁, hbd₁⟩ := exists_bound_deriv_thetaCutoff'
  obtain ⟨M₂, hM₂, hbd₂⟩ := exists_bound_deriv_deriv_thetaCutoff'
  obtain ⟨C_F, hC_F, hbd_F⟩ := exists_abs_fiberPotential_le_exp
  obtain ⟨C_t, hC_t, hbd_t⟩ := exists_abs_deriv_fiberPotential_le_exp
  obtain ⟨C_tt, hC_tt, hbd_tt⟩ := exists_abs_deriv_deriv_fiberPotential_le_exp
  obtain ⟨C_w, hC_w, hbd_w⟩ := exists_norm_fiberDelBar_fiberPotential_le_exp
  obtain ⟨C_dw, hC_dw, hbd_dw⟩ := exists_norm_deriv_fiberDelBar_fiberPotential_le_exp
  obtain ⟨C_L, hC_L, hbd_L⟩ := exists_abs_fiberLaplacian_fiberPotential_le_exp
  let K_wx := M₁ * Real.sqrt (kappaTransport / 2) * C_F + Real.sqrt (2 * kappaTransport) * C_t
  let K_xx := M₂ * kappaTransport * C_F / 2 + 2 * kappaTransport * M₁ * C_t +
    3 * kappaTransport * C_t + 2 * kappaTransport * C_tt
  let K_dw := M₁ * Real.sqrt (kappaTransport / 2) * C_w + Real.sqrt (2 * kappaTransport) * C_dw
  let K_Q := K_xx + (C_L + 2 * K_dw + K_dw ^ 2) * (10 / 9)
  refine ⟨K_wx, by positivity [kappaTransport_pos], K_Q, by positivity [kappaTransport_pos],
    fun η ⟨hη0, hη1⟩ x hx w ↦ ?_⟩
  set t := tTransport η x
  set q := qTransport η x
  have hq0 : 0 ≤ q := qTransport_nonneg_of_le_xStar hη0 hη1 hx.2
  have hq1 : q ≤ 1 := qTransport_le_one_of_ge_bParam hη0 hη1 hx.1
  have ht_mem := tTransport_mem_Icc_of_mem_Icc_bParam_xStar hη0 hη1 hx
  have ht1 : 1 ≤ t := ht_mem.2.2
  have ht_le_t2 : t ≤ t ^ 2 := by nlinarith
  have h1_le_t2 : 1 ≤ t ^ 2 := by nlinarith
  have hx_inv : (aParam η)⁻¹ ≤ x := (inv_aParam_lt_bParam hη0 hη1).le.trans hx.1
  have hθ0 : 0 ≤ thetaCutoff q := thetaCutoff_nonneg q
  have hθ1 : thetaCutoff q ≤ 1 := thetaCutoff_le_one q
  have hdθ_bd : |deriv thetaCutoff q| ≤ M₁ := hbd₁ q
  have hddθ_bd : |deriv (deriv thetaCutoff) q| ≤ M₂ := hbd₂ q
  have hexp_le1 : Real.exp (-t / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_sq : Real.exp (-t / 4) ^ 2 ≤ Real.exp (-t / 4) := by
    nlinarith [Real.exp_pos (-t / 4)]
  have ha_η : aParam η * η ≤ Real.sqrt (kappaTransport / 2) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity [kappaTransport_pos]), mul_pow, sq_aParam hη0]
    have heq : kappaTransport / (2 * η) * η ^ 2 = kappaTransport / 2 * η := by field_simp
    rw [heq]; nlinarith [kappaTransport_pos]
  have h2a_η : 2 * aParam η * η ≤ Real.sqrt (2 * kappaTransport) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity [kappaTransport_pos]), mul_pow, mul_pow, sq_aParam hη0]
    have heq : 2 ^ 2 * (kappaTransport / (2 * η)) * η ^ 2 = 2 * kappaTransport * η := by
      field_simp
    rw [heq]; nlinarith [kappaTransport_pos]
  have hWx : |deriv (fun s ↦ WTransport η s w) x| ≤ K_wx * t * Real.exp (-t / 4) := by
    rw [deriv_WTransport_eq_of_ge_inv hη0 hx_inv w]
    refine (abs_add_le _ _).trans ?_
    have h1 : |deriv thetaCutoff q * -aParam η * fiberPotential η t w| ≤
        M₁ * Real.sqrt (kappaTransport / 2) * C_F * t * Real.exp (-t / 4) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (aParam_pos hη0)]
      calc _ ≤ M₁ * aParam η * (C_F * η * Real.exp (-t / 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hdθ_bd (aParam_pos hη0).le)
              (hbd_F η hη0 t ht1 w) (abs_nonneg _) (by positivity [aParam_pos hη0])
        _ = M₁ * (aParam η * η) * C_F * 1 * Real.exp (-t / 4) := by ring
        _ ≤ M₁ * Real.sqrt (kappaTransport / 2) * C_F * t * Real.exp (-t / 4) := by gcongr
    have h2 : |thetaCutoff q * (2 * aParam η * q * t * deriv (fun r ↦ fiberPotential η r w) t)| ≤
        Real.sqrt (2 * kappaTransport) * C_t * t * Real.exp (-t / 4) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hθ0, abs_two,
        abs_of_pos (aParam_pos hη0), abs_of_nonneg hq0, abs_of_nonneg (by linarith : 0 ≤ t)]
      calc _ ≤ 1 * (2 * aParam η * 1 * t * (C_t * η * Real.exp (-t / 4))) :=
            mul_le_mul hθ1 (mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hq1 (by positivity [aParam_pos hη0]))
              (by linarith)) (hbd_t η hη0 t ht1 w) (abs_nonneg _) (by positivity [aParam_pos hη0]))
              (by positivity [aParam_pos hη0]) zero_le_one
        _ = (2 * aParam η * η) * C_t * t * Real.exp (-t / 4) := by ring
        _ ≤ Real.sqrt (2 * kappaTransport) * C_t * t * Real.exp (-t / 4) := by gcongr
    dsimp only [K_wx]; linarith
  have hWxx : |deriv (fun s ↦ deriv (fun r ↦ WTransport η r w) s) x| ≤
      K_xx * t ^ 2 * Real.exp (-t / 4) := by
    rw [deriv_deriv_WTransport_eq_of_ge_inv hη0 hx_inv w]
    have h2aq : (2 * aParam η * q) ^ 2 ≤ 2 * kappaTransport / η := by
      rw [mul_pow, mul_pow, sq_aParam hη0]
      have hq2 : q ^ 2 ≤ 1 := by nlinarith
      calc 2 ^ 2 * (kappaTransport / (2 * η)) * q ^ 2 = (2 * kappaTransport / η) * q ^ 2 := by
            ring
        _ ≤ (2 * kappaTransport / η) * 1 :=
            mul_le_mul_of_nonneg_left hq2 (by positivity [kappaTransport_pos])
        _ = 2 * kappaTransport / η := by ring
    have h1 : |deriv (deriv thetaCutoff) q * aParam η ^ 2 * fiberPotential η t w| ≤
        M₂ * kappaTransport * C_F / 2 * t ^ 2 * Real.exp (-t / 4) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (aParam η)), sq_aParam hη0]
      calc _ ≤ M₂ * (kappaTransport / (2 * η)) * (C_F * η * Real.exp (-t / 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hddθ_bd (by positivity [kappaTransport_pos]))
              (hbd_F η hη0 t ht1 w) (abs_nonneg _) (by positivity [kappaTransport_pos])
        _ = (M₂ * kappaTransport * C_F / 2) * 1 * Real.exp (-t / 4) := by field_simp
        _ ≤ (M₂ * kappaTransport * C_F / 2) * t ^ 2 * Real.exp (-t / 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_t2
              (by positivity [kappaTransport_pos])) (Real.exp_pos _).le
    have h2 : |4 * aParam η ^ 2 * q * deriv thetaCutoff q * t *
          deriv (fun r ↦ fiberPotential η r w) t| ≤
        2 * kappaTransport * M₁ * C_t * t ^ 2 * Real.exp (-t / 4) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
        abs_of_nonneg (sq_nonneg (aParam η)), abs_of_nonneg hq0,
        abs_of_nonneg (by linarith : 0 ≤ t), sq_aParam hη0]
      calc _ ≤ 4 * (kappaTransport / (2 * η)) * 1 * M₁ * t * (C_t * η * Real.exp (-t / 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hq1
              (by positivity [kappaTransport_pos])) hdθ_bd (abs_nonneg _)
              (by positivity [kappaTransport_pos])) (by linarith))
              (hbd_t η hη0 t ht1 w) (abs_nonneg _) (by positivity [kappaTransport_pos])
        _ = (2 * kappaTransport * M₁ * C_t) * t * Real.exp (-t / 4) := by field_simp; ring
        _ ≤ (2 * kappaTransport * M₁ * C_t) * t ^ 2 * Real.exp (-t / 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le_t2
              (by positivity [kappaTransport_pos])) (Real.exp_pos _).le
    have h3 : |thetaCutoff q * ((-(kappaTransport / η) + (2 * aParam η * q) ^ 2) * t *
          deriv (fun r ↦ fiberPotential η r w) t + (2 * aParam η * q) ^ 2 * t ^ 2 *
          deriv (fun r ↦ deriv (fun u ↦ fiberPotential η u w) r) t)| ≤
        (3 * kappaTransport * C_t + 2 * kappaTransport * C_tt) * t ^ 2 * Real.exp (-t / 4) := by
      rw [abs_mul, abs_of_nonneg hθ0]
      refine (mul_le_of_le_one_left (abs_nonneg _) hθ1).trans ((abs_add_le _ _).trans ?_)
      have h3a : |(-(kappaTransport / η) + (2 * aParam η * q) ^ 2) * t *
            deriv (fun r ↦ fiberPotential η r w) t| ≤
          3 * kappaTransport * C_t * t ^ 2 * Real.exp (-t / 4) := by
        have hcoef : |-(kappaTransport / η) + (2 * aParam η * q) ^ 2| ≤ 3 * kappaTransport / η := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_of_nonneg (by positivity [kappaTransport_pos]),
            abs_of_nonneg (sq_nonneg _)]
          linarith [h2aq, show 3 * kappaTransport / η =
            kappaTransport / η + 2 * kappaTransport / η by ring]
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ t)]
        calc _ ≤ (3 * kappaTransport / η) * t * (C_t * η * Real.exp (-t / 4)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by linarith))
                (hbd_t η hη0 t ht1 w) (abs_nonneg _) (by positivity [kappaTransport_pos])
          _ = (3 * kappaTransport * C_t) * t * Real.exp (-t / 4) := by field_simp
          _ ≤ (3 * kappaTransport * C_t) * t ^ 2 * Real.exp (-t / 4) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le_t2
                (by positivity [kappaTransport_pos])) (Real.exp_pos _).le
      have h3b : |(2 * aParam η * q) ^ 2 * t ^ 2 *
            deriv (fun r ↦ deriv (fun u ↦ fiberPotential η u w) r) t| ≤
          2 * kappaTransport * C_tt * t ^ 2 * Real.exp (-t / 4) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        calc _ ≤ (2 * kappaTransport / η) * t ^ 2 * (C_tt * η * Real.exp (-t / 4)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h2aq (sq_nonneg t))
                (hbd_tt η hη0 t ht1 w) (abs_nonneg _) (by positivity [kappaTransport_pos])
          _ = 2 * kappaTransport * C_tt * t ^ 2 * Real.exp (-t / 4) := by field_simp
      linarith
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_sub _ _) h3).trans ?_
    dsimp only [K_xx]; linarith
  have hWL : |fiberLaplacian (WTransport η x) w| ≤ C_L * t ^ 2 * Real.exp (-t / 4) := by
    rw [fiberLaplacian_WTransport hη0 x w, abs_mul, abs_of_nonneg hθ0]
    calc _ ≤ 1 * (C_L * η * Real.exp (-t / 4)) :=
          mul_le_mul hθ1 (hbd_L η hη0 t ht1 w) (abs_nonneg _) zero_le_one
      _ ≤ 1 * (C_L * 1 * Real.exp (-t / 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hC_L.le) (Real.exp_pos _).le) zero_le_one
      _ ≤ C_L * t ^ 2 * Real.exp (-t / 4) := by
          have : C_L * 1 * Real.exp (-t / 4) ≤ C_L * t ^ 2 * Real.exp (-t / 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_t2 hC_L.le)
              (Real.exp_pos _).le
          linarith
  have hWdw : ‖deriv (fun s ↦ fiberDelBar (WTransport η s) w) x‖ ≤
      K_dw * t * Real.exp (-t / 4) := by
    rw [deriv_fiberDelBar_WTransport_eq_of_ge_inv hη0 hx_inv w]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖((deriv thetaCutoff q * -aParam η : ℝ) : ℂ) *
          fiberDelBar (fiberPotential η t) w‖ ≤
        M₁ * Real.sqrt (kappaTransport / 2) * C_w * t * Real.exp (-t / 4) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (aParam_pos hη0)]
      calc _ ≤ M₁ * aParam η * (C_w * η * Real.exp (-t / 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hdθ_bd (aParam_pos hη0).le)
              (hbd_w η hη0 t ht1 w) (norm_nonneg _) (by positivity [aParam_pos hη0])
        _ = M₁ * (aParam η * η) * C_w * 1 * Real.exp (-t / 4) := by ring
        _ ≤ M₁ * Real.sqrt (kappaTransport / 2) * C_w * t * Real.exp (-t / 4) := by gcongr
    have h2 : ‖(thetaCutoff q : ℂ) * ((2 * aParam η * q * t : ℝ) : ℂ) *
          deriv (fun r ↦ fiberDelBar (fiberPotential η r) w) t‖ ≤
        Real.sqrt (2 * kappaTransport) * C_dw * t * Real.exp (-t / 4) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hθ0,
        Real.norm_of_nonneg (by positivity [aParam_pos hη0] : 0 ≤ 2 * aParam η * q * t)]
      calc _ ≤ 1 * (2 * aParam η * 1 * t) * (C_dw * η * Real.exp (-t / 4)) :=
            mul_le_mul (mul_le_mul hθ1 (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hq1 (by positivity [aParam_pos hη0])) (by linarith))
              (by positivity [aParam_pos hη0]) zero_le_one)
              (hbd_dw η hη0 t ht1 w) (norm_nonneg _) (by positivity [aParam_pos hη0])
        _ = (2 * aParam η * η) * C_dw * t * Real.exp (-t / 4) := by ring
        _ ≤ Real.sqrt (2 * kappaTransport) * C_dw * t * Real.exp (-t / 4) := by gcongr
    dsimp only [K_dw]; linarith
  have hWdw1 : ‖deriv (fun s ↦ fiberDelBar (WTransport η s) w) x‖ ≤
      K_dw * t ^ 2 * Real.exp (-t / 4) := by
    calc _ ≤ K_dw * t * Real.exp (-t / 4) := hWdw
      _ ≤ K_dw * t ^ 2 * Real.exp (-t / 4) := by gcongr
  have hWdw2 : ‖deriv (fun s ↦ fiberDelBar (WTransport η s) w) x‖ ^ 2 ≤
      K_dw ^ 2 * t ^ 2 * Real.exp (-t / 4) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hWdw 2
    calc _ ≤ (K_dw * t * Real.exp (-t / 4)) ^ 2 := hsq
      _ = K_dw ^ 2 * t ^ 2 * Real.exp (-t / 4) ^ 2 := by ring
      _ ≤ K_dw ^ 2 * t ^ 2 * Real.exp (-t / 4) := by gcongr
  have hden := one_sub_lt_one_add_fiberLaplacian_WTransport hη0 x w
  have hQ_abs := abs_QOp_sub_mu_mul_one_sub_mu_le (V := WTransport η)
    (lt_trans hη1 (by norm_num)) hden
  have hinv_eta : (1 - η)⁻¹ ≤ 10 / 9 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  have hfrac : (|fiberLaplacian (WTransport η x) w| +
        2 * ‖deriv (fun s ↦ fiberDelBar (WTransport η s) w) x‖ +
        ‖deriv (fun s ↦ fiberDelBar (WTransport η s) w) x‖ ^ 2) / (1 - η) ≤
      (C_L + 2 * K_dw + K_dw ^ 2) * (10 / 9) * t ^ 2 * Real.exp (-t / 4) := by
    rw [div_eq_mul_inv]
    calc _ ≤ (C_L * t ^ 2 * Real.exp (-t / 4) +
            2 * (K_dw * t ^ 2 * Real.exp (-t / 4)) +
            K_dw ^ 2 * t ^ 2 * Real.exp (-t / 4)) * (10 / 9) :=
          mul_le_mul (add_le_add (add_le_add hWL (mul_le_mul_of_nonneg_left hWdw1 zero_le_two))
            hWdw2) hinv_eta (inv_nonneg.mpr (by linarith)) (by positivity [kappaTransport_pos])
      _ = (C_L + 2 * K_dw + K_dw ^ 2) * (10 / 9) * t ^ 2 * Real.exp (-t / 4) := by ring
  refine ⟨hWx, hQ_abs.trans (by dsimp only [K_Q]; linarith)⟩

/-- Strict positivity `0 < Q[W_η]` on `[b_η, x_η^*]` for all sufficiently small `η > 0`. -/
theorem exists_QOp_WTransport_pos_on_Icc_bParam_xStar :
    ∃ η₀ ∈ Set.Ioo (0 : ℝ) (1 / 10), ∀ η ∈ Set.Ioo 0 η₀,
      ∀ x ∈ Set.Icc (bParam η) (xStarParam η), ∀ w : EllipticFiber,
        0 < QOp (WTransport η) x w := by
  obtain ⟨_, _, K_Q, hK_Q, hbd⟩ := deriv_and_QOp_bounds_on_Icc_bParam_xStar
  let S_thr : ℝ := max (18432 / kappaTransport) (max (8 * K_Q * 120 ^ 5) 10)
  have hS_ge10 : 10 ≤ S_thr := le_trans (le_max_right _ _) (le_max_right _ _)
  have hS_pos : 0 < S_thr := by linarith
  refine ⟨1 / (S_thr ^ 2 + 1), ⟨by positivity, ?_⟩, fun η ⟨hη0, hη_ub⟩ x hx w ↦ ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hη1 : η < 1 / 10 := lt_trans hη_ub (by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have ht_mem := tTransport_mem_Icc_of_mem_Icc_bParam_xStar hη0 hη1 hx
  set t := tTransport η x
  let s := Real.sqrt (1 / η)
  have hs_sq : s ^ 2 = 1 / η := Real.sq_sqrt (one_div_pos.mpr hη0).le
  have hS_lt_inv : S_thr ^ 2 < 1 / η := by
    have hlt : S_thr ^ 2 + 1 < 1 / η := (lt_div_iff₀ hη0).mpr (by
      have := mul_lt_mul_of_pos_right hη_ub (by positivity : 0 < S_thr ^ 2 + 1)
      field_simp at this ⊢; linarith)
    linarith
  have hs_gt : S_thr < s := by
    by_contra hle; push Not at hle
    have : s ^ 2 ≤ S_thr ^ 2 := by nlinarith [Real.sqrt_nonneg (1 / η)]
    linarith
  have hs10 : 10 < s := lt_of_le_of_lt hS_ge10 hs_gt
  have hs_k : 18432 / kappaTransport < s := lt_of_le_of_lt (le_max_left _ _) hs_gt
  have hs_K : 8 * K_Q * 120 ^ 5 < s :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hs_gt
  have hlog_inv_le : Real.log (1 / η) ≤ 2 * s := by
    have hlog : Real.log (1 / η) = 2 * Real.log s := by
      rw [← hs_sq, Real.log_pow]; norm_num
    have hs_pos : 0 < s := by linarith
    have hlog_sub := Real.log_le_sub_one_of_pos hs_pos
    linarith
  have hq0_sq_le : qZeroParam η ^ 2 ≤ 4 * s ^ 5 := by
    rw [sq_qZeroParam hη0 hη1, log_inv_mul_epsParam_eq hη0]
    have hinv_η2 : (η ^ 2)⁻¹ = s ^ 4 := by
      have : (η⁻¹) ^ 2 = (s ^ 2) ^ 2 := by rw [← one_div, ← hs_sq]
      linarith [show (η ^ 2)⁻¹ = (η⁻¹) ^ 2 by ring, show (s ^ 2) ^ 2 = s ^ 4 by ring]
    have h1_le_s4 : 1 ≤ s ^ 4 := one_le_pow₀ (by linarith : 1 ≤ s)
    have hsum : 1 + (η ^ 2)⁻¹ ≤ 2 * s ^ 4 := by linarith
    calc (1 + (η ^ 2)⁻¹) * Real.log (1 / η) ≤ (2 * s ^ 4) * (2 * s) := by
          gcongr; rw [one_div, Real.log_inv, neg_nonneg]
          exact Real.log_nonpos hη0.le (by linarith : η ≤ 1)
      _ = 4 * s ^ 5 := by ring
  have hxStar_sq : xStarParam η ^ 2 ≤ 32 / kappaTransport * s ^ 3 := by
    have hq0 := ten_lt_qZeroParam hη0 hη1
    have hnum : (qZeroParam η + 1 / 2) ^ 2 ≤ 16 * s ^ 5 := by
      have h1 : (qZeroParam η + 1 / 2) ^ 2 ≤ 4 * qZeroParam η ^ 2 := by nlinarith
      linarith
    rw [xStarParam_def, div_pow, sq_aParam hη0,
      show kappaTransport / (2 * η) = kappaTransport * (1 / η) / 2 by ring, ← hs_sq]
    rw [div_le_iff₀ (by positivity [kappaTransport_pos])]
    calc (qZeroParam η + 1 / 2) ^ 2 ≤ 16 * s ^ 5 := hnum
      _ = 32 / kappaTransport * s ^ 3 * (kappaTransport * s ^ 2 / 2) := by
          have : kappaTransport ≠ 0 := kappaTransport_pos.ne'
          field_simp; ring
  have hs2_div3_lt_t : s ^ 2 / 3 < t := by
    have h3 : s ^ 2 / 3 < (Real.exp 1 * η)⁻¹ := by
      rw [inv_eq_one_div, div_lt_div_iff₀ (by norm_num) (mul_pos (Real.exp_pos 1) hη0),
        hs_sq, one_div]
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have hmul := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hη0)
      field_simp at hmul ⊢; linarith
    exact lt_of_lt_of_le h3 ht_mem.1
  have hxStar_lt_t8 : xStarParam η < t / 8 := by
    have ht8_sq : s ^ 4 / 576 < (t / 8) ^ 2 := by
      have h1 : s ^ 2 / 24 < t / 8 := by linarith
      have h2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
      linarith [show (s ^ 2 / 24) ^ 2 = s ^ 4 / 576 by ring]
    have hx_lt : xStarParam η ^ 2 < (t / 8) ^ 2 := by
      have h1 : 32 / kappaTransport * s ^ 3 < s ^ 4 / 576 := by
        have hk := mul_lt_mul_of_pos_left hs_k kappaTransport_pos
        rw [mul_div_cancel₀ _ kappaTransport_pos.ne'] at hk
        have hpos3 : 0 < s ^ 3 := by positivity
        have h2 : 18432 * s ^ 3 < kappaTransport * s * s ^ 3 :=
          mul_lt_mul_of_pos_right hk hpos3
        rw [show 32 / kappaTransport * s ^ 3 = (32 * s ^ 3) / kappaTransport by ring,
          div_lt_div_iff₀ kappaTransport_pos (by norm_num)]
        linarith
      linarith
    have hx_nn : 0 ≤ xStarParam η := by
      have := ten_lt_qZeroParam hη0 hη1; have := aParam_pos hη0
      rw [xStarParam_def]; positivity
    nlinarith [ht_mem.2.2]
  have hexp_t8 : Real.exp (-t / 8) ≤ 120 ^ 5 / s ^ 10 := by
    have ht40 : 0 ≤ t / 40 := by linarith [ht_mem.2.2]
    have hadd := Real.add_one_le_exp (t / 40)
    have hpow : (t / 40) ^ 5 ≤ Real.exp (t / 8) := by
      have h1 := pow_le_pow_left₀ ht40 (by linarith : t / 40 ≤ Real.exp (t / 40)) 5
      rwa [← Real.exp_nat_mul, show (5 : ℕ) * (t / 40) = t / 8 by push_cast; ring] at h1
    have ht_gt : s ^ 2 / 3 < t := hs2_div3_lt_t
    have h40_lt : s ^ 2 / 120 < t / 40 := by linarith
    have hpow_lo : (s ^ 2 / 120) ^ 5 ≤ Real.exp (t / 8) :=
      (pow_le_pow_left₀ (by positivity) h40_lt.le 5).trans hpow
    rw [show -t / 8 = -(t / 8) by ring, Real.exp_neg]
    exact (inv_anti₀ (by positivity) hpow_lo).trans_eq (by ring)
  have hQ_err_le : K_Q * t ^ 2 * Real.exp (-t / 4) ≤ 1 / 8 * Real.exp (-xStarParam η) := by
    have ht_s2 : t ≤ s ^ 2 := by rw [hs_sq, one_div]; exact ht_mem.2.1
    have ht2_s4 : t ^ 2 ≤ s ^ 4 :=
      (pow_le_pow_left₀ (by linarith [ht_mem.2.2]) ht_s2 2).trans_eq (by ring)
    have hexp_split : Real.exp (-t / 4) = Real.exp (-t / 8) * Real.exp (-t / 8) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_xStar : Real.exp (-t / 8) ≤ Real.exp (-xStarParam η) :=
      Real.exp_le_exp.mpr (by linarith)
    have hs_ge1 : 1 ≤ s ^ 5 := one_le_pow₀ (by linarith : 1 ≤ s)
    have hK_le : K_Q * t ^ 2 * Real.exp (-t / 8) ≤ 1 / 8 := by
      calc K_Q * t ^ 2 * Real.exp (-t / 8)
          ≤ K_Q * s ^ 4 * (120 ^ 5 / s ^ 10) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht2_s4 hK_Q.le) hexp_t8
              (Real.exp_pos _).le (by positivity)
        _ = (K_Q * 120 ^ 5) / s ^ 6 := by field_simp
        _ ≤ (K_Q * 120 ^ 5) / s := by
            have hs6 : s ≤ s ^ 6 := by
              calc s = s * 1 := (mul_one s).symm
                _ ≤ s * s ^ 5 := mul_le_mul_of_nonneg_left hs_ge1 (by linarith)
                _ = s ^ 6 := by ring
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hs6
        _ ≤ 1 / 8 := by
            rw [div_le_iff₀ (by positivity)]; linarith
    rw [hexp_split, ← mul_assoc]
    exact mul_le_mul hK_le hexp_xStar (Real.exp_pos _).le (by positivity)
  have hμ_lb : 1 / 4 * Real.exp (-xStarParam η) ≤ muCoord x * (1 - muCoord x) := by
    have hx0 : 0 ≤ x :=
      ((inv_pos.mpr (aParam_pos hη0)).trans (inv_aParam_lt_bParam hη0 hη1)).le.trans hx.1
    have hexp1 : 1 ≤ Real.exp x := Real.one_le_exp hx0
    have hden_le : (1 + Real.exp x) ^ 2 ≤ 4 * Real.exp x ^ 2 := by nlinarith
    have hmu_eq : muCoord x * (1 - muCoord x) = Real.exp x / (1 + Real.exp x) ^ 2 := by
      rw [muCoord_def]
      have : 0 < 1 + Real.exp x := by positivity
      field_simp; ring
    have hexp_neg : Real.exp (-xStarParam η) ≤ Real.exp (-x) :=
      Real.exp_le_exp.mpr (by linarith [hx.2])
    have hexp_eq : 1 / 4 * Real.exp (-x) = Real.exp x / (4 * Real.exp x ^ 2) := by
      rw [Real.exp_neg]; field_simp
    rw [hmu_eq]
    calc 1 / 4 * Real.exp (-xStarParam η) ≤ 1 / 4 * Real.exp (-x) := by gcongr
      _ = Real.exp x / (4 * Real.exp x ^ 2) := hexp_eq
      _ ≤ Real.exp x / (1 + Real.exp x) ^ 2 :=
          div_le_div_of_nonneg_left (Real.exp_pos x).le (by positivity) hden_le
  have hdiff := (hbd η ⟨hη0, hη1⟩ x hx w).2
  have hpos_x : 0 < 1 / 4 * Real.exp (-xStarParam η) := by positivity
  linarith [(abs_sub_le_iff.mp hdiff).2]

/-! ### 6. Uniform Negative Slope Bound `\eqref{eq:direct-negative-slope}` -/

/-- Uniform negative slope bound `\eqref{eq:direct-negative-slope}`: for any `ε > 0`,
`max (-∂_x W_η(x, w)) 0 ≤ ε` uniformly on `ℝ × EllipticFiber` for all small `η > 0`. -/
theorem exists_negPart_deriv_WTransport_le :
    ∀ ε > 0, ∃ η₀ ∈ Set.Ioo (0 : ℝ) (1 / 10), ∀ η ∈ Set.Ioo 0 η₀,
      ∀ x : ℝ, ∀ w : EllipticFiber, max (-(deriv (fun s ↦ WTransport η s w) x)) 0 ≤ ε := by
  intro ε hε
  obtain ⟨C_k, hC_k, hbd_k⟩ := exists_heatKernel_sub_one_le_exp
  obtain ⟨K_wx, hK_wx, _, _, hbd_b⟩ := deriv_and_QOp_bounds_on_Icc_bParam_xStar
  let thr1 := ε ^ 4 / (36 * kappaTransport ^ 2 + 1)
  let thr2 := ε ^ 4 / ((64 * C_k ^ 2 * kappaTransport) ^ 2 + 1)
  let thr3 := ε / (192 * K_wx + 1)
  refine ⟨min (1 / 20) (min thr1 (min thr2 thr3)),
    ⟨by positivity [kappaTransport_pos],
      lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩,
    fun η ⟨hη0, hη_ub⟩ x w ↦ ?_⟩
  have hη1 : η < 1 / 10 := lt_trans hη_ub (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  have hη_thr1 : η < thr1 := lt_of_lt_of_le hη_ub
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη_thr2 : η < thr2 := lt_of_lt_of_le hη_ub
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hη_thr3 : η < thr3 := lt_of_lt_of_le hη_ub
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [deriv_WTransport_eq_zero_of_nonpos hη0 hη1 hx0 w, neg_zero, max_self]; exact hε.le
  · rcases le_or_gt (xStarParam η) x with hx_star | hx_star
    · rw [deriv_WTransport_eq_zero_of_ge_xStar hη0 hη1 hx_star w, neg_zero, max_self]; exact hε.le
    · rcases le_or_gt x (bParam η) with hxb | hxb
      · rw [deriv_WTransport_eq_of_le_bParam hη0 hη1 hxb w]
        set t := tTransport η x
        set q := qTransport η x
        set σ := sigmaTransport η x
        have ht_pos : 0 < t := tTransport_pos hη0 x
        have hq1 : 1 ≤ q := qTransport_ge_one_of_le_bParam hη0 hη1 hxb
        have hσ_nn : 0 ≤ σ := by
          dsimp only [σ]; rw [sigmaTransport_def]
          exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (aParam_pos hη0).le)
            (by linarith)) (chiCutoff_nonneg _)
        have hσ_le : σ ≤ 2 * aParam η * q := by
          dsimp only [σ]; rw [sigmaTransport_def]
          exact mul_le_of_le_one_right (by positivity [aParam_pos hη0]) (chiCutoff_le_one _)
        have hη_sqrt : η ≤ Real.sqrt η := by
          refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
          rw [Real.sq_sqrt hη0.le]; nlinarith
        have hlog_η := eta_mul_log_inv_le_two_sqrt hη0
        rcases le_or_gt t 1 with ht1 | ht1
        · have hk_pos : 0 < heatKernel t w := heatKernel_pos ht_pos w
          have hneg_le : -(σ * η * t * (heatKernel t w - 1)) ≤ σ * η * t := by
            have : -(σ * η * t * (heatKernel t w - 1)) = σ * η * t * (1 - heatKernel t w) := by
              ring
            rw [this]
            exact mul_le_of_le_one_right (by positivity) (by linarith)
          have hq_sq : q ^ 2 = Real.log (1 / η) + Real.log (1 / t) := by
            rw [sq_qTransport_eq_log_inv_mul_tTransport hη0,
              show 1 / (η * t) = (1 / η) * (1 / t) by ring,
              Real.log_mul (one_div_pos.mpr hη0).ne' (one_div_pos.mpr ht_pos).ne']
          have hlog_t : t ^ 2 * Real.log (1 / t) ≤ 1 := by
            have h1 : Real.log (1 / t) ≤ 1 / t :=
              (Real.log_le_sub_one_of_pos (one_div_pos.mpr ht_pos)).trans (by linarith)
            calc t ^ 2 * Real.log (1 / t) ≤ t ^ 2 * (1 / t) := by gcongr
              _ = t := by field_simp
              _ ≤ 1 := ht1
          have hσ_sq : σ ^ 2 ≤ 2 * kappaTransport / η * q ^ 2 := by
            calc σ ^ 2 ≤ (2 * aParam η * q) ^ 2 := by nlinarith
              _ = 2 * kappaTransport / η * q ^ 2 := by
                  rw [mul_pow, mul_pow, sq_aParam hη0]; ring
          have hprod_sq : (σ * η * t) ^ 2 ≤ 6 * kappaTransport * Real.sqrt η := by
            have hηqt : η * q ^ 2 * t ^ 2 ≤ 3 * Real.sqrt η := by
              rw [hq_sq]
              calc η * (Real.log (1 / η) + Real.log (1 / t)) * t ^ 2
                  = (η * Real.log (1 / η)) * t ^ 2 + η * (t ^ 2 * Real.log (1 / t)) := by ring
                _ ≤ (2 * Real.sqrt η) * 1 + η * 1 :=
                    add_le_add
                      (mul_le_mul hlog_η (pow_le_one₀ ht_pos.le ht1) (sq_nonneg t) (by positivity))
                      (mul_le_mul_of_nonneg_left hlog_t hη0.le)
                _ ≤ 3 * Real.sqrt η := by linarith
            calc (σ * η * t) ^ 2 = σ ^ 2 * η ^ 2 * t ^ 2 := by ring
              _ ≤ (2 * kappaTransport / η * q ^ 2) * η ^ 2 * t ^ 2 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ_sq (sq_nonneg η))
                    (sq_nonneg t)
              _ = 2 * kappaTransport * (η * q ^ 2 * t ^ 2) := by field_simp
              _ ≤ 2 * kappaTransport * (3 * Real.sqrt η) :=
                  mul_le_mul_of_nonneg_left hηqt (by positivity [kappaTransport_pos])
              _ = 6 * kappaTransport * Real.sqrt η := by ring
          have hpow4 : (σ * η * t) ^ 4 < ε ^ 4 := by
            have h1 : (σ * η * t) ^ 4 ≤ (6 * kappaTransport) ^ 2 * η := by
              calc (σ * η * t) ^ 4 = ((σ * η * t) ^ 2) ^ 2 := by ring
                _ ≤ (6 * kappaTransport * Real.sqrt η) ^ 2 :=
                    pow_le_pow_left₀ (sq_nonneg _) hprod_sq 2
                _ = (6 * kappaTransport) ^ 2 * Real.sqrt η ^ 2 := by ring
                _ = (6 * kappaTransport) ^ 2 * η := by rw [Real.sq_sqrt hη0.le]
            have h2 : (6 * kappaTransport) ^ 2 * η < ε ^ 4 := by
              rw [lt_div_iff₀ (by positivity)] at hη_thr1; linarith
            linarith
          have hbd_ε : σ * η * t ≤ ε := by
            by_contra hlt; push Not at hlt
            have : ε ^ 4 < (σ * η * t) ^ 4 := pow_lt_pow_left₀ hlt hε.le (by norm_num)
            linarith
          exact max_le (hneg_le.trans hbd_ε) hε.le
        · have hq_sq : q ^ 2 ≤ Real.log (1 / η) :=
            sq_qTransport_le_log_inv_of_one_le_tTransport hη0 ht1.le
          have hk_bd : |heatKernel t w - 1| ≤ C_k * Real.exp (-t / 4) := hbd_k ht1.le w
          have hte : t * Real.exp (-t / 4) ≤ 4 := by
            have hadd := Real.add_one_le_exp (t / 4)
            have hexp := Real.exp_pos (t / 4)
            have hmul := mul_le_mul_of_nonneg_right (by linarith : t / 4 ≤ Real.exp (t / 4))
              (Real.exp_pos (-t / 4)).le
            have h1 : Real.exp (t / 4) * Real.exp (-t / 4) = 1 := by
              rw [← Real.exp_add, show t / 4 + -t / 4 = 0 by ring, Real.exp_zero]
            linarith
          have habs_sq : (σ * η * t * (heatKernel t w - 1)) ^ 2 ≤
              64 * C_k ^ 2 * kappaTransport * Real.sqrt η := by
            have h1 : |σ * η * t * (heatKernel t w - 1)| ≤
                4 * C_k * (2 * aParam η * q * η) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hσ_nn, abs_of_pos hη0,
                abs_of_pos ht_pos]
              have hq_nn : 0 ≤ q := by linarith
              calc σ * η * t * |heatKernel t w - 1|
                  ≤ (2 * aParam η * q) * η * t * (C_k * Real.exp (-t / 4)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ_le
                      hη0.le) ht_pos.le) hk_bd (abs_nonneg _) (by positivity [aParam_pos hη0])
                _ = (C_k * (2 * aParam η * q * η)) * (t * Real.exp (-t / 4)) := by ring
                _ ≤ (C_k * (2 * aParam η * q * η)) * 4 :=
                    mul_le_mul_of_nonneg_left hte (by positivity [aParam_pos hη0])
                _ = 4 * C_k * (2 * aParam η * q * η) := by ring
            have hsq : (σ * η * t * (heatKernel t w - 1)) ^ 2 ≤
                (4 * C_k * (2 * aParam η * q * η)) ^ 2 := by
              rw [← sq_abs (σ * η * t * (heatKernel t w - 1))]
              exact pow_le_pow_left₀ (abs_nonneg _) h1 2
            calc (σ * η * t * (heatKernel t w - 1)) ^ 2
                ≤ 16 * C_k ^ 2 * (4 * aParam η ^ 2 * q ^ 2 * η ^ 2) := hsq.trans_eq (by ring)
              _ = 16 * C_k ^ 2 * (2 * kappaTransport * (η * q ^ 2)) := by
                  rw [sq_aParam hη0]; field_simp; ring
              _ ≤ 16 * C_k ^ 2 * (2 * kappaTransport * (η * Real.log (1 / η))) := by
                  gcongr; positivity [kappaTransport_pos]
              _ ≤ 16 * C_k ^ 2 * (2 * kappaTransport * (2 * Real.sqrt η)) := by
                  gcongr; positivity [kappaTransport_pos]
              _ = 64 * C_k ^ 2 * kappaTransport * Real.sqrt η := by ring
          have hpow4 : (σ * η * t * (heatKernel t w - 1)) ^ 4 < ε ^ 4 := by
            have h1 : (σ * η * t * (heatKernel t w - 1)) ^ 4 ≤
                (64 * C_k ^ 2 * kappaTransport) ^ 2 * η := by
              calc (σ * η * t * (heatKernel t w - 1)) ^ 4
                  = ((σ * η * t * (heatKernel t w - 1)) ^ 2) ^ 2 := by ring
                _ ≤ (64 * C_k ^ 2 * kappaTransport * Real.sqrt η) ^ 2 :=
                    pow_le_pow_left₀ (sq_nonneg _) habs_sq 2
                _ = (64 * C_k ^ 2 * kappaTransport) ^ 2 * Real.sqrt η ^ 2 := by ring
                _ = (64 * C_k ^ 2 * kappaTransport) ^ 2 * η := by rw [Real.sq_sqrt hη0.le]
            have h2 : (64 * C_k ^ 2 * kappaTransport) ^ 2 * η < ε ^ 4 := by
              rw [lt_div_iff₀ (by positivity)] at hη_thr2; linarith
            linarith
          have hneg_lt : -(σ * η * t * (heatKernel t w - 1)) ≤ ε := by
            by_contra hlt; push Not at hlt
            have hneg_sq : ε ^ 4 < (-(σ * η * t * (heatKernel t w - 1))) ^ 4 :=
              pow_lt_pow_left₀ hlt hε.le (by norm_num)
            rw [show (-(σ * η * t * (heatKernel t w - 1))) ^ 4 =
              (σ * η * t * (heatKernel t w - 1)) ^ 4 by ring] at hneg_sq
            linarith
          exact max_le hneg_lt hε.le
      · have hx_mem : x ∈ Set.Icc (bParam η) (xStarParam η) := ⟨hxb.le, hx_star.le⟩
        have ht_mem := tTransport_mem_Icc_of_mem_Icc_bParam_xStar hη0 hη1 hx_mem
        set t := tTransport η x
        have hWx := (hbd_b η ⟨hη0, hη1⟩ x hx_mem w).1
        have hte1 : t * Real.exp (-t / 8) ≤ 8 := by
          have hadd := Real.add_one_le_exp (t / 8)
          have hmul := mul_le_mul_of_nonneg_right (by linarith : t / 8 ≤ Real.exp (t / 8))
            (Real.exp_pos (-t / 8)).le
          have h1 : Real.exp (t / 8) * Real.exp (-t / 8) = 1 := by
            rw [← Real.exp_add, show t / 8 + -t / 8 = 0 by ring, Real.exp_zero]
          linarith
        have he2 : Real.exp (-t / 8) ≤ 24 * η := by
          have h1 : Real.exp (-t / 8) ≤ 8 / t := by
            rw [le_div_iff₀ (by linarith [ht_mem.2.2])]; linarith
          have h2 : 8 / t ≤ 8 * (Real.exp 1 * η) := by
            rw [div_le_iff₀ (by linarith [ht_mem.2.2])]
            calc 8 ≤ 8 * (t * (Real.exp 1 * η)) := by
                  have := mul_le_mul_of_nonneg_right ht_mem.1 (by positivity : 0 ≤ Real.exp 1 * η)
                  rw [inv_mul_cancel₀ (by positivity)] at this
                  linarith
              _ = 8 * (Real.exp 1 * η) * t := by ring
          have h3 : 8 * (Real.exp 1 * η) ≤ 24 * η := by nlinarith [Real.exp_one_lt_three]
          linarith
        have hte_full : t * Real.exp (-t / 4) ≤ 192 * η := by
          have hsp : Real.exp (-t / 4) = Real.exp (-t / 8) * Real.exp (-t / 8) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hsp, ← mul_assoc]
          exact (mul_le_mul hte1 he2 (Real.exp_pos _).le (by norm_num)).trans_eq (by ring)
        have hWx_le : |deriv (fun s ↦ WTransport η s w) x| ≤ ε := by
          have hthr : 192 * K_wx * η < ε := by
            rw [lt_div_iff₀ (by positivity)] at hη_thr3; linarith
          calc |deriv (fun s ↦ WTransport η s w) x|
              ≤ K_wx * t * Real.exp (-t / 4) := hWx
            _ = K_wx * (t * Real.exp (-t / 4)) := by ring
            _ ≤ K_wx * (192 * η) := by gcongr
            _ = 192 * K_wx * η := by ring
            _ ≤ ε := hthr.le
        exact max_le ((neg_le_abs _).trans hWx_le) hε.le

end Papers.arxiv_2608_21053

end
