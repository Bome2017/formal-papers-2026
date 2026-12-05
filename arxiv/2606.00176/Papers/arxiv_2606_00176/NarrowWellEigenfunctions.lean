module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swagat S. Mishra, Edmund J. Copeland, Anne
   M. Green, "Eigenvalue formulation of Stochastic Inflation and application to large
   perturbation generating inflationary features", arXiv:2606.00176 (v3),
   https://arxiv.org/abs/2606.00176. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00176.NarrowWellSpectrum

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Narrow-Well Amplitudes and Eigenfunctions

Formalizes the narrow-well ($\alpha \ll 1$) amplitudes and linearized eigenfunctions of Section
4.3.1 and Appendix D.2 of `arXiv:2606.00176v3` (`SI_EigenTech_arXiv3.tex`):

1. **Narrow-well amplitudes** (`eq:CD_NW_An`): `cdAnNW` and $\mathcal{O}(\alpha^2)$ error bound
   `cdAn_sub_cdAnNW_abs_le`.
2. **Narrow-well eigenfunctions** (`eq:CD_diff_dom_eigen_fun_NW`,
   `eq:CD_diff_dom_eigen_fun_NW_final_reduced_alpha`): `cdPsiNWExp`, `cdPsiNW`, boundary and
   $\alpha = 0$ limits, and uniform $\mathcal{O}(\alpha^2)$ proximity to exact constant-drift
   eigenfunctions on $[0, 1]$.
-/

namespace Papers.arxiv_2606_00176

open MeasureTheory Set Filter

public section

private lemma exp_sub_linear_bounds {x : ℝ} (hx1 : x ≤ 1 / 2) :
    0 ≤ Real.exp x - (1 + x) ∧ Real.exp x - (1 + x) ≤ 2 * x ^ 2 := by
  have hlo : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hprod : (1 - x) * Real.exp x ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos x).le
    rwa [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero x)] at hmul
  exact ⟨sub_nonneg.mpr hlo, by nlinarith⟩

private lemma exp_le_two_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h1 : 1 / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2)).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)] at hm
    linarith
  exact (Real.exp_le_exp.mpr hx).trans h2

private lemma abs_sin_add_sub_linear_le {a y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |Real.sin (a + y) - (Real.sin a + y * Real.cos a)| ≤ y ^ 2 := by
  have hcos_lb : 1 - y ^ 2 / 2 ≤ Real.cos y := Real.one_sub_sq_div_two_le_cos
  have hcos_ub : Real.cos y ≤ 1 := Real.cos_le_one y
  have hsin_ub : Real.sin y ≤ y := Real.sin_le hy0
  have hsin_lb : y - y ^ 2 / 2 ≤ Real.sin y := by
    let f : ℝ → ℝ := fun t ↦ Real.sin t - (t - t ^ 2 / 2)
    have hf_ge : 0 ≤ f y := by
      have hd : ∀ t, HasDerivAt f (Real.cos t - 1 + t) t := fun t ↦
        ((Real.hasDerivAt_sin t).sub
          ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2))).congr_deriv
          (by simp only [id_eq]; ring)
      rcases eq_or_lt_of_le hy0 with rfl | hyp
      · simp [f]
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ Real.cos t - 1 + t) hyp
        (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ hd t)
      have hc1 : c ≤ 1 := hc.2.le.trans hy1
      have hdc : 0 ≤ Real.cos c - 1 + c := by
        have := Real.one_sub_sq_div_two_le_cos (x := c)
        nlinarith [hc.1]
      have hmul := mul_nonneg (hslope ▸ hdc) hy0
      rw [sub_zero, div_mul_cancel₀ _ hyp.ne'] at hmul
      simpa [f] using hmul
    dsimp [f] at hf_ge; linarith
  have hdiff : Real.sin (a + y) - (Real.sin a + y * Real.cos a) =
      Real.sin a * (Real.cos y - 1) + Real.cos a * (Real.sin y - y) := by
    rw [Real.sin_add]; ring
  rw [hdiff]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hc_abs : |Real.cos y - 1| ≤ y ^ 2 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs_abs : |Real.sin y - y| ≤ y ^ 2 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 := mul_le_mul (Real.abs_sin_le_one a) hc_abs (abs_nonneg _) zero_le_one
  have h2 := mul_le_mul (Real.abs_cos_le_one a) hs_abs (abs_nonneg _) zero_le_one
  linarith

/-! ### Narrow-Well Amplitudes and Eigenfunctions -/
section AmplitudesAndEigenfunctions

/-- Narrow-well amplitude $A_n^{\mathrm{NW}} = \sqrt{\frac{2}{w_0 \Delta\phi_{\mathrm{well}}}}
\left(1 - \frac{\alpha}{(2n+1)^2 \pi^2}\right)$ (`eq:CD_NW_An`). -/
noncomputable def cdAnNW (w0 deltaPhi alpha : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 / (w0 * deltaPhi)) * (1 - alpha / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2))

/-- Definitional equality for `cdAnNW`. -/
lemma cdAnNW_def (w0 deltaPhi alpha : ℝ) :
    cdAnNW w0 deltaPhi alpha = fun n : ℕ ↦
      Real.sqrt (2 / (w0 * deltaPhi)) * (1 - alpha / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) := by
  ext n; rw [cdAnNW]

/-- Pointwise evaluation of `cdAnNW`. -/
@[simp] lemma cdAnNW_apply (w0 deltaPhi alpha : ℝ) (n : ℕ) :
    cdAnNW w0 deltaPhi alpha n =
      Real.sqrt (2 / (w0 * deltaPhi)) * (1 - alpha / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) := by
  rw [cdAnNW]

/-- Reduction of `cdAnNW` to `driftFreeAn` at $\alpha = 0$. -/
lemma cdAnNW_alpha_zero (w0 deltaPhi : ℝ) (n : ℕ) :
    cdAnNW w0 deltaPhi 0 n = driftFreeAn w0 deltaPhi := by
  simp [cdAnNW_apply, driftFreeAn_apply]

/-- Unexpanded narrow-well eigenfunction (`eq:CD_diff_dom_eigen_fun_NW`). -/
noncomputable def cdPsiNWExp (w0 deltaPhi alpha : ℝ) (n : ℕ) (f : ℝ) : ℝ :=
  cdPsi (cdAnNW w0 deltaPhi alpha n) alpha (cdZNW alpha n) f

/-- Definitional equality for `cdPsiNWExp`. -/
lemma cdPsiNWExp_def (w0 deltaPhi alpha : ℝ) (n : ℕ) :
    cdPsiNWExp w0 deltaPhi alpha n =
      fun f ↦ cdPsi (cdAnNW w0 deltaPhi alpha n) alpha (cdZNW alpha n) f := by
  ext f; rw [cdPsiNWExp]

/-- Pointwise evaluation of `cdPsiNWExp`. -/
@[simp] lemma cdPsiNWExp_apply (w0 deltaPhi alpha : ℝ) (n : ℕ) (f : ℝ) :
    cdPsiNWExp w0 deltaPhi alpha n f =
      cdPsi (cdAnNW w0 deltaPhi alpha n) alpha (cdZNW alpha n) f := by
  rw [cdPsiNWExp]

/-- Displayed factored form of `cdPsiNWExp` (`eq:CD_diff_dom_eigen_fun_NW`). -/
theorem cdPsiNWExp_eq_mul (w0 deltaPhi alpha : ℝ) (n : ℕ) (f : ℝ) :
    cdPsiNWExp w0 deltaPhi alpha n f =
      cdAnNW w0 deltaPhi alpha n * Real.exp (alpha / 2 * f) * Real.sin
        ((2 * n + 1 : ℝ) * (Real.pi / 2) * (1 + 2 * alpha / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2))
          * f) := by
  rw [cdPsiNWExp_apply, cdPsi_apply, cdZNW_eq_mul]

/-- Linearized narrow-well eigenfunction $\Psi_n^{\mathrm{NW}}(f)$
(`eq:CD_diff_dom_eigen_fun_NW_final_reduced_alpha`). -/
noncomputable def cdPsiNW (w0 deltaPhi alpha : ℝ) (n : ℕ) (f : ℝ) : ℝ :=
  Real.sqrt (2 / (w0 * deltaPhi)) *
    (Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) + (alpha / 2) *
      ((f - 2 / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) *
          Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
        (2 * f / ((2 * n + 1 : ℝ) * Real.pi)) *
          Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * f)))

/-- Definitional equality for `cdPsiNW`. -/
lemma cdPsiNW_def (w0 deltaPhi alpha : ℝ) (n : ℕ) :
    cdPsiNW w0 deltaPhi alpha n = fun f ↦ Real.sqrt (2 / (w0 * deltaPhi)) *
      (Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) + (alpha / 2) *
        ((f - 2 / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) *
            Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
          (2 * f / ((2 * n + 1 : ℝ) * Real.pi)) *
            Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * f))) := by
  ext f; rw [cdPsiNW]

/-- Pointwise evaluation of `cdPsiNW`. -/
@[simp] lemma cdPsiNW_apply (w0 deltaPhi alpha : ℝ) (n : ℕ) (f : ℝ) :
    cdPsiNW w0 deltaPhi alpha n f = Real.sqrt (2 / (w0 * deltaPhi)) *
      (Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) + (alpha / 2) *
        ((f - 2 / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) *
            Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
          (2 * f / ((2 * n + 1 : ℝ) * Real.pi)) *
            Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * f))) := by
  rw [cdPsiNW]

/-- Absorbing boundary condition `cdPsiNW w0 deltaPhi alpha n 0 = 0`. -/
lemma cdPsiNW_zero (w0 deltaPhi alpha : ℝ) (n : ℕ) : cdPsiNW w0 deltaPhi alpha n 0 = 0 := by
  simp

/-- Reduction of `cdPsiNW` to `driftFreePsi` at $\alpha = 0$. -/
lemma cdPsiNW_alpha_zero (w0 deltaPhi : ℝ) (n : ℕ) (f : ℝ) :
    cdPsiNW w0 deltaPhi 0 n f = driftFreePsi w0 deltaPhi n f := by
  simp [cdPsiNW_apply, driftFreePsi_apply, driftFreeAn_apply]

private lemma amp_factor_sub_linear_abs_le {alpha : ℝ} (halpha : 0 < alpha) (hle : alpha ≤ 1)
    (n : ℕ) :
    |Real.sqrt ((alpha ^ 2 + 4 * cdZ alpha n ^ 2) / (alpha ^ 2 + 2 * alpha + 4 * cdZ alpha n ^ 2)) -
        (1 - alpha / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2))| ≤ 5 / 8 * alpha ^ 2 := by
  let Z := cdZ alpha n
  let P : ℝ := (2 * n + 1 : ℝ) * Real.pi
  let S : ℝ := alpha ^ 2 + 4 * Z ^ 2
  let u : ℝ := 2 * alpha / (S + 2 * alpha)
  let v : ℝ := alpha / P ^ 2
  have hP_ge2 : 2 ≤ P := Real.two_le_pi.trans (le_mul_of_one_le_left Real.pi_pos.le (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))
  have hP_pos : 0 < P := by positivity
  have hZ_gt : P / 2 < Z := by
    have := cdZ_eq_add_cdDelta alpha n
    have := (cdDelta_mem_Ioo halpha n).1
    dsimp [Z, P]; linarith
  have h4Z2 : P ^ 2 < 4 * Z ^ 2 := by nlinarith
  have hS_gt : P ^ 2 < S := by dsimp [S]; linarith [sq_nonneg alpha]
  have hP2_ge4 : 4 ≤ P ^ 2 := by nlinarith
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_le : u ≤ alpha / 2 := by
    dsimp [u]
    calc 2 * alpha / (S + 2 * alpha) ≤ 2 * alpha / 4 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = alpha / 2 := by ring
  have hquot : (alpha ^ 2 + 4 * Z ^ 2) / (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2) = 1 - u := by
    have hden : S + 2 * alpha ≠ 0 := by positivity
    dsimp [u, S]; field_simp [hden]; ring
  have hsqrt_err : |Real.sqrt (1 - u) - (1 - u / 2)| ≤ alpha ^ 2 / 8 := by
    have h1u : 0 ≤ 1 - u := by linarith
    have hsq_diff : (1 - u / 2) ^ 2 - Real.sqrt (1 - u) ^ 2 = u ^ 2 / 4 := by
      rw [Real.sq_sqrt h1u]; ring
    have hsum_pos : 1 / 2 ≤ (1 - u / 2) + Real.sqrt (1 - u) := by
      linarith [Real.sqrt_nonneg (1 - u)]
    have hdiff_nn : 0 ≤ (1 - u / 2) - Real.sqrt (1 - u) := by nlinarith
    have hdiff_le : (1 - u / 2) - Real.sqrt (1 - u) ≤ u ^ 2 / 2 := by nlinarith
    rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
    exact hdiff_le.trans (by nlinarith [pow_le_pow_left₀ hu_pos.le hu_le 2])
  have hlin_err : |v - u / 2| ≤ alpha ^ 2 / 2 := by
    have hd_lt : cdDelta alpha n < alpha / P := (cdDelta_lt_cdDeltaNW halpha n).2.trans_eq
      (cdDeltaNW_apply alpha n)
    have hd_pos : 0 < cdDelta alpha n := (cdDelta_mem_Ioo halpha n).1
    have hdiff_Z : 4 * Z ^ 2 - P ^ 2 = 4 * P * cdDelta alpha n + 4 * cdDelta alpha n ^ 2 := by
      have := cdZ_eq_add_cdDelta alpha n
      dsimp [Z, P]; rw [this]; ring
    have hnum_bnd : 0 < S + 2 * alpha - P ^ 2 ∧ S + 2 * alpha - P ^ 2 ≤ 8 * alpha := by
      refine ⟨by linarith, ?_⟩
      have hPd : P * cdDelta alpha n ≤ alpha := by
        have := mul_le_mul_of_nonneg_left hd_lt.le hP_pos.le
        rwa [mul_div_cancel₀ _ hP_pos.ne'] at this
      have hd2 : cdDelta alpha n ^ 2 ≤ alpha ^ 2 / P ^ 2 := by
        rw [← div_pow]; exact pow_le_pow_left₀ hd_pos.le hd_lt.le 2
      have h4d2 : 4 * cdDelta alpha n ^ 2 ≤ alpha := by
        have ha2 : alpha ^ 2 ≤ alpha := by nlinarith
        have hP4 : 4 * (alpha ^ 2 / P ^ 2) ≤ alpha ^ 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < P ^ 2)]
          nlinarith [sq_nonneg alpha]
        linarith
      have ha2 : alpha ^ 2 ≤ alpha := by nlinarith
      dsimp [S]; linarith
    have heq_vu : v - u / 2 = alpha * (S + 2 * alpha - P ^ 2) / (P ^ 2 * (S + 2 * alpha)) := by
      have hden : S + 2 * alpha ≠ 0 := by positivity
      have hP2_ne : P ^ 2 ≠ 0 := by positivity
      have hhalf : 2 * alpha / (S + 2 * alpha) / 2 = alpha / (S + 2 * alpha) := by ring
      dsimp [v, u]
      rw [hhalf, div_sub_div _ _ hP2_ne hden]
      congr 1; ring
    have hden_ge : 16 ≤ P ^ 2 * (S + 2 * alpha) := by nlinarith
    have hpos_vu : 0 ≤ v - u / 2 := by
      rw [heq_vu]; exact div_nonneg (mul_nonneg halpha.le hnum_bnd.1.le) (by positivity)
    rw [abs_of_nonneg hpos_vu, heq_vu]
    calc alpha * (S + 2 * alpha - P ^ 2) / (P ^ 2 * (S + 2 * alpha))
        ≤ alpha * (8 * alpha) / 16 := div_le_div₀ (by positivity) (by nlinarith)
          (by positivity) hden_ge
      _ = alpha ^ 2 / 2 := by ring
  rw [hquot, show (2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2 = P ^ 2 by dsimp [P]; ring]
  calc |Real.sqrt (1 - u) - (1 - v)|
      = |(Real.sqrt (1 - u) - (1 - u / 2)) + (v - u / 2)| := by ring_nf
    _ ≤ |Real.sqrt (1 - u) - (1 - u / 2)| + |v - u / 2| := abs_add_le _ _
    _ ≤ alpha ^ 2 / 8 + alpha ^ 2 / 2 := add_le_add hsqrt_err hlin_err
    _ = 5 / 8 * alpha ^ 2 := by ring

/-- Quadratic error bound $|A_n - A_n^{\mathrm{NW}}| \le
\sqrt{\frac{2}{w_0\Delta\phi_{\mathrm{well}}}} \alpha^2$ for $0 < \alpha \le 1$ (`eq:CD_NW_An`). -/
theorem cdAn_sub_cdAnNW_abs_le (w0 deltaPhi : ℝ) {alpha : ℝ} (halpha : 0 < alpha)
    (hle : alpha ≤ 1) (n : ℕ) :
    |cdAn w0 deltaPhi alpha (cdZ alpha n) - cdAnNW w0 deltaPhi alpha n| ≤
      Real.sqrt (2 / (w0 * deltaPhi)) * alpha ^ 2 := by
  rw [cdAn_apply, cdAnNW_apply]
  rcases le_or_gt (2 / (w0 * deltaPhi)) 0 with hle0 | hgt0
  · have hnum : 0 ≤ (alpha ^ 2 + 4 * cdZ alpha n ^ 2) /
        (alpha ^ 2 + 2 * alpha + 4 * cdZ alpha n ^ 2) := by positivity
    rw [Real.sqrt_eq_zero_of_nonpos hle0, Real.sqrt_eq_zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg hle0 hnum), zero_mul, sub_zero, abs_zero, zero_mul]
  · rw [Real.sqrt_mul hgt0.le, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      ((amp_factor_sub_linear_abs_le halpha hle n).trans (by nlinarith [sq_nonneg alpha]))
      (Real.sqrt_nonneg _)

/-- Quadratic error bound between `cdPsiNWExp` (`eq:CD_diff_dom_eigen_fun_NW`) and `cdPsiNW`
(`eq:CD_diff_dom_eigen_fun_NW_final_reduced_alpha`) on $f \in [0, 1]$ for $0 < \alpha \le 1$. -/
theorem cdPsiNWExp_sub_cdPsiNW_abs_le (w0 deltaPhi : ℝ) {alpha : ℝ} (halpha : 0 < alpha)
    (hle : alpha ≤ 1) (n : ℕ) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    |cdPsiNWExp w0 deltaPhi alpha n f - cdPsiNW w0 deltaPhi alpha n f| ≤
      Real.sqrt (2 / (w0 * deltaPhi)) * alpha ^ 2 := by
  let P : ℝ := (2 * n + 1 : ℝ) * Real.pi
  let K : ℝ := (2 * n + 1 : ℝ) * (Real.pi / 2)
  have hP_ge3 : 3 ≤ P := Real.pi_gt_three.le.trans (le_mul_of_one_le_left Real.pi_pos.le (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))
  have hP_pos : 0 < P := by positivity
  have hf0 : 0 ≤ f := hf.1
  have hf1 : f ≤ 1 := hf.2
  let a0 := 1 - alpha / P ^ 2
  let E2 := Real.exp (alpha / 2 * f)
  let L2 := 1 + alpha / 2 * f
  let E3 := Real.sin (cdZNW alpha n * f)
  let L3 := Real.sin (K * f) + (alpha * f / P) * Real.cos (K * f)
  have ha0_abs : |a0| ≤ 1 := by
    have : 0 ≤ alpha / P ^ 2 := div_nonneg halpha.le (sq_nonneg P)
    have : alpha / P ^ 2 ≤ 1 / 9 :=
      (div_le_div_of_nonneg_right hle (sq_nonneg P)).trans
        (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hexp_err : |E2 - L2| ≤ alpha ^ 2 / 2 := by
    have hb := exp_sub_linear_bounds (by nlinarith : alpha / 2 * f ≤ 1 / 2)
    have hf2 : f ^ 2 ≤ 1 := by nlinarith
    rw [abs_of_nonneg hb.1]
    exact hb.2.trans (by nlinarith [sq_nonneg alpha])
  have hL2_abs : |L2| ≤ 3 / 2 := by
    have hL2_lo : 0 ≤ L2 := by dsimp [L2]; positivity
    have hL2_hi : L2 ≤ 3 / 2 := by dsimp [L2]; nlinarith
    exact abs_le.mpr ⟨by linarith, hL2_hi⟩
  have hsin_err : |E3 - L3| ≤ alpha ^ 2 / 9 := by
    have hZ_arg : cdZNW alpha n * f = K * f + alpha * f / P := by
      dsimp [K, P]; rw [cdZNW_apply, cdDeltaNW_apply]; field_simp [hP_pos.ne']
    have hy0 : 0 ≤ alpha * f / P := div_nonneg (mul_nonneg halpha.le hf0) hP_pos.le
    have hy1 : alpha * f / P ≤ 1 :=
      div_le_one_of_le₀ (by nlinarith) hP_pos.le
    have hle_sin := abs_sin_add_sub_linear_le (a := K * f) hy0 hy1
    rw [← hZ_arg] at hle_sin
    have hsq : (alpha * f / P) ^ 2 ≤ alpha ^ 2 / 9 := by
      have : alpha * f ≤ alpha := by nlinarith
      have hdiv : alpha * f / P ≤ alpha / 3 :=
        (div_le_div_of_nonneg_right this hP_pos.le).trans
          (div_le_div_of_nonneg_left halpha.le zero_lt_three hP_ge3)
      have : (alpha * f / P) ^ 2 ≤ (alpha / 3) ^ 2 := pow_le_pow_left₀ hy0 hdiv 2
      linarith
    exact hle_sin.trans hsq
  have hlin_diff : |a0 * L2 * L3 - (Real.sin (K * f) + (alpha / 2) *
      ((f - 2 / P ^ 2) * Real.sin (K * f) + (2 * f / P) * Real.cos (K * f)))| ≤
      5 / 18 * alpha ^ 2 := by
    have hid : a0 * L2 * L3 - (Real.sin (K * f) + (alpha / 2) *
        ((f - 2 / P ^ 2) * Real.sin (K * f) + (2 * f / P) * Real.cos (K * f))) =
        alpha ^ 2 * (-(f / (2 * P ^ 2)) * Real.sin (K * f) +
          (f / (2 * P) * (f - 2 / P ^ 2 - alpha * f / P ^ 2)) * Real.cos (K * f)) := by
      dsimp [a0, L2, L3]; field_simp [hP_pos.ne']; ring
    rw [hid, abs_mul, abs_of_nonneg (sq_nonneg alpha)]
    have hb1 : |-(f / (2 * P ^ 2)) * Real.sin (K * f)| ≤ 1 / 18 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hf0 (by positivity))]
      have hdiv : f / (2 * P ^ 2) ≤ 1 / (2 * 9) :=
        (div_le_div_of_nonneg_right hf1 (by positivity)).trans
          (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
      calc (f / (2 * P ^ 2)) * |Real.sin (K * f)|
          ≤ (1 / (2 * 9)) * 1 :=
            mul_le_mul hdiv (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
        _ = 1 / 18 := by norm_num
    have hb2 : |(f / (2 * P) * (f - 2 / P ^ 2 - alpha * f / P ^ 2)) * Real.cos (K * f)| ≤
        1 / 6 := by
      rw [abs_mul]
      have hfac1 : |f / (2 * P)| ≤ 1 / 6 := by
        rw [abs_of_nonneg (div_nonneg hf0 (by positivity))]
        exact (div_le_div_of_nonneg_right hf1 (by positivity)).trans
          (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
      have hfac2 : |f - 2 / P ^ 2 - alpha * f / P ^ 2| ≤ 1 := by
        have hp2 : 2 / P ^ 2 ≤ 2 / 9 :=
          div_le_div_of_nonneg_left zero_le_two (by positivity) (by nlinarith)
        have hp4 : alpha * f / P ^ 2 ≤ 1 / 9 :=
          (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg P)).trans
            (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
        have hp1 : 0 ≤ 2 / P ^ 2 := div_nonneg zero_le_two (sq_nonneg P)
        have hp3 : 0 ≤ alpha * f / P ^ 2 := div_nonneg (mul_nonneg halpha.le hf0) (sq_nonneg P)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc |f / (2 * P) * (f - 2 / P ^ 2 - alpha * f / P ^ 2)| * |Real.cos (K * f)|
          ≤ (|f / (2 * P)| * |f - 2 / P ^ 2 - alpha * f / P ^ 2|) * 1 := by
            rw [abs_mul]; gcongr; exact Real.abs_cos_le_one _
        _ ≤ (1 / 6 * 1) * 1 := by gcongr
        _ = 1 / 6 := by norm_num
    have htri := (abs_add_le _ _).trans (add_le_add hb1 hb2)
    nlinarith [sq_nonneg alpha]
  have hprod_diff : |a0 * E2 * E3 - a0 * L2 * L3| ≤ 2 / 3 * alpha ^ 2 := by
    have hid : a0 * E2 * E3 - a0 * L2 * L3 = a0 * ((E2 - L2) * E3 + L2 * (E3 - L3)) := by ring
    rw [hid, abs_mul]
    have hE3 : |E3| ≤ 1 := Real.abs_sin_le_one _
    have ht1 : |(E2 - L2) * E3| ≤ alpha ^ 2 / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg (E2 - L2), abs_nonneg E3]
    have ht2 : |L2 * (E3 - L3)| ≤ 1 / 6 * alpha ^ 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg L2, abs_nonneg (E3 - L3)]
    have ht : |(E2 - L2) * E3 + L2 * (E3 - L3)| ≤ 2 / 3 * alpha ^ 2 :=
      (abs_add_le _ _).trans (by linarith)
    calc |a0| * |(E2 - L2) * E3 + L2 * (E3 - L3)|
        ≤ 1 * (2 / 3 * alpha ^ 2) := mul_le_mul ha0_abs ht (abs_nonneg _) zero_le_one
      _ = 2 / 3 * alpha ^ 2 := one_mul _
  have htot : |a0 * E2 * E3 - (Real.sin (K * f) + (alpha / 2) *
      ((f - 2 / P ^ 2) * Real.sin (K * f) + (2 * f / P) * Real.cos (K * f)))| ≤ alpha ^ 2 := by
    calc _ ≤ |a0 * E2 * E3 - a0 * L2 * L3| + |a0 * L2 * L3 - _| := by
          rw [← sub_add_sub_cancel _ (a0 * L2 * L3)]; exact abs_add_le _ _
      _ ≤ 2 / 3 * alpha ^ 2 + 5 / 18 * alpha ^ 2 := add_le_add hprod_diff hlin_diff
      _ ≤ alpha ^ 2 := by nlinarith [sq_nonneg alpha]
  rw [cdPsiNWExp_apply, cdPsi_apply, cdAnNW_apply, cdPsiNW_apply]
  have hL : Real.sqrt (2 / (w0 * deltaPhi)) * (1 - alpha / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) *
      Real.exp (alpha / 2 * f) * Real.sin (cdZNW alpha n * f) =
      Real.sqrt (2 / (w0 * deltaPhi)) * (a0 * E2 * E3) := by
    dsimp [a0, E2, E3, P]; ring
  rw [hL, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hPsq : ((2 * n + 1 : ℝ) * Real.pi) ^ 2 = (2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2 := by ring
  have htot' : |a0 * E2 * E3 - (Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) + (alpha / 2) *
      ((f - 2 / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) *
          Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
        (2 * f / ((2 * n + 1 : ℝ) * Real.pi)) *
          Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * f)))| ≤ alpha ^ 2 := by
    simpa only [P, K, hPsq] using htot
  exact mul_le_mul_of_nonneg_left htot' (Real.sqrt_nonneg _)

/-- Quadratic error bound between the exact eigenfunction and `cdPsiNWExp`
(`eq:CD_diff_dom_eigen_fun_NW`) on $f \in [0, 1]$ for $0 < \alpha \le 1$. -/
theorem cdPsi_sub_cdPsiNWExp_abs_le (w0 deltaPhi : ℝ) {alpha : ℝ} (halpha : 0 < alpha)
    (hle : alpha ≤ 1) (n : ℕ) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    |cdPsi (cdAn w0 deltaPhi alpha (cdZ alpha n)) alpha (cdZ alpha n) f -
        cdPsiNWExp w0 deltaPhi alpha n f| ≤
      2 * Real.sqrt (2 / (w0 * deltaPhi)) * alpha ^ 2 := by
  let A := cdAn w0 deltaPhi alpha (cdZ alpha n)
  let A0 := cdAnNW w0 deltaPhi alpha n
  let Z := cdZ alpha n
  let Z0 := cdZNW alpha n
  let R0 := Real.sqrt (2 / (w0 * deltaPhi))
  have hf0 : 0 ≤ f := hf.1
  have hf1 : f ≤ 1 := hf.2
  have hA_err : |A - A0| ≤ 5 / 8 * R0 * alpha ^ 2 := by
    dsimp [A, A0, R0]
    rw [cdAn_apply, cdAnNW_apply]
    rcases le_or_gt (2 / (w0 * deltaPhi)) 0 with hle0 | hgt0
    · have hnum : 0 ≤ (alpha ^ 2 + 4 * cdZ alpha n ^ 2) /
          (alpha ^ 2 + 2 * alpha + 4 * cdZ alpha n ^ 2) := by positivity
      rw [Real.sqrt_eq_zero_of_nonpos hle0, Real.sqrt_eq_zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg hle0 hnum), zero_mul, sub_zero, abs_zero]
      positivity
    · rw [Real.sqrt_mul hgt0.le, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (amp_factor_sub_linear_abs_le halpha hle n)
        (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hA0_abs : |A0| ≤ R0 := by
    rw [show A0 = R0 * (1 - alpha / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) from
      cdAnNW_apply w0 deltaPhi alpha n, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hP_ge3 : 3 ≤ (2 * n + 1 : ℝ) * Real.pi :=
      Real.pi_gt_three.le.trans (le_mul_of_one_le_left Real.pi_pos.le (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))
    have hdiv1 : 0 ≤ alpha / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2) := by positivity
    have hdiv2 : alpha / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (hle.trans (by nlinarith)) (by positivity)
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hexp_le : Real.exp (alpha / 2 * f) ≤ 2 :=
    exp_le_two_of_le_half (by nlinarith)
  have hZ_err : |Z - Z0| ≤ 2 * alpha ^ 2 / 9 := by
    have hsmall : cdDeltaNW alpha n ≤ 1 :=
      cdDeltaNW_le_one_of_le_pi (hle.trans (Real.pi_gt_three.le.trans' (by norm_num))) n
    have hZ0 := cdZ_sub_cdZNW_abs_le halpha n hsmall
    have hd0_sq : cdDeltaNW alpha n ^ 2 ≤ alpha ^ 2 / 9 := by
      rw [cdDeltaNW_apply, div_pow]
      have hP2 : 9 ≤ ((2 * n + 1 : ℝ) * Real.pi) ^ 2 := by
        have h1 : (1 : ℝ) ≤ 2 * n + 1 := by
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        have h3 : 3 ≤ (2 * n + 1 : ℝ) * Real.pi :=
          Real.pi_gt_three.le.trans (le_mul_of_one_le_left Real.pi_pos.le h1)
        nlinarith
      exact div_le_div_of_nonneg_left (sq_nonneg alpha) (by norm_num) hP2
    exact hZ0.trans (by linarith)
  have hsin_err : |Real.sin (Z * f) - Real.sin (Z0 * f)| ≤ 2 / 9 * alpha ^ 2 := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [← sub_mul, abs_mul, abs_of_nonneg hf0]
    exact (mul_le_mul_of_nonneg_left hf1 (abs_nonneg _)).trans (by linarith)
  rw [cdPsiNWExp_apply, cdPsi_apply, cdPsi_apply]
  have hid : A * Real.exp (alpha / 2 * f) * Real.sin (Z * f) -
      A0 * Real.exp (alpha / 2 * f) * Real.sin (Z0 * f) =
      Real.exp (alpha / 2 * f) * ((A - A0) * Real.sin (Z * f) +
        A0 * (Real.sin (Z * f) - Real.sin (Z0 * f))) := by ring
  rw [hid, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |(A - A0) * Real.sin (Z * f)| ≤ 5 / 8 * R0 * alpha ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hA_err (Real.abs_sin_le_one _) (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  have h2 : |A0 * (Real.sin (Z * f) - Real.sin (Z0 * f))| ≤ 2 / 9 * R0 * alpha ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hA0_abs hsin_err (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hsum : |(A - A0) * Real.sin (Z * f) + A0 * (Real.sin (Z * f) - Real.sin (Z0 * f))| ≤
      61 / 72 * (R0 * alpha ^ 2) := by
    have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
    linarith
  have htot := mul_le_mul hexp_le hsum (abs_nonneg _) zero_le_two
  have hR0a : 0 ≤ R0 * alpha ^ 2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg alpha)
  exact htot.trans (by linarith)

/-- Uniform $\mathcal{O}(\alpha^2)$ proximity between exact constant-drift eigenfunctions and the
linearized narrow-well approximation `cdPsiNW` (`eq:CD_diff_dom_eigen_fun_NW_final_reduced_alpha`)
on $f \in [0, 1]$ for $0 < \alpha \le 1$. -/
theorem cdPsi_sub_cdPsiNW_abs_le (w0 deltaPhi : ℝ) {alpha : ℝ} (halpha : 0 < alpha)
    (hle : alpha ≤ 1) (n : ℕ) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    |cdPsi (cdAn w0 deltaPhi alpha (cdZ alpha n)) alpha (cdZ alpha n) f -
        cdPsiNW w0 deltaPhi alpha n f| ≤
      4 * Real.sqrt (2 / (w0 * deltaPhi)) * alpha ^ 2 := by
  have h1 := cdPsi_sub_cdPsiNWExp_abs_le w0 deltaPhi halpha hle n hf
  have h2 := cdPsiNWExp_sub_cdPsiNW_abs_le w0 deltaPhi halpha hle n hf
  have htri : |cdPsi (cdAn w0 deltaPhi alpha (cdZ alpha n)) alpha (cdZ alpha n) f -
      cdPsiNW w0 deltaPhi alpha n f| ≤
      |cdPsi (cdAn w0 deltaPhi alpha (cdZ alpha n)) alpha (cdZ alpha n) f -
        cdPsiNWExp w0 deltaPhi alpha n f| +
      |cdPsiNWExp w0 deltaPhi alpha n f - cdPsiNW w0 deltaPhi alpha n f| := by
    rw [← sub_add_sub_cancel _ (cdPsiNWExp w0 deltaPhi alpha n f)]
    exact abs_add_le _ _
  linarith [mul_nonneg (Real.sqrt_nonneg (2 / (w0 * deltaPhi))) (sq_nonneg alpha)]

end AmplitudesAndEigenfunctions

end

end Papers.arxiv_2606_00176
