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

public import Papers.arxiv_2606_00176.ConstantDriftSpectrum
public import Papers.arxiv_2606_00176.DriftFreeDiffusion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Narrow-Well Constant-Drift Phase Shift, Wavenumbers, and Eigenvalues

Formalizes the narrow-well ($\alpha \ll 1$) phase-shift and eigenvalue expansion of Section 4.3.1
of `arXiv:2606.00176v3` (`SI_EigenTech_arXiv3.tex`):

1. **Phase shift and wavenumber** (`eq:CD_diff_dom_varepsilon_NW`, `eq:CD_NW_deltan_final`,
   `eq:epsilon_Z_NW`): `cdDelta`, `cdDeltaNW`, `cdXiNW`, `cdZNW`, transcendental equation,
   monotonicity, and $\mathcal{O}(\alpha^2)$ and $\mathcal{O}(\alpha^2 / (2n+1)^3)$ error bounds.
2. **Quantized eigenvalues** (`eq:CD_diff_dom_NW_Lambda_n`): `cdLambdaNW` and uniform
   $\mathcal{O}(\alpha^2 / \varepsilon)$ proximity to `cdLambda`.
-/

namespace Papers.arxiv_2606_00176

open MeasureTheory Set Filter

public section

private lemma self_lt_tan_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    x < Real.tan x := by
  let g : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hgd : ∀ t, HasDerivAt g (t * Real.sin t) t := fun t ↦
    ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).congr_deriv
      (by simp only [id_eq]; ring)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ t * Real.sin t) hx0
    (fun t _ ↦ (hgd t).continuousAt.continuousWithinAt) (fun t _ ↦ hgd t)
  have hsin_c : 0 < Real.sin c :=
    Real.sin_pos_of_pos_of_lt_pi hc.1 (lt_trans hc.2 (lt_trans hxpi (half_lt_self Real.pi_pos)))
  have hmul : 0 < (g x - g 0) / (x - 0) * x :=
    mul_pos (hslope ▸ mul_pos hc.1 hsin_c) hx0
  rw [sub_zero, div_mul_cancel₀ _ hx0.ne'] at hmul
  have hg0 : g 0 = 0 := by simp [g]
  have hcos_x : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr Real.pi_div_two_pos) hx0, hxpi⟩
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos_x]
  dsimp [g] at hmul hg0; linarith

private lemma tan_sub_self_le_cube {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.tan x - x ≤ x ^ 3 := by
  have hcos_ge : (1 / 2 : ℝ) ≤ 1 - x ^ 2 / 2 := by nlinarith
  have hcos_lb : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hcos_pos : 0 < Real.cos x := by linarith
  have hsin_le : Real.sin x ≤ x := Real.sin_le hx0
  have hnum : Real.sin x - x * Real.cos x ≤ Real.cos x * x ^ 3 := by
    have hx3 : 0 ≤ x ^ 3 := by positivity
    nlinarith
  rw [Real.tan_eq_sin_div_cos, sub_le_iff_le_add, div_le_iff₀ hcos_pos]
  linarith

/-! ### 1. Narrow-Well Phase Shift and Wavenumber -/
section PhaseShiftAndWavenumber

/-- Exact narrow-well phase shift $\delta_n = \frac{\pi}{2} - \xi_n$
(`eq:CD_diff_dom_varepsilon_NW`). -/
noncomputable def cdDelta (alpha : ℝ) (n : ℕ) : ℝ := Real.pi / 2 - cdXi alpha n

/-- Definitional equality for `cdDelta`. -/
lemma cdDelta_def (alpha : ℝ) : cdDelta alpha = fun n : ℕ ↦ Real.pi / 2 - cdXi alpha n := by
  ext n; rw [cdDelta]

/-- Pointwise evaluation of `cdDelta`. -/
@[simp] lemma cdDelta_apply (alpha : ℝ) (n : ℕ) :
    cdDelta alpha n = Real.pi / 2 - cdXi alpha n := by rw [cdDelta]

/-- Decomposition $\mathcal{Z}_n = (2n + 1)\frac{\pi}{2} + \delta_n$. -/
theorem cdZ_eq_add_cdDelta (alpha : ℝ) (n : ℕ) :
    cdZ alpha n = (2 * n + 1 : ℝ) * (Real.pi / 2) + cdDelta alpha n := by
  rw [cdZ_apply, cdDelta_apply]; ring

/-- Open-interval containment $\delta_n \in (0, \pi / 2)$ for $\alpha > 0$. -/
theorem cdDelta_mem_Ioo {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ) :
    cdDelta alpha n ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  have hxi := cdXi_mem_Ioo halpha n
  rw [cdDelta_apply]
  exact ⟨sub_pos.mpr hxi.2, sub_lt_self _ hxi.1⟩

/-- Transcendental equation for $\delta_n$:
$\tan \delta_n = \frac{\alpha}{(2n+1)\pi + 2\delta_n}$ (Section 4.3.1). -/
theorem cdDelta_tan_eq {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ) :
    Real.tan (cdDelta alpha n) = alpha / ((2 * n + 1 : ℝ) * Real.pi + 2 * cdDelta alpha n) := by
  have htan := cdXi_tan_eq halpha n
  have hdelta := cdDelta_mem_Ioo halpha n
  have hxi_eq : cdXi alpha n = Real.pi / 2 - cdDelta alpha n := by rw [cdDelta_apply]; ring
  rw [hxi_eq, Real.tan_pi_div_two_sub] at htan
  have hden : (2 * n + 1 : ℝ) * Real.pi + 2 * cdDelta alpha n ≠ 0 := by
    have := hdelta.1; positivity
  have hinv : (Real.tan (cdDelta alpha n))⁻¹ =
      ((2 * n + 1 : ℝ) * Real.pi + 2 * cdDelta alpha n) / alpha := by
    rw [htan]; field_simp [halpha.ne']; ring
  rw [← inv_inv (Real.tan (cdDelta alpha n)), hinv, inv_div]

/-- Leading narrow-well phase shift $\delta_n^{\mathrm{NW}} = \frac{\alpha}{(2n+1)\pi}$
(`eq:CD_NW_deltan_final`). -/
noncomputable def cdDeltaNW (alpha : ℝ) (n : ℕ) : ℝ := alpha / ((2 * n + 1 : ℝ) * Real.pi)

/-- Definitional equality for `cdDeltaNW`. -/
lemma cdDeltaNW_def (alpha : ℝ) :
    cdDeltaNW alpha = fun n : ℕ ↦ alpha / ((2 * n + 1 : ℝ) * Real.pi) := by
  ext n; rw [cdDeltaNW]

/-- Pointwise evaluation of `cdDeltaNW`. -/
@[simp] lemma cdDeltaNW_apply (alpha : ℝ) (n : ℕ) :
    cdDeltaNW alpha n = alpha / ((2 * n + 1 : ℝ) * Real.pi) := by rw [cdDeltaNW]

/-- Narrow-well approximation $\xi_n^{\mathrm{NW}} = \frac{\pi}{2} - \delta_n^{\mathrm{NW}}$
(`eq:epsilon_Z_NW`). -/
noncomputable def cdXiNW (alpha : ℝ) (n : ℕ) : ℝ := Real.pi / 2 - cdDeltaNW alpha n

/-- Definitional equality for `cdXiNW`. -/
lemma cdXiNW_def (alpha : ℝ) :
    cdXiNW alpha = fun n : ℕ ↦ Real.pi / 2 - cdDeltaNW alpha n := by
  ext n; rw [cdXiNW]

/-- Pointwise evaluation of `cdXiNW`. -/
@[simp] lemma cdXiNW_apply (alpha : ℝ) (n : ℕ) :
    cdXiNW alpha n = Real.pi / 2 - cdDeltaNW alpha n := by rw [cdXiNW]

/-- Narrow-well wavenumber $\mathcal{Z}_n^{\mathrm{NW}} = (2n+1)\frac{\pi}{2} +
\delta_n^{\mathrm{NW}}$ (`eq:epsilon_Z_NW`). -/
noncomputable def cdZNW (alpha : ℝ) (n : ℕ) : ℝ :=
  (2 * n + 1 : ℝ) * (Real.pi / 2) + cdDeltaNW alpha n

/-- Definitional equality for `cdZNW`. -/
lemma cdZNW_def (alpha : ℝ) :
    cdZNW alpha = fun n : ℕ ↦ (2 * n + 1 : ℝ) * (Real.pi / 2) + cdDeltaNW alpha n := by
  ext n; rw [cdZNW]

/-- Pointwise evaluation of `cdZNW`. -/
@[simp] lemma cdZNW_apply (alpha : ℝ) (n : ℕ) :
    cdZNW alpha n = (2 * n + 1 : ℝ) * (Real.pi / 2) + cdDeltaNW alpha n := by rw [cdZNW]

/-- Factored narrow-well wavenumber identity (`eq:CD_diff_dom_eigen_fun_NW`). -/
theorem cdZNW_eq_mul (alpha : ℝ) (n : ℕ) :
    cdZNW alpha n =
      (2 * n + 1 : ℝ) * (Real.pi / 2) * (1 + 2 * alpha / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) := by
  rw [cdZNW_apply, cdDeltaNW_apply]
  have hodd : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hodd, Real.pi_ne_zero]

/-- Bounds $0 < \delta_n < \delta_n^{\mathrm{NW}}$ for $\alpha > 0$. -/
theorem cdDelta_lt_cdDeltaNW {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ) :
    0 < cdDelta alpha n ∧ cdDelta alpha n < cdDeltaNW alpha n := by
  have hd := cdDelta_mem_Ioo halpha n
  refine ⟨hd.1, ?_⟩
  have hlt := self_lt_tan_of_mem_Ioo hd.1 hd.2
  rw [cdDelta_tan_eq halpha n] at hlt
  have hP : 0 < (2 * n + 1 : ℝ) * Real.pi := by positivity
  have hdiv : alpha / ((2 * n + 1 : ℝ) * Real.pi + 2 * cdDelta alpha n) <
      alpha / ((2 * n + 1 : ℝ) * Real.pi) :=
    div_lt_div_of_pos_left halpha hP (by linarith [hd.1])
  exact hlt.trans (hdiv.trans_eq (cdDeltaNW_apply alpha n).symm)

/-- Sufficiency of $\alpha \le \pi$ for $\delta_n^{\mathrm{NW}} \le 1$. -/
theorem cdDeltaNW_le_one_of_le_pi {alpha : ℝ} (hle : alpha ≤ Real.pi) (n : ℕ) :
    cdDeltaNW alpha n ≤ 1 := by
  rw [cdDeltaNW_apply]
  have hP : Real.pi ≤ (2 * n + 1 : ℝ) * Real.pi := by
    have : (1 : ℝ) ≤ 2 * n + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    exact le_mul_of_one_le_left Real.pi_pos.le this
  exact div_le_one_of_le₀ (hle.trans hP) (by positivity)

/-- Non-asymptotic quadratic error bound for $\delta_n^{\mathrm{NW}} - \delta_n$
(`eq:CD_NW_deltan_final`). -/
theorem cdDeltaNW_sub_cdDelta_le {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ)
    (hsmall : cdDeltaNW alpha n ≤ 1) :
    0 < cdDeltaNW alpha n - cdDelta alpha n ∧
      cdDeltaNW alpha n - cdDelta alpha n ≤ 2 * cdDeltaNW alpha n ^ 2 := by
  have hlt := cdDelta_lt_cdDeltaNW halpha n
  refine ⟨sub_pos.mpr hlt.2, ?_⟩
  let d := cdDelta alpha n
  let d0 := cdDeltaNW alpha n
  let P : ℝ := (2 * n + 1 : ℝ) * Real.pi
  have hd_pos : 0 < d := hlt.1
  have hd_le1 : d ≤ 1 := hlt.2.le.trans hsmall
  have htan_err : Real.tan d - d ≤ d ^ 3 := tan_sub_self_le_cube hd_pos.le hd_le1
  have hd_cube : d ^ 3 ≤ d0 ^ 2 :=
    (pow_le_pow_left₀ hd_pos.le hlt.2.le 3).trans
      (by nlinarith [pow_nonneg (hd_pos.le.trans hlt.2.le) 2, hsmall])
  have hP2 : 2 ≤ P := by
    have h1 : (1 : ℝ) ≤ 2 * n + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    exact Real.two_le_pi.trans (le_mul_of_one_le_left Real.pi_pos.le h1)
  have htan_eq : Real.tan d = alpha / (P + 2 * d) := cdDelta_tan_eq halpha n
  have hP_pos : 0 < P := by positivity
  have hPd_pos : 0 < P + 2 * d := by linarith
  have hdiff_tan : d0 - Real.tan d = (2 / (P + 2 * d)) * d * d0 := by
    dsimp [d0]; rw [cdDeltaNW_apply, htan_eq]
    field_simp [hP_pos.ne', hPd_pos.ne']; ring
  have hdiv_le1 : 2 / (P + 2 * d) ≤ 1 := div_le_one_of_le₀ (by linarith) hPd_pos.le
  have hdiff_tan_le : d0 - Real.tan d ≤ d0 ^ 2 := by
    rw [hdiff_tan]
    have h1 : (2 / (P + 2 * d)) * d ≤ 1 * d0 := mul_le_mul hdiv_le1 hlt.2.le hd_pos.le zero_le_one
    have h2 := mul_le_mul_of_nonneg_right h1 (hd_pos.le.trans hlt.2.le)
    nlinarith
  linarith

/-- Quadratic error bound $|\xi_n - \xi_n^{\mathrm{NW}}| \le 2 (\delta_n^{\mathrm{NW}})^2$
(`eq:epsilon_Z_NW`). -/
theorem cdXi_sub_cdXiNW_abs_le {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ)
    (hsmall : cdDeltaNW alpha n ≤ 1) :
    |cdXi alpha n - cdXiNW alpha n| ≤ 2 * cdDeltaNW alpha n ^ 2 := by
  have herr := cdDeltaNW_sub_cdDelta_le halpha n hsmall
  rw [cdXiNW_apply, show cdXi alpha n = Real.pi / 2 - cdDelta alpha n by rw [cdDelta_apply]; ring,
    show Real.pi / 2 - cdDelta alpha n - (Real.pi / 2 - cdDeltaNW alpha n) =
      cdDeltaNW alpha n - cdDelta alpha n by ring, abs_of_pos herr.1]
  exact herr.2

/-- Quadratic error bound $|\mathcal{Z}_n - \mathcal{Z}_n^{\mathrm{NW}}| \le
2 (\delta_n^{\mathrm{NW}})^2$ (`eq:epsilon_Z_NW`). -/
theorem cdZ_sub_cdZNW_abs_le {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ)
    (hsmall : cdDeltaNW alpha n ≤ 1) :
    |cdZ alpha n - cdZNW alpha n| ≤ 2 * cdDeltaNW alpha n ^ 2 := by
  have herr := cdDeltaNW_sub_cdDelta_le halpha n hsmall
  rw [cdZ_eq_add_cdDelta, cdZNW_apply,
    show (2 * n + 1 : ℝ) * (Real.pi / 2) + cdDelta alpha n -
        ((2 * n + 1 : ℝ) * (Real.pi / 2) + cdDeltaNW alpha n) =
      -(cdDeltaNW alpha n - cdDelta alpha n) by ring, abs_neg, abs_of_pos herr.1]
  exact herr.2

/-- Cubic-denominator phase-shift bound
$0 < \delta_n^{\mathrm{NW}} - \delta_n \le \frac{3\alpha^2}{((2n+1)\pi)^3}$
for $0 < \alpha \le 1$. -/
theorem cdDeltaNW_sub_cdDelta_le_cube {alpha : ℝ} (halpha : 0 < alpha) (hle : alpha ≤ 1) (n : ℕ) :
    0 < cdDeltaNW alpha n - cdDelta alpha n ∧
      cdDeltaNW alpha n - cdDelta alpha n ≤ 3 * alpha ^ 2 / ((2 * n + 1 : ℝ) * Real.pi) ^ 3 := by
  let d := cdDelta alpha n
  let d0 := cdDeltaNW alpha n
  let P : ℝ := (2 * n + 1 : ℝ) * Real.pi
  have hlt := cdDelta_lt_cdDeltaNW halpha n
  refine ⟨sub_pos.mpr hlt.2, ?_⟩
  have hP_pos : 0 < P := by positivity
  have hd_pos : 0 < d := hlt.1
  have hsmall : d0 ≤ 1 :=
    cdDeltaNW_le_one_of_le_pi (hle.trans (by linarith [Real.pi_gt_three])) n
  have hd_le1 : d ≤ 1 := hlt.2.le.trans hsmall
  have htan_err : Real.tan d - d ≤ alpha ^ 2 / P ^ 3 := by
    have h1 : Real.tan d - d ≤ d ^ 3 := tan_sub_self_le_cube hd_pos.le hd_le1
    have h2 : d ^ 3 ≤ (alpha / P) ^ 3 := pow_le_pow_left₀ hd_pos.le hlt.2.le 3
    have h3 : alpha ^ 3 ≤ alpha ^ 2 := by nlinarith [sq_nonneg alpha]
    rw [div_pow] at h2
    exact h1.trans (h2.trans (div_le_div_of_nonneg_right h3 (by positivity)))
  have hdiff_tan : d0 - Real.tan d ≤ 2 * alpha ^ 2 / P ^ 3 := by
    have hPd_pos : 0 < P + 2 * d := by linarith
    have heq : d0 - Real.tan d = 2 * d * alpha / (P * (P + 2 * d)) := by
      dsimp [d0, d]; rw [cdDeltaNW_apply, cdDelta_tan_eq halpha n]
      dsimp [P]
      have hden1 : (2 * (n : ℝ) + 1) * Real.pi ≠ 0 := by positivity
      have hden2 : (2 * (n : ℝ) + 1) * Real.pi + 2 * cdDelta alpha n ≠ 0 := by positivity
      field_simp [hden1, hden2]; ring
    rw [heq]
    have hnum : 2 * d * alpha ≤ 2 * (alpha / P) * alpha := by
      have hlt' : d < alpha / P := hlt.2
      nlinarith
    calc 2 * d * alpha / (P * (P + 2 * d))
        ≤ 2 * (alpha / P) * alpha / (P * P) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith) hP_pos.le) |>.trans'
            (div_le_div_of_nonneg_right hnum (by positivity))
      _ = 2 * alpha ^ 2 / P ^ 3 := by field_simp [hP_pos.ne']
  have hsum : d0 - d ≤ 3 * alpha ^ 2 / P ^ 3 := by
    have : d0 - d = (d0 - Real.tan d) + (Real.tan d - d) := by ring
    linarith [show 2 * alpha ^ 2 / P ^ 3 + alpha ^ 2 / P ^ 3 = 3 * alpha ^ 2 / P ^ 3 by ring]
  simpa [d, d0, P] using hsum

end PhaseShiftAndWavenumber

/-! ### 2. Narrow-Well Eigenvalues -/
section Eigenvalues

/-- Narrow-well eigenvalue $\Lambda_n^{\mathrm{NW}} = \Lambda_n^{\mathrm{Free}} +
\frac{\alpha}{2\varepsilon}$ (`eq:CD_diff_dom_NW_Lambda_n`). -/
noncomputable def cdLambdaNW (eps alpha : ℝ) (n : ℕ) : ℝ :=
  driftFreeLambda eps n + alpha / (2 * eps)

/-- Definitional equality for `cdLambdaNW`. -/
lemma cdLambdaNW_def (eps alpha : ℝ) :
    cdLambdaNW eps alpha = fun n : ℕ ↦ driftFreeLambda eps n + alpha / (2 * eps) := by
  ext n; rw [cdLambdaNW]

/-- Pointwise evaluation of `cdLambdaNW`. -/
@[simp] lemma cdLambdaNW_apply (eps alpha : ℝ) (n : ℕ) :
    cdLambdaNW eps alpha n = driftFreeLambda eps n + alpha / (2 * eps) := by rw [cdLambdaNW]

/-- Multiplicative form of `cdLambdaNW` (`eq:CD_diff_dom_NW_Lambda_n`). -/
theorem cdLambdaNW_eq_mul (eps alpha : ℝ) (n : ℕ) :
    cdLambdaNW eps alpha n =
      driftFreeLambda eps n * (1 + 4 * alpha / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) := by
  rw [cdLambdaNW_apply, driftFreeLambda_apply]
  have hodd : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hodd, Real.pi_ne_zero]; ring

/-- Reduction to `driftFreeLambda` at $\alpha = 0$ (Section 4.3.1). -/
lemma cdLambdaNW_alpha_zero (eps : ℝ) (n : ℕ) : cdLambdaNW eps 0 n = driftFreeLambda eps n := by
  simp

/-- Positivity of `cdLambdaNW` for $\varepsilon > 0$ and $\alpha \ge 0$. -/
theorem cdLambdaNW_pos {eps alpha : ℝ} (heps : 0 < eps) (halpha : 0 ≤ alpha) (n : ℕ) :
    0 < cdLambdaNW eps alpha n := by
  rw [cdLambdaNW_apply]
  exact add_pos_of_pos_of_nonneg (driftFreeLambda_pos heps n) (by positivity)

/-- Uniform quadratic eigenvalue error $|\Lambda_n - \Lambda_n^{\mathrm{NW}}| \le
\frac{\alpha^2}{2\varepsilon}$ for $0 < \alpha \le \pi$ and $\varepsilon > 0$. -/
theorem cdLambda_sub_cdLambdaNW_abs_le {eps alpha : ℝ} (heps : 0 < eps) (halpha : 0 < alpha)
    (hle : alpha ≤ Real.pi) (n : ℕ) :
    |cdLambda eps alpha n - cdLambdaNW eps alpha n| ≤ alpha ^ 2 / (2 * eps) := by
  let d := cdDelta alpha n
  let d0 := cdDeltaNW alpha n
  let P : ℝ := (2 * n + 1 : ℝ) * Real.pi
  have hlt := cdDelta_lt_cdDeltaNW halpha n
  have hsmall := cdDeltaNW_le_one_of_le_pi hle n
  have hd_pos : 0 < d := hlt.1
  have hd_le1 : d ≤ 1 := hlt.2.le.trans hsmall
  have hP_ge : Real.pi ≤ P := by
    have : (1 : ℝ) ≤ 2 * n + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    exact le_mul_of_one_le_left Real.pi_pos.le this
  have hP_ge2 : 2 ≤ P := Real.two_le_pi.trans hP_ge
  have hP_pos : 0 < P := by positivity
  have hdiff_eq : cdLambda eps alpha n - cdLambdaNW eps alpha n =
      (-P * (d0 - d) + d ^ 2 + alpha ^ 2 / 4) / (2 * eps) := by
    rw [cdLambda_apply, cdLambdaNW_apply, driftFreeLambda_apply, cdZ_eq_add_cdDelta]
    dsimp [d, d0, P]; rw [cdDeltaNW_apply]; field_simp [heps.ne', hP_pos.ne']; ring
  have htan_err : Real.tan d - d ≤ d ^ 3 := tan_sub_self_le_cube hd_pos.le hd_le1
  have hP_diff_tan : P * (d0 - Real.tan d) ≤ 2 * alpha ^ 2 / P ^ 2 := by
    rw [cdDelta_tan_eq halpha n]
    dsimp [d, d0, P]; rw [cdDeltaNW_apply]
    have hPd_pos : 0 < P + 2 * d := by linarith
    have hcalc : P * (alpha / P - alpha / (P + 2 * d)) = 2 * d * alpha / (P + 2 * d) := by
      field_simp [hP_pos.ne', hPd_pos.ne']; ring
    rw [hcalc]
    have hd_bnd : 2 * d * alpha ≤ 2 * (alpha / P) * alpha := by
      have hlt' : d < alpha / P := hlt.2
      nlinarith
    calc 2 * d * alpha / (P + 2 * d)
        ≤ 2 * (alpha / P) * alpha / P := div_le_div₀ (by positivity) hd_bnd hP_pos (by linarith)
      _ = 2 * alpha ^ 2 / P ^ 2 := by field_simp [hP_pos.ne']
  have hP_tan_err : P * (Real.tan d - d) ≤ alpha ^ 3 / P ^ 2 := by
    have hd3 : d ^ 3 ≤ (alpha / P) ^ 3 := pow_le_pow_left₀ hd_pos.le hlt.2.le 3
    calc P * (Real.tan d - d) ≤ P * d ^ 3 := mul_le_mul_of_nonneg_left htan_err hP_pos.le
      _ ≤ P * (alpha / P) ^ 3 := mul_le_mul_of_nonneg_left hd3 hP_pos.le
      _ = alpha ^ 3 / P ^ 2 := by field_simp [hP_pos.ne']
  have hP_diff_le : P * (d0 - d) ≤ alpha ^ 2 := by
    have h1 : 2 / P ^ 2 + alpha / P ^ 2 ≤ 1 := by
      have hsq : 4 ≤ P ^ 2 := by nlinarith
      have ha_le_P : alpha ≤ P := hle.trans hP_ge
      rw [← add_div, div_le_one (by positivity)]
      nlinarith
    have hsum : P * (d0 - d) ≤ (2 / P ^ 2 + alpha / P ^ 2) * alpha ^ 2 := by
      have : P * (d0 - d) = P * (d0 - Real.tan d) + P * (Real.tan d - d) := by ring
      linarith [show 2 * alpha ^ 2 / P ^ 2 + alpha ^ 3 / P ^ 2 =
        (2 / P ^ 2 + alpha / P ^ 2) * alpha ^ 2 by ring]
    exact hsum.trans (mul_le_of_le_one_left (sq_nonneg alpha) h1)
  have hupper : -P * (d0 - d) + d ^ 2 + alpha ^ 2 / 4 ≤ alpha ^ 2 := by
    have hd2 : d ^ 2 ≤ (alpha / P) ^ 2 := pow_le_pow_left₀ hd_pos.le hlt.2.le 2
    have hP_d0_nn : 0 ≤ P * (d0 - d) := mul_nonneg hP_pos.le (sub_nonneg.mpr hlt.2.le)
    have hsq : 4 ≤ P ^ 2 := by nlinarith
    have hfrac : (alpha / P) ^ 2 ≤ alpha ^ 2 / 4 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg alpha) (by norm_num) hsq
    linarith
  have hlower : -(alpha ^ 2) ≤ -P * (d0 - d) + d ^ 2 + alpha ^ 2 / 4 := by
    have : 0 ≤ d ^ 2 + alpha ^ 2 / 4 := by positivity
    linarith
  rw [hdiff_eq, abs_div, abs_of_pos (by positivity : 0 < 2 * eps)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hlower, hupper⟩) (by positivity)

end Eigenvalues

end

end Papers.arxiv_2606_00176
