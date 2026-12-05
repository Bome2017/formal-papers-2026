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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Narrow-Well Normalization $\mathcal{B}^{\mathrm{NW}}$

Formalizes the narrow-well ($\alpha \ll 1$) normalization constant $\mathcal{B}^{\mathrm{NW}}$
of Section 4.3.1 and Appendix D.2 of `arXiv:2606.00176v3` (`SI_EigenTech_arXiv3.tex`):

1. `cdBNW`, `cdBNW_eq_driftFreeNormB`, and `cdBNW_inv_identity` (`eq:CD_NW_B_int1a`,
   `eq:CD_NW_B_int2`).
2. `cdSin_sub_linear_abs_le` and `cdQZ_sub_abs_le`: mode-wise linearized phase and amplitude
   approximations.
3. `cdToB_summand_linearized_abs_le` and `cdToBNW_linearized_tendsto`: termwise
   $\mathcal{O}(\alpha^2 / (2m+1)^3)$ justification and boundary limit $f \to 0^+$ of the
   linearized `eq:To_B_f1` series.
-/

namespace Papers.arxiv_2606_00176

open MeasureTheory Set Filter

public section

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

private lemma summable_one_div_odd_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (2 * n + 1 : ℝ) ^ p) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((Real.summable_one_div_nat_pow.mpr hp).comp_injective Nat.succ_injective)
  have hle : ((n + 1 : ℕ) : ℝ) ≤ (2 * n + 1 : ℝ) := by push_cast; linarith
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle p)

private lemma summable_sin_odd_div_pow {p : ℕ} (hp : 1 < p) (f : ℝ) :
    Summable (fun n : ℕ ↦
      Real.sin ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ p) := by
  refine Summable.of_norm_bounded (summable_one_div_odd_pow hp) fun n ↦ ?_
  have hpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) ^ p := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  push_cast
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

private lemma summable_cos_odd_div_pow {p : ℕ} (hp : 1 < p) (f : ℝ) :
    Summable (fun n : ℕ ↦
      Real.cos ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ p) := by
  refine Summable.of_norm_bounded (summable_one_div_odd_pow hp) fun n ↦ ?_
  have hpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) ^ p := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  push_cast
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)

/-! ### Narrow-Well Normalization $\mathcal{B}^{\mathrm{NW}}$ -/
section Normalization

/-- Narrow-well normalization constant $\mathcal{B}^{\mathrm{NW}} =
\frac{\Delta\phi_{\mathrm{well}}^2}{2\varepsilon}$ (`eq:CD_NW_B_int2`). -/
noncomputable def cdBNW (deltaPhi eps : ℝ) : ℝ := deltaPhi ^ 2 / (2 * eps)

/-- Definitional equality for `cdBNW`. -/
lemma cdBNW_def (deltaPhi eps : ℝ) : cdBNW deltaPhi eps = deltaPhi ^ 2 / (2 * eps) := by
  rw [cdBNW]

/-- Pointwise evaluation of `cdBNW`. -/
@[simp] lemma cdBNW_apply (deltaPhi eps : ℝ) : cdBNW deltaPhi eps = deltaPhi ^ 2 / (2 * eps) := by
  rw [cdBNW]

/-- Agreement of `cdBNW` with the drift-free normalization factor (`eq:B_free_final`). -/
theorem cdBNW_eq_driftFreeNormB {w0 deltaPhi eps : ℝ} (hw0 : 0 < w0) (hdelta : 0 < deltaPhi)
    (heps : 0 < eps) {B f : ℝ} (hf : f ∈ Ioo (0 : ℝ) 2)
    (hnorm : Tendsto (fun N : ℕ ↦ (B / deltaPhi) * ∑ m ∈ Finset.range N,
        (deriv (fun u ↦ w0 * driftFreePsi w0 deltaPhi m u) 0 / driftFreeLambda eps m) *
          driftFreePsi w0 deltaPhi m f)
      atTop (nhds 1)) : B = cdBNW deltaPhi eps := by
  rw [cdBNW_apply]
  exact ((driftFreeNormB_of_boundary_sum hw0 hdelta heps hf).2 B hnorm).1

/-- Inverse normalization identity $\bigl(\frac{w_0}{\Delta\phi_{\mathrm{well}}}
\mathcal{B}^{\mathrm{NW}}\bigr)^{-1} = \frac{2\varepsilon}{w_0 \Delta\phi_{\mathrm{well}}}$
(`eq:CD_NW_B_int1a`). -/
theorem cdBNW_inv_identity (w0 deltaPhi eps : ℝ) :
    (w0 / deltaPhi * cdBNW deltaPhi eps)⁻¹ = 2 * eps / (w0 * deltaPhi) := by
  rw [cdBNW_apply]
  by_cases hw0 : w0 = 0
  · simp [hw0]
  by_cases hd : deltaPhi = 0
  · simp [hd]
  by_cases he : eps = 0
  · simp [he]
  field_simp [hw0, hd, he]

/-- Linearized sine error bound
$|\sin(\mathcal{Z}_n f) - (\sin(K_n f) + \frac{\alpha f}{P_n}\cos(K_n f))| \le
\frac{2\alpha^2}{P_n^2}$ on $[0, 1]$ for $0 < \alpha \le 1$. -/
theorem cdSin_sub_linear_abs_le {alpha : ℝ} (halpha : 0 < alpha) (hle : alpha ≤ 1)
    (n : ℕ) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    |Real.sin (cdZ alpha n * f) -
        (Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
          (alpha * f / ((2 * n + 1 : ℝ) * Real.pi)) *
            Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * f))| ≤
      2 * alpha ^ 2 / ((2 * n + 1 : ℝ) * Real.pi) ^ 2 := by
  let P : ℝ := (2 * n + 1 : ℝ) * Real.pi
  let K : ℝ := (2 * n + 1 : ℝ) * (Real.pi / 2)
  let Z : ℝ := cdZ alpha n
  let d : ℝ := cdDelta alpha n
  have hP_pos : 0 < P := by positivity
  have hP_ge3 : 3 ≤ P := Real.pi_gt_three.le.trans (le_mul_of_one_le_left Real.pi_pos.le (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))
  have hd_pos : 0 < d := (cdDelta_mem_Ioo halpha n).1
  have hd_lt : d < alpha / P := (cdDelta_lt_cdDeltaNW halpha n).2.trans_eq (cdDeltaNW_apply alpha n)
  have hZ_arg : Z * f = K * f + d * f := by
    have hZ : Z = K + d := cdZ_eq_add_cdDelta alpha n
    rw [hZ]; ring
  have hf0 : 0 ≤ f := hf.1
  have hf1 : f ≤ 1 := hf.2
  have hsmall : cdDeltaNW alpha n ≤ 1 :=
    cdDeltaNW_le_one_of_le_pi (hle.trans (by linarith [Real.pi_gt_three])) n
  have hdy0 : 0 ≤ d * f := mul_nonneg hd_pos.le hf0
  have hdy1 : d * f ≤ 1 :=
    (mul_le_of_le_one_right hd_pos.le hf1).trans (hd_lt.le.trans (by simpa [P] using hsmall))
  have h1 := abs_sin_add_sub_linear_le (a := K * f) hdy0 hdy1
  rw [← hZ_arg] at h1
  have h1' : |Real.sin (Z * f) - (Real.sin (K * f) + d * f * Real.cos (K * f))| ≤
      alpha ^ 2 / P ^ 2 := by
    have hsq : (d * f) ^ 2 ≤ (alpha / P) ^ 2 :=
      pow_le_pow_left₀ hdy0 ((mul_le_of_le_one_right hd_pos.le hf1).trans hd_lt.le) 2
    rw [div_pow] at hsq
    exact h1.trans hsq
  have h2 : |(d * f - alpha * f / P) * Real.cos (K * f)| ≤ alpha ^ 2 / P ^ 2 := by
    rw [abs_mul]
    have hd_sub : |d * f - alpha * f / P| ≤ 3 * alpha ^ 2 / P ^ 3 := by
      rw [show d * f - alpha * f / P = -(f * (alpha / P - d)) by ring, abs_neg, abs_mul,
        abs_of_nonneg hf0]
      have hcube' : alpha / P - d ≤ 3 * alpha ^ 2 / P ^ 3 := by
        simpa only [d, P, cdDeltaNW_apply] using (cdDeltaNW_sub_cdDelta_le_cube halpha hle n).2
      have hnn : 0 ≤ alpha / P - d := by linarith
      rw [abs_of_nonneg hnn]
      exact (mul_le_mul hf1 hcube' hnn zero_le_one).trans_eq (one_mul _)
    have h3P : 3 * alpha ^ 2 / P ^ 3 ≤ alpha ^ 2 / P ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hP_pos 3) (pow_pos hP_pos 2)]
      have hle3 : 3 * alpha ^ 2 ≤ P * alpha ^ 2 :=
        mul_le_mul_of_nonneg_right hP_ge3 (sq_nonneg alpha)
      calc 3 * alpha ^ 2 * P ^ 2 ≤ (P * alpha ^ 2) * P ^ 2 :=
            mul_le_mul_of_nonneg_right hle3 (sq_nonneg P)
        _ = alpha ^ 2 * P ^ 3 := by ring
    exact (mul_le_mul (hd_sub.trans h3P) (Real.abs_cos_le_one _) (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  have hsplit : Real.sin (Z * f) - (Real.sin (K * f) + (alpha * f / P) * Real.cos (K * f)) =
      (Real.sin (Z * f) - (Real.sin (K * f) + d * f * Real.cos (K * f))) +
        (d * f - alpha * f / P) * Real.cos (K * f) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add h1' h2).trans_eq (by ring))

/-- Quadratic amplitude-wavenumber approximation bound
$\left|\frac{\alpha^2 + 4\mathcal{Z}_n^2}{\alpha^2 + 2\alpha + 4\mathcal{Z}_n^2}\mathcal{Z}_n -
(2n+1)\frac{\pi}{2}\right| \le \frac{5\alpha^2}{2(2n+1)\pi}$. -/
theorem cdQZ_sub_abs_le {alpha : ℝ} (halpha : 0 < alpha) (hle : alpha ≤ 1) (n : ℕ) :
    |((alpha ^ 2 + 4 * cdZ alpha n ^ 2) / (alpha ^ 2 + 2 * alpha + 4 * cdZ alpha n ^ 2)) *
        cdZ alpha n - (2 * n + 1 : ℝ) * (Real.pi / 2)| ≤
      5 * alpha ^ 2 / (2 * ((2 * n + 1 : ℝ) * Real.pi)) := by
  let P : ℝ := (2 * n + 1 : ℝ) * Real.pi
  let K : ℝ := (2 * n + 1 : ℝ) * (Real.pi / 2)
  let Z : ℝ := cdZ alpha n
  let d : ℝ := cdDelta alpha n
  have hP_pos : 0 < P := by positivity
  have hP_ge3 : 3 ≤ P := Real.pi_gt_three.le.trans (le_mul_of_one_le_left Real.pi_pos.le (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))
  have hP2_ge9 : 9 ≤ P ^ 2 := by nlinarith
  have hd_pos : 0 < d := (cdDelta_mem_Ioo halpha n).1
  have hd_lt : d < alpha / P := (cdDelta_lt_cdDeltaNW halpha n).2.trans_eq (cdDeltaNW_apply alpha n)
  have hZ_eq : Z = K + d := cdZ_eq_add_cdDelta alpha n
  have hP_eq : P = 2 * K := by dsimp [P, K]; ring
  have hden_pos : 0 < alpha ^ 2 + 2 * alpha + 4 * Z ^ 2 := by positivity
  have hden_ge : P ^ 2 ≤ alpha ^ 2 + 2 * alpha + 4 * Z ^ 2 := by
    have h4Z2 : P ^ 2 < 4 * Z ^ 2 := by rw [hP_eq]; nlinarith
    nlinarith [sq_nonneg alpha]
  have hQZ_eq : ((alpha ^ 2 + 4 * Z ^ 2) / (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)) * Z - K =
      (-2 * alpha * K +
        (alpha ^ 2 + 4 * Z ^ 2) * d) / (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2) := by
    have hden_ne : alpha ^ 2 + 2 * alpha + 4 * (K + d) ^ 2 ≠ 0 := by positivity
    rw [hZ_eq]; field_simp [hden_ne]; ring
  have hnum_eq : -2 * alpha * K + (alpha ^ 2 + 4 * Z ^ 2) * d =
      alpha ^ 2 * d - P * (alpha - P * d) + (4 * P * d + 4 * d ^ 2) * d := by
    have h4Z : 4 * Z ^ 2 = P ^ 2 + 4 * P * d + 4 * d ^ 2 := by rw [hZ_eq, hP_eq]; ring
    rw [h4Z, hP_eq]; ring
  rw [hQZ_eq, hnum_eq, abs_div, abs_of_pos hden_pos]
  have hPd_diff : 0 ≤ alpha - P * d ∧ alpha - P * d ≤ 3 * alpha ^ 2 / P ^ 2 := by
    have h1' : 0 < alpha / P - d := by
      simpa only [d, P, cdDeltaNW_apply] using (cdDeltaNW_sub_cdDelta_le_cube halpha hle n).1
    have h2' : alpha / P - d ≤ 3 * alpha ^ 2 / P ^ 3 := by
      simpa only [d, P, cdDeltaNW_apply] using (cdDeltaNW_sub_cdDelta_le_cube halpha hle n).2
    have heq : alpha - P * d = P * (alpha / P - d) := by field_simp [hP_pos.ne']
    rw [heq]
    refine ⟨mul_nonneg hP_pos.le h1'.le, ?_⟩
    calc P * (alpha / P - d) ≤ P * (3 * alpha ^ 2 / P ^ 3) :=
          mul_le_mul_of_nonneg_left h2' hP_pos.le
      _ = 3 * alpha ^ 2 / P ^ 2 := by field_simp [hP_pos.ne']
  have ht_a : alpha ^ 2 * d ≤ (1 / 2) * (P * alpha ^ 2) := by
    have h1 : d ≤ P / 2 := by
      have : alpha / P ≤ P / 2 := by
        rw [div_le_div_iff₀ hP_pos zero_lt_two]
        nlinarith [sq_nonneg P]
      linarith
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg alpha)).trans_eq (by ring)
  have ht_b : P * (alpha - P * d) ≤ (3 / P ^ 2) * (P * alpha ^ 2) := by
    calc P * (alpha - P * d) ≤ P * (3 * alpha ^ 2 / P ^ 2) :=
          mul_le_mul_of_nonneg_left hPd_diff.2 hP_pos.le
      _ = (3 / P ^ 2) * (P * alpha ^ 2) := by field_simp [hP_pos.ne']
  have ht_c : (4 * P * d + 4 * d ^ 2) * d ≤ (8 / P ^ 2) * (P * alpha ^ 2) := by
    have hPd_le : P * d ≤ alpha := by
      have := mul_le_mul_of_nonneg_left hd_lt.le hP_pos.le
      rwa [mul_div_cancel₀ _ hP_pos.ne'] at this
    have h4d2 : 4 * d ^ 2 ≤ 4 * alpha := by
      have hd2 : d ^ 2 ≤ (alpha / P) ^ 2 := pow_le_pow_left₀ hd_pos.le hd_lt.le 2
      rw [div_pow] at hd2
      have hP4 : 4 * (alpha ^ 2 / P ^ 2) ≤ alpha ^ 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg alpha]
      have ha2 : alpha ^ 2 ≤ alpha := by nlinarith
      nlinarith
    calc (4 * P * d + 4 * d ^ 2) * d ≤ (4 * alpha + 4 * alpha) * (alpha / P) :=
          mul_le_mul (by linarith) hd_lt.le hd_pos.le (by positivity)
      _ = (8 / P ^ 2) * (P * alpha ^ 2) := by field_simp [hP_pos.ne']; ring
  have hnum_le : |alpha ^ 2 * d - P * (alpha - P * d) + (4 * P * d + 4 * d ^ 2) * d| ≤
      (1 / 2 + 11 / P ^ 2) * (P * alpha ^ 2) := by
    have h1 : 0 ≤ (4 * P * d + 4 * d ^ 2) * d := by positivity
    have h2 : 0 ≤ alpha ^ 2 * d := mul_nonneg (sq_nonneg alpha) hd_pos.le
    have h3 : 0 ≤ P * (alpha - P * d) := mul_nonneg hP_pos.le hPd_diff.1
    have hrhs : (1 / 2) * (P * alpha ^ 2) + (3 / P ^ 2) * (P * alpha ^ 2) +
        (8 / P ^ 2) * (P * alpha ^ 2) = (1 / 2 + 11 / P ^ 2) * (P * alpha ^ 2) := by ring
    have hlo : -((1 / 2 + 11 / P ^ 2) * (P * alpha ^ 2)) ≤
        alpha ^ 2 * d - P * (alpha - P * d) + (4 * P * d + 4 * d ^ 2) * d := by linarith
    have hhi : alpha ^ 2 * d - P * (alpha - P * d) + (4 * P * d + 4 * d ^ 2) * d ≤
        (1 / 2 + 11 / P ^ 2) * (P * alpha ^ 2) := by linarith
    exact abs_le.mpr ⟨hlo, hhi⟩
  have h11P2 : 1 / 2 + 11 / P ^ 2 ≤ 5 / 2 := by
    have : 11 / P ^ 2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  calc |alpha ^ 2 * d - P * (alpha - P * d) + (4 * P * d + 4 * d ^ 2) * d| /
        (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)
      ≤ ((5 / 2) * (P * alpha ^ 2)) / P ^ 2 :=
        div_le_div₀ (by positivity)
          (hnum_le.trans (mul_le_mul_of_nonneg_right h11P2 (by positivity)))
          (by positivity) hden_ge
    _ = 5 * alpha ^ 2 / (2 * P) := by field_simp [hP_pos.ne']

/-- Termwise $\mathcal{O}(\alpha^2 / (2m+1)^3)$ justification for the Appendix D.2 first-order
expansion of the `eq:To_B_f1` summand. -/
theorem cdToB_summand_linearized_abs_le {w0 deltaPhi eps alpha : ℝ} (hw0 : 0 < w0)
    (hdelta : 0 < deltaPhi) (heps : 0 < eps) (halpha : 0 < alpha) (hle : alpha ≤ 1) (m : ℕ)
    {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    |8 * eps * (cdZ alpha m * cdAn w0 deltaPhi alpha (cdZ alpha m) ^ 2 *
        Real.sin (cdZ alpha m * f) / (alpha ^ 2 + 4 * cdZ alpha m ^ 2)) -
      (8 * eps / (w0 * deltaPhi)) *
        (Real.sin ((2 * m + 1 : ℝ) * (Real.pi / 2) * f) / ((2 * m + 1 : ℝ) * Real.pi) -
          4 * alpha * Real.sin ((2 * m + 1 : ℝ) * (Real.pi / 2) * f) /
            ((2 * m + 1 : ℝ) ^ 3 * Real.pi ^ 3) +
          alpha * f * Real.cos ((2 * m + 1 : ℝ) * (Real.pi / 2) * f) /
            ((2 * m + 1 : ℝ) ^ 2 * Real.pi ^ 2))| ≤
      15 * (8 * eps / (w0 * deltaPhi)) * alpha ^ 2 / ((2 * m + 1 : ℝ) ^ 3 * Real.pi ^ 3) := by
  let P : ℝ := (2 * m + 1 : ℝ) * Real.pi
  let K : ℝ := (2 * m + 1 : ℝ) * (Real.pi / 2)
  let Z : ℝ := cdZ alpha m
  let d : ℝ := cdDelta alpha m
  have hP_pos : 0 < P := by positivity
  have hP_ge3 : 3 ≤ P := Real.pi_gt_three.le.trans (le_mul_of_one_le_left Real.pi_pos.le (by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith))
  have hP2_ge9 : 9 ≤ P ^ 2 := by nlinarith
  have hd_pos : 0 < d := (cdDelta_mem_Ioo halpha m).1
  have hd_lt : d < alpha / P := (cdDelta_lt_cdDeltaNW halpha m).2.trans_eq (cdDeltaNW_apply alpha m)
  have hZ_eq : Z = P / 2 + d := by
    have := cdZ_eq_add_cdDelta alpha m
    dsimp [Z, P, d]; linarith
  have hZ_pos : 0 < Z := by linarith
  have hden_pos : 0 < alpha ^ 2 + 2 * alpha + 4 * Z ^ 2 := by positivity
  have hexact_eq : 8 * eps * (Z * cdAn w0 deltaPhi alpha Z ^ 2 *
      Real.sin (Z * f) / (alpha ^ 2 + 4 * Z ^ 2)) =
      (8 * eps / (w0 * deltaPhi)) * ((2 * Z / (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)) *
        Real.sin (Z * f)) := by
    rw [cdAn_sq hw0 hdelta halpha.le hZ_pos.ne']
    have h1 : alpha ^ 2 + 4 * Z ^ 2 ≠ 0 := by positivity
    field_simp [hw0.ne', hdelta.ne', h1, hden_pos.ne']
  have hlin_eq : Real.sin (K * f) / P - 4 * alpha * Real.sin (K * f) / P ^ 3 +
      alpha * f * Real.cos (K * f) / P ^ 2 =
      (1 / P - 4 * alpha / P ^ 3) * Real.sin (K * f) +
        (alpha * f / P ^ 2) * Real.cos (K * f) := by ring
  let G : ℝ := 2 * Z / (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)
  let G0 : ℝ := 1 / P - 4 * alpha / P ^ 3
  have hG_diff : |G - G0| ≤ 10 * alpha ^ 2 / P ^ 3 := by
    have hd_sub : alpha / P - d ≤ 3 * alpha ^ 2 / P ^ 3 := by
      simpa only [d, P, cdDeltaNW_apply] using (cdDeltaNW_sub_cdDelta_le_cube halpha hle m).2
    have h4Z2 : P ^ 2 < 4 * Z ^ 2 := by rw [hZ_eq]; nlinarith [hd_pos, hP_pos]
    have hden_ge : P ^ 2 ≤ alpha ^ 2 + 2 * alpha + 4 * Z ^ 2 := by
      have ha_nn : 0 ≤ alpha ^ 2 + 2 * alpha := by positivity
      linarith
    have hG_eq : G - 1 / P = (-alpha ^ 2 - 2 * alpha - 2 * P * d - 4 * d ^ 2) /
        (P * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)) := by
      have hden_ne : alpha ^ 2 + 2 * alpha + 4 * (P / 2 + d) ^ 2 ≠ 0 := by positivity
      dsimp [G]; rw [hZ_eq]; field_simp [hP_pos.ne', hden_ne]; ring
    have hT1 : |(-alpha ^ 2 - 2 * alpha - 2 * P * d - 4 * d ^ 2) /
        (P * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)) + 4 * alpha /
        (P * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2))| ≤ 6 * alpha ^ 2 / P ^ 3 := by
      have hid1 : (-alpha ^ 2 - 2 * alpha - 2 * P * d - 4 * d ^ 2) /
          (P * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)) + 4 * alpha /
          (P * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)) =
          (2 * P * (alpha / P - d) - alpha ^ 2 - 4 * d ^ 2) /
          (P * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)) := by
        field_simp [hP_pos.ne', hden_pos.ne']; ring
      rw [hid1, abs_div, abs_of_pos (mul_pos hP_pos hden_pos)]
      have hnum_abs : |2 * P * (alpha / P - d) - alpha ^ 2 - 4 * d ^ 2| ≤ 6 * alpha ^ 2 := by
        have h1 : 0 ≤ 2 * P * (alpha / P - d) := mul_nonneg (by positivity) (by linarith)
        have h2 : 2 * P * (alpha / P - d) ≤ 6 * alpha ^ 2 := by
          calc 2 * P * (alpha / P - d) ≤ 2 * P * (3 * alpha ^ 2 / P ^ 3) :=
                mul_le_mul_of_nonneg_left hd_sub (by positivity)
            _ = 6 * alpha ^ 2 / P ^ 2 := by field_simp [hP_pos.ne']; ring
            _ ≤ 6 * alpha ^ 2 := div_le_self (by positivity) (by linarith)
        have h4 : 4 * d ^ 2 ≤ alpha ^ 2 := by
          have hd2 : d ^ 2 ≤ alpha ^ 2 / P ^ 2 := by
            rw [← div_pow]; exact pow_le_pow_left₀ hd_pos.le hd_lt.le 2
          have hP4 : 4 * (alpha ^ 2 / P ^ 2) ≤ alpha ^ 2 := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            exact (mul_le_mul_of_nonneg_right (by linarith [hP2_ge9] : (4 : ℝ) ≤ P ^ 2)
              (sq_nonneg alpha)).trans_eq (mul_comm _ _)
          linarith [mul_le_mul_of_nonneg_left hd2 zero_le_four]
        have ha2_nn : 0 ≤ alpha ^ 2 := sq_nonneg alpha
        have hd2_nn : 0 ≤ d ^ 2 := sq_nonneg d
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc |2 * P * (alpha / P - d) - alpha ^ 2 - 4 * d ^ 2| /
            (P * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2))
          ≤ (6 * alpha ^ 2) / (P * P ^ 2) :=
            div_le_div₀ (by positivity) hnum_abs (by positivity)
              (mul_le_mul_of_nonneg_left hden_ge hP_pos.le)
        _ = 6 * alpha ^ 2 / P ^ 3 := by ring
    have hT2 : |4 * alpha / P ^ 3 - 4 * alpha / (P * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2))| ≤
        4 * alpha ^ 2 / P ^ 3 := by
      have hid2 : 4 * alpha / P ^ 3 - 4 * alpha / (P * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)) =
          4 * alpha * (alpha ^ 2 + 2 * alpha + 4 * P * d + 4 * d ^ 2) /
          (P ^ 3 * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)) := by
        have h4Z_eq : 4 * Z ^ 2 = P ^ 2 + 4 * P * d + 4 * d ^ 2 := by rw [hZ_eq]; ring
        field_simp [hP_pos.ne', hden_pos.ne']; rw [h4Z_eq]; ring
      rw [hid2, abs_div, abs_of_pos (mul_pos (pow_pos hP_pos 3) hden_pos),
        abs_of_nonneg (by positivity :
          0 ≤ 4 * alpha * (alpha ^ 2 + 2 * alpha + 4 * P * d + 4 * d ^ 2))]
      have hPd : P * d ≤ alpha := by
        have := mul_le_mul_of_nonneg_left hd_lt.le hP_pos.le
        rwa [mul_div_cancel₀ _ hP_pos.ne'] at this
      have ha2 : alpha ^ 2 ≤ alpha := by
        simpa [sq] using mul_le_of_le_one_left halpha.le hle
      have h4d2 : 4 * d ^ 2 ≤ alpha := by
        have hd2 : d ^ 2 ≤ alpha ^ 2 / P ^ 2 := by
          rw [← div_pow]; exact pow_le_pow_left₀ hd_pos.le hd_lt.le 2
        have hP4 : 4 * (alpha ^ 2 / P ^ 2) ≤ alpha ^ 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          exact (mul_le_mul_of_nonneg_right (by linarith [hP2_ge9] : (4 : ℝ) ≤ P ^ 2)
            (sq_nonneg alpha)).trans_eq (mul_comm _ _)
        have hmul4 := mul_le_mul_of_nonneg_left hd2 zero_le_four
        linarith
      have hsum8 : alpha ^ 2 + 2 * alpha + 4 * P * d + 4 * d ^ 2 ≤ 8 * alpha := by linarith
      have hnum_le : 4 * alpha * (alpha ^ 2 + 2 * alpha + 4 * P * d + 4 * d ^ 2) ≤
          4 * alpha ^ 2 * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2) := by
        have h32 : 4 * alpha * (alpha ^ 2 + 2 * alpha + 4 * P * d + 4 * d ^ 2) ≤ 32 * alpha ^ 2 :=
          (mul_le_mul_of_nonneg_left hsum8 (by positivity)).trans_eq (by ring)
        have hden9 : 9 ≤ alpha ^ 2 + 2 * alpha + 4 * Z ^ 2 := hP2_ge9.trans hden_ge
        have h32_36 : 32 * alpha ^ 2 ≤ 4 * alpha ^ 2 * 9 := by linarith [sq_nonneg alpha]
        exact h32.trans (h32_36.trans (mul_le_mul_of_nonneg_left hden9 (by positivity)))
      calc 4 * alpha * (alpha ^ 2 + 2 * alpha + 4 * P * d + 4 * d ^ 2) /
            (P ^ 3 * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2))
          ≤ (4 * alpha ^ 2 * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)) /
            (P ^ 3 * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = 4 * alpha ^ 2 / P ^ 3 := by field_simp [hP_pos.ne', hden_pos.ne']
    have hG_split : G - G0 =
        ((-alpha ^ 2 - 2 * alpha - 2 * P * d - 4 * d ^ 2) /
          (P * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)) + 4 * alpha /
          (P * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2))) +
        (4 * alpha / P ^ 3 - 4 * alpha / (P * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2))) := by
      dsimp [G, G0]; field_simp [hP_pos.ne', hden_pos.ne']; rw [hZ_eq]; ring
    rw [hG_split]
    exact (abs_add_le _ _).trans ((add_le_add hT1 hT2).trans_eq (by ring))
  have hG_abs : |G| ≤ 1 / P := by
    rw [abs_of_pos (by dsimp [G]; positivity)]
    dsimp [G]; rw [div_le_div_iff₀ hden_pos hP_pos]
    have h4Z_eq : 4 * Z ^ 2 = P ^ 2 + 4 * P * d + 4 * d ^ 2 := by rw [hZ_eq]; ring
    rw [h4Z_eq, hZ_eq]
    have hdiff_nn : 0 ≤ alpha ^ 2 + 2 * alpha + 2 * P * d + 4 * d ^ 2 := by positivity
    linarith [show 2 * (P / 2 + d) * P + (alpha ^ 2 + 2 * alpha + 2 * P * d + 4 * d ^ 2) =
      1 * (alpha ^ 2 + 2 * alpha + (P ^ 2 + 4 * P * d + 4 * d ^ 2)) by ring]
  have hsin_err : |Real.sin (Z * f) - (Real.sin (K * f) + (alpha * f / P) * Real.cos (K * f))| ≤
      2 * alpha ^ 2 / P ^ 2 := cdSin_sub_linear_abs_le halpha hle m hf
  have hcos_rem : |(G - 1 / P) * ((alpha * f / P) * Real.cos (K * f))| ≤ 3 * alpha ^ 2 / P ^ 3 := by
    rw [abs_mul, abs_mul]
    have hG1 : |G - 1 / P| ≤ 2 * alpha / P ^ 2 := by
      have hG_eq : G - 1 / P = -(alpha ^ 2 + 2 * alpha + 2 * P * d + 4 * d ^ 2) /
          (P * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)) := by
        have hden_ne : alpha ^ 2 + 2 * alpha + 4 * (P / 2 + d) ^ 2 ≠ 0 := by positivity
        dsimp [G]; rw [hZ_eq]; field_simp [hP_pos.ne', hden_ne]; ring
      rw [hG_eq, abs_div, abs_neg,
        abs_of_pos (by positivity : 0 < alpha ^ 2 + 2 * alpha + 2 * P * d + 4 * d ^ 2),
        abs_of_pos (mul_pos hP_pos hden_pos)]
      have hPd : P * d ≤ alpha := by
        have := mul_le_mul_of_nonneg_left hd_lt.le hP_pos.le
        rwa [mul_div_cancel₀ _ hP_pos.ne'] at this
      have ha2 : alpha ^ 2 ≤ alpha := by
        simpa [sq] using mul_le_of_le_one_left halpha.le hle
      have h4d2 : 4 * d ^ 2 ≤ alpha := by
        have hd2 : d ^ 2 ≤ alpha ^ 2 / P ^ 2 := by
          rw [← div_pow]; exact pow_le_pow_left₀ hd_pos.le hd_lt.le 2
        have hP4 : 4 * (alpha ^ 2 / P ^ 2) ≤ alpha ^ 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          exact (mul_le_mul_of_nonneg_right (by linarith [hP2_ge9] : (4 : ℝ) ≤ P ^ 2)
            (sq_nonneg alpha)).trans_eq (mul_comm _ _)
        have hmul4 := mul_le_mul_of_nonneg_left hd2 zero_le_four
        linarith
      have h4Z2 : P ^ 2 < 4 * Z ^ 2 := by rw [hZ_eq]; nlinarith [hd_pos, hP_pos]
      have hden_ge : P ^ 2 ≤ alpha ^ 2 + 2 * alpha + 4 * Z ^ 2 := by
        have ha_nn : 0 ≤ alpha ^ 2 + 2 * alpha := by positivity
        linarith
      have hden : 3 * P ^ 2 ≤ P * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2) :=
        (mul_le_mul_of_nonneg_right hP_ge3 (sq_nonneg P)).trans
          (mul_le_mul_of_nonneg_left hden_ge hP_pos.le)
      calc (alpha ^ 2 + 2 * alpha + 2 * P * d + 4 * d ^ 2) /
            (P * (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2))
          ≤ (6 * alpha) / (3 * P ^ 2) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hden
        _ = 2 * alpha / P ^ 2 := by field_simp; ring
    have hafP : |alpha * f / P| ≤ alpha / P := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg halpha.le hf.1) hP_pos.le)]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right halpha.le hf.2) hP_pos.le
    calc |G - 1 / P| * (|alpha * f / P| * |Real.cos (K * f)|)
        ≤ (2 * alpha / P ^ 2) * ((alpha / P) * 1) :=
          mul_le_mul hG1 (mul_le_mul hafP (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = 2 * alpha ^ 2 / P ^ 3 := by field_simp
      _ ≤ 3 * alpha ^ 2 / P ^ 3 := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg alpha])
          (by positivity)
  have hinner : |G * Real.sin (Z * f) -
      (G0 * Real.sin (K * f) + (alpha * f / P ^ 2) * Real.cos (K * f))| ≤
      15 * alpha ^ 2 / P ^ 3 := by
    have hid : G * Real.sin (Z * f) -
        (G0 * Real.sin (K * f) + (alpha * f / P ^ 2) * Real.cos (K * f)) =
        (G - G0) * Real.sin (K * f) +
          G * (Real.sin (Z * f) - (Real.sin (K * f) + (alpha * f / P) * Real.cos (K * f))) +
          (G - 1 / P) * ((alpha * f / P) * Real.cos (K * f)) := by
      field_simp; ring
    rw [hid]
    have ht1 : |(G - G0) * Real.sin (K * f)| ≤ 10 * alpha ^ 2 / P ^ 3 := by
      rw [abs_mul]; exact (mul_le_mul hG_diff (Real.abs_sin_le_one _) (abs_nonneg _)
        (by positivity)).trans_eq (mul_one _)
    have ht2 : |G * (Real.sin (Z * f) - (Real.sin (K * f) + (alpha * f / P) * Real.cos (K * f)))| ≤
        2 * alpha ^ 2 / P ^ 3 := by
      rw [abs_mul]
      exact (mul_le_mul hG_abs hsin_err (abs_nonneg _) (by positivity)).trans_eq (by
        field_simp)
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2))
      hcos_rem)).trans_eq (by ring)
  have hG_fold : 2 * Z / (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2) = G := rfl
  have hG0_fold : 1 / P - 4 * alpha / P ^ 3 = G0 := rfl
  have hP1_eq : P = (2 * m + 1 : ℝ) * Real.pi := rfl
  have hK_eq : K = (2 * m + 1 : ℝ) * (Real.pi / 2) := rfl
  have hP3_eq : P ^ 3 = (2 * m + 1 : ℝ) ^ 3 * Real.pi ^ 3 := by dsimp [P]; ring
  have hP2_eq : P ^ 2 = (2 * m + 1 : ℝ) ^ 2 * Real.pi ^ 2 := by dsimp [P]; ring
  rw [← hP3_eq, ← hP2_eq, ← hP1_eq, ← hK_eq, hexact_eq, hlin_eq, hG_fold, hG0_fold,
    ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 8 * eps / (w0 * deltaPhi)), hP3_eq]
  rw [hP3_eq] at hinner
  calc (8 * eps / (w0 * deltaPhi)) * |G * Real.sin (Z * f) - _|
      ≤ (8 * eps / (w0 * deltaPhi)) * (15 * alpha ^ 2 / ((2 * m + 1 : ℝ) ^ 3 * Real.pi ^ 3)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 15 * (8 * eps / (w0 * deltaPhi)) * alpha ^ 2 / ((2 * m + 1 : ℝ) ^ 3 * Real.pi ^ 3) := by
        ring

/-- Appendix D.2 boundary-limit reduction: for each $f \in (0, 2)$, the
$\mathcal{O}(\alpha)$-linearized normalization series converges via `tendsto_sum_sin_odd_one`
(`eq:Sum_sin_odd_1`) and `tsum_sin_odd_cube` (`eq:Sum_sin_odd_3A`), and as $f \to 0^+$ the
cosine and subleading sine sums vanish, leaving $\frac{2\varepsilon}{w_0
\Delta\phi_{\mathrm{well}}}$ (`eq:CD_NW_B_int1a`). -/
theorem cdToBNW_linearized_tendsto (w0 deltaPhi eps alpha : ℝ) :
    let L : ℝ → ℝ := fun f ↦ (8 * eps / (w0 * deltaPhi)) * (1 / 4 -
      (alpha / 4) * f * (1 - f / 2) + (alpha * f / Real.pi ^ 2) *
        ∑' m : ℕ, Real.cos ((2 * m + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * m + 1 : ℕ) : ℝ) ^ 2)
    (∀ f ∈ Ioo (0 : ℝ) 2, Tendsto (fun N : ℕ ↦ (8 * eps / (w0 * deltaPhi)) *
        ∑ m ∈ Finset.range N,
          (Real.sin ((2 * m + 1 : ℕ) * (Real.pi / 2) * f) / (((2 * m + 1 : ℕ) : ℝ) * Real.pi) -
            4 * alpha * Real.sin ((2 * m + 1 : ℕ) * (Real.pi / 2) * f) /
              (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3) +
            alpha * f * Real.cos ((2 * m + 1 : ℕ) * (Real.pi / 2) * f) /
              (((2 * m + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)))
      atTop (nhds (L f))) ∧
    Tendsto L (nhdsWithin 0 (Ioi 0)) (nhds (2 * eps / (w0 * deltaPhi))) := by
  intro L
  refine ⟨fun f hf ↦ ?_, ?_⟩
  · have ht1 : Tendsto (fun N : ℕ ↦ (1 / Real.pi) * ∑ m ∈ Finset.range N,
        Real.sin ((2 * m + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * m + 1 : ℕ) : ℝ))
        atTop (nhds (1 / 4 : ℝ)) := by
      simpa only [show (1 / Real.pi) * (Real.pi / 4) = (1 / 4 : ℝ) by
        field_simp [Real.pi_ne_zero]] using
        (tendsto_sum_sin_odd_one hf.1 hf.2).const_mul (1 / Real.pi)
    have ht2 : Tendsto (fun N : ℕ ↦ (4 * alpha / Real.pi ^ 3) * ∑ m ∈ Finset.range N,
        Real.sin ((2 * m + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * m + 1 : ℕ) : ℝ) ^ 3)
        atTop (nhds ((alpha / 4) * f * (1 - f / 2))) := by
      have hts :=
        ((summable_sin_odd_div_pow (by norm_num : 1 < 3) f).tendsto_sum_tsum_nat).const_mul
          (4 * alpha / Real.pi ^ 3)
      rw [tsum_sin_odd_cube hf.1.le hf.2.le] at hts
      simpa only [show (4 * alpha / Real.pi ^ 3) * (Real.pi ^ 3 / 16 * f * (1 - f / 2)) =
        (alpha / 4) * f * (1 - f / 2) by field_simp [Real.pi_ne_zero]; ring] using hts
    have ht3 : Tendsto (fun N : ℕ ↦ (alpha * f / Real.pi ^ 2) * ∑ m ∈ Finset.range N,
        Real.cos ((2 * m + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * m + 1 : ℕ) : ℝ) ^ 2)
        atTop (nhds ((alpha * f / Real.pi ^ 2) * ∑' m : ℕ,
          Real.cos ((2 * m + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * m + 1 : ℕ) : ℝ) ^ 2)) :=
      ((summable_cos_odd_div_pow one_lt_two f).tendsto_sum_tsum_nat).const_mul _
    have hcomb := ((ht1.sub ht2).add ht3).const_mul (8 * eps / (w0 * deltaPhi))
    refine hcomb.congr fun N ↦ ?_
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  · let C : ℝ := ∑' m : ℕ, (1 : ℝ) / (2 * m + 1 : ℝ) ^ 2
    have hC : Summable (fun m : ℕ ↦ (1 : ℝ) / (2 * m + 1 : ℝ) ^ 2) :=
      summable_one_div_odd_pow one_lt_two
    have hcos_bdd : ∀ f : ℝ,
        ‖∑' m : ℕ, Real.cos ((2 * m + 1 : ℕ) * (Real.pi / 2) * f) /
          ((2 * m + 1 : ℕ) : ℝ) ^ 2‖ ≤ C := fun f ↦ by
      have hs := (summable_cos_odd_div_pow one_lt_two f).norm
      refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun m ↦ ?_) hC)
      have hpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
      push_cast
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
    have ht_zero1 : Tendsto (fun f : ℝ ↦ (alpha / 4) * f * (1 - f / 2))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hcont : Continuous (fun f : ℝ ↦ (alpha / 4) * f * (1 - f / 2)) := by fun_prop
      have h0 : (alpha / 4) * (0 : ℝ) * (1 - (0 : ℝ) / 2) = 0 := by ring
      simpa only [h0] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have ht_zero2 : Tendsto (fun f : ℝ ↦ (alpha * f / Real.pi ^ 2) * ∑' m : ℕ,
        Real.cos ((2 * m + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * m + 1 : ℕ) : ℝ) ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h0 : Tendsto (fun f : ℝ ↦ (|alpha| / Real.pi ^ 2 * C) * ‖f‖)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have hcont : Continuous (fun f : ℝ ↦ (|alpha| / Real.pi ^ 2 * C) * ‖f‖) := by fun_prop
        have h0' : (|alpha| / Real.pi ^ 2 * C) * ‖(0 : ℝ)‖ = 0 := by simp
        simpa only [h0'] using
          (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun f ↦ ?_))
      rw [norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos (sq_pos_of_pos Real.pi_pos)]
      calc |alpha| * |f| / Real.pi ^ 2 * ‖∑' m : ℕ, _‖
          ≤ |alpha| * |f| / Real.pi ^ 2 * C := by gcongr; exact hcos_bdd f
        _ = (|alpha| / Real.pi ^ 2 * C) * ‖f‖ := by rw [Real.norm_eq_abs]; ring
    have hlim := (((tendsto_const_nhds (x := (1 / 4 : ℝ))).sub ht_zero1).add ht_zero2).const_mul
      (8 * eps / (w0 * deltaPhi))
    have hlim_eq : (8 * eps / (w0 * deltaPhi)) * ((1 / 4 : ℝ) - 0 + 0) =
        2 * eps / (w0 * deltaPhi) := by ring
    rwa [hlim_eq] at hlim

end Normalization

end

end Papers.arxiv_2606_00176
