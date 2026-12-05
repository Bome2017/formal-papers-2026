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
public import PaperLib.Analysis.Fourier.TrigonometricSeries
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.CosineTheta
public import PaperLib.NumberTheory.ModularForms.RogersRamanujan.ClassInvariants

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Broad-Well Limit of Constant-Drift Inflation

Formalizes Section 4.3.2 and Appendix C (`eq:Sum_sinh`) of `arXiv:2606.00176v3`
(`SI_EigenTech_arXiv3.tex`):

1. **Broad-well spectrum** (`eq:epsilon_Z_BW`, `eq:CD_diff_dom_Lambda_n_BW`): `cdXiBW`, `cdZBW`,
   `cdLambdaBW`, strict inequalities, and quadratic/residual bounds.
2. **Piecewise spectrum and error benchmarks** (`eq:nc_def`, `zncases`, `eq:Zn_Err`):
   `cdModeCutoff`, `cdZPiecewise`, `cdZFracError`, uniform regime bounds, and the 10%
   ($\alpha = 10, n_c = 1$) and 1% ($\alpha = 50, n_c = 7$) benchmarks.
3. **Broad-well normalization and series PDF** (`AnBW`, `eq:CD_BW_B_int2-Ed1`, `PdfBWnew`):
   `cdAnBW`, `cdBBW`, normalization limit via `Fourier.tendsto_sum_mul_sin_div_sq_add`, and
   `cdPDFBWSeries`.
4. **Jacobi $\vartheta_3'$ elliptic formula and tail suppression** (`eq:PDF_CD_BW_elliptic`):
   `Real.jacobiTheta3` to `Real.jacobiTheta₂Cos` bridge, `cdPDFBWTheta`, and exponential tail
   suppression relative to `driftFreeTailPDF`.
5. **Broad-well mean e-folds and shifted $\delta\mathcal{N}$ PDF** (`Nave-new`, `Nave-new1`):
   `cdMeanNBWSeries`, `cdMeanNBWClosed` via `Fourier.hasSum_mul_sin_div_sq_add_sq`, asymptotic
   equivalence to `cdClassicalEfolds`, shifted $\delta\mathcal{N}$ PDFs, and non-vacuity.
-/

namespace Papers.arxiv_2606_00176

open MeasureTheory Set Filter

public section

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hnn : ∀ t, 0 < t → 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hd t).deriv]; exact hnn t (by simpa using ht)
  simpa [hf0] using hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 :=
  sub_nonneg.mp <| nonneg_of_deriv_nonneg (by norm_num)
    (fun t ↦ ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
    (fun t ht ↦ sub_nonneg.mpr (Real.sin_ge_sub_cube ht.le)) hx

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 :=
  sub_nonneg.mp <| nonneg_of_deriv_nonneg (by norm_num)
    (fun t ↦ ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring))
    (fun t ht ↦ sub_nonneg.mpr (cos_le_taylor4 ht.le)) hx

private lemma taylor6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x :=
  sub_nonneg.mp <| nonneg_of_deriv_nonneg (by norm_num)
    (fun t ↦ ((Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
      ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv (by ring))
    (fun t ht ↦ sub_nonneg.mpr (sin_le_taylor5 ht.le)) hx

private lemma tan_le_div_one_sub_sq_div_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.tan x ≤ x / (1 - x ^ 2 / 2) := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_le_div₀ hx0 (Real.sin_le hx0) (by nlinarith) Real.one_sub_sq_div_two_le_cos

/-! ### 1. Broad-Well Phase Shift, Wavenumber, and Eigenvalues -/

section BroadWellSpectrum

/-- Broad-well phase shift $\xi_n^{\mathrm{BW}} = (2/\alpha)(n+1)\pi$ (`eq:epsilon_Z_BW`). -/
noncomputable def cdXiBW (alpha : ℝ) (n : ℕ) : ℝ := (2 / alpha) * ((n + 1 : ℝ) * Real.pi)
/-- Definitional equality for `cdXiBW`. -/
lemma cdXiBW_def (alpha : ℝ) :
    cdXiBW alpha = fun n : ℕ ↦ (2 / alpha) * ((n + 1 : ℝ) * Real.pi) := by ext n; rw [cdXiBW]
/-- Pointwise evaluation of `cdXiBW`. -/
@[simp] lemma cdXiBW_apply (alpha : ℝ) (n : ℕ) :
    cdXiBW alpha n = (2 / alpha) * ((n + 1 : ℝ) * Real.pi) := by rw [cdXiBW]

/-- Broad-well wavenumber $\mathcal{Z}_n^{\mathrm{BW}} = (n+1)\pi(1 - 2/\alpha)$
(`eq:epsilon_Z_BW`). -/
noncomputable def cdZBW (alpha : ℝ) (n : ℕ) : ℝ := (n + 1 : ℝ) * Real.pi * (1 - 2 / alpha)
/-- Definitional equality for `cdZBW`. -/
lemma cdZBW_def (alpha : ℝ) :
    cdZBW alpha = fun n : ℕ ↦ (n + 1 : ℝ) * Real.pi * (1 - 2 / alpha) := by ext n; rw [cdZBW]
/-- Pointwise evaluation of `cdZBW`. -/
@[simp] lemma cdZBW_apply (alpha : ℝ) (n : ℕ) :
    cdZBW alpha n = (n + 1 : ℝ) * Real.pi * (1 - 2 / alpha) := by rw [cdZBW]

/-- Relation $\mathcal{Z}_n^{\mathrm{BW}} = (n+1)\pi - \xi_n^{\mathrm{BW}}$. -/
lemma cdZBW_eq_sub (alpha : ℝ) (n : ℕ) :
    cdZBW alpha n = (n + 1 : ℝ) * Real.pi - cdXiBW alpha n := by
  rw [cdZBW_apply, cdXiBW_apply]; ring

/-- Strict positivity of `cdZBW alpha n` for $\alpha > 2$. -/
theorem cdZBW_pos {alpha : ℝ} (halpha : 2 < alpha) (n : ℕ) : 0 < cdZBW alpha n := by
  rw [cdZBW_apply]
  have hc : 0 < 1 - 2 / alpha := sub_pos.mpr ((div_lt_one (by linarith)).mpr halpha)
  positivity

/-- Strict bounds $0 < \xi_n < \xi_n^{\mathrm{BW}}$ for $\alpha > 0$. -/
theorem cdXi_lt_cdXiBW {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ) :
    0 < cdXi alpha n ∧ cdXi alpha n < cdXiBW alpha n := by
  have hmem := cdXi_mem_Ioo halpha n
  refine ⟨hmem.1, ?_⟩
  have hlt := (Real.lt_tan hmem.1 hmem.2).trans_eq (cdXi_tan_eq halpha n)
  rw [cdXiBW_apply]; nlinarith [div_pos two_pos halpha, hmem.1]

/-- Quadratic error bound $0 < \xi_n^{\mathrm{BW}} - \xi_n \le 2 (\xi_n^{\mathrm{BW}})^2$
whenever $\alpha > 0$ and $\xi_n^{\mathrm{BW}} \le 1$ (`eq:epsilon_Z_BW`). -/
theorem cdXiBW_sub_cdXi_le {alpha : ℝ} (halpha : 0 < alpha) {n : ℕ} (hle : cdXiBW alpha n ≤ 1) :
    0 < cdXiBW alpha n - cdXi alpha n ∧ cdXiBW alpha n - cdXi alpha n ≤ 2 * cdXiBW alpha n ^ 2 := by
  obtain ⟨hpos, hlt⟩ := cdXi_lt_cdXiBW halpha n
  refine ⟨sub_pos.mpr hlt, ?_⟩
  have hxi1 : cdXi alpha n ≤ 1 := hlt.le.trans hle
  have htan := tan_le_div_one_sub_sq_div_two hpos.le hxi1
  have heq : cdXiBW alpha n - cdXi alpha n =
      (Real.tan (cdXi alpha n) - cdXi alpha n) + (2 / alpha) * cdXi alpha n := by
    rw [cdXi_tan_eq halpha n, cdXiBW_apply]; ring
  have h1 : Real.tan (cdXi alpha n) - cdXi alpha n ≤ cdXiBW alpha n ^ 2 := by
    have hden : 0 < 1 - cdXi alpha n ^ 2 / 2 := by nlinarith
    have h2 : 2 - cdXi alpha n ^ 2 ≠ 0 := by linarith
    have hr : cdXi alpha n / (1 - cdXi alpha n ^ 2 / 2) - cdXi alpha n =
        cdXi alpha n ^ 3 / (2 - cdXi alpha n ^ 2) := by field_simp [hden.ne', h2]; ring
    have hs := div_le_self (by positivity : 0 ≤ cdXi alpha n ^ 3) (by nlinarith : 1 ≤
      2 - cdXi alpha n ^ 2)
    have hc : cdXi alpha n ^ 3 ≤ cdXi alpha n ^ 2 := by nlinarith
    nlinarith
  have hpi1 : (1 : ℝ) ≤ (n + 1 : ℝ) * Real.pi := by
    have : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith [Real.pi_gt_three]
  have h2a : 2 / alpha ≤ cdXiBW alpha n := by
    rw [cdXiBW_apply]; exact le_mul_of_one_le_right (div_nonneg zero_le_two halpha.le) hpi1
  nlinarith

/-- Quadratic error bound $0 < \mathcal{Z}_n - \mathcal{Z}_n^{\mathrm{BW}} \le
2 (\xi_n^{\mathrm{BW}})^2$ whenever $\alpha > 0$ and $\xi_n^{\mathrm{BW}} \le 1$. -/
theorem cdZ_sub_cdZBW_le {alpha : ℝ} (halpha : 0 < alpha) {n : ℕ} (hle : cdXiBW alpha n ≤ 1) :
    0 < cdZ alpha n - cdZBW alpha n ∧ cdZ alpha n - cdZBW alpha n ≤ 2 * cdXiBW alpha n ^ 2 := by
  rw [show cdZ alpha n - cdZBW alpha n = cdXiBW alpha n - cdXi alpha n by
    rw [cdZ_apply, cdZBW_eq_sub]; ring]
  exact cdXiBW_sub_cdXi_le halpha hle

/-- Broad-well quantized eigenvalue $\Lambda_n^{\mathrm{BW}}$ (`eq:CD_diff_dom_Lambda_n_BW`). -/
noncomputable def cdLambdaBW (eps alpha : ℝ) (n : ℕ) : ℝ :=
  (alpha ^ 2 / (8 * eps)) * (1 + 4 * Real.pi ^ 2 * (n + 1 : ℝ) ^ 2 / alpha ^ 2)
/-- Definitional equality for `cdLambdaBW`. -/
lemma cdLambdaBW_def (eps alpha : ℝ) : cdLambdaBW eps alpha = fun n : ℕ ↦
    (alpha ^ 2 / (8 * eps)) * (1 + 4 * Real.pi ^ 2 * (n + 1 : ℝ) ^ 2 / alpha ^ 2) := by
  ext n; rw [cdLambdaBW]
/-- Pointwise evaluation of `cdLambdaBW`. -/
@[simp] lemma cdLambdaBW_apply (eps alpha : ℝ) (n : ℕ) : cdLambdaBW eps alpha n =
    (alpha ^ 2 / (8 * eps)) * (1 + 4 * Real.pi ^ 2 * (n + 1 : ℝ) ^ 2 / alpha ^ 2) := by
  rw [cdLambdaBW]

/-- Exact residual bound $0 < \Lambda_n^{\mathrm{BW}} - \Lambda_n \le
2 (n+1)^2 \pi^2 / (\alpha \varepsilon)$ for all $\varepsilon > 0$, $\alpha > 0$, $n$
(`eq:CD_diff_dom_Lambda_n_BW`). -/
theorem cdLambdaBW_sub_cdLambda_bounds {eps alpha : ℝ} (heps : 0 < eps) (halpha : 0 < alpha)
    (n : ℕ) :
    0 < cdLambdaBW eps alpha n - cdLambda eps alpha n ∧
      cdLambdaBW eps alpha n - cdLambda eps alpha n ≤
        2 * (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / (alpha * eps) := by
  have hdiff : cdLambdaBW eps alpha n - cdLambda eps alpha n =
      cdXi alpha n * (2 * (n + 1 : ℝ) * Real.pi - cdXi alpha n) / (2 * eps) := by
    rw [cdLambdaBW_apply, cdLambda_apply, cdZ_apply]; field_simp [heps.ne', halpha.ne']; ring
  obtain ⟨hxi_pos, hxi_lt⟩ := cdXi_lt_cdXiBW halpha n
  have hmem := cdXi_mem_Ioo halpha n
  have hfac_pos : 0 < 2 * (n + 1 : ℝ) * Real.pi - cdXi alpha n := by
    have : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith [Real.pi_pos, hmem.2]
  rw [hdiff]
  refine ⟨div_pos (mul_pos hxi_pos hfac_pos) (by positivity), ?_⟩
  have hnum := mul_lt_mul'' hxi_lt (sub_lt_self _ hxi_pos) hxi_pos.le hfac_pos.le
  refine (div_lt_div_of_pos_right hnum (by positivity)).le.trans_eq ?_
  rw [cdXiBW_apply]; field_simp [heps.ne', halpha.ne']

end BroadWellSpectrum

/-! ### 2. Piecewise Spectrum Construction and Fractional Error Bounds -/

section PiecewiseSpectrum

/-- Mode transition cutoff
$n_c = \lfloor \frac{1}{2}(\frac{\alpha}{\pi} - 1) \rfloor$ (`eq:nc_def`). -/
noncomputable def cdModeCutoff (alpha : ℝ) : ℤ :=
  Int.floor ((1 / 2 : ℝ) * (alpha / Real.pi - 1))
/-- Definitional equality for `cdModeCutoff`. -/
lemma cdModeCutoff_def :
    cdModeCutoff = fun alpha : ℝ ↦ Int.floor ((1 / 2 : ℝ) * (alpha / Real.pi - 1)) := by
  ext alpha; rw [cdModeCutoff]
/-- Pointwise evaluation of `cdModeCutoff`. -/
@[simp] lemma cdModeCutoff_apply (alpha : ℝ) :
    cdModeCutoff alpha = Int.floor ((1 / 2 : ℝ) * (alpha / Real.pi - 1)) := by
  rw [cdModeCutoff]

/-- Piecewise wavenumber construction $\mathcal{Z}_n^{\mathrm{Piecewise}}$ (`zncases`). -/
noncomputable def cdZPiecewise (alpha : ℝ) (n : ℕ) : ℝ :=
  if (n : ℤ) ≤ cdModeCutoff alpha then cdZBW alpha n
  else (2 * n + 1 : ℝ) * (Real.pi / 2) * (1 + 2 * alpha / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2))
/-- Definitional equality for `cdZPiecewise`. -/
lemma cdZPiecewise_def (alpha : ℝ) : cdZPiecewise alpha = fun n : ℕ ↦
    if (n : ℤ) ≤ cdModeCutoff alpha then cdZBW alpha n
    else (2 * n + 1 : ℝ) * (Real.pi / 2) *
      (1 + 2 * alpha / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) := by ext n; rw [cdZPiecewise]
/-- Pointwise evaluation of `cdZPiecewise`. -/
@[simp] lemma cdZPiecewise_apply (alpha : ℝ) (n : ℕ) : cdZPiecewise alpha n =
    if (n : ℤ) ≤ cdModeCutoff alpha then cdZBW alpha n
    else (2 * n + 1 : ℝ) * (Real.pi / 2) *
      (1 + 2 * alpha / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) := by rw [cdZPiecewise]

/-- Piecewise formula for $n \le n_c$. -/
lemma cdZPiecewise_eq_cdZBW_of_le {alpha : ℝ} {n : ℕ} (h : (n : ℤ) ≤ cdModeCutoff alpha) :
    cdZPiecewise alpha n = cdZBW alpha n := by
  rw [cdZPiecewise_apply, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- Piecewise formula for $n > n_c$. -/
lemma cdZPiecewise_eq_nw_of_gt {alpha : ℝ} {n : ℕ} (h : cdModeCutoff alpha < (n : ℤ)) :
    cdZPiecewise alpha n =
      (2 * n + 1 : ℝ) * (Real.pi / 2) + alpha / ((2 * n + 1 : ℝ) * Real.pi) := by
  rw [cdZPiecewise_apply, ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le.mpr h)]
  have hpos : (0 : ℝ) < (2 * n + 1 : ℝ) := by positivity
  field_simp [hpos.ne', Real.pi_ne_zero]

/-- Fractional error $|\mathcal{Z}_n - \mathcal{Z}_n^{\mathrm{Piecewise}}| / \mathcal{Z}_n$
(`eq:Zn_Err`). -/
noncomputable def cdZFracError (alpha : ℝ) (n : ℕ) : ℝ :=
  |cdZ alpha n - cdZPiecewise alpha n| / cdZ alpha n
/-- Definitional equality for `cdZFracError`. -/
lemma cdZFracError_def (alpha : ℝ) :
    cdZFracError alpha = fun n : ℕ ↦ |cdZ alpha n - cdZPiecewise alpha n| / cdZ alpha n := by
  ext n; rw [cdZFracError]
/-- Pointwise evaluation of `cdZFracError`. -/
@[simp] lemma cdZFracError_apply (alpha : ℝ) (n : ℕ) :
    cdZFracError alpha n = |cdZ alpha n - cdZPiecewise alpha n| / cdZ alpha n := by
  rw [cdZFracError]

/-- Above $n_c$, the narrow-well parameter $\alpha/((2n+1)\pi)$ is strictly less than $1$. -/
theorem alpha_div_lt_one_of_gt_cdModeCutoff {alpha : ℝ} {n : ℕ}
    (h : cdModeCutoff alpha < (n : ℤ)) :
    alpha / ((2 * n + 1 : ℝ) * Real.pi) < 1 := by
  rw [cdModeCutoff_apply] at h
  have hlt : (1 / 2 : ℝ) * (alpha / Real.pi - 1) < (n : ℝ) := by exact_mod_cast Int.floor_lt.mp h
  rw [div_lt_one (by positivity)]
  exact (div_lt_iff₀ Real.pi_pos).mp (by linarith)

private lemma lt_cdXi_of_tan_lt {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ) {L : ℝ}
    (hL0 : 0 < L) (hLpi : L < Real.pi / 2)
    (htan : Real.tan L < (2 / alpha) * ((n + 1 : ℝ) * Real.pi - L)) : L < cdXi alpha n := by
  by_contra hle
  have hmono : StrictMonoOn (fun x ↦ Real.tan x - (2 / alpha) * ((n + 1 : ℝ) * Real.pi - x))
      (Ioo 0 (Real.pi / 2)) := fun a ha b hb h ↦ by
    linarith [Real.strictMonoOn_tan ⟨lt_trans (neg_lt_zero.mpr Real.pi_div_two_pos) ha.1, ha.2⟩
      ⟨lt_trans (neg_lt_zero.mpr Real.pi_div_two_pos) hb.1, hb.2⟩ h,
      mul_lt_mul_of_pos_left (sub_lt_sub_left h ((n + 1 : ℝ) * Real.pi)) (div_pos two_pos halpha)]
  rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
  · have := cdXi_tan_eq halpha n; rw [heq] at this; linarith
  · have hfa := hmono (cdXi_mem_Ioo halpha n) ⟨hL0, hLpi⟩ hlt
    dsimp only at hfa; rw [cdXi_tan_eq halpha n, sub_self] at hfa; linarith

private lemma tan_delta_eq {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ) :
    let delta := Real.pi / 2 - cdXi alpha n
    let M := (2 * n + 1 : ℝ) * (Real.pi / 2)
    let r := alpha / ((2 * n + 1 : ℝ) * Real.pi)
    delta ∈ Ioo 0 (Real.pi / 2) ∧ Real.tan delta = r / (1 + delta / M) := by
  intro delta M r
  have hmem := cdXi_mem_Ioo halpha n
  have hdel : delta ∈ Ioo 0 (Real.pi / 2) := ⟨sub_pos.mpr hmem.2, sub_lt_self _ hmem.1⟩
  refine ⟨hdel, ?_⟩
  have htan_sub : Real.tan (cdXi alpha n) = Real.cos delta / Real.sin delta := by
    rw [Real.tan_eq_sin_div_cos, ← Real.cos_pi_div_two_sub delta, ← Real.sin_pi_div_two_sub delta]
    congr 2 <;> dsimp [delta] <;> ring
  have hcd := cdXi_tan_eq halpha n
  have harg : (n + 1 : ℝ) * Real.pi - cdXi alpha n = M + delta := by dsimp [M, delta]; ring
  rw [htan_sub, harg] at hcd
  have hMpos : 0 < M := by dsimp [M]; positivity
  have h2M : 2 * M = (2 * n + 1 : ℝ) * Real.pi := by dsimp [M]; ring
  rw [Real.tan_eq_sin_div_cos, ← inv_div (Real.cos delta) (Real.sin delta), hcd]
  dsimp [r]; rw [← h2M]
  have hMdel : M + delta ≠ 0 := by linarith [hdel.1]
  have h1del : 1 + delta / M ≠ 0 := by linarith [div_pos hdel.1 hMpos]
  field_simp [halpha.ne', hMpos.ne', hMdel, h1del]

private lemma lt_delta_of_tan_lt {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ) {L : ℝ}
    (hL0 : 0 < L) (hLpi : L < Real.pi / 2)
    (htan : Real.tan L < (alpha / ((2 * n + 1 : ℝ) * Real.pi)) /
      (1 + L / ((2 * n + 1 : ℝ) * (Real.pi / 2)))) : L < Real.pi / 2 - cdXi alpha n := by
  obtain ⟨hdel, htan_del⟩ := tan_delta_eq halpha n
  set M := (2 * n + 1 : ℝ) * (Real.pi / 2)
  set r := alpha / ((2 * n + 1 : ℝ) * Real.pi)
  have hM : 0 < M := by positivity
  have hr : 0 < r := by positivity
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
  · rw [← heq] at htan; linarith
  · have hmono : StrictMonoOn (fun x ↦ Real.tan x - r / (1 + x / M)) (Ioo 0 (Real.pi / 2)) :=
      fun a ha b hb h ↦ by
        linarith [Real.strictMonoOn_tan ⟨lt_trans (neg_lt_zero.mpr Real.pi_div_two_pos) ha.1, ha.2⟩
          ⟨lt_trans (neg_lt_zero.mpr Real.pi_div_two_pos) hb.1, hb.2⟩ h,
          div_lt_div_of_pos_left hr (by linarith [div_pos ha.1 hM])
            (add_lt_add_right (div_lt_div_of_pos_right h hM) 1)]
    have hfa := hmono hdel ⟨hL0, hLpi⟩ hlt
    dsimp only at hfa; change Real.tan (Real.pi / 2 - cdXi alpha n) = _ at htan_del
    rw [htan_del, sub_self] at hfa; linarith

/-- General fractional-error bound for $n \le n_c$ when $\xi_n^{\mathrm{BW}} \le 1$ and
$\alpha > 2$. -/
theorem cdZFracError_le_of_le_cdModeCutoff {alpha : ℝ} (halpha : 2 < alpha) {n : ℕ}
    (hn : (n : ℤ) ≤ cdModeCutoff alpha) (hle : cdXiBW alpha n ≤ 1) :
    cdZFracError alpha n ≤ 2 * cdXiBW alpha n ^ 2 / cdZ alpha n := by
  have ha0 : 0 < alpha := by linarith
  obtain ⟨hpos, hbound⟩ := cdZ_sub_cdZBW_le ha0 hle
  rw [cdZFracError_apply, cdZPiecewise_eq_cdZBW_of_le hn, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right hbound (cdZ_pos ha0 n).le

/-- General uniform fractional-error bound for $n > n_c$ (`eq:Zn_Err`, `zncases`). -/
theorem cdZFracError_le_of_gt_cdModeCutoff {alpha : ℝ} (halpha : 0 < alpha) {n : ℕ}
    (hn : cdModeCutoff alpha < (n : ℤ)) :
    let r := alpha / ((2 * n + 1 : ℝ) * Real.pi)
    0 < r ∧ r < 1 ∧ cdZ alpha n < cdZPiecewise alpha n ∧
      cdZFracError alpha n ≤
        (2 * r ^ 2 / ((2 * n + 1 : ℝ) * Real.pi) + r ^ 3) / ((2 * n + 1 : ℝ) * (Real.pi / 2)) := by
  intro r
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt : r < 1 := alpha_div_lt_one_of_gt_cdModeCutoff hn
  set delta := Real.pi / 2 - cdXi alpha n
  set M := (2 * n + 1 : ℝ) * (Real.pi / 2)
  have hM_pos : 0 < M := by positivity
  obtain ⟨hdel, htan_del⟩ := tan_delta_eq halpha n
  change Real.tan delta = r / (1 + delta / M) at htan_del
  have hdel0 : 0 < delta := hdel.1
  have hdel_lt_r : delta < r :=
    ((Real.lt_tan hdel.1 hdel.2).trans_eq htan_del).trans
      (div_lt_self hr_pos (by linarith [div_pos hdel0 hM_pos]))
  have hz_eq : cdZ alpha n = M + delta := by dsimp [M, delta]; rw [cdZ_apply]; ring
  have hpw_eq : cdZPiecewise alpha n = M + r := by rw [cdZPiecewise_eq_nw_of_gt hn]
  have hz_lt : cdZ alpha n < cdZPiecewise alpha n := by linarith
  have hdiff_le : r - delta ≤ 2 * r ^ 2 / ((2 * n + 1 : ℝ) * Real.pi) + r ^ 3 := by
    have hdel1 : delta ≤ 1 := hdel_lt_r.le.trans hr_lt.le
    have htan_le := tan_le_div_one_sub_sq_div_two hdel0.le hdel1
    have h1 : r - Real.tan delta ≤ 2 * r ^ 2 / ((2 * n + 1 : ℝ) * Real.pi) := by
      have hne : 1 + delta / M ≠ 0 := by linarith [div_pos hdel0 hM_pos]
      have hr1 : r - Real.tan delta = r * (delta / M) / (1 + delta / M) := by
        rw [htan_del]; field_simp [hne]; ring
      have hr2 := div_le_self (mul_nonneg hr_pos.le (div_nonneg hdel0.le hM_pos.le))
        (by linarith [div_pos hdel0 hM_pos] : 1 ≤ 1 + delta / M)
      have hr3 : r * (delta / M) ≤ r ^ 2 / M := by
        rw [mul_div_assoc', sq]; exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdel_lt_r.le hr_pos.le) hM_pos.le
      refine (hr1 ▸ hr2.trans hr3).trans_eq ?_
      dsimp [M]; field_simp [(by positivity : (2 * n + 1 : ℝ) ≠ 0), Real.pi_ne_zero]
    have h2 : Real.tan delta - delta ≤ r ^ 3 := by
      have hden : 0 < 1 - delta ^ 2 / 2 := by nlinarith
      have h2d : 1 ≤ 2 - delta ^ 2 := by nlinarith
      have hr : delta / (1 - delta ^ 2 / 2) - delta = delta ^ 3 / (2 - delta ^ 2) := by
        field_simp [hden.ne', (by linarith : 2 - delta ^ 2 ≠ 0)]; ring
      have hs := div_le_self (pow_nonneg hdel0.le 3) h2d
      have hpow : delta ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hdel0.le hdel_lt_r.le 3
      linarith
    linarith
  refine ⟨hr_pos, hr_lt, hz_lt, ?_⟩
  rw [cdZFracError_apply, abs_of_neg (sub_neg.mpr hz_lt), neg_sub, hpw_eq, hz_eq,
    add_sub_add_left_eq_sub]
  exact div_le_div₀ (by linarith [hdel_lt_r]) hdiff_le hM_pos (by linarith [hdel0])

private lemma cdModeCutoff_eq_of_bounds {alpha : ℝ} {k : ℤ} (hk : (0 : ℝ) ≤ 2 * k + 1)
    (hlo : (2 * k + 1 : ℝ) * 3.15 ≤ alpha) (hhi : alpha ≤ (2 * k + 3 : ℝ) * 3.14) :
    cdModeCutoff alpha = k := by
  rw [cdModeCutoff_apply, Int.floor_eq_iff]
  have hpi1 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
  have h1 : (2 * (k : ℝ) + 1) * Real.pi ≤ alpha := by nlinarith
  have h2 : alpha < (2 * (k : ℝ) + 3) * Real.pi := by nlinarith
  constructor
  · have := (le_div_iff₀ Real.pi_pos).mpr h1; linarith
  · have := (div_lt_iff₀ Real.pi_pos).mpr h2; linarith

private lemma cdZFracError_bw_lt_of_lt_cdXi {alpha q : ℝ} (ha : 0 < alpha) (hq : q < 1) {n : ℕ}
    (hn : (n : ℤ) ≤ cdModeCutoff alpha)
    (hlt : ((n + 1 : ℝ) * Real.pi * (2 / alpha - q)) / (1 - q) < cdXi alpha n) :
    cdZFracError alpha n < q := by
  have hz := cdZ_pos ha n
  have hpos : 0 < cdZ alpha n - cdZBW alpha n := by
    rw [cdZ_apply, cdZBW_eq_sub]; linarith [(cdXi_lt_cdXiBW ha n).2]
  rw [cdZFracError_apply, cdZPiecewise_eq_cdZBW_of_le hn, abs_of_pos hpos, div_lt_iff₀ hz,
    cdZ_apply, cdZBW_eq_sub, cdXiBW_apply]
  rw [div_lt_iff₀ (sub_pos.mpr hq)] at hlt; linarith

private lemma cdZFracError_nw_lt_of_lt_delta {alpha q : ℝ} (ha : 0 < alpha) (hq : 0 < q)
    {n : ℕ} (hn : cdModeCutoff alpha < (n : ℤ))
    (hlt : (alpha / ((2 * n + 1 : ℝ) * Real.pi) - q * ((2 * n + 1 : ℝ) * (Real.pi / 2))) /
      (1 + q) < Real.pi / 2 - cdXi alpha n) :
    cdZFracError alpha n < q := by
  set M := (2 * n + 1 : ℝ) * (Real.pi / 2)
  set r := alpha / ((2 * n + 1 : ℝ) * Real.pi)
  have hM : 0 < M := by positivity
  have hr : 0 < r := by positivity
  obtain ⟨hdel, htan⟩ := tan_delta_eq ha n
  change Real.tan (Real.pi / 2 - cdXi alpha n) = r / (1 + (Real.pi / 2 - cdXi alpha n) / M) at htan
  have hdel_lt : Real.pi / 2 - cdXi alpha n < r :=
    ((Real.lt_tan hdel.1 hdel.2).trans_eq htan).trans
      (div_lt_self hr (by linarith [div_pos hdel.1 hM]))
  have hz : cdZ alpha n = M + (Real.pi / 2 - cdXi alpha n) := by dsimp [M]; rw [cdZ_apply]; ring
  have hpw : cdZPiecewise alpha n = M + r := by rw [cdZPiecewise_eq_nw_of_gt hn]
  rw [cdZFracError_apply, abs_of_neg (by linarith), neg_sub, hpw, hz, add_sub_add_left_eq_sub,
    div_lt_iff₀ (by linarith [hdel.1])]
  rw [div_lt_iff₀ (by linarith)] at hlt; linarith

/-- Benchmark cutoff value $n_c(10) = 1$ (Section 4.3.2). -/
theorem cdModeCutoff_ten : cdModeCutoff 10 = 1 :=
  cdModeCutoff_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)

/-- Benchmark fractional error bound $\Delta \mathcal{Z}_n / \mathcal{Z}_n < 1/10$ for all $n$
at $\alpha = 10$ (`fig:CD_Zn`). -/
theorem cdZFracError_ten_lt : ∀ n : ℕ, cdZFracError 10 n < 1 / 10 := by
  intro n
  have ha : (0 : ℝ) < 10 := by norm_num
  have hpi1 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
  by_cases hn : (n : ℤ) ≤ cdModeCutoff 10
  · have hn' := hn; rw [cdModeCutoff_ten] at hn'
    have hn1 : (n : ℝ) + 1 ≤ 2 := by exact_mod_cast (by omega : n + 1 ≤ 2)
    have hn0 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    set L : ℝ := ((n : ℝ) + 1) * Real.pi / 9
    have hL0 : 0 < L := by positivity
    have hL_le : L ≤ 2 * 3.15 / 9 := by dsimp [L]; nlinarith
    have hden : 0.755 ≤ 1 - L ^ 2 / 2 := by nlinarith
    have h1 := (tan_le_div_one_sub_sq_div_two hL0.le (by linarith)).trans
      (div_le_div_of_nonneg_left hL0.le (by norm_num) hden)
    have h2 : L / 0.755 < (8 / 5 : ℝ) * L :=
      div_lt_iff₀ (by norm_num) |>.mpr (by linarith)
    have htan : Real.tan L < (2 / 10 : ℝ) * ((n + 1 : ℝ) * Real.pi - L) := by
      rw [show (2 / 10 : ℝ) * ((n + 1 : ℝ) * Real.pi - L) = (8 / 5 : ℝ) * L by dsimp [L]; ring]
      linarith
    refine cdZFracError_bw_lt_of_lt_cdXi ha (by norm_num) hn ?_
    rw [show ((n + 1 : ℝ) * Real.pi * (2 / 10 - 1 / 10)) / (1 - 1 / 10) = L by dsimp [L]; ring]
    exact lt_cdXi_of_tan_lt ha n hL0 (by linarith) htan
  · have hgt : cdModeCutoff 10 < (n : ℤ) := lt_of_not_ge hn
    have hgt1 : 1 < (n : ℤ) := by rwa [cdModeCutoff_ten] at hgt
    have hn2 : (5 : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast (by omega : 5 ≤ 2 * n + 1)
    set M := (2 * n + 1 : ℝ) * (Real.pi / 2)
    set r := (10 : ℝ) / ((2 * n + 1 : ℝ) * Real.pi)
    have hM : 5 * 3.14 / 2 ≤ M := by dsimp [M]; nlinarith
    have hr : r < 10 / (5 * 3.14) := by
      dsimp [r]; exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith)
    have hneg : (r - (1 / 10 : ℝ) * M) / (1 + 1 / 10) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by norm_num)
    exact cdZFracError_nw_lt_of_lt_delta ha (by norm_num) hgt
      (hneg.trans (tan_delta_eq ha n).1.1)

/-- Benchmark cutoff value $n_c(50) = 7$ (Section 4.3.2). -/
theorem cdModeCutoff_fifty : cdModeCutoff 50 = 7 :=
  cdModeCutoff_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)

/-- Benchmark fractional error bound $\Delta \mathcal{Z}_n / \mathcal{Z}_n < 1/100$ for all $n$
at $\alpha = 50$ (`fig:CD_Zn`). -/
theorem cdZFracError_fifty_lt : ∀ n : ℕ, cdZFracError 50 n < 1 / 100 := by
  intro n
  have ha : (0 : ℝ) < 50 := by norm_num
  have hpi1 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
  by_cases hn : (n : ℤ) ≤ cdModeCutoff 50
  · have hn' := hn; rw [cdModeCutoff_fifty] at hn'
    have hn8 : (n : ℝ) + 1 ≤ 8 := by exact_mod_cast (by omega : n + 1 ≤ 8)
    have hn0 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    set L : ℝ := ((n : ℝ) + 1) * Real.pi / 33
    have hL0 : 0 < L := by positivity
    have hL_le : L ≤ 8 * 3.15 / 33 := by dsimp [L]; nlinarith
    have hL_sq : L ^ 2 ≤ 0.585 := by nlinarith
    have hLpi : L < Real.pi / 2 := by linarith
    have hcos_pos : 0 < Real.cos L := Real.cos_pos_of_mem_Ioo ⟨by linarith, hLpi⟩
    have hpoly : 25 * (1 - L ^ 2 / 6 + L ^ 4 / 120) <
        32 * (1 - L ^ 2 / 2 + L ^ 4 / 24 - L ^ 6 / 720) := by
      set t := L ^ 2
      have hlin : (0 : ℝ) < 2520 - 4260 * t := by linarith
      have hcub : 0 ≤ t ^ 2 * (405 - 16 * t) := mul_nonneg (sq_nonneg t) (by linarith [sq_nonneg L])
      have hid : 32 * (1 - t / 2 + t ^ 2 / 24 - t ^ 3 / 720) - 25 * (1 - t / 6 + t ^ 2 / 120) =
          ((2520 - 4260 * t) + t ^ 2 * (405 - 16 * t)) / 360 := by ring
      linarith
    have hsin_lt : 25 * Real.sin L < 32 * L * Real.cos L := by
      have h1 : 25 * Real.sin L ≤ 25 * L * (1 - L ^ 2 / 6 + L ^ 4 / 120) := by
        nlinarith [sin_le_taylor5 hL0.le]
      have h2 : 32 * L * (1 - L ^ 2 / 2 + L ^ 4 / 24 - L ^ 6 / 720) ≤ 32 * L * Real.cos L := by
        nlinarith [taylor6_le_cos hL0.le]
      have h3 : 25 * L * (1 - L ^ 2 / 6 + L ^ 4 / 120) <
          32 * L * (1 - L ^ 2 / 2 + L ^ 4 / 24 - L ^ 6 / 720) := by
        nlinarith [mul_lt_mul_of_pos_left hpoly hL0]
      linarith
    have htan : Real.tan L < (2 / 50 : ℝ) * ((n + 1 : ℝ) * Real.pi - L) := by
      rw [Real.tan_eq_sin_div_cos,
        show (2 / 50 : ℝ) * ((n + 1 : ℝ) * Real.pi - L) = (32 / 25 : ℝ) * L by dsimp [L]; ring,
        div_lt_iff₀ hcos_pos]
      linarith
    refine cdZFracError_bw_lt_of_lt_cdXi ha (by norm_num) hn ?_
    rw [show ((n + 1 : ℝ) * Real.pi * (2 / 50 - 1 / 100)) / (1 - 1 / 100) = L by dsimp [L]; ring]
    exact lt_cdXi_of_tan_lt ha n hL0 hLpi htan
  · have hgt : cdModeCutoff 50 < (n : ℤ) := lt_of_not_ge hn
    have hgt7 : 7 < (n : ℤ) := by rwa [cdModeCutoff_fifty] at hgt
    have hn17 : (17 : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast (by omega : 17 ≤ 2 * n + 1)
    set M := (2 * n + 1 : ℝ) * (Real.pi / 2)
    set r := (50 : ℝ) / ((2 * n + 1 : ℝ) * Real.pi)
    have hM_ge : 26.69 ≤ M := by
      dsimp [M]; calc (26.69 : ℝ) = 17 * (3.14 / 2) := by norm_num
        _ ≤ (2 * n + 1 : ℝ) * (Real.pi / 2) := by gcongr
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hrM : r * M = 25 := by
      dsimp [r, M]; field_simp [(by positivity : (2 * n + 1 : ℝ) ≠ 0), Real.pi_ne_zero]; ring
    have hr_le : r ≤ 25 / 26.69 :=
      (eq_div_of_mul_eq (by linarith) hrM).trans_le
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM_ge)
    refine cdZFracError_nw_lt_of_lt_delta ha (by norm_num) hgt ?_
    by_cases heasy : r ≤ M / 100
    · dsimp [r, M] at heasy
      exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
        (tan_delta_eq ha n).1.1
    · have heasy' : M < 100 * r := by linarith
      set L : ℝ := (r - (1 / 100 : ℝ) * M) / (1 + 1 / 100)
      have hL0 : 0 < L := div_pos (by linarith) (by norm_num)
      have hL_le : L ≤ 0.664 := by
        dsimp [L]; rw [div_le_iff₀ (by norm_num)]; linarith
      have hden1 : 0.779 ≤ 1 - L ^ 2 / 2 := by nlinarith
      have hden2 : 1 + L / M ≤ 1.025 := by
        have := div_le_div₀ (by norm_num) hL_le (by norm_num) hM_ge; linarith
      have hLr : L < 0.71 * r := by
        have hM_sq : 712 ≤ M ^ 2 := by nlinarith
        have h712 : 712 * r ≤ M ^ 2 * r := mul_le_mul_of_nonneg_right hM_sq hr_pos.le
        have h25 : M ^ 2 * r = 25 * M := by rw [sq, mul_assoc, mul_comm M r, hrM]; ring
        have hMr : 712 * r ≤ 25 * M := by linarith
        dsimp [L]; rw [div_lt_iff₀ (by norm_num)]; linarith
      have htan_lt : Real.tan L < r / (1 + L / M) :=
        (tan_le_div_one_sub_sq_div_two hL0.le (by linarith)).trans_lt
          ((div_lt_div_iff₀ (by linarith) (by positivity)).mpr (by nlinarith))
      exact lt_delta_of_tan_lt ha n hL0 (by linarith) htan_lt

end PiecewiseSpectrum

/-! ### 3. Broad-Well Normalization, $\mathcal{B}^{\mathrm{BW}}$, and Series PDF -/

section BroadWellNormalizationAndPDF

/-- Broad-well normalization amplitude
$A_n^{\mathrm{BW}} = \sqrt{2 / (w_0 \Delta\phi)}$ (`AnBW`). -/
noncomputable def cdAnBW (w0 deltaPhi : ℝ) : ℝ := Real.sqrt (2 / (w0 * deltaPhi))
/-- Definitional equality for `cdAnBW`. -/
lemma cdAnBW_def (w0 deltaPhi : ℝ) :
    cdAnBW w0 deltaPhi = Real.sqrt (2 / (w0 * deltaPhi)) := by rw [cdAnBW]
/-- Pointwise evaluation of `cdAnBW`. -/
@[simp] lemma cdAnBW_apply (w0 deltaPhi : ℝ) :
    cdAnBW w0 deltaPhi = Real.sqrt (2 / (w0 * deltaPhi)) := by rw [cdAnBW]

/-- `cdAnBW` coincides with the drift-free normalization `driftFreeAn`. -/
lemma cdAnBW_eq_driftFreeAn (w0 deltaPhi : ℝ) :
    cdAnBW w0 deltaPhi = driftFreeAn w0 deltaPhi := by rw [cdAnBW_apply, driftFreeAn_apply]

/-- Strict inequality $A_n < A_n^{\mathrm{BW}}$ for $w_0, \Delta\phi, \alpha > 0$. -/
theorem cdAn_lt_cdAnBW {w0 deltaPhi alpha : ℝ} (hw0 : 0 < w0) (hdelta : 0 < deltaPhi)
    (halpha : 0 < alpha) (Z : ℝ) : cdAn w0 deltaPhi alpha Z < cdAnBW w0 deltaPhi := by
  rw [cdAn_apply, cdAnBW_apply]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have hden : 0 < alpha ^ 2 + 2 * alpha + 4 * Z ^ 2 := by positivity
  have hlt : (alpha ^ 2 + 4 * Z ^ 2) / (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2) < 1 :=
    (div_lt_one hden).mpr (by linarith)
  simpa using mul_lt_mul_of_pos_left hlt (div_pos two_pos (mul_pos hw0 hdelta))

/-- $O(1/\alpha)$ error bound on $A_n^{\mathrm{BW}} - A_n$ for $\alpha > 0$ (`AnBW`). -/
theorem cdAnBW_sub_cdAn_le {w0 deltaPhi alpha : ℝ} (hw0 : 0 < w0) (hdelta : 0 < deltaPhi)
    (halpha : 0 < alpha) (Z : ℝ) :
    0 < cdAnBW w0 deltaPhi - cdAn w0 deltaPhi alpha Z ∧
      cdAnBW w0 deltaPhi - cdAn w0 deltaPhi alpha Z ≤ (2 / alpha) * cdAnBW w0 deltaPhi := by
  refine ⟨sub_pos.mpr (cdAn_lt_cdAnBW hw0 hdelta halpha Z), ?_⟩
  set r : ℝ := (alpha ^ 2 + 4 * Z ^ 2) / (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)
  have hden : 0 < alpha ^ 2 + 2 * alpha + 4 * Z ^ 2 := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hsqrt : r ≤ Real.sqrt r := by
    simpa [Real.sqrt_sq hr0] using Real.sqrt_le_sqrt (by nlinarith : r ^ 2 ≤ r)
  have h1r : 1 - r ≤ 2 / alpha := by
    rw [show 1 - r = 2 * alpha / (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2) by
      dsimp [r]; field_simp [hden.ne']; ring, div_le_div_iff₀ hden halpha]
    nlinarith [sq_nonneg Z]
  have hcd : cdAn w0 deltaPhi alpha Z = cdAnBW w0 deltaPhi * Real.sqrt r := by
    rw [cdAn_apply, cdAnBW_apply, Real.sqrt_mul (by positivity)]
  rw [hcd, show cdAnBW w0 deltaPhi - cdAnBW w0 deltaPhi * Real.sqrt r =
    (1 - Real.sqrt r) * cdAnBW w0 deltaPhi by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (by rw [cdAnBW_apply]; positivity)

/-- Leading-order broad-well normalization factor
$\mathcal{B}^{\mathrm{BW}} = \Delta\phi_{\mathrm{well}}^2 / (2\varepsilon)$
(`eq:CD_BW_B_int2-Ed1`). -/
noncomputable def cdBBW (deltaPhi eps : ℝ) : ℝ := deltaPhi ^ 2 / (2 * eps)
/-- Definitional equality for `cdBBW`. -/
lemma cdBBW_def (deltaPhi eps : ℝ) : cdBBW deltaPhi eps = deltaPhi ^ 2 / (2 * eps) := by rw [cdBBW]
/-- Pointwise evaluation of `cdBBW`. -/
@[simp] lemma cdBBW_apply (deltaPhi eps : ℝ) : cdBBW deltaPhi eps = deltaPhi ^ 2 / (2 * eps) := by
  rw [cdBBW]

/-- Evaluating the `cdToB_summand_eq` partial sum with `cdZBW` and `cdAnBW` via
`Fourier.tendsto_sum_mul_sin_div_sq_add` (`eq:Sum_sinh`) yields the exact hyperbolic closed form
for $\alpha > 2$ and $f \in (0, 2)$. -/
theorem cdToB_BW_partialSum_tendsto {w0 deltaPhi eps alpha f : ℝ} (hw0 : 0 < w0)
    (hdelta : 0 < deltaPhi) (heps : 0 < eps) (halpha : 2 < alpha) (hf : f ∈ Ioo (0 : ℝ) 2) :
    let c := 1 - 2 / alpha
    let A := alpha / (2 * c)
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, 8 * eps * w0 * Real.exp (alpha / 2 * f) *
        (cdZBW alpha m * cdAnBW w0 deltaPhi ^ 2 * Real.sin (cdZBW alpha m * f) /
          (alpha ^ 2 + 4 * cdZBW alpha m ^ 2)))
      atTop (nhds ((2 * eps / (deltaPhi * c)) * Real.exp (alpha / 2 * f) *
        (Real.sinh (A * (1 - c * f)) / Real.sinh A))) := by
  intro c A
  have hc0 : 0 < c := sub_pos.mpr ((div_lt_one (by linarith)).mpr halpha)
  have hc1 : c < 1 := sub_lt_self 1 (by positivity)
  set b : ℝ := alpha / (2 * Real.pi * c)
  set x : ℝ := Real.pi * c * f
  have hb : b ≠ 0 := by dsimp [b]; positivity
  have hx0 : 0 < x := mul_pos (mul_pos Real.pi_pos hc0) hf.1
  have hx2pi : x < 2 * Real.pi := by
    have : c * f < 2 := by nlinarith [hf.1, hf.2]
    dsimp [x]; nlinarith [Real.pi_pos]
  have hshift : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ) *
        Real.sin (((m + 1 : ℕ) : ℝ) * x) / (((m + 1 : ℕ) : ℝ) ^ 2 + b ^ 2))
      atTop (nhds ((Real.pi / 2) * Real.sinh (b * (Real.pi - x)) / Real.sinh (Real.pi * b))) := by
    refine ((Fourier.tendsto_sum_mul_sin_div_sq_add hb hx0 hx2pi).comp
      (tendsto_add_atTop_nat 1)).congr fun M ↦ ?_
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Function.comp_apply, Nat.add_assoc,
        Finset.sum_Ico_succ_top (by omega)]
      simp only [Function.comp_apply] at ih
      rw [ih]
  have hbpi : Real.pi * b = A := by dsimp [b, A]; field_simp [Real.pi_ne_zero, hc0.ne']
  have hbx : b * (Real.pi - x) = A * (1 - c * f) := by
    dsimp [b, x, A]; field_simp [Real.pi_ne_zero, hc0.ne']
  have hpref_eq : (4 * eps * Real.exp (alpha / 2 * f) / (Real.pi * c * deltaPhi)) *
      ((Real.pi / 2) * Real.sinh (b * (Real.pi - x)) / Real.sinh (Real.pi * b)) =
      (2 * eps / (deltaPhi * c)) * Real.exp (alpha / 2 * f) *
        (Real.sinh (A * (1 - c * f)) / Real.sinh A) := by
    rw [hbpi, hbx]; field_simp [Real.pi_ne_zero, hc0.ne', hdelta.ne']; ring
  refine hpref_eq ▸ (hshift.const_mul (4 * eps * Real.exp (alpha / 2 * f) /
    (Real.pi * c * deltaPhi))).congr' (Eventually.of_forall fun M ↦ ?_)
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hAn2 : cdAnBW w0 deltaPhi ^ 2 = 2 / (w0 * deltaPhi) := by
    rw [cdAnBW_apply]; exact Real.sq_sqrt (by positivity)
  have hden1 : ((m + 1 : ℕ) : ℝ) ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hc_eq : (1 - 2 / alpha : ℝ) = c := rfl
  have harg : (m + 1 : ℝ) * Real.pi * c * f = ((m + 1 : ℕ) : ℝ) * x := by
    dsimp [x]; push_cast; ring
  have halpha_eq : alpha = 2 * Real.pi * c * b := by
    dsimp [b]; field_simp [Real.pi_ne_zero, hc0.ne']
  rw [hAn2, cdZBW_apply, hc_eq, harg]; push_cast; rw [halpha_eq]
  have hden2 : (2 * Real.pi * c * b) ^ 2 + 4 * (((m : ℝ) + 1) * Real.pi * c) ^ 2 ≠ 0 := by
    positivity
  field_simp [hw0.ne', hdelta.ne', Real.pi_ne_zero, hc0.ne', hden1, hden2]; ring

/-- Boundary limit ($f \to 0^+$) of the broad-well `cdToB` sum determines
$\mathcal{B} =
  (1 - 2/\alpha) \mathcal{B}^{\mathrm{BW}} \to \mathcal{B}^{\mathrm{BW}}$
  (`eq:CD_BW_B_int2-Ed1`). -/
theorem cdToB_BW_approx_limit {deltaPhi eps alpha : ℝ} (hdelta : 0 < deltaPhi) (heps : 0 < eps)
    (halpha : 2 < alpha) :
    let c := 1 - 2 / alpha
    let A := alpha / (2 * c)
    Tendsto (fun f : ℝ ↦ (2 * eps / (deltaPhi * c)) * Real.exp (alpha / 2 * f) *
        (Real.sinh (A * (1 - c * f)) / Real.sinh A))
      (nhdsWithin 0 (Ioi 0)) (nhds (2 * eps / (deltaPhi * c))) ∧
    (∀ B : ℝ, (B / deltaPhi) * (2 * eps / (deltaPhi * c)) = 1 →
      B = (1 - 2 / alpha) * cdBBW deltaPhi eps) ∧
    Tendsto (fun a : ℝ ↦ (1 - 2 / a) * cdBBW deltaPhi eps) atTop (nhds (cdBBW deltaPhi eps)) := by
  intro c A
  have hc0 : 0 < c := sub_pos.mpr ((div_lt_one (by linarith)).mpr halpha)
  have hsh0 : Real.sinh A ≠ 0 := Real.sinh_ne_zero.mpr (by dsimp [A]; positivity)
  have hcont : ContinuousAt (fun f : ℝ ↦ (2 * eps / (deltaPhi * c)) * Real.exp (alpha / 2 * f) *
      (Real.sinh (A * (1 - c * f)) / Real.sinh A)) 0 := by fun_prop
  refine ⟨by simpa [hsh0] using hcont.tendsto.mono_left nhdsWithin_le_nhds, fun B hB ↦ ?_, ?_⟩
  · rw [cdBBW_apply]; field_simp [hdelta.ne', heps.ne', hc0.ne'] at hB ⊢
    have hc_eq : c = 1 - 2 / alpha := rfl
    rw [hc_eq] at hB
    have hha : alpha ≠ 0 := by linarith
    field_simp [hha] at hB
    linarith
  · have hdiv : Tendsto (fun a : ℝ ↦ 1 - 2 / a) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    simpa [sub_zero] using hdiv.mul_const (cdBBW deltaPhi eps)

/-- Broad-well series PDF (`PdfBWnew`). -/
noncomputable def cdPDFBWSeries (Z : ℕ → ℝ) (eps alpha N f : ℝ) : ℝ :=
  (1 / eps) * Real.exp (alpha / 2 * f) *
    ∑' n : ℕ, Z n * Real.sin (Z n * f) * Real.exp (-((Z n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * N)
/-- Definitional equality for `cdPDFBWSeries`. -/
lemma cdPDFBWSeries_def (Z : ℕ → ℝ) (eps alpha : ℝ) : cdPDFBWSeries Z eps alpha = fun N f ↦
    (1 / eps) * Real.exp (alpha / 2 * f) * ∑' n : ℕ, Z n * Real.sin (Z n * f) *
      Real.exp (-((Z n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * N) := by ext N f; rw [cdPDFBWSeries]
/-- Pointwise evaluation of `cdPDFBWSeries`. -/
@[simp] lemma cdPDFBWSeries_apply (Z : ℕ → ℝ) (eps alpha N f : ℝ) :
    cdPDFBWSeries Z eps alpha N f = (1 / eps) * Real.exp (alpha / 2 * f) *
      ∑' n : ℕ, Z n * Real.sin (Z n * f) *
        Real.exp (-((Z n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * N) := by rw [cdPDFBWSeries]

/-- Absolute summability of `cdPDFBWSeries (cdZBW alpha)` for $\varepsilon > 0, \alpha > 2,
\mathcal{N} > 0$. -/
theorem summable_cdPDFBWSeries_cdZBW {eps alpha N : ℝ} (heps : 0 < eps) (halpha : 2 < alpha)
    (hN : 0 < N) (f : ℝ) :
    Summable fun n : ℕ ↦ cdZBW alpha n * Real.sin (cdZBW alpha n * f) *
      Real.exp (-((cdZBW alpha n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * N) := by
  set c := 1 - 2 / alpha
  have hc : 0 < c := sub_pos.mpr ((div_lt_one (by linarith)).mpr halpha)
  set X : ℝ := (Real.pi / 2) * (N / eps) * c ^ 2
  refine ((Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 1 (by positivity : 0 < X)).mul_left
    (Real.pi * c)).of_norm_bounded fun n ↦ ?_
  have hz0 : 0 ≤ cdZBW alpha n := (cdZBW_pos halpha n).le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hz0, abs_of_pos (Real.exp_pos _), pow_one]
  have hexp_le : Real.exp (-((cdZBW alpha n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * N) ≤
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) := by
    refine Real.exp_le_exp.mpr ?_
    have hc_eq : (1 - 2 / alpha : ℝ) = c := rfl
    have hsplit : ((cdZBW alpha n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * N =
        Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X + (alpha ^ 2 / 4) / (2 * eps) * N := by
      rw [cdZBW_apply, hc_eq]; dsimp [X]; push_cast; ring
    have hnn : 0 ≤ (alpha ^ 2 / 4) / (2 * eps) * N := by positivity
    linarith
  have hsin := Real.abs_sin_le_one (cdZBW alpha n * f)
  calc cdZBW alpha n * |Real.sin (cdZBW alpha n * f)| *
        Real.exp (-((cdZBW alpha n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * N)
      ≤ cdZBW alpha n * 1 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) := by gcongr
    _ = (Real.pi * c) * (((n + 1 : ℕ) : ℝ) *
          Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X)) := by
        rw [cdZBW_apply]; push_cast; ring

/-- Absorbing boundary condition at $f = 0$ for `cdPDFBWSeries`. -/
theorem cdPDFBWSeries_zero_right (Z : ℕ → ℝ) (eps alpha N : ℝ) :
    cdPDFBWSeries Z eps alpha N 0 = 0 := by simp [cdPDFBWSeries_apply]

end BroadWellNormalizationAndPDF

/-! ### 4. Jacobi $\vartheta_3'$ Elliptic Formula and Tail Suppression -/

section EllipticThetaAndTailSuppression

/-- Bridge from `Real.jacobiTheta3` to `Real.jacobiTheta₂Cos` for $X > 0$. -/
theorem jacobiTheta3_eq_jacobiTheta₂Cos {X : ℝ} (hX : 0 < X) (z : ℝ) :
    Real.jacobiTheta3 z (Real.exp (-Real.pi * X)) = Real.jacobiTheta₂Cos X (z / Real.pi) := by
  rw [Real.jacobiTheta3_def, Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum hX]
  congr 2; refine tsum_congr fun n ↦ ?_
  rw [← Real.exp_nat_mul]
  refine congrArg₂ (· * ·) (congrArg Real.exp ?_) (congrArg Real.cos ?_)
  · push_cast; ring
  · push_cast; field_simp [Real.pi_ne_zero]

/-- Termwise $z$-derivative of `fun x ↦ Real.jacobiTheta3 x (Real.exp (-Real.pi * X))`. -/
theorem hasDerivAt_jacobiTheta3_left {X : ℝ} (hX : 0 < X) (z : ℝ) :
    HasDerivAt (fun x ↦ Real.jacobiTheta3 x (Real.exp (-Real.pi * X)))
      (-4 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.sin (2 * ((n + 1 : ℕ) : ℝ) * z)) z := by
  have hcomp := (Real.hasDerivAt_jacobiTheta₂Cos_right hX (z / Real.pi)).comp z
    ((hasDerivAt_id z).div_const Real.pi)
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
    dsimp [Function.comp_def]; rw [jacobiTheta3_eq_jacobiTheta₂Cos hX x])).congr_deriv ?_
  have hsin : ∀ n : ℕ, Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (z / Real.pi)) =
      Real.sin (2 * ((n + 1 : ℕ) : ℝ) * z) := fun n ↦ by
    congr 1; field_simp [Real.pi_ne_zero]
  simp_rw [hsin]
  have hts : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
      Real.sin (2 * ((n + 1 : ℕ) : ℝ) * z)) =
      ∑' n : ℕ, ((1 + n : ℕ) : ℝ) * Real.exp (-(Real.pi * X * ((1 + n : ℕ) : ℝ) ^ 2)) *
        Real.sin (2 * z * ((1 + n : ℕ) : ℝ)) :=
    tsum_congr fun n ↦ by
      rw [add_comm n 1,
        show -Real.pi * ((1 + n : ℕ) : ℝ) ^ 2 * X =
          -(Real.pi * X * ((1 + n : ℕ) : ℝ) ^ 2) by ring,
        show 2 * ((1 + n : ℕ) : ℝ) * z = 2 * z * ((1 + n : ℕ) : ℝ) by ring]
  rw [hts]; field_simp [Real.pi_ne_zero]; congr 2; funext n; ring

/-- Explicit $z$-derivative formula for `Real.jacobiTheta3` when $X > 0$. -/
theorem deriv_jacobiTheta3_left {X : ℝ} (hX : 0 < X) (z : ℝ) :
    deriv (fun x ↦ Real.jacobiTheta3 x (Real.exp (-Real.pi * X))) z =
      -4 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.sin (2 * ((n + 1 : ℕ) : ℝ) * z) :=
  (hasDerivAt_jacobiTheta3_left hX z).deriv

/-- Closed-form Jacobi $\vartheta_3'$ elliptic formula for the broad-well PDF
(`eq:PDF_CD_BW_elliptic`). -/
noncomputable def cdPDFBWTheta (eps alpha N f : ℝ) : ℝ :=
  -(Real.pi / 4) * (1 / eps) * (1 - 2 / alpha) * Real.exp (alpha / 2 * f) *
    Real.exp (-(alpha ^ 2 * N) / (8 * eps)) *
    deriv (fun x ↦ Real.jacobiTheta3 x
        (Real.exp (-(Real.pi ^ 2 / 2) * (N / eps) * (1 - 2 / alpha) ^ 2)))
      ((Real.pi / 2) * (1 - 2 / alpha) * f)
/-- Definitional equality for `cdPDFBWTheta`. -/
lemma cdPDFBWTheta_def (eps alpha : ℝ) : cdPDFBWTheta eps alpha = fun N f ↦
    -(Real.pi / 4) * (1 / eps) * (1 - 2 / alpha) * Real.exp (alpha / 2 * f) *
      Real.exp (-(alpha ^ 2 * N) / (8 * eps)) *
      deriv (fun x ↦ Real.jacobiTheta3 x
          (Real.exp (-(Real.pi ^ 2 / 2) * (N / eps) * (1 - 2 / alpha) ^ 2)))
        ((Real.pi / 2) * (1 - 2 / alpha) * f) := by ext N f; rw [cdPDFBWTheta]
/-- Pointwise evaluation of `cdPDFBWTheta`. -/
@[simp] lemma cdPDFBWTheta_apply (eps alpha N f : ℝ) : cdPDFBWTheta eps alpha N f =
    -(Real.pi / 4) * (1 / eps) * (1 - 2 / alpha) * Real.exp (alpha / 2 * f) *
      Real.exp (-(alpha ^ 2 * N) / (8 * eps)) *
      deriv (fun x ↦ Real.jacobiTheta3 x
          (Real.exp (-(Real.pi ^ 2 / 2) * (N / eps) * (1 - 2 / alpha) ^ 2)))
        ((Real.pi / 2) * (1 - 2 / alpha) * f) := by rw [cdPDFBWTheta]

/-- Exact equality `cdPDFBWSeries (cdZBW alpha) eps alpha N f = cdPDFBWTheta eps alpha N f`
for $\varepsilon > 0$, $\alpha > 2$, and $\mathcal{N} > 0$ (`eq:PDF_CD_BW_elliptic`). -/
theorem cdPDFBWSeries_cdZBW_eq_cdPDFBWTheta {eps alpha N : ℝ} (heps : 0 < eps)
    (halpha : 2 < alpha) (hN : 0 < N) (f : ℝ) :
    cdPDFBWSeries (cdZBW alpha) eps alpha N f = cdPDFBWTheta eps alpha N f := by
  set c : ℝ := 1 - 2 / alpha
  have hc : 0 < c := sub_pos.mpr ((div_lt_one (by linarith)).mpr halpha)
  set X : ℝ := (Real.pi / 2) * (N / eps) * c ^ 2
  have hX : 0 < X := by positivity
  have harg : -(Real.pi ^ 2 / 2) * (N / eps) * (1 - 2 / alpha) ^ 2 = -Real.pi * X := by
    dsimp [X, c]; ring
  rw [cdPDFBWTheta_apply, harg, deriv_jacobiTheta3_left hX ((Real.pi / 2) * (1 - 2 / alpha) * f),
    cdPDFBWSeries_apply]
  have htsum : (Real.pi * c * Real.exp (-(alpha ^ 2 * N) / (8 * eps))) * ∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
          Real.sin (2 * ((n + 1 : ℕ) : ℝ) * ((Real.pi / 2) * c * f)) =
      ∑' n : ℕ, cdZBW alpha n * Real.sin (cdZBW alpha n * f) *
        Real.exp (-((cdZBW alpha n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * N) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [cdZBW_apply]
    have hexp : Real.exp (-(alpha ^ 2 * N) / (8 * eps)) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) =
        Real.exp (-((((n + 1 : ℝ) * Real.pi * c) ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * N) := by
      rw [← Real.exp_add]; congr 1; dsimp [X]; push_cast; field_simp [heps.ne']; ring
    have hsin : Real.sin (2 * ((n + 1 : ℕ) : ℝ) * ((Real.pi / 2) * c * f)) =
        Real.sin ((n + 1 : ℝ) * Real.pi * c * f) := by congr 1; push_cast; ring
    have hc_eq : (1 - 2 / alpha : ℝ) = c := rfl
    rw [hc_eq, hsin, ← hexp]; push_cast; ring
  have hc_eq : (1 - 2 / alpha : ℝ) = c := rfl
  rw [hc_eq, ← htsum]; ring

/-- Ground-state eigenvalue dominance $\Lambda_0^{\mathrm{Free}} < \Lambda_0$ (Section 4.3.2). -/
theorem driftFreeLambda_zero_lt_cdLambda_zero {eps alpha : ℝ} (heps : 0 < eps)
    (halpha : 0 < alpha) : driftFreeLambda eps 0 < cdLambda eps alpha 0 := by
  rw [driftFreeLambda_apply, cdLambda_apply]
  have hz := (cdZ_bounds halpha 0).1
  simp only [Nat.cast_zero, zero_mul, zero_add] at hz
  have hpi2 : Real.pi ^ 2 / 4 < cdZ alpha 0 ^ 2 := by nlinarith [Real.pi_pos]
  have ha2 : 0 < alpha ^ 2 := sq_pos_of_pos halpha
  rw [show (2 * ((0 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8 / eps =
    (Real.pi ^ 2 / 4) / (2 * eps) by simp; ring]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Strict ground-state lower bound $\alpha^2 / (8\varepsilon) < \Lambda_0$
(Sections 4.3 and 4.3.2). -/
theorem alpha_sq_div_lt_cdLambda_zero {eps alpha : ℝ} (heps : 0 < eps) (halpha : 0 < alpha) :
    alpha ^ 2 / (8 * eps) < cdLambda eps alpha 0 := cdLambda_gt heps halpha 0

/-- Exponential suppression of the constant-drift ground-state decay factor relative to the
drift-free ground state as $\mathcal{N} \to \infty$ (Section 4.3.2). -/
theorem exp_neg_cdLambda_zero_div_driftFree_tendsto {eps alpha : ℝ} (heps : 0 < eps)
    (halpha : 0 < alpha) :
    Tendsto
      (fun N : ℝ ↦ Real.exp (-cdLambda eps alpha 0 * N) / Real.exp (-driftFreeLambda eps 0 * N))
      atTop (nhds 0) := by
  have hlt := driftFreeLambda_zero_lt_cdLambda_zero heps halpha
  refine (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
    (by linarith : driftFreeLambda eps 0 - cdLambda eps alpha 0 < 0))).congr fun N ↦ ?_
  rw [← Real.exp_sub]; exact congrArg Real.exp (by dsimp; ring)

/-- Exponential suppression of `cdPDFBWTheta` relative to `driftFreeTailPDF` as
$\mathcal{N} \to \infty$ for $\alpha \ge \pi$ (Section 4.3.2). -/
theorem cdPDFBWTheta_div_driftFreeTailPDF_tendsto {eps alpha : ℝ} (heps : 0 < eps)
    (halpha : Real.pi ≤ alpha) (f : ℝ) :
    Tendsto (fun N : ℝ ↦ cdPDFBWTheta eps alpha N f / driftFreeTailPDF eps N f) atTop (nhds 0) := by
  by_cases hsin : Real.sin (Real.pi / 2 * f) = 0
  · exact tendsto_const_nhds.congr'
      (Eventually.of_forall fun N ↦ by simp [driftFreeTailPDF_apply, hsin])
  have ha2 : 2 < alpha := lt_of_lt_of_le (by linarith [Real.pi_gt_three]) halpha
  set c : ℝ := 1 - 2 / alpha
  have hc : 0 < c := sub_pos.mpr ((div_lt_one (by linarith)).mpr ha2)
  set lam0 : ℝ := (cdZBW alpha 0 ^ 2 + alpha ^ 2 / 4) / (2 * eps)
  have hlam0_gt : driftFreeLambda eps 0 < lam0 := by
    dsimp [lam0]; rw [driftFreeLambda_apply, cdZBW_apply]
    simp only [Nat.cast_zero, zero_add, one_mul]
    have hcz : 0 < Real.pi * (1 - 2 / alpha) := mul_pos Real.pi_pos hc
    have hpi_le : Real.pi ^ 2 ≤ alpha ^ 2 := by nlinarith [Real.pi_pos]
    rw [show (2 * (0 : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8 / eps = (Real.pi ^ 2 / 4) / (2 * eps) by ring]
    exact div_lt_div_of_pos_right (by linarith [sq_pos_of_pos hcz]) (by positivity)
  set d0 : ℝ := lam0 - driftFreeLambda eps 0
  have hd0 : 0 < d0 := sub_pos.mpr hlam0_gt
  set X1 : ℝ := (Real.pi / 2) * (1 / eps) * c ^ 2
  have hX1 : 0 < X1 := by positivity
  have hsumm_ub : Summable fun n : ℕ ↦ (Real.pi * c * Real.exp (Real.pi * X1)) *
      (((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X1)) :=
    ((Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 1 hX1).congr
      fun _ ↦ by simp only [pow_one]).mul_left _
  set S : ℝ := ∑' n : ℕ, (Real.pi * c * Real.exp (Real.pi * X1)) *
    (((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X1))
  set A0 : ℝ :=
    (1 / eps) * Real.exp (alpha / 2 * f) / ((Real.pi / (2 * eps)) * Real.sin (Real.pi / 2 * f))
  have hlim0 : Tendsto (fun N : ℝ ↦ (|A0| * S) * Real.exp (-d0 * N)) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.mpr hd0))).const_mul (|A0| * S)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim0 (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
  have hN0 : 0 < N := by linarith
  have hts : (∑' n : ℕ, cdZBW alpha n * Real.sin (cdZBW alpha n * f) *
        Real.exp (-((cdZBW alpha n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * N)) *
      Real.exp (driftFreeLambda eps 0 * N) =
      ∑' n : ℕ, cdZBW alpha n * Real.sin (cdZBW alpha n * f) *
        Real.exp (-((cdZBW alpha n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * N) *
        Real.exp (driftFreeLambda eps 0 * N) :=
    ((summable_cdPDFBWSeries_cdZBW heps ha2 hN0 f).tsum_mul_right
      (Real.exp (driftFreeLambda eps 0 * N))).symm
  have hrew : cdPDFBWTheta eps alpha N f / driftFreeTailPDF eps N f = A0 *
      ∑' n : ℕ, cdZBW alpha n * Real.sin (cdZBW alpha n * f) *
        Real.exp (-((cdZBW alpha n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * N) *
        Real.exp (driftFreeLambda eps 0 * N) := by
    rw [← cdPDFBWSeries_cdZBW_eq_cdPDFBWTheta heps ha2 hN0 f, cdPDFBWSeries_apply,
      driftFreeTailPDF_apply,
      show -(Real.pi ^ 2 / 8) * (N / eps) = -(driftFreeLambda eps 0 * N) by
        rw [driftFreeLambda_apply]; norm_num; ring,
      ← hts, Real.exp_neg (driftFreeLambda eps 0 * N), div_eq_mul_inv, mul_inv, inv_inv]
    dsimp [A0]; ring
  rw [hrew, Real.norm_eq_abs, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hs :=
    (summable_cdPDFBWSeries_cdZBW heps ha2 hN0 f).mul_right (Real.exp (driftFreeLambda eps 0 * N))
  have hle_term : ∀ n : ℕ, ‖cdZBW alpha n * Real.sin (cdZBW alpha n * f) *
      Real.exp (-((cdZBW alpha n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * N) *
      Real.exp (driftFreeLambda eps 0 * N)‖ ≤
      Real.exp (-d0 * N) * ((Real.pi * c * Real.exp (Real.pi * X1)) *
        (((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X1))) := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (cdZBW_pos ha2 n),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hexp_eq : Real.exp (-((cdZBW alpha n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * N) *
        Real.exp (driftFreeLambda eps 0 * N) =
        Real.exp (-d0 * N) * Real.exp (-((((n + 1 : ℝ) ^ 2 - 1) * Real.pi ^ 2 * c ^ 2 /
          (2 * eps)) * N)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      dsimp [d0, lam0]; rw [cdZBW_apply, cdZBW_apply]; simp only [Nat.cast_zero, zero_add]; ring
    have hnn_diff : 0 ≤ ((n + 1 : ℝ) ^ 2 - 1) * Real.pi ^ 2 * c ^ 2 / (2 * eps) := by
      have : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have : 0 ≤ (n + 1 : ℝ) ^ 2 - 1 := by nlinarith
      positivity
    have hexp_n : Real.exp (-((((n + 1 : ℝ) ^ 2 - 1) * Real.pi ^ 2 * c ^ 2 / (2 * eps)) * N)) ≤
        Real.exp (Real.pi * X1) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X1) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hN hnn_diff
      have hrhs : Real.pi * X1 + -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X1 =
          -((((n + 1 : ℝ) ^ 2 - 1) * Real.pi ^ 2 * c ^ 2 / (2 * eps)) * 1) := by
        dsimp [X1]; push_cast; ring
      linarith
    have hsin1 := Real.abs_sin_le_one (cdZBW alpha n * f)
    have hz0 : 0 ≤ cdZBW alpha n := (cdZBW_pos ha2 n).le
    calc cdZBW alpha n * |Real.sin (cdZBW alpha n * f)| *
          Real.exp (-((cdZBW alpha n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * N) *
            Real.exp (driftFreeLambda eps 0 * N)
        = cdZBW alpha n * |Real.sin (cdZBW alpha n * f)| *
            (Real.exp (-((cdZBW alpha n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * N) *
              Real.exp (driftFreeLambda eps 0 * N)) := by ring
      _ ≤ cdZBW alpha n * 1 * (Real.exp (-d0 * N) *
            (Real.exp (Real.pi * X1) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X1))) := by
          rw [hexp_eq]; exact mul_le_mul (mul_le_mul_of_nonneg_left hsin1 hz0)
            (mul_le_mul_of_nonneg_left hexp_n (Real.exp_pos _).le) (by positivity) (by positivity)
      _ = Real.exp (-d0 * N) * ((Real.pi * c * Real.exp (Real.pi * X1)) *
            (((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X1))) := by
          rw [cdZBW_apply]; push_cast; ring
  have hle_tsum := (norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum hle_term (hsumm_ub.mul_left _))
  rw [tsum_mul_left] at hle_tsum
  exact hle_tsum.trans_eq (by dsimp [S]; ring)

end EllipticThetaAndTailSuppression

/-! ### 5. Broad-Well Mean e-Folds and Shifted $\delta\mathcal{N}$ PDF -/

section BroadWellMeanNAndShift

/-- Broad-well mean e-folds series (`Nave-new`). -/
noncomputable def cdMeanNBWSeries (Z : ℕ → ℝ) (eps alpha f : ℝ) : ℝ :=
  64 * eps * Real.exp (alpha * f / 2) *
    ∑' n : ℕ, Z n * Real.sin (Z n * f) / (alpha ^ 2 + 4 * Z n ^ 2) ^ 2
/-- Definitional equality for `cdMeanNBWSeries`. -/
lemma cdMeanNBWSeries_def (Z : ℕ → ℝ) (eps alpha : ℝ) : cdMeanNBWSeries Z eps alpha = fun f ↦
    64 * eps * Real.exp (alpha * f / 2) *
      ∑' n : ℕ, Z n * Real.sin (Z n * f) / (alpha ^ 2 + 4 * Z n ^ 2) ^ 2 := by
  ext f; rw [cdMeanNBWSeries]
/-- Pointwise evaluation of `cdMeanNBWSeries`. -/
@[simp] lemma cdMeanNBWSeries_apply (Z : ℕ → ℝ) (eps alpha f : ℝ) : cdMeanNBWSeries Z eps alpha f =
    64 * eps * Real.exp (alpha * f / 2) *
      ∑' n : ℕ, Z n * Real.sin (Z n * f) / (alpha ^ 2 + 4 * Z n ^ 2) ^ 2 := by rw [cdMeanNBWSeries]

/-- Closed-form hyperbolic expression for `cdMeanNBWSeries (cdZBW alpha)` (`Nave-new1`). -/
noncomputable def cdMeanNBWClosed (eps alpha f : ℝ) : ℝ :=
  let c : ℝ := 1 - 2 / alpha
  (2 * eps / (alpha * c ^ 2)) * Real.exp (alpha * f / 2) *
    (c * f * Real.sinh (alpha / (2 * c)) * Real.cosh (alpha / (2 * c) - alpha * f / 2) -
      Real.sinh (alpha * f / 2)) / Real.sinh (alpha / (2 * c)) ^ 2
/-- Definitional equality for `cdMeanNBWClosed`. -/
lemma cdMeanNBWClosed_def (eps alpha : ℝ) : cdMeanNBWClosed eps alpha = fun f ↦
    let c : ℝ := 1 - 2 / alpha
    (2 * eps / (alpha * c ^ 2)) * Real.exp (alpha * f / 2) *
      (c * f * Real.sinh (alpha / (2 * c)) * Real.cosh (alpha / (2 * c) - alpha * f / 2) -
        Real.sinh (alpha * f / 2)) / Real.sinh (alpha / (2 * c)) ^ 2 := by
  ext f; rw [cdMeanNBWClosed]
/-- Pointwise evaluation of `cdMeanNBWClosed`. -/
@[simp] lemma cdMeanNBWClosed_apply (eps alpha f : ℝ) : cdMeanNBWClosed eps alpha f =
    let c : ℝ := 1 - 2 / alpha
    (2 * eps / (alpha * c ^ 2)) * Real.exp (alpha * f / 2) *
      (c * f * Real.sinh (alpha / (2 * c)) * Real.cosh (alpha / (2 * c) - alpha * f / 2) -
        Real.sinh (alpha * f / 2)) / Real.sinh (alpha / (2 * c)) ^ 2 := by rw [cdMeanNBWClosed]

/-- Exact closed-form evaluation of `cdMeanNBWSeries (cdZBW alpha)` for $\alpha > 2$ and
$f \in [0, 1]$ via `Fourier.hasSum_mul_sin_div_sq_add_sq` (`eq:Sum_sinh`). -/
theorem cdMeanNBWSeries_cdZBW_eq_closed {eps alpha : ℝ} (halpha : 2 < alpha)
    {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    cdMeanNBWSeries (cdZBW alpha) eps alpha f = cdMeanNBWClosed eps alpha f := by
  set c : ℝ := 1 - 2 / alpha
  have hc0 : 0 < c := sub_pos.mpr ((div_lt_one (by linarith)).mpr halpha)
  have hc1 : c < 1 := sub_lt_self 1 (by positivity)
  set b : ℝ := alpha / (2 * Real.pi * c)
  set x : ℝ := Real.pi * c * f
  have hb : b ≠ 0 := by dsimp [b]; positivity
  have hx : x ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    refine ⟨mul_nonneg (mul_nonneg Real.pi_pos.le hc0.le) hf.1, ?_⟩
    have : c * f ≤ 2 := by nlinarith [hf.1, hf.2]
    dsimp [x]; nlinarith [Real.pi_pos]
  have hsum := Fourier.hasSum_mul_sin_div_sq_add_sq hb hx
  have hsum_shift : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * Real.sin (((n + 1 : ℕ) : ℝ) * x) /
      (((n + 1 : ℕ) : ℝ) ^ 2 + b ^ 2) ^ 2 = (Real.pi / (4 * b * Real.sinh (Real.pi * b) ^ 2)) *
        (x * Real.sinh (Real.pi * b) * Real.cosh (b * (Real.pi - x)) -
          Real.pi * Real.sinh (b * x)) := by
    rw [← hsum.tsum_eq, hsum.summable.tsum_eq_zero_add]
    simp only [↓reduceIte, zero_add]
    exact tsum_congr fun n ↦ by simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  have hc_eq : (1 - 2 / alpha : ℝ) = c := rfl
  have hterm_eq : ∀ n : ℕ, cdZBW alpha n * Real.sin (cdZBW alpha n * f) /
      (alpha ^ 2 + 4 * cdZBW alpha n ^ 2) ^ 2 = (1 / (16 * Real.pi ^ 3 * c ^ 3)) *
        (((n + 1 : ℕ) : ℝ) * Real.sin (((n + 1 : ℕ) : ℝ) * x) /
          (((n + 1 : ℕ) : ℝ) ^ 2 + b ^ 2) ^ 2) := fun n ↦ by
    have harg : (n + 1 : ℝ) * Real.pi * c * f = ((n + 1 : ℕ) : ℝ) * x := by
      dsimp [x]; push_cast; ring
    have halpha_eq : alpha = 2 * Real.pi * c * b := by
      dsimp [b]; field_simp [Real.pi_ne_zero, hc0.ne']
    have hden1 : ((n : ℝ) + 1) ^ 2 + b ^ 2 ≠ 0 := by positivity
    have hden2 : (2 * Real.pi * c * b) ^ 2 + 4 * (((n : ℝ) + 1) * Real.pi * c) ^ 2 ≠ 0 := by
      positivity
    rw [cdZBW_apply, hc_eq, harg]; push_cast; rw [halpha_eq]
    field_simp [Real.pi_ne_zero, hc0.ne', hden1, hden2]; ring
  rw [cdMeanNBWSeries_apply, cdMeanNBWClosed_apply]; change _ = (2 * eps / (alpha * c ^ 2)) *
    Real.exp (alpha * f / 2) * (c * f * Real.sinh (alpha / (2 * c)) *
      Real.cosh (alpha / (2 * c) - alpha * f / 2) - Real.sinh (alpha * f / 2)) /
      Real.sinh (alpha / (2 * c)) ^ 2
  simp_rw [hterm_eq, tsum_mul_left, hsum_shift]
  have hpb : Real.pi * b = alpha / (2 * c) := by dsimp [b]; field_simp [Real.pi_ne_zero, hc0.ne']
  have hbx : b * x = alpha * f / 2 := by dsimp [b, x]; field_simp [Real.pi_ne_zero, hc0.ne']
  have hbpx : b * (Real.pi - x) = alpha / (2 * c) - alpha * f / 2 := by
    dsimp [b, x]; field_simp [Real.pi_ne_zero, hc0.ne']
  have hsh : Real.sinh (alpha / (2 * c)) ≠ 0 := Real.sinh_ne_zero.mpr (by positivity)
  rw [hpb, hbx, hbpx]; dsimp [x]
  field_simp [Real.pi_ne_zero, hc0.ne', hb, hsh, (by positivity : alpha ≠ 0)]
  have hba : alpha = 2 * Real.pi * c * b := by dsimp [b]; field_simp [Real.pi_ne_zero, hc0.ne']
  rw [hba]; ring

/-- Large-$\alpha$ convergence of `cdMeanNBWClosed` to `cdClassicalEfolds` on $f \in (0, 1)$
(`Nave-new1`). -/
theorem cdMeanNBWClosed_div_classical_tendsto {eps : ℝ} (heps : 0 < eps) {f : ℝ}
    (hf : f ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun alpha : ℝ ↦ cdMeanNBWClosed eps alpha f / cdClassicalEfolds eps alpha f)
      atTop (nhds 1) := by
  have hc_tend : Tendsto (fun alpha : ℝ ↦ 1 - 2 / alpha) atTop (nhds 1) := by
    simpa [sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (nhds 1)).sub
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (2 : ℝ)) atTop (nhds 2)).div_atTop tendsto_id)
  have hA_top : Tendsto (fun alpha : ℝ ↦ alpha / (2 * (1 - 2 / alpha))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const two_pos)
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with alpha ha
    have hc0 : 0 < 1 - 2 / alpha := sub_pos.mpr ((div_lt_one (by linarith)).mpr ha)
    have hc1 : 1 - 2 / alpha ≤ 1 := by linarith [div_pos two_pos (by linarith : 0 < alpha)]
    change alpha / 2 ≤ alpha / (2 * (1 - 2 / alpha))
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
  have hAu_top : Tendsto (fun alpha : ℝ ↦ alpha / (2 * (1 - 2 / alpha)) - alpha * f / 2)
      atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_id.atTop_mul_const (by linarith [hf.2] : 0 < (1 - f) / 2))
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with alpha ha
    have hc0 : 0 < 1 - 2 / alpha := sub_pos.mpr ((div_lt_one (by linarith)).mpr ha)
    have hge : alpha / 2 ≤ alpha / (2 * (1 - 2 / alpha)) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity)
        (by nlinarith [div_pos two_pos (by linarith : 0 < alpha)])
    change alpha * ((1 - f) / 2) ≤ alpha / (2 * (1 - 2 / alpha)) - alpha * f / 2
    linarith
  have hexpA : Tendsto (fun alpha : ℝ ↦ Real.exp (-2 * (alpha / (2 * (1 - 2 / alpha)))))
      atTop (nhds 0) := Real.tendsto_exp_atBot.comp (hA_top.const_mul_atTop_of_neg (by norm_num))
  have hexpAu : Tendsto (fun alpha : ℝ ↦ Real.exp (-2 * (alpha / (2 * (1 - 2 / alpha)) -
      alpha * f / 2))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (hAu_top.const_mul_atTop_of_neg (by norm_num))
  have hr1 : Tendsto (fun alpha : ℝ ↦
      (1 + Real.exp (-2 * (alpha / (2 * (1 - 2 / alpha)) - alpha * f / 2))) /
        (1 - Real.exp (-2 * (alpha / (2 * (1 - 2 / alpha)))))) atTop (nhds 1) := by
    have h1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    have h := (h1.add hexpAu).div (h1.sub hexpA) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    convert h using 1; norm_num
  have hr2 : Tendsto (fun alpha : ℝ ↦
      2 * (Real.exp (-2 * (alpha / (2 * (1 - 2 / alpha)) - alpha * f / 2)) -
        Real.exp (-2 * (alpha / (2 * (1 - 2 / alpha))))) /
        (1 - Real.exp (-2 * (alpha / (2 * (1 - 2 / alpha))))) ^ 2) atTop (nhds 0) := by
    have h1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    have h := ((hexpAu.sub hexpA).const_mul 2).div ((h1.sub hexpA).pow 2)
      (by norm_num : ((1 : ℝ) - 0) ^ 2 ≠ 0)
    convert h using 1; norm_num
  have hcomb : Tendsto (fun alpha : ℝ ↦ (1 / (1 - 2 / alpha) ^ 2) *
      ((1 - 2 / alpha) * ((1 + Real.exp (-2 * (alpha / (2 * (1 - 2 / alpha)) - alpha * f / 2))) /
          (1 - Real.exp (-2 * (alpha / (2 * (1 - 2 / alpha)))))) -
        (1 / f) * (2 * (Real.exp (-2 * (alpha / (2 * (1 - 2 / alpha)) - alpha * f / 2)) -
          Real.exp (-2 * (alpha / (2 * (1 - 2 / alpha))))) /
          (1 - Real.exp (-2 * (alpha / (2 * (1 - 2 / alpha))))) ^ 2))) atTop (nhds 1) := by
    have h := ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (nhds 1)).div
      (hc_tend.pow 2) (by norm_num)).mul ((hc_tend.mul hr1).sub (hr2.const_mul (1 / f)))
    simpa using h
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with alpha ha
  set c : ℝ := 1 - 2 / alpha; set A : ℝ := alpha / (2 * c); set u : ℝ := alpha * f / 2
  have hc0 : 0 < c := sub_pos.mpr ((div_lt_one (by linarith)).mpr ha)
  have hA0 : 0 < A := by dsimp [A]; positivity
  have hsh : Real.sinh A ≠ 0 := Real.sinh_ne_zero.mpr hA0.ne'
  have hden : 1 - Real.exp (-2 * A) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith)).ne'
  have hAu : Real.exp (A - u) = Real.exp A / Real.exp u := Real.exp_sub A u
  have huA : Real.exp (-(A - u)) = Real.exp u / Real.exp A := by rw [neg_sub, Real.exp_sub]
  have h2Au : Real.exp (-2 * (A - u)) = (Real.exp u / Real.exp A) ^ 2 := by
    rw [show -2 * (A - u) = (u - A) + (u - A) by ring, Real.exp_add, Real.exp_sub, sq]
  have h2A : Real.exp (-2 * A) = (Real.exp A)⁻¹ ^ 2 := by
    rw [show -2 * A = (-A) + (-A) by ring, Real.exp_add, Real.exp_neg, sq]
  have hratio1 : Real.exp u * Real.cosh (A - u) / Real.sinh A =
      (1 + Real.exp (-2 * (A - u))) / (1 - Real.exp (-2 * A)) := by
    rw [Real.cosh_eq, Real.sinh_eq, hAu, huA, h2Au, h2A, Real.exp_neg]
    field_simp [(Real.exp_pos A).ne', (Real.exp_pos u).ne']
  have hratio2 : Real.exp u * Real.sinh u / Real.sinh A ^ 2 =
      2 * (Real.exp (-2 * (A - u)) - Real.exp (-2 * A)) / (1 - Real.exp (-2 * A)) ^ 2 := by
    rw [Real.sinh_eq, Real.sinh_eq, h2Au, h2A, Real.exp_neg, Real.exp_neg]
    field_simp [(Real.exp_pos A).ne', (Real.exp_pos u).ne']
  rw [cdMeanNBWClosed_apply, cdClassicalEfolds_apply]
  change (1 / c ^ 2) * (c * ((1 + Real.exp (-2 * (A - u))) / (1 - Real.exp (-2 * A))) -
    (1 / f) * (2 * (Real.exp (-2 * (A - u)) - Real.exp (-2 * A)) /
      (1 - Real.exp (-2 * A)) ^ 2)) =
    (2 * eps / (alpha * c ^ 2) * Real.exp u * (c * f * Real.sinh A * Real.cosh (A - u) -
      Real.sinh u) / Real.sinh A ^ 2) / (2 * eps / alpha * f)
  rw [← hratio1, ← hratio2]
  field_simp [heps.ne', (by linarith : alpha ≠ 0), hc0.ne', hf.1.ne', hsh]

/-- Large-$\alpha$ convergence of exact `cdMeanNClosed` to `cdClassicalEfolds` on $(0, 1]$
(Section 4.3.2). -/
theorem cdMeanNClosed_div_classical_tendsto {eps : ℝ} (heps : 0 < eps) {f : ℝ}
    (hf : f ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun alpha : ℝ ↦ cdMeanNClosed eps alpha f / cdClassicalEfolds eps alpha f)
      atTop (nhds 1) := by
  have hrem : Tendsto (fun alpha : ℝ ↦ (Real.exp (-alpha * (1 - f)) - Real.exp (-alpha)) /
      (alpha * f)) atTop (nhds 0) := by
    have hinv : Tendsto (fun alpha : ℝ ↦ 1 / (alpha * f)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hf.1)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hinv (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with alpha ha
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ha hf.1)]
    refine div_le_div_of_nonneg_right ?_ (mul_pos ha hf.1).le
    have h1 := Real.exp_pos (-alpha * (1 - f))
    have h2 : Real.exp (-alpha * (1 - f)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hf.2])
    have h3 := Real.exp_pos (-alpha)
    have h4 : Real.exp (-alpha) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_le]; constructor <;> linarith
  refine (by simpa using tendsto_const_nhds.sub hrem :
      Tendsto (fun alpha : ℝ ↦ 1 - (Real.exp (-alpha * (1 - f)) - Real.exp (-alpha)) / (alpha * f))
        atTop (nhds 1)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with alpha ha
  rw [cdMeanNClosed_apply, cdClassicalEfolds_apply]
  field_simp [heps.ne', ha.ne', hf.1.ne']

/-- Shifted curvature-perturbation broad-well series PDF (Section 4.3.2). -/
theorem deltaNPDF_cdPDFBWSeries (Z : ℕ → ℝ) (eps alpha meanN deltaN f : ℝ) :
    deltaNPDF (fun N ↦ cdPDFBWSeries Z eps alpha N f) meanN deltaN =
      (1 / eps) * Real.exp (alpha / 2 * f) * ∑' n : ℕ, Z n * Real.sin (Z n * f) *
        Real.exp (-((Z n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * meanN) *
        Real.exp (-((Z n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * deltaN) := by
  rw [deltaNPDF_apply, cdPDFBWSeries_apply]
  congr 1; exact tsum_congr fun n ↦ by rw [mul_assoc (_ * _), ← Real.exp_add]; congr 2; ring

/-- Shifted broad-well Jacobi $\vartheta_3'$ PDF $P(\delta\mathcal{N}; f)$ (Section 4.3.2). -/
theorem deltaNPDF_cdPDFBWTheta {eps alpha meanN deltaN : ℝ} (heps : 0 < eps) (halpha : 2 < alpha)
    (hpos : 0 < deltaN + meanN) (f : ℝ) :
    deltaNPDF (fun N ↦ cdPDFBWTheta eps alpha N f) meanN deltaN =
      (1 / eps) * Real.exp (alpha / 2 * f) * ∑' n : ℕ, cdZBW alpha n *
        Real.sin (cdZBW alpha n * f) *
        Real.exp (-((cdZBW alpha n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * meanN) *
        Real.exp (-((cdZBW alpha n ^ 2 + alpha ^ 2 / 4) / (2 * eps)) * deltaN) := by
  rw [deltaNPDF_apply, ← cdPDFBWSeries_cdZBW_eq_cdPDFBWTheta heps halpha hpos f,
    ← deltaNPDF_apply (fun N ↦ cdPDFBWSeries (cdZBW alpha) eps alpha N f) meanN deltaN,
    deltaNPDF_cdPDFBWSeries]

/-- Joint non-vacuity witness for the broad-well regime ($\alpha = 50, \varepsilon = 1,
\mathcal{N} = 1, f = 1/2$). -/
theorem nonvacuity_broad_well :
    ∃ eps alpha N f : ℝ,
      0 < eps ∧ 2 < alpha ∧ Real.pi ≤ alpha ∧ 0 < N ∧ f ∈ Ioo (0 : ℝ) 1 ∧
      cdModeCutoff alpha = 7 ∧ (∀ n : ℕ, cdZFracError alpha n < 1 / 100) ∧
      cdPDFBWSeries (cdZBW alpha) eps alpha N f = cdPDFBWTheta eps alpha N f ∧
      driftFreeLambda eps 0 < cdLambda eps alpha 0 ∧
      cdMeanNBWSeries (cdZBW alpha) eps alpha f = cdMeanNBWClosed eps alpha f :=
  ⟨1, 50, 1, 1 / 2, one_pos, by norm_num, by linarith [Real.pi_lt_four], one_pos,
    ⟨by norm_num, by norm_num⟩, cdModeCutoff_fifty, cdZFracError_fifty_lt,
    cdPDFBWSeries_cdZBW_eq_cdPDFBWTheta one_pos (by norm_num) one_pos (1 / 2),
    driftFreeLambda_zero_lt_cdLambda_zero one_pos (by norm_num),
    cdMeanNBWSeries_cdZBW_eq_closed (by norm_num) ⟨by norm_num, by norm_num⟩⟩

end BroadWellMeanNAndShift

end

end Papers.arxiv_2606_00176
