module
/- Source paper attribution (adapted work):
Authors: Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
Title: Norm of the generalized Hilbert operator on weighted Bergman spaces.
Source: arXiv:2609.04833v1, https://arxiv.org/abs/2609.04833v1.
Copyright (c) 2026 Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode).
Distributed WITHOUT WARRANTY OF ANY KIND (CC BY 4.0 Section 5).
Modifications: Adapted and formalized in Lean 4 by Formal Papers; no endorsement by the original
authors is implied. -/

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanShift
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2609_04833.KernelLemmas
public import Papers.arxiv_2609_04833.Slice

import PaperLib.Analysis.Complex.DiskSpace.BergmanDensity
import PaperLib.Analysis.Complex.DiskSpace.ForelliRudin
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Horocycle Slice Geometry, Conformal Change of Variables, and Taylor Slice Decomposition

Formalizes the horocycle image disc $D_s = \varphi_s(\mathbb{D}) = D(c_s, \rho_s)$ of the slice
self-map $\varphi_s(z) = \frac{s}{(s - 1) z + 1}$, the conformal change-of-variables formulas for
$\|T_s f\|_{A_\alpha^p}^p$, the radial circle-average slice upper bound for $\alpha \ge 0$, and
the $m$-term Taylor--backward-shift slice decomposition with Forelli--Rudin monomial evaluation for
all $\alpha > -1$.

## Main declarations

* `Papers.«arxiv-2609.04833».sliceImageCenter`, `sliceImageRadius`, `genHilbertSliceMap_image_ball`,
  `mem_ball_zero_of_mem_sliceImage`, `div_two_sub_lt_norm_of_mem_sliceImage`,
  `sq_lt_norm_of_mem_sliceImage`, `one_sub_norm_sliceMap_inv_sq`,
  `sliceImage_sq_diff_div_le_one_sub_sq_sub`, `sliceImage_sq_diff_div_le_one_sub_sq`,
  `sliceImage_sq_diff_div_le_two_mul`:
  horocycle image disc $D_s = D(1/(2-s), (1-s)/(2-s))$ of $\varphi_s$ and sharp algebraic kernel
  estimates on $D_s$.
* `Papers.«arxiv-2609.04833».integrableOn_sliceImage`,
  `weightedBergmanNorm_rpow_genHilbertSliceCLM_eq`, `integrableOn_sliceImage_factored`,
  `weightedBergmanNorm_rpow_genHilbertSliceCLM_eq_factored`,
  `integrableOn_radial_circleAverage_Ioo_sq`,
  `weightedBergmanNorm_rpow_genHilbertSliceCLM_le_radial`:
  exact area change-of-variables formulas and radial $L^p$-mean slice estimate on $(s^2, 1)$.
* `Papers.«arxiv-2609.04833».mulMonomial`, `eq_sum_taylorCoeffCLM_add_mulMonomial`,
  `weightedBergmanNorm_sliceCLM_le_sum_add_mulMonomial`,
  `weightedBergmanNorm_rpow_sliceCLM_monomial_eq`, `weightedBergmanNorm_sliceCLM_monomial_eq`,
  `weightedBergmanNorm_sliceCLM_taylor_term_le`, `integrableOn_monomial_hypergeometric_Ioo`,
  `integrableOn_sliceImage_mulMonomial`, `weightedBergmanNorm_rpow_sliceCLM_mulMonomial_eq`:
  reusable $m$-term Taylor--backward-shift slice decomposition ($\alpha > -1$).

## Source correspondence

Formalizes Section 3, lines 797--829, 858--890, 982--1009, 1148--1165, 1445--1454, and 1655--1671
(`\label{eq-693}`, `\label{eq6006}`, `\label{eq-var}`, `\label{eq66}`, `\label{eq126}`,
`\label{eq-694}`, `\label{eq919}`, `\label{eq305-1}`, `\label{eqts}`, `\label{eqtso}`,
`\label{eqtsm}`, `\label{eq306-1}`, `\label{eq-4.3}`) of
`GeneralizedhilbertOperators+20260802.tex`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace Papers.arxiv_2609_04833

private lemma p_pos_sg {p : ℝ} [Fact (1 ≤ p)] : 0 < p :=
  lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
private lemma alpha_add_one_pos_sg {α : ℝ} [Fact (-1 < α)] : 0 < α + 1 := by
  linarith [(Fact.out : -1 < α)]

/-- Identity `(s ^ (p - 2 - α) * (1 - s) ^ (2 - p * b + α))⁻¹ = betaKernel b p α s ^ p`
for `s ∈ (0, 1)` and `0 < p`. -/
theorem inv_s_one_sub_eq_betaKernel_rpow {b p α s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp0 : 0 < p) :
    (s ^ (p - 2 - α) * (1 - s) ^ (2 - p * b + α))⁻¹ = betaKernel b p α s ^ p := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  rw [betaKernel_def, Real.mul_rpow (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg h1s.le _),
    ← Real.rpow_mul hs.1.le, ← Real.rpow_mul h1s.le, mul_inv,
    ← Real.rpow_neg hs.1.le, ← Real.rpow_neg h1s.le]
  congr 1 <;> (congr 1; field_simp [hp0.ne']; ring)

/-! ### 1. Slice Disc Geometry $D_s = \varphi_s(\mathbb{D}) = D(c_s, \rho_s)$ -/

section SliceDiscGeometry

/-- Center $c_s = \frac{1}{2 - s}$ of the image disc $D_s = \varphi_s(\mathbb{D})$. -/
def sliceImageCenter (s : ℝ) : ℝ := 1 / (2 - s)
/-- Definitional expansion of `sliceImageCenter`. -/
theorem sliceImageCenter_def (s : ℝ) : sliceImageCenter s = 1 / (2 - s) := rfl

/-- Radius $\rho_s = \frac{1 - s}{2 - s}$ of the image disc $D_s = \varphi_s(\mathbb{D})$. -/
def sliceImageRadius (s : ℝ) : ℝ := (1 - s) / (2 - s)
/-- Definitional expansion of `sliceImageRadius`. -/
theorem sliceImageRadius_def (s : ℝ) : sliceImageRadius s = (1 - s) / (2 - s) := rfl

/-- For `s ∈ (0, 1)`, `sliceImageCenter s > 0`. -/
theorem sliceImageCenter_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < sliceImageCenter s :=
  div_pos one_pos (by linarith [hs.2])
/-- For `s ∈ (0, 1)`, `sliceImageRadius s > 0`. -/
theorem sliceImageRadius_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < sliceImageRadius s :=
  div_pos (sub_pos.mpr hs.2) (by linarith [hs.2])

/-- Horocycle tangency relation $\rho_s + c_s = 1$ for $s \in (0, 1)$. -/
theorem sliceImageRadius_add_sliceImageCenter {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    sliceImageRadius s + sliceImageCenter s = 1 := by
  rw [sliceImageRadius_def, sliceImageCenter_def]
  have h2s : 2 - s ≠ 0 := by linarith [hs.2]
  field_simp [h2s]; ring

/-- Inner-radius difference $c_s - \rho_s = \frac{s}{2 - s}$. -/
theorem sliceImageCenter_sub_sliceImageRadius (s : ℝ) :
    sliceImageCenter s - sliceImageRadius s = s / (2 - s) := by
  rw [sliceImageCenter_def, sliceImageRadius_def]; ring

private lemma sliceImage_sq_diff_div_eq_re {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (z : ℂ) :
    (sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) / sliceImageRadius s =
      (2 * z.re - s - (2 - s) * ‖z‖ ^ 2) / (1 - s) := by
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have h2s : 2 - s ≠ 0 := by linarith [hs.2]
  have hnorm_sub : ‖z - (sliceImageCenter s : ℂ)‖ ^ 2 =
      ‖z‖ ^ 2 - 2 * sliceImageCenter s * z.re + sliceImageCenter s ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, sub_zero]; ring
  rw [hnorm_sub, sliceImageRadius_def, sliceImageCenter_def]; field_simp [h1s, h2s]; ring

/-- Exact identity $1 - |\varphi_s^{-1}(z)|^2 = \frac{s}{1 - s} |z|^{-2}
\frac{\rho_s^2 - |z - c_s|^2}{\rho_s}$ for `s ∈ (0, 1)` and `z ≠ 0`. -/
theorem one_sub_norm_sliceMap_inv_sq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {z : ℂ} (hz : z ≠ 0) :
    1 - ‖(z - (s : ℂ)) / ((1 - (s : ℂ)) * z)‖ ^ 2 =
      (s / (1 - s)) * ‖z‖ ^ (-2 : ℝ) *
        ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) / sliceImageRadius s) := by
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_zs : ‖z - (s : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 2 * s * z.re + s ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, sub_zero]; ring
  have hden : ‖(1 - (s : ℂ)) * z‖ = (1 - s) * ‖z‖ := by
    rw [norm_mul, show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg h1s_pos.le]
  have hrpow : ‖z‖ ^ (-2 : ℝ) = (‖z‖ ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hzn.le, Real.rpow_natCast]
  rw [sliceImage_sq_diff_div_eq_re hs z, norm_div, hden, div_pow, hnorm_zs, hrpow]
  field_simp [h1s_pos.ne', hzn.ne']; ring

/-- Every point of `ball (sliceImageCenter s) (sliceImageRadius s)` lies in `ball (0 : ℂ) 1`. -/
theorem mem_ball_zero_of_mem_sliceImage {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ ball (sliceImageCenter s : ℂ) (sliceImageRadius s)) :
    z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  have hzc : ‖z - (sliceImageCenter s : ℂ)‖ < sliceImageRadius s := by
    simpa [mem_ball, dist_eq_norm] using hz
  calc ‖z‖ = ‖(z - (sliceImageCenter s : ℂ)) + (sliceImageCenter s : ℂ)‖ := by ring_nf
    _ ≤ ‖z - (sliceImageCenter s : ℂ)‖ + ‖(sliceImageCenter s : ℂ)‖ := norm_add_le _ _
    _ = ‖z - (sliceImageCenter s : ℂ)‖ + sliceImageCenter s := by
        rw [Complex.norm_of_nonneg (sliceImageCenter_pos hs).le]
    _ < sliceImageRadius s + sliceImageCenter s := by linarith
    _ = 1 := sliceImageRadius_add_sliceImageCenter hs

/-- Every point `z ∈ ball (sliceImageCenter s) (sliceImageRadius s)` satisfies
`s / (2 - s) < ‖z‖`. -/
theorem div_two_sub_lt_norm_of_mem_sliceImage {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ ball (sliceImageCenter s : ℂ) (sliceImageRadius s)) :
    s / (2 - s) < ‖z‖ := by
  have hzc : ‖(sliceImageCenter s : ℂ) - z‖ < sliceImageRadius s := by
    rw [norm_sub_rev]; simpa [mem_ball, dist_eq_norm] using hz
  have htri := norm_sub_norm_le (sliceImageCenter s : ℂ) z
  rw [Complex.norm_of_nonneg (sliceImageCenter_pos hs).le] at htri
  linarith [sliceImageCenter_sub_sliceImageRadius s]

/-- Every point `z ∈ ball (sliceImageCenter s) (sliceImageRadius s)` satisfies `s ^ 2 < ‖z‖`. -/
theorem sq_lt_norm_of_mem_sliceImage {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ ball (sliceImageCenter s : ℂ) (sliceImageRadius s)) :
    s ^ 2 < ‖z‖ := by
  have hgap : s ^ 2 < s / (2 - s) := by
    rw [lt_div_iff₀ (by linarith [hs.2])]
    nlinarith [mul_pos hs.1 (sq_pos_of_pos (sub_pos.mpr hs.2))]
  exact hgap.trans (div_two_sub_lt_norm_of_mem_sliceImage hs hz)

/-- Positivity of `(sliceImageRadius s ^ 2 - ‖z - sliceImageCenter s‖ ^ 2) / sliceImageRadius s`
on `ball (sliceImageCenter s) (sliceImageRadius s)`. -/
theorem sliceImage_sq_diff_div_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ ball (sliceImageCenter s : ℂ) (sliceImageRadius s)) :
    0 < (sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) / sliceImageRadius s := by
  have hzc : ‖z - (sliceImageCenter s : ℂ)‖ < sliceImageRadius s := by
    simpa [mem_ball, dist_eq_norm] using hz
  exact div_pos (by nlinarith [norm_nonneg (z - (sliceImageCenter s : ℂ))])
    (sliceImageRadius_pos hs)

/-- For `s ∈ (0, 1)`, `genHilbertSliceMap s` maps `ball (0 : ℂ) 1` onto the horocycle disc
`ball (sliceImageCenter s) (sliceImageRadius s)`. -/
theorem genHilbertSliceMap_image_ball {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    genHilbertSliceMap s '' ball (0 : ℂ) 1 =
      ball (sliceImageCenter s : ℂ) (sliceImageRadius s) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hρ : 0 < sliceImageRadius s := sliceImageRadius_pos hs
  ext w; constructor
  · rintro ⟨u, hu, rfl⟩
    have hw0 : genHilbertSliceMap s u ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr hs.1.ne') (sliceDen_ne_zero hs hu)
    have hinv := genHilbertSliceMap_inv hs hu
    have hu1 : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, mem_ball_zero_iff.mp hu]
    rw [← hinv, one_sub_norm_sliceMap_inv_sq hs hw0] at hu1
    have hpos_fac : 0 < (s / (1 - s)) * ‖genHilbertSliceMap s u‖ ^ (-2 : ℝ) :=
      mul_pos (div_pos hs.1 h1s) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw0) _)
    have hdiff_pos : 0 < (sliceImageRadius s ^ 2 -
        ‖genHilbertSliceMap s u - (sliceImageCenter s : ℂ)‖ ^ 2) / sliceImageRadius s :=
      pos_of_mul_pos_right hu1 hpos_fac.le
    have hsq_lt : ‖genHilbertSliceMap s u - (sliceImageCenter s : ℂ)‖ ^ 2 <
        sliceImageRadius s ^ 2 := by linarith [(div_pos_iff_of_pos_right hρ).mp hdiff_pos]
    rw [mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg (genHilbertSliceMap s u - (sliceImageCenter s : ℂ))]
  · intro hw
    have hw_pos : 0 < ‖w‖ := (div_pos hs.1 (by linarith [hs.2])).trans
      (div_two_sub_lt_norm_of_mem_sliceImage hs hw)
    have hw0 : w ≠ 0 := norm_pos_iff.mp hw_pos
    let u : ℂ := (w - (s : ℂ)) / ((1 - (s : ℂ)) * w)
    refine ⟨u, ?_, genHilbertSliceMap_comp_inv hs hw0⟩
    have hu_sq : 0 < 1 - ‖u‖ ^ 2 := by
      dsimp only [u]; rw [one_sub_norm_sliceMap_inv_sq hs hw0]
      exact mul_pos (mul_pos (div_pos hs.1 h1s) (Real.rpow_pos_of_pos hw_pos _))
        (sliceImage_sq_diff_div_pos hs hw)
    rw [mem_ball_zero_iff]; nlinarith [norm_nonneg u]

/-- Refined upper bound $\frac{\rho_s^2 - |z - c_s|^2}{\rho_s} \le 1 - |z|^2 -
\frac{(1 - |z|)^2}{1 - s}$ for all $s \in (0, 1)$ and $z \in \mathbb{C}$. -/
theorem sliceImage_sq_diff_div_le_one_sub_sq_sub {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (z : ℂ) :
    (sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) / sliceImageRadius s ≤
      1 - ‖z‖ ^ 2 - (1 - ‖z‖) ^ 2 / (1 - s) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  rw [sliceImage_sq_diff_div_eq_re hs z]
  exact (div_le_div_of_nonneg_right (by linarith [Complex.re_le_norm z]) h1s.le).trans_eq
    (show (2 * ‖z‖ - s - (2 - s) * ‖z‖ ^ 2) / (1 - s) =
      1 - ‖z‖ ^ 2 - (1 - ‖z‖) ^ 2 / (1 - s) by field_simp [h1s.ne']; ring)

/-- Upper bound $\frac{\rho_s^2 - |z - c_s|^2}{\rho_s} \le 1 - |z|^2$ for $s \in (0, 1)$ and
$z \in \mathbb{C}$. -/
theorem sliceImage_sq_diff_div_le_one_sub_sq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (z : ℂ) :
    (sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) / sliceImageRadius s ≤
      1 - ‖z‖ ^ 2 :=
  (sliceImage_sq_diff_div_le_one_sub_sq_sub hs z).trans
    (sub_le_self _ (div_nonneg (sq_nonneg _) (sub_pos.mpr hs.2).le))

/-- Upper bound $\frac{\rho_s^2 - |z - c_s|^2}{\rho_s} \le 2 |z| (1 - |z|)$ for $s \in (0, 1)$
and $z \in \mathbb{C}$. -/
theorem sliceImage_sq_diff_div_le_two_mul {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (z : ℂ) :
    (sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) / sliceImageRadius s ≤
      2 * ‖z‖ * (1 - ‖z‖) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  rw [sliceImage_sq_diff_div_eq_re hs z]
  exact ((div_le_div_of_nonneg_right (by linarith [Complex.re_le_norm z]) h1s.le).trans_eq
    (show (2 * ‖z‖ - s - (2 - s) * ‖z‖ ^ 2) / (1 - s) =
      2 * ‖z‖ * (1 - ‖z‖) - s * (1 - ‖z‖) ^ 2 / (1 - s) by field_simp [h1s.ne']; ring)).trans
    (sub_le_self _ (div_nonneg (mul_nonneg hs.1.le (sq_nonneg _)) h1s.le))

end SliceDiscGeometry

/-! ### 2. Conformal Change of Variables and Radial Mean Estimate for $T_s$ -/

section SliceChangeOfVariables

private lemma integrableOn_diskAreaMeasure_iff_of_subset {E : Type*} [NormedAddCommGroup E]
    {S : Set ℂ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ ball (0 : ℂ) 1) {g : ℂ → E} :
    IntegrableOn g S diskAreaMeasure ↔ IntegrableOn g S volume := by
  have hpi : ENNReal.ofReal Real.pi⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
  rw [IntegrableOn, IntegrableOn, diskAreaMeasure_def, Measure.restrict_smul,
    Measure.restrict_restrict hS_meas, inter_eq_left.mpr hS_sub,
    integrable_smul_measure hpi ENNReal.ofReal_ne_top]

private lemma setIntegral_diskAreaMeasure_of_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set ℂ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ ball (0 : ℂ) 1)
    (g : ℂ → E) :
    ∫ z in S, g z ∂diskAreaMeasure = Real.pi⁻¹ • ∫ z in S, g z := by
  rw [setIntegral_diskAreaMeasure_eq hS_meas, inter_eq_left.mpr hS_sub]

private lemma slice_pullback_pt {b p α s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (f : ℂ → ℂ) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    ‖deriv (genHilbertSliceMap s) u‖ ^ 2 *
        (‖genHilbertSliceMap s u‖ ^ (p - 4) * ‖f (genHilbertSliceMap s u)‖ ^ p *
          ((s / (1 - s)) * ‖genHilbertSliceMap s u‖ ^ (-2 : ℝ) *
            ((sliceImageRadius s ^ 2 -
              ‖genHilbertSliceMap s u - (sliceImageCenter s : ℂ)‖ ^ 2) /
                sliceImageRadius s)) ^ α) =
      s ^ (p - 2) * (1 - s) ^ (2 - p * b) *
        ((1 - ‖u‖ ^ 2) ^ α * ‖genHilbertSliceOp b s f u‖ ^ p) := by
  set z : ℂ := genHilbertSliceMap s u
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hz0 : z ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hs.1.ne') (sliceDen_ne_zero hs hu)
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hinv : (z - (s : ℂ)) / ((1 - (s : ℂ)) * z) = u := genHilbertSliceMap_inv hs hu
  have h1u : 1 - ‖u‖ ^ 2 = (s / (1 - s)) * ‖z‖ ^ (-2 : ℝ) *
      ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) / sliceImageRadius s) := by
    rw [← hinv]; exact one_sub_norm_sliceMap_inv_sq hs hz0
  have hw_eq : genHilbertSliceWeight b s u = z / (s : ℂ) * (((1 - s) ^ b : ℝ) : ℂ) := by
    rw [← hinv]; exact genHilbertSliceWeight_comp_inv b hs hz0
  have hw_norm : ‖genHilbertSliceWeight b s u‖ = ‖z‖ / s * (1 - s) ^ b := by
    rw [hw_eq, norm_mul, norm_div, Complex.norm_of_nonneg hs.1.le,
      Complex.norm_of_nonneg (Real.rpow_nonneg h1s.le _)]
  have hw_p : ‖genHilbertSliceOp b s f u‖ ^ p =
      ‖z‖ ^ p * s ^ (-p) * (1 - s) ^ (p * b) * ‖f z‖ ^ p := by
    rw [genHilbertSliceOp_def, norm_mul, hw_norm,
      Real.mul_rpow (mul_nonneg (div_nonneg hzn.le hs.1.le) (Real.rpow_nonneg h1s.le _))
        (norm_nonneg _),
      Real.mul_rpow (div_nonneg hzn.le hs.1.le) (Real.rpow_nonneg h1s.le _),
      Real.div_rpow hzn.le hs.1.le, div_eq_mul_inv, ← Real.rpow_neg hs.1.le,
      ← Real.rpow_mul h1s.le, mul_comm b p]
  have hder := norm_deriv_genHilbertSliceMap_sq b hs hu
  rw [hw_norm] at hder
  rw [hder, ← h1u, hw_p]
  have hz4 : (‖z‖ / s * (1 - s) ^ b) ^ 4 = ‖z‖ ^ (4 : ℝ) * s ^ (-4 : ℝ) * (1 - s) ^ (4 * b) := by
    rw [mul_pow, div_pow, div_eq_mul_inv, ← Real.rpow_natCast ‖z‖ 4, ← Real.rpow_natCast s 4,
      ← Real.rpow_neg hs.1.le, ← Real.rpow_natCast ((1 - s) ^ b) 4, ← Real.rpow_mul h1s.le]
    push_cast; ring_nf
  have hs2 : s ^ 2 = s ^ (2 : ℝ) := (Real.rpow_natCast s 2).symm
  rw [hz4, hs2, div_eq_mul_inv (s ^ (2 : ℝ)), ← Real.rpow_neg h1s.le]
  calc (s ^ (2 : ℝ) * (1 - s) ^ (-(4 * b - 2)) *
          (‖z‖ ^ (4 : ℝ) * s ^ (-4 : ℝ) * (1 - s) ^ (4 * b))) *
          (‖z‖ ^ (p - 4) * ‖f z‖ ^ p * (1 - ‖u‖ ^ 2) ^ α)
      = (s ^ (2 : ℝ) * s ^ (-4 : ℝ)) * ((1 - s) ^ (-(4 * b - 2)) * (1 - s) ^ (4 * b)) *
          (‖z‖ ^ (4 : ℝ) * ‖z‖ ^ (p - 4)) * ‖f z‖ ^ p * (1 - ‖u‖ ^ 2) ^ α := by ring
    _ = s ^ (-2 : ℝ) * (1 - s) ^ (2 : ℝ) * ‖z‖ ^ p * ‖f z‖ ^ p * (1 - ‖u‖ ^ 2) ^ α := by
      rw [← Real.rpow_add hs.1, ← Real.rpow_add h1s, ← Real.rpow_add hzn]; ring_nf
    _ = (s ^ (p - 2) * s ^ (-p)) * ((1 - s) ^ (2 - p * b) * (1 - s) ^ (p * b)) *
          ‖z‖ ^ p * ‖f z‖ ^ p * (1 - ‖u‖ ^ 2) ^ α := by
      rw [← Real.rpow_add hs.1, ← Real.rpow_add h1s]; ring_nf
    _ = s ^ (p - 2) * (1 - s) ^ (2 - p * b) *
          ((1 - ‖u‖ ^ 2) ^ α * (‖z‖ ^ p * s ^ (-p) * (1 - s) ^ (p * b) * ‖f z‖ ^ p)) := by ring

/-- Integrability of the conformal slice-image integrand on
`ball (sliceImageCenter s) (sliceImageRadius s)` with respect to `diskAreaMeasure`. -/
theorem integrableOn_sliceImage {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (f : DiskWeightedBergmanSpace p α) :
    IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (p - 4) * ‖f z‖ ^ p *
        ((s / (1 - s)) * ‖z‖ ^ (-2 : ℝ) *
          ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
            sliceImageRadius s)) ^ α)
      (ball (sliceImageCenter s : ℂ) (sliceImageRadius s)) diskAreaMeasure := by
  have hsub : ball (sliceImageCenter s : ℂ) (sliceImageRadius s) ⊆ ball (0 : ℂ) 1 :=
    fun _ hz ↦ mem_ball_zero_of_mem_sliceImage hs hz
  rw [integrableOn_diskAreaMeasure_iff_of_subset isOpen_ball.measurableSet hsub,
    ← genHilbertSliceMap_image_ball hs,
    TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
      (fun u hu ↦ (hasDerivAt_genHilbertSliceMap hs hu).differentiableAt)
      isOpen_ball.measurableSet (injOn_genHilbertSliceMap hs)]
  have hF_int : IntegrableOn (fun u : ℂ ↦ (1 - ‖u‖ ^ 2) ^ α * ‖genHilbertSliceOp b s f u‖ ^ p)
      (ball (0 : ℂ) 1) volume := by
    have h1 := integrable_weightedDiskAreaMeasure_iff.mp
      (genHilbertSliceCLM b p α hs f).integrable_norm_rpow
    rw [integrable_diskAreaMeasure_iff] at h1
    exact h1.congr_fun (fun u hu ↦ by
      dsimp only; rw [smul_eq_mul, genHilbertSliceCLM_apply_of_mem hs f hu])
      isOpen_ball.measurableSet
  exact IntegrableOn.congr_fun (hF_int.const_mul (s ^ (p - 2) * (1 - s) ^ (2 - p * b)))
    (fun u hu ↦ by rw [smul_eq_mul, slice_pullback_pt hs f hu]) isOpen_ball.measurableSet

/-- **Conformal change-of-variables formula for `genHilbertSliceCLM`**:
for `s ∈ (0, 1)`, `-1 < α`, `1 ≤ p`, and `f : DiskWeightedBergmanSpace p α`,
`weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ^ p` equals `(α + 1) / (s ^ (p - 2) *
(1 - s) ^ (2 - p * b))` times the `diskAreaMeasure` integral over `D_s`. -/
theorem weightedBergmanNorm_rpow_genHilbertSliceCLM_eq (b : ℝ) {p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (f : DiskWeightedBergmanSpace p α) :
    weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ^ p =
      (α + 1) / (s ^ (p - 2) * (1 - s) ^ (2 - p * b)) *
        ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
          ‖z‖ ^ (p - 4) * ‖f z‖ ^ p *
            ((s / (1 - s)) * ‖z‖ ^ (-2 : ℝ) *
              ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
                sliceImageRadius s)) ^ α ∂diskAreaMeasure := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hsp : s ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos hs.1 _).ne'
  have h1sp : (1 - s) ^ (2 - p * b) ≠ 0 := (Real.rpow_pos_of_pos h1s _).ne'
  have hsub : ball (sliceImageCenter s : ℂ) (sliceImageRadius s) ⊆ ball (0 : ℂ) 1 :=
    fun _ hz ↦ mem_ball_zero_of_mem_sliceImage hs hz
  have hpull : ∫ u in ball (0 : ℂ) 1,
        ‖deriv (genHilbertSliceMap s) u‖ ^ 2 •
          (‖genHilbertSliceMap s u‖ ^ (p - 4) * ‖f (genHilbertSliceMap s u)‖ ^ p *
            ((s / (1 - s)) * ‖genHilbertSliceMap s u‖ ^ (-2 : ℝ) *
              ((sliceImageRadius s ^ 2 -
                ‖genHilbertSliceMap s u - (sliceImageCenter s : ℂ)‖ ^ 2) /
                  sliceImageRadius s)) ^ α) =
      ∫ u in ball (0 : ℂ) 1,
        s ^ (p - 2) * (1 - s) ^ (2 - p * b) *
          ((1 - ‖u‖ ^ 2) ^ α * ‖genHilbertSliceOp b s f u‖ ^ p) :=
    setIntegral_congr_fun isOpen_ball.measurableSet fun u hu ↦ by
      rw [smul_eq_mul, slice_pullback_pt hs f hu]
  have hcongr : ∫ z in ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α • ‖genHilbertSliceCLM b p α hs f z‖ ^ p =
      ∫ u in ball (0 : ℂ) 1, (1 - ‖u‖ ^ 2) ^ α * ‖genHilbertSliceOp b s f u‖ ^ p :=
    setIntegral_congr_fun isOpen_ball.measurableSet fun u hu ↦ by
      rw [smul_eq_mul, genHilbertSliceCLM_apply_of_mem hs f hu]
  rw [setIntegral_diskAreaMeasure_of_subset isOpen_ball.measurableSet hsub, smul_eq_mul,
    ← genHilbertSliceMap_image_ball hs,
    TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
      (fun u hu ↦ (hasDerivAt_genHilbertSliceMap hs hu).differentiableAt)
      isOpen_ball.measurableSet (injOn_genHilbertSliceMap hs),
    hpull, integral_const_mul, weightedBergmanNorm_rpow_eq_integral,
    integral_weightedDiskAreaMeasure_eq, integral_diskAreaMeasure_eq, smul_eq_mul, hcongr]
  field_simp [hsp, h1sp]

private lemma sliceImage_integrand_factor_eq {p α s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (f : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ ball (sliceImageCenter s : ℂ) (sliceImageRadius s)) :
    ‖z‖ ^ (p - 4) * ‖f z‖ ^ p *
        ((s / (1 - s)) * ‖z‖ ^ (-2 : ℝ) *
          ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
            sliceImageRadius s)) ^ α =
      (s / (1 - s)) ^ α *
        (‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p *
          ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
            sliceImageRadius s) ^ α) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hzn : 0 < ‖z‖ := (div_pos hs.1 (by linarith [hs.2])).trans
    (div_two_sub_lt_norm_of_mem_sliceImage hs hz)
  have hdiff := sliceImage_sq_diff_div_pos hs hz
  rw [Real.mul_rpow (mul_nonneg (div_nonneg hs.1.le h1s.le) (Real.rpow_nonneg hzn.le _)) hdiff.le,
    Real.mul_rpow (div_nonneg hs.1.le h1s.le) (Real.rpow_nonneg hzn.le _),
    ← Real.rpow_mul hzn.le]
  calc ‖z‖ ^ (p - 4) * ‖f z‖ ^ p *
        ((s / (1 - s)) ^ α * ‖z‖ ^ (-2 * α) *
          ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
            sliceImageRadius s) ^ α)
      = (s / (1 - s)) ^ α * ((‖z‖ ^ (p - 4) * ‖z‖ ^ (-2 * α)) * ‖f z‖ ^ p *
          ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
            sliceImageRadius s) ^ α) := by ring
    _ = _ := by rw [← Real.rpow_add hzn]; ring_nf

/-- Integrability of the factored slice-image integrand
`‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p * ((ρ_s ^ 2 - ‖z - c_s‖ ^ 2) / ρ_s) ^ α` on `D_s`. -/
theorem integrableOn_sliceImage_factored {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (f : DiskWeightedBergmanSpace p α) :
    IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p *
        ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
          sliceImageRadius s) ^ α)
      (ball (sliceImageCenter s : ℂ) (sliceImageRadius s)) diskAreaMeasure := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hc_pos : 0 < (s / (1 - s)) ^ α := Real.rpow_pos_of_pos (div_pos hs.1 h1s) _
  have hint := (integrableOn_sliceImage (b := 0) hs f).congr_fun
    (fun z hz ↦ sliceImage_integrand_factor_eq hs f hz) isOpen_ball.measurableSet
  exact IntegrableOn.congr_fun (hint.const_mul ((s / (1 - s)) ^ α)⁻¹)
    (fun z _ ↦ by rw [inv_mul_cancel_left₀ hc_pos.ne']) isOpen_ball.measurableSet

/-- Factored conformal change-of-variables formula for `genHilbertSliceCLM`:
`weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ^ p = (α + 1) / (s ^ (p - 2 - α) *
(1 - s) ^ (2 - p * b + α)) * ∫ z in D_s, ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p *
((ρ_s ^ 2 - ‖z - c_s‖ ^ 2) / ρ_s) ^ α ∂diskAreaMeasure`. -/
theorem weightedBergmanNorm_rpow_genHilbertSliceCLM_eq_factored (b : ℝ) {p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (f : DiskWeightedBergmanSpace p α) :
    weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ^ p =
      (α + 1) / (s ^ (p - 2 - α) * (1 - s) ^ (2 - p * b + α)) *
        ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
          ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p *
            ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
              sliceImageRadius s) ^ α ∂diskAreaMeasure := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  rw [weightedBergmanNorm_rpow_genHilbertSliceCLM_eq b hs f,
    setIntegral_congr_fun isOpen_ball.measurableSet
      (fun z hz ↦ sliceImage_integrand_factor_eq hs f hz), integral_const_mul, ← mul_assoc]
  congr 1; rw [Real.div_rpow hs.1.le h1s.le]
  have hs_eq : s ^ (p - 2) = s ^ (p - 2 - α) * s ^ α := by
    rw [← Real.rpow_add hs.1]; congr 1; ring
  have h1s_eq : (1 - s) ^ (2 - p * b + α) = (1 - s) ^ (2 - p * b) * (1 - s) ^ α := by
    rw [← Real.rpow_add h1s]
  rw [hs_eq, h1s_eq]
  field_simp [(Real.rpow_pos_of_pos hs.1 _).ne', (Real.rpow_pos_of_pos h1s _).ne']

/-- For `s ∈ (0, 1)`, `0 ≤ α`, and `f : DiskWeightedBergmanSpace p α`, the radial density
`r ↦ 2 * r ^ (p - 3 - α) * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r` is
integrable on `Ioo (s ^ 2) 1`. -/
theorem integrableOn_radial_circleAverage_Ioo_sq {p α : ℝ} [Fact (1 ≤ p)]
    (hα : 0 ≤ α) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (f : DiskWeightedBergmanSpace p α) :
    IntegrableOn (fun r : ℝ ↦
        2 * r ^ (p - 3 - α) * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)
      (Ioo (s ^ 2) 1) volume := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs.1
  have hbase := (integrableOn_radial_circleAverage_weighted f.integrable_norm_rpow).mono_set
    (Ioo_subset_Ioo_left hs2.le)
  let C : ℝ := max 1 ((s ^ 2) ^ (p - 4 - α))
  have hC_nn : 0 ≤ C := le_max_of_le_left zero_le_one
  have hmono_avg : MonotoneOn (fun r : ℝ ↦ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)
      (Ioo (s ^ 2) 1) := fun r₁ hr₁ r₂ hr₂ h12 ↦
    DiskBergmanSpace.circleAverage_norm_rpow_mono f.differentiableOn
      (hs2.trans hr₁.1).le h12 hr₂.2
  have hmeas_w : AEStronglyMeasurable (fun r : ℝ ↦ 2 * r ^ (p - 3 - α) * (1 - r) ^ α)
      (volume.restrict (Ioo (s ^ 2) 1)) :=
    (((continuousOn_const.mul (continuousOn_id.rpow_const fun r (hr : r ∈ Ioo (s ^ 2) 1) ↦
      Or.inl (hs2.trans hr.1).ne')).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun r (hr : r ∈ Ioo (s ^ 2) 1) ↦
        Or.inl (sub_pos.mpr hr.2).ne')).aestronglyMeasurable measurableSet_Ioo)
  have hmeas : AEStronglyMeasurable (fun r : ℝ ↦
        2 * r ^ (p - 3 - α) * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)
      (volume.restrict (Ioo (s ^ 2) 1)) :=
    hmeas_w.mul
      (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hmono_avg).aestronglyMeasurable
  refine (hbase.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr0 : 0 < r := hs2.trans hr.1
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have havg_nn : 0 ≤ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r :=
    Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hrpow_bd : r ^ (p - 4 - α) ≤ C := by
    rcases le_or_gt 0 (p - 4 - α) with hexp | hexp
    · exact (Real.rpow_le_one hr0.le hr.2.le hexp).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hs2 hr.1.le hexp.le).trans (le_max_right _ _)
  have h1r2 : (1 - r) ^ α ≤ (1 - r ^ 2) ^ α :=
    Real.rpow_le_rpow h1r.le (by nlinarith) hα
  have hr_split : r ^ (p - 3 - α) = r ^ (p - 4 - α) * r := by
    rw [← Real.rpow_add_one hr0.ne']; congr 1; ring
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
    (Real.rpow_nonneg hr0.le _)) (Real.rpow_nonneg h1r.le _)) havg_nn), hr_split]
  calc 2 * (r ^ (p - 4 - α) * r) * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r
      = r ^ (p - 4 - α) * ((1 - r) ^ α *
          (2 * r * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)) := by ring
    _ ≤ C * ((1 - r ^ 2) ^ α * (2 * r * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)) :=
        mul_le_mul hrpow_bd
          (mul_le_mul_of_nonneg_right h1r2 (mul_nonneg (by positivity) havg_nn))
          (mul_nonneg (Real.rpow_nonneg h1r.le _) (mul_nonneg (by positivity) havg_nn)) hC_nn
    _ = C * (2 * r * (1 - r ^ 2) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := by ring

/-- **Radial $L^p$-mean slice upper bound**: for `0 ≤ α`, `1 ≤ p`, `s ∈ (0, 1)`, and
`f : DiskWeightedBergmanSpace p α`,
`weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ^ p ≤ 2 ^ α * (α + 1) *
betaKernel b p α s ^ p * ∫ r in Ioo (s ^ 2) 1, 2 * r ^ (p - 3 - α) * (1 - r) ^ α *
Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r`. -/
theorem weightedBergmanNorm_rpow_genHilbertSliceCLM_le_radial (b : ℝ) {p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] (hα : 0 ≤ α) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (f : DiskWeightedBergmanSpace p α) :
    weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ^ p ≤
      2 ^ α * (α + 1) * betaKernel b p α s ^ p *
        ∫ r in Ioo (s ^ 2) 1,
          2 * r ^ (p - 3 - α) * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
  have hp0 : 0 < p := p_pos_sg (p := p)
  have hα1 : 0 < α + 1 := alpha_add_one_pos_sg (α := α)
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs.1
  let A : Set ℂ := {z : ℂ | s ^ 2 < ‖z‖ ∧ ‖z‖ < 1}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let g : ℂ → ℝ := A.indicator fun z ↦ ‖z‖ ^ (p - 4 - α) * ‖f z‖ ^ p * (1 - ‖z‖) ^ α
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ by
    dsimp only [g]
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (sub_pos.mpr hz.2).le _)
    · rw [indicator_of_notMem hz]
  have hg_int : Integrable g diskAreaMeasure := by
    let C : ℝ := max 1 ((s ^ 2) ^ (p - 4 - α))
    have hcont_A : ContinuousOn (fun z : ℂ ↦ ‖z‖ ^ (p - 4 - α) * ‖f z‖ ^ p * (1 - ‖z‖) ^ α) A :=
      (((continuous_norm.continuousOn.rpow_const fun z (hz : z ∈ A) ↦
        Or.inl (hs2.trans hz.1).ne').mul
        ((f.continuousOn.mono fun _ (hz : _ ∈ A) ↦ mem_ball_zero_iff.mpr hz.2).norm.rpow_const
          fun _ _ ↦ Or.inr hp0.le)).mul
        ((continuous_const.sub continuous_norm).continuousOn.rpow_const
          fun z (hz : z ∈ A) ↦ Or.inl (sub_pos.mpr hz.2).ne'))
    have hmeas_g : AEStronglyMeasurable g diskAreaMeasure := by
      have hm_vol : AEStronglyMeasurable g volume :=
        (aestronglyMeasurable_indicator_iff hA_open.measurableSet).mpr
          (hcont_A.aestronglyMeasurable (μ := volume) hA_open.measurableSet)
      rw [diskAreaMeasure_def]
      exact (hm_vol.mono_measure Measure.restrict_le_self).smul_measure _
    have hdom : Integrable (fun z : ℂ ↦ C * ((1 - ‖z‖ ^ 2) ^ α * ‖f z‖ ^ p)) diskAreaMeasure :=
      ((integrable_weightedDiskAreaMeasure_iff.mp f.integrable_norm_rpow).congr
        (ae_mem_ball_diskAreaMeasure.mono fun _ _ ↦ rfl)).const_mul C
    refine hdom.mono' hmeas_g (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn z)]
    dsimp only [g]
    by_cases hzA : z ∈ A
    · rw [indicator_of_mem hzA]
      have hzn : 0 < ‖z‖ := hs2.trans hzA.1
      have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hzA.2
      have hrpow : ‖z‖ ^ (p - 4 - α) ≤ C := by
        rcases le_or_gt 0 (p - 4 - α) with hexp | hexp
        · exact (Real.rpow_le_one hzn.le hzA.2.le hexp).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_nonpos hs2 hzA.1.le hexp.le).trans (le_max_right _ _)
      have h1z2 : (1 - ‖z‖) ^ α ≤ (1 - ‖z‖ ^ 2) ^ α :=
        Real.rpow_le_rpow h1z.le (by nlinarith) hα
      calc ‖z‖ ^ (p - 4 - α) * ‖f z‖ ^ p * (1 - ‖z‖) ^ α
          = ‖z‖ ^ (p - 4 - α) * ((1 - ‖z‖) ^ α * ‖f z‖ ^ p) := by ring
        _ ≤ C * ((1 - ‖z‖ ^ 2) ^ α * ‖f z‖ ^ p) :=
          mul_le_mul hrpow (mul_le_mul_of_nonneg_right h1z2 (Real.rpow_nonneg (norm_nonneg _) _))
            (mul_nonneg (Real.rpow_nonneg h1z.le _) (Real.rpow_nonneg (norm_nonneg _) _))
            (le_max_of_le_left zero_le_one)
    · rw [indicator_of_notMem hzA]
      exact mul_nonneg (le_max_of_le_left zero_le_one)
        (mul_nonneg (Real.rpow_nonneg (by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]) _)
          (Real.rpow_nonneg (norm_nonneg _) _))
  have hDs_le : ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
        ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p *
          ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
            sliceImageRadius s) ^ α ∂diskAreaMeasure ≤
      2 ^ α * ∫ z, g z ∂diskAreaMeasure := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on (integrableOn_sliceImage_factored hs f)
      (hg_int.const_mul (2 ^ α)).integrableOn isOpen_ball.measurableSet fun z hz ↦ ?_).trans
      (setIntegral_le_integral (hg_int.const_mul (2 ^ α))
        (Eventually.of_forall fun z ↦ mul_nonneg (Real.rpow_nonneg zero_le_two _) (hg_nn z)))
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (mem_ball_zero_of_mem_sliceImage hs hz)
    have hzs2 : s ^ 2 < ‖z‖ := sq_lt_norm_of_mem_sliceImage hs hz
    have hzn : 0 < ‖z‖ := hs2.trans hzs2
    have h2_bd : ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
        sliceImageRadius s) ^ α ≤ 2 ^ α * ‖z‖ ^ α * (1 - ‖z‖) ^ α :=
      (Real.rpow_le_rpow (sliceImage_sq_diff_div_pos hs hz).le
        (sliceImage_sq_diff_div_le_two_mul hs z) hα).trans_eq (by
          rw [Real.mul_rpow (mul_nonneg zero_le_two hzn.le) (sub_pos.mpr hz1).le,
            Real.mul_rpow zero_le_two hzn.le])
    dsimp only [g]; rw [indicator_of_mem (show z ∈ A from ⟨hzs2, hz1⟩)]
    calc ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p *
            ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
              sliceImageRadius s) ^ α
        ≤ ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p * (2 ^ α * ‖z‖ ^ α * (1 - ‖z‖) ^ α) :=
          mul_le_mul_of_nonneg_left h2_bd
            (mul_nonneg (Real.rpow_nonneg hzn.le _) (Real.rpow_nonneg (norm_nonneg _) _))
      _ = 2 ^ α * ((‖z‖ ^ (p - 4 - 2 * α) * ‖z‖ ^ α) * ‖f z‖ ^ p * (1 - ‖z‖) ^ α) := by ring
      _ = _ := by rw [← Real.rpow_add hzn]; ring_nf
  have hpolar : ∫ z, g z ∂diskAreaMeasure = ∫ r in Ioo (s ^ 2) 1,
        2 * r ^ (p - 3 - α) * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
    rw [integral_diskAreaMeasure_eq_integral_circleAverage_real hg_int]
    have hcongr : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * r * Real.circleAverage g 0 r =
        (Ioo (s ^ 2) 1).indicator (fun r ↦ 2 * r ^ (p - 3 - α) * (1 - r) ^ α *
          Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) r := fun r hr ↦ by
      by_cases hrs : s ^ 2 < r
      · rw [indicator_of_mem (show r ∈ Ioo (s ^ 2) 1 from ⟨hrs, hr.2⟩)]
        have havg : Real.circleAverage g 0 r =
            (r ^ (p - 4 - α) * (1 - r) ^ α) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
          rw [← smul_eq_mul, ← Real.circleAverage_smul]
          refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
          have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hw
          dsimp only [g, Pi.smul_apply, smul_eq_mul]
          rw [indicator_of_mem (show w ∈ A from ⟨by rwa [hwn], by rw [hwn]; exact hr.2⟩), hwn]; ring
        have hr_pow : r ^ (p - 4 - α) * r = r ^ (p - 3 - α) := by
          rw [← Real.rpow_add_one hr.1.ne']; congr 1; ring
        rw [havg]
        calc 2 * r * ((r ^ (p - 4 - α) * (1 - r) ^ α) *
                Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)
            = 2 * (r ^ (p - 4 - α) * r) * (1 - r) ^ α *
                Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by ring
          _ = _ := by rw [hr_pow]
      · rw [indicator_of_notMem (fun h : r ∈ Ioo (s ^ 2) 1 ↦ hrs h.1)]
        have havg0 : Real.circleAverage g 0 r = Real.circleAverage (fun _ ↦ (0 : ℝ)) 0 r :=
          Real.circleAverage_congr_sphere fun w hw ↦ by
            have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hw
            dsimp only [g]
            rw [indicator_of_notMem (fun hwA : w ∈ A ↦ hrs (by have h1 := hwA.1; rwa [hwn] at h1))]
        rw [havg0, Real.circleAverage_const, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_left hs2.le)]
  rw [weightedBergmanNorm_rpow_genHilbertSliceCLM_eq_factored b hs f, div_eq_mul_inv,
    inv_s_one_sub_eq_betaKernel_rpow hs hp0]
  exact (mul_le_mul_of_nonneg_left hDs_le
    (mul_nonneg hα1.le (Real.rpow_nonneg (betaKernel_pos b p α hs.1 hs.2).le _))).trans_eq
    (by rw [hpolar]; ring)

end SliceChangeOfVariables

/-! ### 3. Taylor--Backward-Shift Slice Decomposition and Forelli--Rudin Monomial Evaluation -/

section MulMonomial

private lemma sum_range_apply {p α : ℝ} (m : ℕ) (g : ℕ → DiskWeightedBergmanSpace p α) (z : ℂ) :
    (∑ n ∈ Finset.range m, g n) z = ∑ n ∈ Finset.range m, g n z := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, DiskWeightedBergmanSpace.add_apply, ih, Finset.sum_range_succ]

/-- Multiplication by `z ^ m` preserves membership in `L^p(weightedDiskAreaMeasure α)`. -/
theorem memLp_mul_pow {p α : ℝ} (m : ℕ) (f : DiskWeightedBergmanSpace p α) :
    MemLp (fun z : ℂ ↦ z ^ m * f z) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ z ^ m * f z) (weightedDiskAreaMeasure α) :=
    aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      ((continuous_pow m).continuousOn.mul f.continuousOn)
  refine f.memLp.norm.mono' hmeas ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le)

/-- Contractive bound on `mkOfDifferentiableOn` for multiplication by `z ^ m`. -/
theorem norm_mkOfDifferentiableOn_mul_pow_le {p α : ℝ} [Fact (1 ≤ p)] (m : ℕ)
    (f : DiskWeightedBergmanSpace p α) :
    ‖DiskWeightedBergmanSpace.mkOfDifferentiableOn p α (fun z : ℂ ↦ z ^ m * f z)
        ((differentiableOn_pow m).mul f.differentiableOn) (memLp_mul_pow m f)‖ ≤
      1 * ‖f‖ := by
  rw [one_mul, DiskWeightedBergmanSpace.norm_eq_eLpNorm, DiskWeightedBergmanSpace.norm_eq_eLpNorm]
  refine ENNReal.toReal_mono f.memLp.eLpNorm_ne_top (eLpNorm_mono_ae
    (DiskWeightedBergmanSpace.mkOfDifferentiableOn p α _ _
      (memLp_mul_pow m f)).memLp.aestronglyMeasurable ?_)
  filter_upwards [ae_mem_ball_weightedDiskAreaMeasure α] with z hz
  rw [DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le)

variable (p α : ℝ) [Fact (1 ≤ p)]

/-- Bounded multiplication operator $M_{z^m}(f)(z) = z^m f(z)$ on
`Complex.DiskWeightedBergmanSpace p α`. -/
def mulMonomial (m : ℕ) : DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ DiskWeightedBergmanSpace.mkOfDifferentiableOn p α
        (fun z : ℂ ↦ z ^ m * f z)
        ((differentiableOn_pow m).mul f.differentiableOn) (memLp_mul_pow m f)
      map_add' := fun f g ↦ DiskWeightedBergmanSpace.ext fun z hz ↦ by
        simp only [DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz,
          DiskWeightedBergmanSpace.add_apply, mul_add]
      map_smul' := fun c f ↦ DiskWeightedBergmanSpace.ext fun z hz ↦ by
        simp only [DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz,
          DiskWeightedBergmanSpace.smul_apply, RingHom.id_apply]
        ring }
    1 (norm_mkOfDifferentiableOn_mul_pow_le m)

variable {p α}

/-- Definitional expansion of `mulMonomial`. -/
theorem mulMonomial_def (m : ℕ) (f : DiskWeightedBergmanSpace p α) (z : ℂ) :
    mulMonomial p α m f z = (ball (0 : ℂ) 1).indicator (fun w : ℂ ↦ w ^ m * f w) z := rfl

@[simp, grind =]
theorem mulMonomial_apply_of_mem (m : ℕ) (f : DiskWeightedBergmanSpace p α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    mulMonomial p α m f z = z ^ m * f z := by rw [mulMonomial_def, indicator_of_mem hz]

@[grind =]
theorem mulMonomial_apply_of_notMem (m : ℕ) (f : DiskWeightedBergmanSpace p α) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    mulMonomial p α m f z = 0 := (mulMonomial p α m f).eq_zero_of_notMem hz

/-- Contractive norm bound `‖mulMonomial p α m f‖ ≤ ‖f‖`. -/
theorem norm_mulMonomial_le (m : ℕ) (f : DiskWeightedBergmanSpace p α) :
    ‖mulMonomial p α m f‖ ≤ ‖f‖ :=
  ((mulMonomial p α m).le_opNorm f).trans (by
    have hop : ‖mulMonomial p α m‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    nlinarith [norm_nonneg f])

/-- Vector-level $m$-step Taylor--backward-shift decomposition in `DiskWeightedBergmanSpace p α`:
`f = ∑ n ∈ Finset.range m, (taylorCoeffCLM p α n f) • monomial p α n +
mulMonomial p α m ((backwardShift p α)^[m] f)`. -/
theorem eq_sum_taylorCoeffCLM_add_mulMonomial [Fact (-1 < α)]
    (f : DiskWeightedBergmanSpace p α) (m : ℕ) :
    f = (∑ n ∈ Finset.range m,
          (DiskWeightedBergmanSpace.taylorCoeffCLM p α n f) •
            DiskWeightedBergmanSpace.monomial p α n) +
      mulMonomial p α m ((DiskWeightedBergmanSpace.backwardShift p α)^[m] f) := by
  ext z hz
  rw [DiskWeightedBergmanSpace.add_apply, sum_range_apply, mulMonomial_apply_of_mem m _ hz,
    ← DiskWeightedBergmanSpace.iterate_backwardShift_mul_pow_add_sum f m hz]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [DiskWeightedBergmanSpace.smul_apply, DiskWeightedBergmanSpace.monomial_apply_of_mem p α n hz]

end MulMonomial

section TaylorSliceDecomposition

private lemma weightedBergmanNorm_add_le_sg {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (f g : DiskWeightedBergmanSpace p α) :
    weightedBergmanNorm p α (f + g) ≤
      weightedBergmanNorm p α f + weightedBergmanNorm p α g := by
  rw [weightedBergmanNorm_def, weightedBergmanNorm_def, weightedBergmanNorm_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le f g)
    (Real.rpow_nonneg (alpha_add_one_pos_sg (α := α)).le _)

private lemma weightedBergmanNorm_sum_le_sg {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (m : ℕ) (g : ℕ → DiskWeightedBergmanSpace p α) :
    weightedBergmanNorm p α (∑ n ∈ Finset.range m, g n) ≤
      ∑ n ∈ Finset.range m, weightedBergmanNorm p α (g n) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [weightedBergmanNorm_add_le_sg (∑ n ∈ Finset.range k, g n) (g k)]

/-- Triangle-inequality bound for `genHilbertSliceCLM` under the $m$-step Taylor--backward-shift
decomposition (`-1 < α`). -/
theorem weightedBergmanNorm_sliceCLM_le_sum_add_mulMonomial (b : ℝ) {p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (f : DiskWeightedBergmanSpace p α) (m : ℕ) :
    weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ≤
      (∑ n ∈ Finset.range m,
        ‖DiskWeightedBergmanSpace.taylorCoeffCLM p α n f‖ *
          weightedBergmanNorm p α
            (genHilbertSliceCLM b p α hs (DiskWeightedBergmanSpace.monomial p α n))) +
        weightedBergmanNorm p α
          (genHilbertSliceCLM b p α hs
            (mulMonomial p α m
              ((DiskWeightedBergmanSpace.backwardShift p α)^[m] f))) := by
  conv_lhs => rw [eq_sum_taylorCoeffCLM_add_mulMonomial f m]
  rw [map_add, map_sum]
  have hsum : weightedBergmanNorm p α
      (∑ n ∈ Finset.range m, genHilbertSliceCLM b p α hs
        ((DiskWeightedBergmanSpace.taylorCoeffCLM p α n f) •
          DiskWeightedBergmanSpace.monomial p α n)) ≤
      ∑ n ∈ Finset.range m,
        ‖DiskWeightedBergmanSpace.taylorCoeffCLM p α n f‖ *
          weightedBergmanNorm p α
            (genHilbertSliceCLM b p α hs (DiskWeightedBergmanSpace.monomial p α n)) := by
    refine (weightedBergmanNorm_sum_le_sg m _).trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
    rw [map_smul, weightedBergmanNorm_smul]
  linarith [weightedBergmanNorm_add_le_sg
    (∑ n ∈ Finset.range m, genHilbertSliceCLM b p α hs
      ((DiskWeightedBergmanSpace.taylorCoeffCLM p α n f) •
        DiskWeightedBergmanSpace.monomial p α n))
    (genHilbertSliceCLM b p α hs (mulMonomial p α m
      ((DiskWeightedBergmanSpace.backwardShift p α)^[m] f)))]

/-- Exact Forelli--Rudin evaluation of `weightedBergmanNorm p α (genHilbertSliceCLM b p α hs
(monomial p α n)) ^ p` in terms of `ordinaryHypergeometric`. -/
theorem weightedBergmanNorm_rpow_sliceCLM_monomial_eq (b : ℝ) {p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    weightedBergmanNorm p α
        (genHilbertSliceCLM b p α hs (DiskWeightedBergmanSpace.monomial p α n)) ^ p =
      (1 - s) ^ (b * p) * s ^ ((n : ℝ) * p) *
        ordinaryHypergeometric (p * ((n : ℝ) + 1) / 2) (p * ((n : ℝ) + 1) / 2)
          (α + 2) ((1 - s) ^ 2) := by
  have hα : -1 < α := Fact.out
  have hα1 : 0 < α + 1 := alpha_add_one_pos_sg (α := α)
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  let η : ℂ := ((1 - s : ℝ) : ℂ)
  have hη_norm : ‖η‖ = 1 - s := by dsimp only [η]; exact Complex.norm_of_nonneg h1s.le
  have hη_mem : η ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hη_norm]; linarith [hs.1]
  let a : ℝ := p * ((n : ℝ) + 1) / 2
  have hcongr : ∫ z : ℂ,
        ‖genHilbertSliceCLM b p α hs (DiskWeightedBergmanSpace.monomial p α n) z‖ ^ p
          ∂weightedDiskAreaMeasure α =
      (1 - s) ^ (b * p) * s ^ ((n : ℝ) * p) *
        ∫ z : ℂ, ‖1 - starRingEnd ℂ z * η‖ ^ (-(2 * a)) ∂weightedDiskAreaMeasure α := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
    have hden_pos : 0 < ‖((s : ℂ) - 1) * z + 1‖ := hs.1.trans (norm_sliceDen_gt hs hz)
    have hden_eq : ‖((s : ℂ) - 1) * z + 1‖ = ‖1 - starRingEnd ℂ z * η‖ := by
      have hc : starRingEnd ℂ (1 - starRingEnd ℂ z * η) = ((s : ℂ) - 1) * z + 1 := by
        dsimp only [η]; simp [mul_comm]; ring
      rw [← hc, Complex.norm_conj]
    have hφ_mem : genHilbertSliceMap s z ∈ ball (0 : ℂ) 1 := mapsTo_ball_genHilbertSliceMap hs hz
    dsimp only
    rw [genHilbertSliceCLM_apply_of_mem hs _ hz, genHilbertSliceOp_def,
      DiskWeightedBergmanSpace.monomial_apply_of_mem p α n hφ_mem, genHilbertSliceWeight_def,
      genHilbertSliceMap_def, norm_mul, norm_pow, norm_div, norm_div,
      Complex.norm_of_nonneg (Real.rpow_nonneg h1s.le b), Complex.norm_of_nonneg hs.1.le,
      div_pow, Real.mul_rpow (div_nonneg (Real.rpow_nonneg h1s.le b) hden_pos.le)
        (div_nonneg (pow_nonneg hs.1.le n) (pow_nonneg hden_pos.le n)),
      Real.div_rpow (Real.rpow_nonneg h1s.le b) hden_pos.le,
      Real.div_rpow (pow_nonneg hs.1.le n) (pow_nonneg hden_pos.le n),
      ← Real.rpow_mul h1s.le, ← Real.rpow_natCast s n, ← Real.rpow_mul hs.1.le,
      ← Real.rpow_natCast ‖((s : ℂ) - 1) * z + 1‖ n, ← Real.rpow_mul hden_pos.le,
      div_mul_div_comm, ← Real.rpow_add hden_pos, div_eq_mul_inv,
      ← Real.rpow_neg hden_pos.le, hden_eq]
    dsimp only [a]
    have hexp : -(p + ↑n * p) = -(2 * (p * (↑n + 1) / 2)) := by ring
    rw [hexp]
  rw [weightedBergmanNorm_rpow_eq_integral, hcongr,
    integral_weightedDiskAreaMeasure_norm_sub_conj_mul_rpow a hα hη_mem, hη_norm,
    show 2 + α = α + 2 by ring, show 1 + α = α + 1 by ring]
  dsimp only [a]; field_simp [hα1.ne']

private lemma ordinaryHypergeometric_slice_nonneg {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    0 ≤ ordinaryHypergeometric (p * ((n : ℝ) + 1) / 2) (p * ((n : ℝ) + 1) / 2)
      (α + 2) ((1 - s) ^ 2) := by
  have h := weightedBergmanNorm_rpow_sliceCLM_monomial_eq (p := p) (α := α) 0 hs n
  rw [zero_mul, Real.rpow_zero, one_mul] at h
  have hnn : 0 ≤ weightedBergmanNorm p α
      (genHilbertSliceCLM 0 p α hs (DiskWeightedBergmanSpace.monomial p α n)) ^ p :=
    Real.rpow_nonneg (weightedBergmanNorm_nonneg _) _
  rw [h] at hnn
  exact nonneg_of_mul_nonneg_right hnn (Real.rpow_pos_of_pos hs.1 _)

/-- Exact `1 / p`-th root formula for `weightedBergmanNorm p α (genHilbertSliceCLM b p α hs
(monomial p α n))`. -/
theorem weightedBergmanNorm_sliceCLM_monomial_eq (b : ℝ) {p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    weightedBergmanNorm p α
        (genHilbertSliceCLM b p α hs (DiskWeightedBergmanSpace.monomial p α n)) =
      (1 - s) ^ b * s ^ n *
        ordinaryHypergeometric (p * ((n : ℝ) + 1) / 2) (p * ((n : ℝ) + 1) / 2)
          (α + 2) ((1 - s) ^ 2) ^ (1 / p) := by
  have hp0 : 0 < p := p_pos_sg (p := p)
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hF_nn := ordinaryHypergeometric_slice_nonneg (p := p) (α := α) hs n
  have hpow := congrArg (fun x : ℝ ↦ x ^ (1 / p))
    (weightedBergmanNorm_rpow_sliceCLM_monomial_eq (p := p) (α := α) b hs n)
  rw [← Real.rpow_mul (weightedBergmanNorm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (mul_nonneg (Real.rpow_nonneg h1s.le _) (Real.rpow_nonneg hs.1.le _)) hF_nn,
    Real.mul_rpow (Real.rpow_nonneg h1s.le _) (Real.rpow_nonneg hs.1.le _),
    ← Real.rpow_mul h1s.le, mul_assoc b p _, mul_one_div_cancel hp0.ne', mul_one,
    ← Real.rpow_mul hs.1.le, mul_assoc (n : ℝ) p _, mul_one_div_cancel hp0.ne', mul_one,
    Real.rpow_natCast] at hpow
  exact hpow

/-- Cauchy--Bergman + Forelli--Rudin upper bound for the $n$-th Taylor slice term. -/
theorem weightedBergmanNorm_sliceCLM_taylor_term_le (b : ℝ) {p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (f : DiskWeightedBergmanSpace p α) (n : ℕ) :
    ‖DiskWeightedBergmanSpace.taylorCoeffCLM p α n f‖ *
        weightedBergmanNorm p α
          (genHilbertSliceCLM b p α hs (DiskWeightedBergmanSpace.monomial p α n)) ≤
      ((α + 1) * ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1)) ^ (-(1 / p)) *
        ((1 - s) ^ b * s ^ n *
          ordinaryHypergeometric (p * ((n : ℝ) + 1) / 2) (p * ((n : ℝ) + 1) / 2)
            (α + 2) ((1 - s) ^ 2) ^ (1 / p)) *
        weightedBergmanNorm p α f := by
  have hp0 : 0 < p := p_pos_sg (p := p)
  have hα1 : 0 < α + 1 := alpha_add_one_pos_sg (α := α)
  have hB_pos : 0 < ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1) :=
    ProbabilityTheory.beta_pos (by positivity) hα1
  have hαB_pos : 0 < (α + 1) * ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1) :=
    mul_pos hα1 hB_pos
  have hcoeff_p : ‖DiskWeightedBergmanSpace.taylorCoeffCLM p α n f‖ ^ p ≤
      (((α + 1) * ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1)) ^ (-(1 / p)) *
        weightedBergmanNorm p α f) ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg hαB_pos.le _) (weightedBergmanNorm_nonneg f),
      ← Real.rpow_mul hαB_pos.le, neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one,
      weightedBergmanNorm_def, Real.mul_rpow (Real.rpow_nonneg hα1.le _) (norm_nonneg f),
      ← Real.rpow_mul hα1.le, one_div_mul_cancel hp0.ne', Real.rpow_one, mul_inv,
      show ((α + 1)⁻¹ * (ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1))⁻¹) *
          ((α + 1) * ‖f‖ ^ p) =
        ((α + 1)⁻¹ * (α + 1)) * (‖f‖ ^ p / ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1)) by
        ring, inv_mul_cancel₀ hα1.ne', one_mul]
    exact DiskWeightedBergmanSpace.norm_taylorCoeffCLM_rpow_le f n
  have hcoeff := (Real.rpow_le_rpow_iff (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hαB_pos.le _) (weightedBergmanNorm_nonneg f)) hp0).mp hcoeff_p
  calc ‖DiskWeightedBergmanSpace.taylorCoeffCLM p α n f‖ *
          weightedBergmanNorm p α
            (genHilbertSliceCLM b p α hs (DiskWeightedBergmanSpace.monomial p α n))
      ≤ (((α + 1) * ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1)) ^ (-(1 / p)) *
          weightedBergmanNorm p α f) *
          weightedBergmanNorm p α
            (genHilbertSliceCLM b p α hs (DiskWeightedBergmanSpace.monomial p α n)) :=
        mul_le_mul_of_nonneg_right hcoeff (weightedBergmanNorm_nonneg _)
    _ = _ := by rw [weightedBergmanNorm_sliceCLM_monomial_eq b hs n]; ring

private lemma ordinaryHypergeometric_le_two_rpow_mul {a₁ a₂ α : ℝ} (hα : -1 < α)
    (ha : a₁ ≤ a₂) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric a₁ a₁ (α + 2) ((1 - s) ^ 2) ≤
      2 ^ (2 * (a₂ - a₁)) * ordinaryHypergeometric a₂ a₂ (α + 2) ((1 - s) ^ 2) := by
  have hα1 : 0 < 1 + α := by linarith
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  let η : ℂ := ((1 - s : ℝ) : ℂ)
  have hη_norm : ‖η‖ = 1 - s := Complex.norm_of_nonneg h1s.le
  have hη_mem : η ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hη_norm]; linarith [hs.1]
  have h1 := integral_weightedDiskAreaMeasure_norm_sub_conj_mul_rpow a₁ hα hη_mem
  have h2 := integral_weightedDiskAreaMeasure_norm_sub_conj_mul_rpow a₂ hα hη_mem
  rw [hη_norm, show 2 + α = α + 2 by ring] at h1 h2
  have hmono : ∫ ζ : ℂ, ‖1 - starRingEnd ℂ ζ * η‖ ^ (-(2 * a₁)) ∂weightedDiskAreaMeasure α ≤
      2 ^ (2 * (a₂ - a₁)) *
        ∫ ζ : ℂ, ‖1 - starRingEnd ℂ ζ * η‖ ^ (-(2 * a₂)) ∂weightedDiskAreaMeasure α := by
    rw [← integral_const_mul]
    refine integral_mono_ae
      (integrable_weightedDiskAreaMeasure_norm_sub_conj_mul_rpow a₁ hα hη_mem)
      ((integrable_weightedDiskAreaMeasure_norm_sub_conj_mul_rpow a₂ hα hη_mem).const_mul _)
      ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun ζ hζ ↦ ?_)
    have hmul_lt : ‖starRingEnd ℂ ζ * η‖ < 1 := by
      rw [norm_mul, Complex.norm_conj, hη_norm]
      nlinarith [norm_nonneg ζ, mem_ball_zero_iff.mp hζ, hs.1]
    have hD_pos : 0 < ‖1 - starRingEnd ℂ ζ * η‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ ζ * η); rw [norm_one] at htri; linarith
    have hD_le2 : ‖1 - starRingEnd ℂ ζ * η‖ ≤ 2 := by
      have htri := norm_sub_le (1 : ℂ) (starRingEnd ℂ ζ * η); rw [norm_one] at htri; linarith
    have hdiv_le : (‖1 - starRingEnd ℂ ζ * η‖ / 2) ^ (2 * (a₂ - a₁)) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hD_pos.le zero_le_two)
        ((div_le_one zero_lt_two).mpr hD_le2) (by linarith)
    rw [Real.div_rpow hD_pos.le zero_le_two, div_le_one (Real.rpow_pos_of_pos two_pos _)]
      at hdiv_le
    calc ‖1 - starRingEnd ℂ ζ * η‖ ^ (-(2 * a₁))
        = ‖1 - starRingEnd ℂ ζ * η‖ ^ (2 * (a₂ - a₁)) *
            ‖1 - starRingEnd ℂ ζ * η‖ ^ (-(2 * a₂)) := by
          rw [← Real.rpow_add hD_pos]; congr 1; ring
      _ ≤ 2 ^ (2 * (a₂ - a₁)) * ‖1 - starRingEnd ℂ ζ * η‖ ^ (-(2 * a₂)) :=
          mul_le_mul_of_nonneg_right hdiv_le (Real.rpow_nonneg hD_pos.le _)
  rw [h1, h2] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono hα1.le
  calc ordinaryHypergeometric a₁ a₁ (α + 2) ((1 - s) ^ 2)
      = (1 + α) * ((1 + α)⁻¹ * ordinaryHypergeometric a₁ a₁ (α + 2) ((1 - s) ^ 2)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hα1.ne', one_mul]
    _ ≤ _ := hmul
    _ = _ := by field_simp [hα1.ne']

private lemma ordinaryHypergeometric_aux_bdd {u α : ℝ} [Fact (-1 < α)] (h2u : 2 * u < α + 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
      ordinaryHypergeometric u u (α + 2) ((1 - s) ^ 2) ≤ M := by
  have hα : -1 < α := Fact.out
  have hc_pos : 0 < α + 2 := by linarith
  have hα1 : 0 < 1 + α := by linarith
  rcases le_or_gt u 0 with hu | hu
  · refine ⟨2 ^ (-(2 * u)), Real.rpow_nonneg zero_le_two _, fun {s} hs ↦ ?_⟩
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    let η : ℂ := ((1 - s : ℝ) : ℂ)
    have hη_norm : ‖η‖ = 1 - s := Complex.norm_of_nonneg h1s.le
    have hη_mem : η ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hη_norm]; linarith [hs.1]
    have hid := integral_weightedDiskAreaMeasure_norm_sub_conj_mul_rpow u hα hη_mem
    rw [hη_norm, show 2 + α = α + 2 by ring] at hid
    have hint_le : ∫ ζ : ℂ, ‖1 - starRingEnd ℂ ζ * η‖ ^ (-(2 * u)) ∂weightedDiskAreaMeasure α ≤
        (α + 1)⁻¹ * 2 ^ (-(2 * u)) := by
      calc ∫ ζ : ℂ, ‖1 - starRingEnd ℂ ζ * η‖ ^ (-(2 * u)) ∂weightedDiskAreaMeasure α
          ≤ ∫ _ζ : ℂ, (2 : ℝ) ^ (-(2 * u)) ∂weightedDiskAreaMeasure α :=
            integral_mono_ae (integrable_weightedDiskAreaMeasure_norm_sub_conj_mul_rpow u hα hη_mem)
              (integrable_const _) ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun ζ hζ ↦ by
                have htri := norm_sub_le (1 : ℂ) (starRingEnd ℂ ζ * η)
                rw [norm_one, norm_mul, Complex.norm_conj, hη_norm] at htri
                exact Real.rpow_le_rpow (norm_nonneg _)
                  (by nlinarith [norm_nonneg ζ, mem_ball_zero_iff.mp hζ, hs.1]) (by linarith))
        _ = (α + 1)⁻¹ * 2 ^ (-(2 * u)) := by
            rw [integral_const, weightedDiskAreaMeasure_real_univ, one_div, smul_eq_mul]
    rw [hid] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le hα1.le
    rwa [← mul_assoc, mul_inv_cancel₀ hα1.ne', one_mul, show 1 + α = α + 1 by ring,
      ← mul_assoc, mul_inv_cancel₀ (by linarith : α + 1 ≠ 0), one_mul] at hmul
  · have huc : u < α + 2 := by linarith
    have hc2u : 0 < α + 2 - 2 * u := by linarith
    let K : ℝ := Real.Gamma (α + 2) / (Real.Gamma u * Real.Gamma (α + 2 - u))
    have hK_pos : 0 < K := div_pos (Real.Gamma_pos_of_pos hc_pos)
      (mul_pos (Real.Gamma_pos_of_pos hu) (Real.Gamma_pos_of_pos (by linarith)))
    refine ⟨K * ProbabilityTheory.beta u (α + 2 - 2 * u),
      mul_nonneg hK_pos.le (ProbabilityTheory.beta_pos hu hc2u).le, fun {s} hs ↦ ?_⟩
    have h1s_sq : (1 - s) ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    have hx_lt : |(1 - s) ^ 2| < 1 := by rwa [abs_of_nonneg (sq_nonneg _)]
    rw [Real.ordinaryHypergeometric_eq_euler_integral u hu huc hx_lt,
      ← TauCeti.integral_rpow_mul_one_sub_rpow hu hc2u]
    refine mul_le_mul_of_nonneg_left ?_ hK_pos.le
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hdom_int : IntegrableOn (fun t : ℝ ↦ t ^ (u - 1) * (1 - t) ^ (α + 2 - 2 * u - 1))
        (Ioo (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hu hc2u ⟨le_rfl, zero_le_one⟩
          ⟨zero_le_one, le_rfl⟩)
    have hlhs_cont : ContinuousOn
        (fun t : ℝ ↦ t ^ (u - 1) * (1 - t) ^ (α + 2 - u - 1) * (1 - (1 - s) ^ 2 * t) ^ (-u))
        (Ioo (0 : ℝ) 1) :=
      ((continuousOn_id.rpow_const fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ Or.inl ht.1.ne').mul
        ((continuousOn_const.sub continuousOn_id).rpow_const
          fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (sub_pos.mpr ht.2).ne')).mul
        ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).rpow_const
          fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦
            Or.inl (by nlinarith [h1s_sq, ht.1, ht.2] : 1 - (1 - s) ^ 2 * t ≠ 0))
    have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
        t ^ (u - 1) * (1 - t) ^ (α + 2 - u - 1) * (1 - (1 - s) ^ 2 * t) ^ (-u) ≤
          t ^ (u - 1) * (1 - t) ^ (α + 2 - 2 * u - 1) := fun t ht ↦ by
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      calc t ^ (u - 1) * (1 - t) ^ (α + 2 - u - 1) * (1 - (1 - s) ^ 2 * t) ^ (-u)
          ≤ t ^ (u - 1) * (1 - t) ^ (α + 2 - u - 1) * (1 - t) ^ (-u) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos h1t (by nlinarith [h1s_sq, ht.1]) (neg_nonpos.mpr hu.le))
              (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg h1t.le _))
        _ = t ^ (u - 1) * ((1 - t) ^ (α + 2 - u - 1) * (1 - t) ^ (-u)) := by ring
        _ = t ^ (u - 1) * (1 - t) ^ (α + 2 - 2 * u - 1) := by
            rw [← Real.rpow_add h1t]; congr 2; ring
    refine setIntegral_mono_on (hdom_int.mono' (hlhs_cont.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)) hdom_int measurableSet_Ioo hpt
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
      (Real.rpow_nonneg (sub_pos.mpr ht.2).le _))
      (Real.rpow_nonneg (by nlinarith [h1s_sq, ht.1, ht.2]) _))]
    exact hpt t ht

/-- Integrability of `s ↦ (1 - s) ^ b * s ^ n * F(p(n+1)/2, p(n+1)/2, α + 2; (1 - s)^2) ^ (1/p)`
on `Ioo (0 : ℝ) 1` for `-1 < α`, `1 ≤ p`, `-1 < b`, and `n : ℕ`. -/
theorem integrableOn_monomial_hypergeometric_Ioo {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hb : -1 < b) (n : ℕ) :
    IntegrableOn (fun s : ℝ ↦
        (1 - s) ^ b * s ^ n *
          ordinaryHypergeometric (p * ((n : ℝ) + 1) / 2) (p * ((n : ℝ) + 1) / 2)
            (α + 2) ((1 - s) ^ 2) ^ (1 / p))
      (Ioo (0 : ℝ) 1) volume := by
  have hp0 : 0 < p := p_pos_sg (p := p)
  have hα : -1 < α := Fact.out
  let a₀ : ℝ := p * ((n : ℝ) + 1) / 2
  let a : ℝ := max a₀ ((α + 2) / 2 + p / 4)
  have ha_ge : a₀ ≤ a := le_max_left _ _
  have h2a_gt : α + 2 < 2 * a := by
    have h : (α + 2) / 2 + p / 4 ≤ a := le_max_right _ _; linarith
  have hc_ne : ∀ k : ℕ, (α + 2 : ℝ) + k ≠ 0 := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨M, hM_nn, hM_bd⟩ :=
    ordinaryHypergeometric_aux_bdd (α := α) (u := α + 2 - a) (by linarith)
  have hcont_F : ContinuousOn (ordinaryHypergeometric a₀ a₀ (α + 2)) (ball (0 : ℝ) 1) :=
    fun x hx ↦ (hasDerivAt_ordinaryHypergeometric a₀ a₀ hc_ne
      (by simpa [mem_ball, dist_zero_right] using hx)).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun s : ℝ ↦
        (1 - s) ^ b * s ^ n *
          ordinaryHypergeometric a₀ a₀ (α + 2) ((1 - s) ^ 2) ^ (1 / p))
      (Ioo (0 : ℝ) 1) :=
    (((continuousOn_const.sub continuousOn_id).rpow_const
        fun s (hs : s ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (sub_pos.mpr hs.2).ne').mul
      (continuous_pow n).continuousOn).mul
      ((hcont_F.comp (by fun_prop : Continuous fun s : ℝ ↦ (1 - s) ^ 2).continuousOn
        fun s (hs : s ∈ Ioo (0 : ℝ) 1) ↦ by
          rw [mem_ball, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [hs.1, hs.2]).rpow_const fun _ _ ↦ Or.inr (one_div_pos.mpr hp0).le)
  let μ_exp : ℝ := (n : ℝ) + (α + 2 - 2 * a) / p + 1
  have hμ_pos : 0 < μ_exp := by
    dsimp only [μ_exp, a]
    rcases le_total a₀ ((α + 2) / 2 + p / 4) with hle | hle
    · rw [max_eq_right hle, show α + 2 - 2 * ((α + 2) / 2 + p / 4) = -(p / 2) by ring,
        show -(p / 2) / p = -(1 / 2 : ℝ) by field_simp [hp0.ne']]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · rw [max_eq_left hle]; dsimp only [a₀]
      rw [show (α + 2 - 2 * (p * ((n : ℝ) + 1) / 2)) / p = (α + 2) / p - (n : ℝ) - 1 by
        field_simp [hp0.ne']; ring]
      linarith [div_pos (by linarith : 0 < α + 2) hp0]
  have hdom : IntegrableOn
      (fun s : ℝ ↦ (2 ^ (2 * (a - a₀)) * M) ^ (1 / p) *
        (s ^ (μ_exp - 1) * (1 - s) ^ ((b + 1) - 1)))
      (Ioo (0 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hμ_pos (by linarith)
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)).const_mul _
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hF0_nn := ordinaryHypergeometric_slice_nonneg (p := p) (α := α) hs n
  rw [Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg h1s.le _) (pow_nonneg hs.1.le _))
      (Real.rpow_nonneg hF0_nn _))]
  have hx_lt : |(1 - s) ^ 2| < 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hs.1, hs.2]
  have h1x_ge : s ≤ 1 - (1 - s) ^ 2 := by nlinarith [hs.1, hs.2]
  have hF_bd : ordinaryHypergeometric a₀ a₀ (α + 2) ((1 - s) ^ 2) ≤
      (2 ^ (2 * (a - a₀)) * M) * s ^ (α + 2 - 2 * a) := by
    calc ordinaryHypergeometric a₀ a₀ (α + 2) ((1 - s) ^ 2)
        ≤ 2 ^ (2 * (a - a₀)) * ordinaryHypergeometric a a (α + 2) ((1 - s) ^ 2) :=
          ordinaryHypergeometric_le_two_rpow_mul hα ha_ge hs
      _ = 2 ^ (2 * (a - a₀)) * ((1 - (1 - s) ^ 2) ^ (α + 2 - 2 * a) *
            ordinaryHypergeometric (α + 2 - a) (α + 2 - a) (α + 2) ((1 - s) ^ 2)) := by
          rw [Real.ordinaryHypergeometric_euler_transform a a hc_ne hx_lt,
            show α + 2 - a - a = α + 2 - 2 * a by ring]
      _ ≤ 2 ^ (2 * (a - a₀)) * (s ^ (α + 2 - 2 * a) * M) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul
            (Real.rpow_le_rpow_of_nonpos hs.1 h1x_ge (by linarith)) (hM_bd hs) ?_
            (Real.rpow_nonneg hs.1.le _)) (Real.rpow_nonneg zero_le_two _)
          have ha_nn := nonneg_of_mul_nonneg_right
            (hF0_nn.trans (ordinaryHypergeometric_le_two_rpow_mul hα ha_ge hs))
            (Real.rpow_pos_of_pos two_pos _)
          rw [Real.ordinaryHypergeometric_euler_transform a a hc_ne hx_lt,
            show α + 2 - a - a = α + 2 - 2 * a by ring] at ha_nn
          exact nonneg_of_mul_nonneg_right ha_nn (Real.rpow_pos_of_pos (hs.1.trans_le h1x_ge) _)
      _ = _ := by ring
  have hFp_bd : ordinaryHypergeometric a₀ a₀ (α + 2) ((1 - s) ^ 2) ^ (1 / p) ≤
      (2 ^ (2 * (a - a₀)) * M) ^ (1 / p) * s ^ ((α + 2 - 2 * a) / p) :=
    (Real.rpow_le_rpow hF0_nn hF_bd (one_div_pos.mpr hp0).le).trans_eq (by
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg zero_le_two _) hM_nn)
        (Real.rpow_nonneg hs.1.le _), ← Real.rpow_mul hs.1.le, mul_one_div])
  calc (1 - s) ^ b * s ^ n * ordinaryHypergeometric a₀ a₀ (α + 2) ((1 - s) ^ 2) ^ (1 / p)
      ≤ (1 - s) ^ b * s ^ n *
          ((2 ^ (2 * (a - a₀)) * M) ^ (1 / p) * s ^ ((α + 2 - 2 * a) / p)) :=
        mul_le_mul_of_nonneg_left hFp_bd
          (mul_nonneg (Real.rpow_nonneg h1s.le _) (pow_nonneg hs.1.le _))
    _ = (2 ^ (2 * (a - a₀)) * M) ^ (1 / p) *
          ((s ^ (n : ℝ) * s ^ ((α + 2 - 2 * a) / p)) * (1 - s) ^ b) := by
        rw [Real.rpow_natCast]; ring
    _ = _ := by rw [← Real.rpow_add hs.1]; dsimp only [μ_exp]; ring_nf

private lemma sliceImage_mulMonomial_pt {p α s : ℝ} [Fact (1 ≤ p)] (hs : s ∈ Ioo (0 : ℝ) 1)
    (m : ℕ) (g : DiskWeightedBergmanSpace p α) {w : ℂ}
    (hw : w ∈ ball (sliceImageCenter s : ℂ) (sliceImageRadius s)) :
    ‖w‖ ^ (p - 4 - 2 * α) * ‖mulMonomial p α m g w‖ ^ p *
        ((sliceImageRadius s ^ 2 - ‖w - (sliceImageCenter s : ℂ)‖ ^ 2) / sliceImageRadius s) ^ α =
      ‖w‖ ^ (((m : ℝ) + 1) * p - 4 - 2 * α) * ‖g w‖ ^ p *
        ((sliceImageRadius s ^ 2 - ‖w - (sliceImageCenter s : ℂ)‖ ^ 2) /
          sliceImageRadius s) ^ α := by
  have hwB : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_of_mem_sliceImage hs hw
  have hwn : 0 < ‖w‖ := (div_pos hs.1 (by linarith [hs.2])).trans
    (div_two_sub_lt_norm_of_mem_sliceImage hs hw)
  rw [mulMonomial_apply_of_mem m g hwB, norm_mul, norm_pow,
    Real.mul_rpow (pow_nonneg hwn.le m) (norm_nonneg _), ← Real.rpow_natCast ‖w‖ m,
    ← Real.rpow_mul hwn.le, ← mul_assoc (‖w‖ ^ (p - 4 - 2 * α)), ← Real.rpow_add hwn]
  congr 3; ring

/-- Integrability of `w ↦ ‖w‖ ^ ((m + 1) * p - 4 - 2 * α) * ‖g w‖ ^ p *
((ρ_s ^ 2 - ‖w - c_s‖ ^ 2) / ρ_s) ^ α` on `D_s` against `diskAreaMeasure`. -/
theorem integrableOn_sliceImage_mulMonomial {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (m : ℕ) (g : DiskWeightedBergmanSpace p α) :
    IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ (((m : ℝ) + 1) * p - 4 - 2 * α) * ‖g w‖ ^ p *
        ((sliceImageRadius s ^ 2 - ‖w - (sliceImageCenter s : ℂ)‖ ^ 2) / sliceImageRadius s) ^ α)
      (ball (sliceImageCenter s : ℂ) (sliceImageRadius s)) diskAreaMeasure :=
  (integrableOn_sliceImage_factored hs (mulMonomial p α m g)).congr_fun
    (fun _ hw ↦ sliceImage_mulMonomial_pt hs m g hw) isOpen_ball.measurableSet

/-- Factored conformal change-of-variables formula for `genHilbertSliceCLM b p α hs
(mulMonomial p α m g)` (`-1 < α`). -/
theorem weightedBergmanNorm_rpow_sliceCLM_mulMonomial_eq (b : ℝ) {p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (m : ℕ) (g : DiskWeightedBergmanSpace p α) :
    weightedBergmanNorm p α
        (genHilbertSliceCLM b p α hs (mulMonomial p α m g)) ^ p =
      (α + 1) / (s ^ (p - 2 - α) * (1 - s) ^ (2 - p * b + α)) *
        ∫ w in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
          ‖w‖ ^ (((m : ℝ) + 1) * p - 4 - 2 * α) * ‖g w‖ ^ p *
            ((sliceImageRadius s ^ 2 - ‖w - (sliceImageCenter s : ℂ)‖ ^ 2) /
              sliceImageRadius s) ^ α ∂diskAreaMeasure := by
  rw [weightedBergmanNorm_rpow_genHilbertSliceCLM_eq_factored b hs
    (mulMonomial p α m g)]
  exact congrArg _ (setIntegral_congr_fun isOpen_ball.measurableSet
    fun _ hw ↦ sliceImage_mulMonomial_pt hs m g hw)

end TaylorSliceDecomposition
end Papers.arxiv_2609_04833
end
