module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangfu Cao, Li He, Shuqing Zhang,
   "Compactness of Toeplitz Operators on the Bergman Space", arXiv:2609.24614 (2026-09-23),
   https://arxiv.org/abs/2609.24614. Original paper copyright (c) 2026 Guangfu Cao, Li He,
   Shuqing Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_24614.Defs

import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Local Oscillation, Pseudohyperbolic Mass, and Toeplitz Approximation

Formalization of Section 3.2 (`\label{sec:approx}`) of Guangfu Cao, Li He, and Shuqing Zhang,
*Compactness of Toeplitz Operators on the Bergman Space* (`arXiv:2609.24614`), establishing the
implications `(ii) ⇒ (iii) ⇒ (i)` of Theorem 1.1:

1. **Symmetric pseudohyperbolic averaging kernel and mass (`\label{lem:mass}`, `\label{eq:mass}`)**:
   `diskDistToBoundary` ($\delta(w) = 1 - |w|^2$), `symmBergmanKernel` ($q_\rho(z, w)$), and
   `bergmanMassFun` ($m_\rho(w) = \int_{\mathbb{D}} q_\rho(z, w)\,\mathrm{d}A(z)$), with
   two-sided bounds $(1 - \rho)^4 \le m_\rho(w) \le (1 - \rho)^{-4}$, $|m_\rho(w) - 1| \le 5\rho$,
   and $0 \le m_\rho(w) \le 2$ for $0 < \rho \le 1/32$.
2. **Local quadratic mean and oscillation bounds (`\label{lem:oscillation}`,
   `\label{eq:Bglobal}`, `\label{eq:Bpoint}`, `\label{eq:Bosc}`)**: `localBergmanMeanSq`
   ($B_f(w)^2$) and `localBergmanMean` ($B_f(w)$), global $L^2$ bound
   $\int_{\mathbb{D}} B_f(w)^2\,\mathrm{d}A(w) \le \frac{9}{16}\|f\|_2^2$, interior derivative
   bound $|f(v)| + \delta(w)|f'(v)| \le 152 B_f(w)$ on $|v - w| \le \delta(w)/8$, and
   pseudohyperbolic oscillation bounds $|f(z)| + |f(w)| \le 304 B_f(w)$ and
   $|f(z) - f(w)| \le 304\rho B_f(w)$ for $z \in E_\rho(w)$.
3. **Toeplitz norm approximation (`\label{lem:approx}`, `\label{eq:normapprox}`)**:
   $\|T_\varphi - T_{M_\rho\varphi}\| \le C\rho\|\varphi\|_\infty$ for $0 < \rho \le 1/32$.
4. **Boundary-vanishing compactness (`\label{lem:vanishing}`) and Theorem 1.1
   `(ii) ⇒ (iii) ⇒ (i)`**: `isCompactOperator_bergmanToeplitz_of_vanishing` and compactness
   of $T_\varphi$ from boundary vanishing of Bergman metric disk averages along a sequence
   $r_j \to 0^+$.

## Source correspondence

* `arXiv:2609.24614`, Section 3.2 (`\label{sec:approx}`):
  - Lemma 3.1 (`\label{lem:mass}`, `\label{eq:mass}`): `diskDistToBoundary`, `symmBergmanKernel`,
    `bergmanMassFun`, `integral_symmBergmanKernel`, `bergmanMassFun_bounds_of_lt_one`,
    `abs_bergmanMassFun_sub_one_le`, `bergmanMassFun_mem_Icc`.
  - Lemma 3.2 (`\label{lem:oscillation}`, `\label{eq:Bglobal}`, `\label{eq:Bpoint}`,
    `\label{eq:Bosc}`): `localBergmanMeanSq`, `localBergmanMean`,
    `integral_localBergmanMeanSq_le`, `norm_add_diskDistToBoundary_mul_norm_deriv_le`,
    `norm_add_norm_le_localBergmanMean`, `norm_sub_le_mul_localBergmanMean`.
  - Lemma 3.3 (`\label{lem:approx}`, `\label{eq:normapprox}`):
    `norm_bergmanToeplitz_sub_bergmanDiskAvg_le`.
  - Lemma 3.4 (`\label{lem:vanishing}`): `isCompactOperator_bergmanToeplitz_of_vanishing`.
  - Theorem 1.1 `(ii) ⇒ (iii) ⇒ (i)`: `exists_seq_tendsto_bergmanMetricAvgFun_zero`,
    `isCompactOperator_bergmanToeplitz_of_exists_seq_vanishing`,
    `isCompactOperator_bergmanToeplitz_of_forall_radius_vanishing`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2609_24614

/-! ### 1. Pseudohyperbolic Averaging Kernel and Mass (`\label{lem:mass}`) -/

section MassBounds

/-- Boundary distance weight $\delta(w) = 1 - |w|^2$ on the unit disk. -/
@[expose] def diskDistToBoundary (w : ℂ) : ℝ := 1 - ‖w‖ ^ 2

theorem diskDistToBoundary_def (w : ℂ) : diskDistToBoundary w = 1 - ‖w‖ ^ 2 := rfl

/-- Positivity of `diskDistToBoundary w` for `w ∈ ball (0 : ℂ) 1`. -/
theorem diskDistToBoundary_pos {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 0 < diskDistToBoundary w := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [diskDistToBoundary_def]
  nlinarith [norm_nonneg w]

/-- Upper bound `diskDistToBoundary w ≤ 1`. -/
theorem diskDistToBoundary_le_one (w : ℂ) : diskDistToBoundary w ≤ 1 := by
  rw [diskDistToBoundary_def]
  linarith [sq_nonneg ‖w‖]

/-- Asymmetric normalized pseudohyperbolic averaging kernel
$q_\rho(z, w) = \mathbf{1}_{E_\rho(z)}(w) / |E_\rho(z)|$. -/
@[expose] def symmBergmanKernel (ρ : ℝ) (z w : ℂ) : ℝ :=
  (bergmanPseudoDisk z ρ).indicator
    (fun _ ↦ (Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ))⁻¹) w

theorem symmBergmanKernel_def (ρ : ℝ) (z w : ℂ) :
    symmBergmanKernel ρ z w = (bergmanPseudoDisk z ρ).indicator
      (fun _ ↦ (Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ))⁻¹) w := rfl

@[simp, grind =]
theorem symmBergmanKernel_apply_of_mem (ρ : ℝ) {z w : ℂ} (hw : w ∈ bergmanPseudoDisk z ρ) :
    symmBergmanKernel ρ z w = (Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ))⁻¹ :=
  indicator_of_mem hw _

@[grind =]
theorem symmBergmanKernel_apply_of_notMem (ρ : ℝ) {z w : ℂ} (hw : w ∉ bergmanPseudoDisk z ρ) :
    symmBergmanKernel ρ z w = 0 :=
  indicator_of_notMem hw _

/-- Nonnegativity of `symmBergmanKernel ρ z w`. -/
theorem symmBergmanKernel_nonneg (ρ : ℝ) (z w : ℂ) : 0 ≤ symmBergmanKernel ρ z w := by
  rw [symmBergmanKernel_def]
  exact indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr measureReal_nonneg) w

/-- Dual mass function $m_\rho(w) = \int_{\mathbb{D}} q_\rho(z, w)\,\mathrm{d}A(z)$. -/
@[expose] def bergmanMassFun (ρ : ℝ) (w : ℂ) : ℝ :=
  ∫ z, symmBergmanKernel ρ z w ∂Complex.diskAreaMeasure

theorem bergmanMassFun_def (ρ : ℝ) (w : ℂ) :
    bergmanMassFun ρ w = ∫ z, symmBergmanKernel ρ z w ∂Complex.diskAreaMeasure := rfl

/-- First identity of Lemma 3.1 (`\label{lem:mass}`): for `z ∈ ball (0 : ℂ) 1` and `0 < ρ < 1`,
$\int_{\mathbb{D}} q_\rho(z, w)\,\mathrm{d}A(w) = 1$. -/
theorem integral_symmBergmanKernel {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    ∫ w, symmBergmanKernel ρ z w ∂Complex.diskAreaMeasure = 1 := by
  have hpos := diskAreaMeasure_real_bergmanPseudoDisk_pos hz hρ0 hρ1
  simp_rw [symmBergmanKernel_def]
  rw [integral_indicator (measurableSet_bergmanPseudoDisk z ρ), setIntegral_const, smul_eq_mul,
    mul_inv_cancel₀ hpos.ne']

private lemma diskDistToBoundary_ratio_bounds {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hz : z ∈ bergmanPseudoDisk w ρ) :
    (1 - ρ) / (1 + ρ) ≤ diskDistToBoundary w / diskDistToBoundary z ∧
      diskDistToBoundary w / diskDistToBoundary z ≤ (1 + ρ) / (1 - ρ) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hzb : z ∈ ball (0 : ℂ) 1 := (mem_bergmanPseudoDisk_iff.mp hz).1
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hzb
  let u : ℂ := Complex.mobiusInvolution w z
  have hu_lt : ‖u‖ < ρ := (mem_bergmanPseudoDisk_iff.mp hz).2
  have hu1 : ‖u‖ < 1 := hu_lt.trans hρ1
  have hz_eq : z = Complex.mobiusInvolution w u :=
    (Complex.mobiusInvolution_involutive hw1 hz1.le).symm
  have hden_u : 1 - star w * u ≠ 0 := Complex.one_sub_star_mul_ne_zero hw1 hu1.le
  have hden_z : 1 - star w * z ≠ 0 := Complex.one_sub_star_mul_ne_zero hw1 hz1.le
  have hprod_den : (1 - star w * z) * (1 - star w * u) = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [hz_eq, Complex.mobiusInvolution_def]
    have hmul : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj']; push_cast; rfl
    calc (1 - star w * ((w - u) / (1 - star w * u))) * (1 - star w * u)
        = (1 - star w * u) - star w * (((w - u) / (1 - star w * u)) * (1 - star w * u)) := by ring
      _ = 1 - star w * w := by rw [div_mul_cancel₀ _ hden_u]; ring
      _ = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]; push_cast; ring
  have hδw_pos : 0 < diskDistToBoundary w := diskDistToBoundary_pos hw
  have hδz_pos : 0 < diskDistToBoundary z := diskDistToBoundary_pos hzb
  have hnorm_prod : ‖1 - star w * z‖ * ‖1 - star w * u‖ = diskDistToBoundary w := by
    rw [← norm_mul, hprod_den, ← diskDistToBoundary_def, Complex.norm_of_nonneg hδw_pos.le]
  have hid := Complex.norm_sq_one_sub_star_mul_sub_norm_sq_sub w z
  have hu_sq : ‖u‖ ^ 2 * ‖1 - star w * z‖ ^ 2 = ‖w - z‖ ^ 2 := by
    dsimp only [u]; rw [Complex.mobiusInvolution_def, norm_div, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hden_z))]
  have hδ_rel : diskDistToBoundary w * diskDistToBoundary z =
      ‖1 - star w * z‖ ^ 2 * (1 - ‖u‖ ^ 2) := by
    rw [diskDistToBoundary_def, diskDistToBoundary_def]
    nlinarith [hid, hu_sq]
  have hratio_eq : diskDistToBoundary w / diskDistToBoundary z =
      ‖1 - star w * u‖ ^ 2 / (1 - ‖u‖ ^ 2) := by
    have hu_den_pos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    have hnz1 : ‖1 - star w * z‖ ≠ 0 := norm_ne_zero_iff.mpr hden_z
    rw [div_eq_div_iff hδz_pos.ne' hu_den_pos.ne']
    apply mul_left_cancel₀ hnz1
    calc ‖1 - star w * z‖ * (diskDistToBoundary w * (1 - ‖u‖ ^ 2))
        = ‖1 - star w * z‖ * ((‖1 - star w * z‖ * ‖1 - star w * u‖) * (1 - ‖u‖ ^ 2)) := by
            rw [hnorm_prod]
      _ = ‖1 - star w * u‖ * (‖1 - star w * z‖ ^ 2 * (1 - ‖u‖ ^ 2)) := by ring
      _ = ‖1 - star w * u‖ * (diskDistToBoundary w * diskDistToBoundary z) := by rw [← hδ_rel]
      _ = diskDistToBoundary w * (‖1 - star w * u‖ * diskDistToBoundary z) := by ring
      _ = ‖1 - star w * z‖ * (‖1 - star w * u‖ ^ 2 * diskDistToBoundary z) := by
            rw [← hnorm_prod]; ring
  have htri_lo : 1 - ‖u‖ ≤ ‖1 - star w * u‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (star w * u)
    rw [norm_one, norm_mul, norm_star] at h
    nlinarith [norm_nonneg w, norm_nonneg u]
  have htri_hi : ‖1 - star w * u‖ ≤ 1 + ‖u‖ := by
    calc ‖1 - star w * u‖ ≤ ‖(1 : ℂ)‖ + ‖star w * u‖ := norm_sub_le _ _
      _ = 1 + ‖w‖ * ‖u‖ := by rw [norm_one, norm_mul, norm_star]
      _ ≤ 1 + ‖u‖ := by nlinarith [norm_nonneg u]
  have h1mu : 0 < 1 - ‖u‖ := sub_pos.mpr hu1
  have h1pu : 0 < 1 + ‖u‖ := by linarith [norm_nonneg u]
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1pρ : 0 < 1 + ρ := by linarith
  have hfac : 1 - ‖u‖ ^ 2 = (1 - ‖u‖) * (1 + ‖u‖) := by ring
  rw [hratio_eq, hfac]
  refine ⟨?_, ?_⟩
  · have hstep1 : (1 - ρ) / (1 + ρ) ≤ (1 - ‖u‖) / (1 + ‖u‖) := by
      rw [div_le_div_iff₀ h1pρ h1pu]; nlinarith
    have hstep2 : (1 - ‖u‖) / (1 + ‖u‖) ≤ ‖1 - star w * u‖ ^ 2 / ((1 - ‖u‖) * (1 + ‖u‖)) := by
      rw [div_le_div_iff₀ h1pu (mul_pos h1mu h1pu)]
      nlinarith [pow_le_pow_left₀ h1mu.le htri_lo 2]
    exact hstep1.trans hstep2
  · have hstep1 : ‖1 - star w * u‖ ^ 2 / ((1 - ‖u‖) * (1 + ‖u‖)) ≤ (1 + ‖u‖) / (1 - ‖u‖) := by
      rw [div_le_div_iff₀ (mul_pos h1mu h1pu) h1mu]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri_hi 2]
    have hstep2 : (1 + ‖u‖) / (1 - ‖u‖) ≤ (1 + ρ) / (1 - ρ) := by
      rw [div_le_div_iff₀ h1mu h1mρ]; nlinarith
    exact hstep1.trans hstep2

private lemma pseudoDiskArea_ratio_bounds {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hz : z ∈ bergmanPseudoDisk w ρ) :
    (1 - ρ) ^ 4 ≤
      Complex.diskAreaMeasure.real (bergmanPseudoDisk w ρ) /
        Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ) ∧
    Complex.diskAreaMeasure.real (bergmanPseudoDisk w ρ) /
      Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ) ≤ (1 - ρ)⁻¹ ^ 4 := by
  have hzb : z ∈ ball (0 : ℂ) 1 := (mem_bergmanPseudoDisk_iff.mp hz).1
  rw [diskAreaMeasure_real_bergmanPseudoDisk hw hρ0 hρ1,
    diskAreaMeasure_real_bergmanPseudoDisk hzb hρ0 hρ1, ← div_pow,
    TauCeti.pseudoHyperbolicRadius_def, TauCeti.pseudoHyperbolicRadius_def]
  have hρ2_lt : ρ ^ 2 < 1 := pow_lt_one₀ hρ0.le hρ1 two_ne_zero
  have hw2_le : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le
  have hz2_le : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hzb).le
  have hden_w : 0 < 1 - ρ ^ 2 * ‖w‖ ^ 2 := by
    nlinarith [mul_lt_mul_of_nonneg_of_pos hρ2_lt hw2_le (sq_nonneg ρ) zero_lt_one]
  have hden_z : 0 < 1 - ρ ^ 2 * ‖z‖ ^ 2 := by
    nlinarith [mul_lt_mul_of_nonneg_of_pos hρ2_lt hz2_le (sq_nonneg ρ) zero_lt_one]
  have hR_ratio :
      (ρ * (1 - ‖w‖ ^ 2) / (1 - ρ ^ 2 * ‖w‖ ^ 2)) /
        (ρ * (1 - ‖z‖ ^ 2) / (1 - ρ ^ 2 * ‖z‖ ^ 2)) =
      (diskDistToBoundary w / diskDistToBoundary z) *
        ((1 - ρ ^ 2 * ‖z‖ ^ 2) / (1 - ρ ^ 2 * ‖w‖ ^ 2)) := by
    rw [diskDistToBoundary_def, diskDistToBoundary_def]
    field_simp [hρ0.ne', hden_w.ne', hden_z.ne', (diskDistToBoundary_pos hzb).ne']
  rw [hR_ratio]
  obtain ⟨hδ_lo, hδ_hi⟩ := diskDistToBoundary_ratio_bounds hw hρ0 hρ1 hz
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1pρ : 0 < 1 + ρ := by linarith
  have h1mρ2 : 0 < 1 - ρ ^ 2 := sub_pos.mpr hρ2_lt
  have hsec_lo : 1 - ρ ^ 2 ≤ (1 - ρ ^ 2 * ‖z‖ ^ 2) / (1 - ρ ^ 2 * ‖w‖ ^ 2) := by
    rw [le_div_iff₀ hden_w]
    nlinarith [mul_le_of_le_one_right (sq_nonneg ρ) hz2_le,
      mul_nonneg (sq_nonneg ρ) (sq_nonneg ‖w‖)]
  have hsec_hi : (1 - ρ ^ 2 * ‖z‖ ^ 2) / (1 - ρ ^ 2 * ‖w‖ ^ 2) ≤ (1 - ρ ^ 2)⁻¹ := by
    rw [div_le_iff₀ hden_w, inv_mul_eq_div, le_div_iff₀ h1mρ2]
    nlinarith [mul_le_of_le_one_right (sq_nonneg ρ) hw2_le,
      mul_nonneg (sq_nonneg ρ) (sq_nonneg ‖z‖)]
  have hprod_lo : (1 - ρ) ^ 2 ≤
      (diskDistToBoundary w / diskDistToBoundary z) *
        ((1 - ρ ^ 2 * ‖z‖ ^ 2) / (1 - ρ ^ 2 * ‖w‖ ^ 2)) := by
    have hmul := mul_le_mul hδ_lo hsec_lo h1mρ2.le
      (div_nonneg (diskDistToBoundary_pos hw).le (diskDistToBoundary_pos hzb).le)
    have hid_lo : (1 - ρ) / (1 + ρ) * (1 - ρ ^ 2) = (1 - ρ) ^ 2 := by
      have : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
      rw [this]; field_simp [h1pρ.ne']
    linarith
  have hprod_hi :
      (diskDistToBoundary w / diskDistToBoundary z) *
        ((1 - ρ ^ 2 * ‖z‖ ^ 2) / (1 - ρ ^ 2 * ‖w‖ ^ 2)) ≤ (1 - ρ)⁻¹ ^ 2 := by
    have hmul := mul_le_mul hδ_hi hsec_hi
      (div_nonneg hden_z.le hden_w.le) (div_nonneg h1pρ.le h1mρ.le)
    have hid_hi : (1 + ρ) / (1 - ρ) * (1 - ρ ^ 2)⁻¹ = (1 - ρ)⁻¹ ^ 2 := by
      have : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
      rw [this]; field_simp [h1mρ.ne', h1pρ.ne']
    linarith
  refine ⟨?_, ?_⟩
  · calc (1 - ρ) ^ 4 = ((1 - ρ) ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hprod_lo 2
  · calc _ ≤ ((1 - ρ)⁻¹ ^ 2) ^ 2 := pow_le_pow_left₀
            (mul_nonneg (div_nonneg (diskDistToBoundary_pos hw).le
              (diskDistToBoundary_pos hzb).le) (div_nonneg hden_z.le hden_w.le)) hprod_hi 2
      _ = (1 - ρ)⁻¹ ^ 4 := by ring

/-- Two-sided mass bounds `(1 - ρ) ^ 4 ≤ bergmanMassFun ρ w ≤ (1 - ρ)⁻¹ ^ 4` for
`w ∈ ball (0 : ℂ) 1` and `0 < ρ < 1` (Lemma 3.1, `\label{lem:mass}`). -/
theorem bergmanMassFun_bounds_of_lt_one {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (1 - ρ) ^ 4 ≤ bergmanMassFun ρ w ∧ bergmanMassFun ρ w ≤ (1 - ρ)⁻¹ ^ 4 := by
  let Aw : ℝ := Complex.diskAreaMeasure.real (bergmanPseudoDisk w ρ)
  have hAw_pos : 0 < Aw := diskAreaMeasure_real_bergmanPseudoDisk_pos hw hρ0 hρ1
  have hrew : bergmanMassFun ρ w =
      ∫ z in bergmanPseudoDisk w ρ,
        (Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ))⁻¹ ∂Complex.diskAreaMeasure := by
    rw [bergmanMassFun_def, ← integral_indicator (measurableSet_bergmanPseudoDisk w ρ)]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
    by_cases hzw : z ∈ bergmanPseudoDisk w ρ
    · rw [symmBergmanKernel_apply_of_mem ρ ((mem_bergmanPseudoDisk_comm hw hz).mp hzw),
        indicator_of_mem hzw]
    · have hwz : w ∉ bergmanPseudoDisk z ρ := fun h ↦ hzw ((mem_bergmanPseudoDisk_comm hw hz).mpr h)
      rw [symmBergmanKernel_apply_of_notMem ρ hwz, indicator_of_notMem hzw]
  rw [hrew]
  have hpoint : ∀ z ∈ bergmanPseudoDisk w ρ,
      (1 - ρ) ^ 4 * Aw⁻¹ ≤ (Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ))⁻¹ ∧
      (Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ))⁻¹ ≤ (1 - ρ)⁻¹ ^ 4 * Aw⁻¹ := by
    intro z hz
    have hAz_pos :=
      diskAreaMeasure_real_bergmanPseudoDisk_pos (bergmanPseudoDisk_subset_ball w ρ hz) hρ0 hρ1
    obtain ⟨hlo, hhi⟩ := pseudoDiskArea_ratio_bounds hw hρ0 hρ1 hz
    have hlo' : (1 - ρ) ^ 4 * Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ) ≤ Aw :=
      (le_div_iff₀ hAz_pos).mp hlo
    refine ⟨?_, ?_⟩
    · calc (1 - ρ) ^ 4 * Aw⁻¹
          = ((1 - ρ) ^ 4 * Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ)) *
              (Aw⁻¹ * (Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ))⁻¹) := by
              field_simp [hAz_pos.ne']
        _ ≤ Aw * (Aw⁻¹ * (Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ))⁻¹) :=
              mul_le_mul_of_nonneg_right hlo' (by positivity)
        _ = (Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ))⁻¹ := by
              field_simp [hAw_pos.ne']
    · calc (Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ))⁻¹
          = (Aw / Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ)) * Aw⁻¹ := by
              field_simp [hAw_pos.ne']
        _ ≤ (1 - ρ)⁻¹ ^ 4 * Aw⁻¹ :=
              mul_le_mul_of_nonneg_right hhi (inv_nonneg.mpr hAw_pos.le)
  have hint_const : ∀ c : ℝ,
      ∫ _z in bergmanPseudoDisk w ρ, c * Aw⁻¹ ∂Complex.diskAreaMeasure = c := fun c ↦ by
    rw [setIntegral_const, smul_eq_mul]; change Aw * (c * Aw⁻¹) = c; field_simp [hAw_pos.ne']
  have hint_fn : IntegrableOn
      (fun z ↦ (Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ))⁻¹)
      (bergmanPseudoDisk w ρ) Complex.diskAreaMeasure := by
    refine Integrable.mono'
      (integrableOn_const (hs := measure_ne_top _ _) (C := (1 - ρ)⁻¹ ^ 4 * Aw⁻¹)) ?_ ?_
    · have hmeas_inv : Measurable (fun z : ℂ ↦ (TauCeti.pseudoHyperbolicRadius z ρ ^ 2)⁻¹) := by
        simp_rw [TauCeti.pseudoHyperbolicRadius_def]; fun_prop
      refine hmeas_inv.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem (measurableSet_bergmanPseudoDisk w ρ)] with z hz
      rw [diskAreaMeasure_real_bergmanPseudoDisk (bergmanPseudoDisk_subset_ball w ρ hz)
        hρ0 hρ1]
    · filter_upwards [ae_restrict_mem (measurableSet_bergmanPseudoDisk w ρ)] with z hz
      rw [Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
      exact (hpoint z hz).2
  refine ⟨?_, ?_⟩
  · calc (1 - ρ) ^ 4
        = ∫ _z in bergmanPseudoDisk w ρ, (1 - ρ) ^ 4 * Aw⁻¹ ∂Complex.diskAreaMeasure :=
            (hint_const _).symm
      _ ≤ ∫ z in bergmanPseudoDisk w ρ,
            (Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ))⁻¹ ∂Complex.diskAreaMeasure :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _)) hint_fn
            (measurableSet_bergmanPseudoDisk w ρ) fun z hz ↦ (hpoint z hz).1
  · calc ∫ z in bergmanPseudoDisk w ρ,
            (Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ))⁻¹ ∂Complex.diskAreaMeasure
        ≤ ∫ _z in bergmanPseudoDisk w ρ, (1 - ρ)⁻¹ ^ 4 * Aw⁻¹ ∂Complex.diskAreaMeasure :=
          setIntegral_mono_on hint_fn (integrableOn_const (hs := measure_ne_top _ _))
            (measurableSet_bergmanPseudoDisk w ρ) fun z hz ↦ (hpoint z hz).2
      _ = (1 - ρ)⁻¹ ^ 4 := hint_const _

/-- Quantitative deviation bound `|bergmanMassFun ρ w - 1| ≤ 5 * ρ` for `0 < ρ ≤ 1 / 32` and
`w ∈ ball (0 : ℂ) 1` (Lemma 3.1, `\label{eq:mass}`). -/
theorem abs_bergmanMassFun_sub_one_le {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) :
    |bergmanMassFun ρ w - 1| ≤ 5 * ρ := by
  have hρ_lt : ρ < 1 := hρ1.trans_lt (by norm_num)
  obtain ⟨hlo, hhi⟩ := bergmanMassFun_bounds_of_lt_one hw hρ0 hρ_lt
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hpoly_lo : 1 - 5 * ρ ≤ (1 - ρ) ^ 4 := by
    have h1 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    have h2 : ρ ^ 3 ≤ (1 / 32) * ρ ^ 2 := by nlinarith
    nlinarith [sq_nonneg (ρ ^ 2)]
  have hpoly_hi : (1 - ρ)⁻¹ ^ 4 ≤ 1 + 5 * ρ := by
    rw [inv_pow, inv_le_iff_one_le_mul₀' (pow_pos h1mρ 4)]
    have h1 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    have h2 : ρ ^ 2 ≤ (1 / 32) * ρ := by nlinarith
    have h3 : ρ ^ 3 ≤ (1 / 32) * ρ ^ 2 := by nlinarith
    have h4 : ρ ^ 4 ≤ (1 / 32) * ρ ^ 3 := by nlinarith
    have h5 : 0 ≤ ρ ^ 5 := pow_nonneg hρ0.le 5
    have hexp : (1 - ρ) ^ 4 * (1 + 5 * ρ) =
        1 + ρ - 14 * ρ ^ 2 + 26 * ρ ^ 3 - 19 * ρ ^ 4 + 5 * ρ ^ 5 := by ring
    nlinarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Uniform bounds `0 ≤ bergmanMassFun ρ w ∧ bergmanMassFun ρ w ≤ 2` for `0 < ρ ≤ 1 / 32` and
`w ∈ ball (0 : ℂ) 1` (Lemma 3.1, `\label{eq:mass}`). -/
theorem bergmanMassFun_mem_Icc {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) :
    0 ≤ bergmanMassFun ρ w ∧ bergmanMassFun ρ w ≤ 2 := by
  have habs := abs_bergmanMassFun_sub_one_le hw hρ0 hρ1
  rw [abs_le] at habs
  exact ⟨by linarith, by linarith⟩

end MassBounds

/-! ### 2. Local Quadratic Mean and Oscillation Bounds (`\label{lem:oscillation}`) -/

section LocalOscillation

/-- Local quadratic Bergman mean
$B_f(w)^2 = \delta(w)^{-2} \int_{|u - w| < \delta(w)/4} |f(u)|^2\,\mathrm{d}A(u)$
on `ball (0 : ℂ) 1`, extended by `0` outside. -/
@[expose] def localBergmanMeanSq (f : Complex.DiskBergmanSpace 2) (w : ℂ) : ℝ :=
  (ball (0 : ℂ) 1).indicator
    (fun z ↦ (diskDistToBoundary z)⁻¹ ^ 2 *
      ∫ u in Metric.ball z (diskDistToBoundary z / 4), ‖f u‖ ^ 2 ∂Complex.diskAreaMeasure) w

theorem localBergmanMeanSq_def (f : Complex.DiskBergmanSpace 2) (w : ℂ) :
    localBergmanMeanSq f w = (ball (0 : ℂ) 1).indicator
      (fun z ↦ (diskDistToBoundary z)⁻¹ ^ 2 *
        ∫ u in Metric.ball z (diskDistToBoundary z / 4), ‖f u‖ ^ 2 ∂Complex.diskAreaMeasure) w :=
  rfl

@[simp, grind =]
theorem localBergmanMeanSq_apply_of_mem (f : Complex.DiskBergmanSpace 2) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    localBergmanMeanSq f w = (diskDistToBoundary w)⁻¹ ^ 2 *
      ∫ u in Metric.ball w (diskDistToBoundary w / 4), ‖f u‖ ^ 2 ∂Complex.diskAreaMeasure :=
  indicator_of_mem hw _

@[grind =]
theorem localBergmanMeanSq_apply_of_notMem (f : Complex.DiskBergmanSpace 2) {w : ℂ}
    (hw : w ∉ ball (0 : ℂ) 1) : localBergmanMeanSq f w = 0 :=
  indicator_of_notMem hw _

/-- Nonnegativity of `localBergmanMeanSq f w`. -/
theorem localBergmanMeanSq_nonneg (f : Complex.DiskBergmanSpace 2) (w : ℂ) :
    0 ≤ localBergmanMeanSq f w := by
  by_cases hw : w ∈ ball (0 : ℂ) 1
  · rw [localBergmanMeanSq_apply_of_mem f hw]
    exact mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)
  · rw [localBergmanMeanSq_apply_of_notMem f hw]

/-- Local oscillation control functional $B_f(w) = \sqrt{B_f(w)^2}$. -/
@[expose] def localBergmanMean (f : Complex.DiskBergmanSpace 2) (w : ℂ) : ℝ :=
  Real.sqrt (localBergmanMeanSq f w)

theorem localBergmanMean_def (f : Complex.DiskBergmanSpace 2) (w : ℂ) :
    localBergmanMean f w = Real.sqrt (localBergmanMeanSq f w) := rfl

/-- Nonnegativity of `localBergmanMean f w`. -/
theorem localBergmanMean_nonneg (f : Complex.DiskBergmanSpace 2) (w : ℂ) :
    0 ≤ localBergmanMean f w :=
  Real.sqrt_nonneg _

/-- Squaring `localBergmanMean f w` recovers `localBergmanMeanSq f w`. -/
@[simp]
theorem sq_localBergmanMean (f : Complex.DiskBergmanSpace 2) (w : ℂ) :
    localBergmanMean f w ^ 2 = localBergmanMeanSq f w :=
  Real.sq_sqrt (localBergmanMeanSq_nonneg f w)

private lemma diskAreaMeasure_real_ball_of_subset {c : ℂ} {r : ℝ} (hr0 : 0 ≤ r)
    (hsub : Metric.ball c r ⊆ ball (0 : ℂ) 1) :
    Complex.diskAreaMeasure.real (Metric.ball c r) = r ^ 2 := by
  rw [Measure.real, Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hsub, Complex.volume_ball,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le), ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr0, ENNReal.coe_toReal, NNReal.coe_real_pi]
  field_simp [Real.pi_pos.ne']

private lemma ball_diskDistToBoundary_subset {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) :
    Metric.ball w (c * diskDistToBoundary w) ⊆ ball (0 : ℂ) 1 := by
  intro u hu
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hδ : diskDistToBoundary w ≤ 2 * (1 - ‖w‖) := by
    rw [diskDistToBoundary_def]; nlinarith [norm_nonneg w]
  have hdist : ‖u - w‖ < c * diskDistToBoundary w := mem_ball_iff_norm.mp hu
  rw [mem_ball_zero_iff]
  calc ‖u‖ = ‖(u - w) + w‖ := by ring_nf
    _ ≤ ‖u - w‖ + ‖w‖ := norm_add_le _ _
    _ < c * diskDistToBoundary w + ‖w‖ := by linarith
    _ ≤ (1 / 2) * (2 * (1 - ‖w‖)) + ‖w‖ := by nlinarith [diskDistToBoundary_pos hw]
    _ = 1 := by ring

private lemma integrable_localBergmanMeanSq_aux (f : Complex.DiskBergmanSpace 2) :
    Integrable (localBergmanMeanSq f) Complex.diskAreaMeasure ∧
      ∫ w, localBergmanMeanSq f w ∂Complex.diskAreaMeasure ≤ (9 / 16 : ℝ) * ‖f‖ ^ 2 := by
  let E : Set (ℂ × ℂ) :=
    (ball (0 : ℂ) 1 ×ˢ univ) ∩ {p : ℂ × ℂ | dist p.2 p.1 < diskDistToBoundary p.1 / 4}
  have hE_open : IsOpen E :=
    (isOpen_ball.prod isOpen_univ).inter
      (isOpen_lt (by fun_prop) (by simp_rw [diskDistToBoundary_def]; fun_prop))
  have hE_meas : MeasurableSet E := hE_open.measurableSet
  have hslice_ind : ∀ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) (ψ : ℂ → ℝ),
      (fun u ↦ E.indicator (fun p : ℂ × ℂ ↦ ψ p.2) (w, u)) =
        (Metric.ball w (diskDistToBoundary w / 4)).indicator ψ := fun w hw ψ ↦
    funext fun u ↦ by
      by_cases hu : u ∈ Metric.ball w (diskDistToBoundary w / 4)
      · rw [indicator_of_mem (⟨⟨hw, mem_univ u⟩, Metric.mem_ball.mp hu⟩ : (w, u) ∈ E),
          indicator_of_mem hu]
      · rw [indicator_of_notMem (fun (h : (w, u) ∈ E) ↦ hu (Metric.mem_ball.mpr h.2)),
          indicator_of_notMem hu]
  let G : ℂ × ℂ → ℝ := E.indicator (fun p ↦ (diskDistToBoundary p.1)⁻¹ ^ 2 * ‖f p.2‖ ^ 2)
  have hf_sq_int : Integrable (fun u : ℂ ↦ ‖f u‖ ^ 2) Complex.diskAreaMeasure := by
    simpa using f.integrable_norm_rpow
  have hG_meas : AEStronglyMeasurable G (Complex.diskAreaMeasure.prod Complex.diskAreaMeasure) := by
    have h1 : Measurable (fun p : ℂ × ℂ ↦ (diskDistToBoundary p.1)⁻¹ ^ 2) := by
      simp_rw [diskDistToBoundary_def]; fun_prop
    have h2 : AEStronglyMeasurable (fun p : ℂ × ℂ ↦ ‖f p.2‖ ^ 2)
        (Complex.diskAreaMeasure.prod Complex.diskAreaMeasure) :=
      hf_sq_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := Complex.diskAreaMeasure))
    exact (h1.aestronglyMeasurable.mul h2).indicator hE_meas
  have hG_nonneg : ∀ p, 0 ≤ G p := fun p ↦
    indicator_nonneg (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) p
  have hslice_w : ∀ w : ℂ,
      ∫⁻ u, ENNReal.ofReal (G (w, u)) ∂Complex.diskAreaMeasure =
        ENNReal.ofReal (localBergmanMeanSq f w) := by
    intro w
    by_cases hw : w ∈ ball (0 : ℂ) 1
    · have heq : (fun u ↦ G (w, u)) =
          (Metric.ball w (diskDistToBoundary w / 4)).indicator
            (fun u ↦ (diskDistToBoundary w)⁻¹ ^ 2 * ‖f u‖ ^ 2) :=
        hslice_ind w hw (fun u ↦ (diskDistToBoundary w)⁻¹ ^ 2 * ‖f u‖ ^ 2)
      have hint_u : Integrable (fun u ↦ G (w, u)) Complex.diskAreaMeasure := by
        rw [heq]; exact (hf_sq_int.const_mul _).indicator measurableSet_ball
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u (Eventually.of_forall fun u ↦ hG_nonneg _),
        heq, integral_indicator measurableSet_ball, integral_const_mul,
        localBergmanMeanSq_apply_of_mem f hw]
    · have hzero : ∀ u, G (w, u) = 0 := fun u ↦
        indicator_of_notMem (fun (h : (w, u) ∈ E) ↦ hw h.1.1) _
      simp_rw [hzero]
      simp only [ENNReal.ofReal_zero, lintegral_zero, localBergmanMeanSq_apply_of_notMem f hw]
  have hslice_u : ∀ u ∈ ball (0 : ℂ) 1,
      ∫⁻ w, ENNReal.ofReal (G (w, u)) ∂Complex.diskAreaMeasure ≤
        ENNReal.ofReal ((9 / 16 : ℝ) * ‖f u‖ ^ 2) := by
    intro u hu
    have hδu_pos : 0 < diskDistToBoundary u := diskDistToBoundary_pos hu
    have hsub_u : Metric.ball u (diskDistToBoundary u / 2) ⊆ ball (0 : ℂ) 1 := by
      simpa [div_eq_inv_mul] using ball_diskDistToBoundary_subset hu (by norm_num) (by norm_num)
    have hdom : ∀ w : ℂ,
        ENNReal.ofReal (G (w, u)) ≤
          ENNReal.ofReal ((Metric.ball u (diskDistToBoundary u / 2)).indicator
            (fun _ ↦ (9 / 4 : ℝ) * (diskDistToBoundary u)⁻¹ ^ 2 * ‖f u‖ ^ 2) w) := by
      intro w
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [G]
      by_cases hwu : (w, u) ∈ E
      · have ⟨⟨hw, _⟩, hdist⟩ := hwu
        change dist u w < diskDistToBoundary w / 4 at hdist
        rw [dist_eq_norm] at hdist
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
        have hδw_pos : 0 < diskDistToBoundary w := diskDistToBoundary_pos hw
        have hdiff : |diskDistToBoundary u - diskDistToBoundary w| < diskDistToBoundary w / 2 := by
          have habs_eq : |diskDistToBoundary u - diskDistToBoundary w| =
              |‖w‖ - ‖u‖| * (‖w‖ + ‖u‖) := by
            rw [diskDistToBoundary_def, diskDistToBoundary_def,
              show (1 - ‖u‖ ^ 2) - (1 - ‖w‖ ^ 2) = (‖w‖ - ‖u‖) * (‖w‖ + ‖u‖) by ring,
              abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg w) (norm_nonneg u))]
          have htri : |‖w‖ - ‖u‖| ≤ ‖u - w‖ := by
            rw [norm_sub_rev]; exact abs_norm_sub_norm_le w u
          have h1 : |‖w‖ - ‖u‖| * (‖w‖ + ‖u‖) ≤ ‖u - w‖ * 2 :=
            mul_le_mul htri (by linarith) (add_nonneg (norm_nonneg w) (norm_nonneg u))
              (norm_nonneg _)
          linarith
        rw [abs_lt] at hdiff
        have hδw_lt : diskDistToBoundary w < 2 * diskDistToBoundary u := by linarith
        have hδw_gt : (2 / 3 : ℝ) * diskDistToBoundary u < diskDistToBoundary w := by linarith
        have hw_mem : w ∈ Metric.ball u (diskDistToBoundary u / 2) := by
          rw [mem_ball_iff_norm, norm_sub_rev]; linarith
        have hinv_le : (diskDistToBoundary w)⁻¹ ^ 2 ≤
            (9 / 4 : ℝ) * (diskDistToBoundary u)⁻¹ ^ 2 := by
          have h1 : (diskDistToBoundary w)⁻¹ ≤ ((2 / 3 : ℝ) * diskDistToBoundary u)⁻¹ :=
            inv_anti₀ (by positivity) hδw_gt.le
          have h2 : (diskDistToBoundary w)⁻¹ ^ 2 ≤ (((2 / 3 : ℝ) * diskDistToBoundary u)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.mpr hδw_pos.le) h1 2
          calc (diskDistToBoundary w)⁻¹ ^ 2
              ≤ (((2 / 3 : ℝ) * diskDistToBoundary u)⁻¹) ^ 2 := h2
            _ = (9 / 4 : ℝ) * (diskDistToBoundary u)⁻¹ ^ 2 := by field_simp [hδu_pos.ne']; ring
        rw [indicator_of_mem hwu, indicator_of_mem hw_mem]
        exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
      · rw [indicator_of_notMem hwu]
        exact indicator_nonneg (fun _ _ ↦ by positivity) w
    have hint_dom : Integrable
        ((Metric.ball u (diskDistToBoundary u / 2)).indicator
          (fun _ ↦ (9 / 4 : ℝ) * (diskDistToBoundary u)⁻¹ ^ 2 * ‖f u‖ ^ 2))
        Complex.diskAreaMeasure :=
      (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator measurableSet_ball
    calc ∫⁻ w, ENNReal.ofReal (G (w, u)) ∂Complex.diskAreaMeasure
        ≤ ∫⁻ w, ENNReal.ofReal ((Metric.ball u (diskDistToBoundary u / 2)).indicator
            (fun _ ↦ (9 / 4 : ℝ) * (diskDistToBoundary u)⁻¹ ^ 2 * ‖f u‖ ^ 2) w)
            ∂Complex.diskAreaMeasure := lintegral_mono hdom
      _ = ENNReal.ofReal (∫ w, (Metric.ball u (diskDistToBoundary u / 2)).indicator
            (fun _ ↦ (9 / 4 : ℝ) * (diskDistToBoundary u)⁻¹ ^ 2 * ‖f u‖ ^ 2) w
            ∂Complex.diskAreaMeasure) :=
          (ofReal_integral_eq_lintegral_ofReal hint_dom (Eventually.of_forall fun w ↦
            indicator_nonneg (fun _ _ ↦ by positivity) w)).symm
      _ = ENNReal.ofReal ((9 / 16 : ℝ) * ‖f u‖ ^ 2) := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
            diskAreaMeasure_real_ball_of_subset (by positivity) hsub_u]
          congr 1; field_simp [hδu_pos.ne']; ring
  have htonelli :
      ∫⁻ w, ENNReal.ofReal (localBergmanMeanSq f w) ∂Complex.diskAreaMeasure ≤
        ENNReal.ofReal ((9 / 16 : ℝ) * ‖f‖ ^ 2) := by
    have hG_ofReal_aem : AEMeasurable (fun p : ℂ × ℂ ↦ ENNReal.ofReal (G p))
        (Complex.diskAreaMeasure.prod Complex.diskAreaMeasure) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hG_meas.aemeasurable
    calc ∫⁻ w, ENNReal.ofReal (localBergmanMeanSq f w) ∂Complex.diskAreaMeasure
        = ∫⁻ w, ∫⁻ u, ENNReal.ofReal (G (w, u)) ∂Complex.diskAreaMeasure
            ∂Complex.diskAreaMeasure := lintegral_congr fun w ↦ (hslice_w w).symm
      _ = ∫⁻ u, ∫⁻ w, ENNReal.ofReal (G (w, u)) ∂Complex.diskAreaMeasure
            ∂Complex.diskAreaMeasure :=
          (lintegral_prod (fun p : ℂ × ℂ ↦ ENNReal.ofReal (G p)) hG_ofReal_aem).symm.trans
            (lintegral_prod_symm (fun p : ℂ × ℂ ↦ ENNReal.ofReal (G p)) hG_ofReal_aem)
      _ ≤ ∫⁻ u, ENNReal.ofReal ((9 / 16 : ℝ) * ‖f u‖ ^ 2) ∂Complex.diskAreaMeasure :=
          lintegral_mono_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun u hu ↦ hslice_u u hu)
      _ = ENNReal.ofReal (∫ u, (9 / 16 : ℝ) * ‖f u‖ ^ 2 ∂Complex.diskAreaMeasure) :=
          (ofReal_integral_eq_lintegral_ofReal (hf_sq_int.const_mul _)
            (Eventually.of_forall fun u ↦ by positivity)).symm
      _ = ENNReal.ofReal ((9 / 16 : ℝ) * ‖f‖ ^ 2) := by
          rw [integral_const_mul]
          have hnorm2 : ‖f‖ ^ (2 : ℝ) = ∫ u, ‖f u‖ ^ (2 : ℝ) ∂Complex.diskAreaMeasure :=
            f.norm_rpow_eq_integral
          norm_cast at hnorm2; rw [hnorm2]
  have hB_meas : AEStronglyMeasurable (localBergmanMeanSq f) Complex.diskAreaMeasure := by
    have h1 : Measurable (fun w : ℂ ↦ (diskDistToBoundary w)⁻¹ ^ 2) := by
      simp_rw [diskDistToBoundary_def]; fun_prop
    have h2 : AEStronglyMeasurable
        (fun w : ℂ ↦ ∫ u, E.indicator (fun p : ℂ × ℂ ↦ ‖f p.2‖ ^ 2) (w, u)
          ∂Complex.diskAreaMeasure) Complex.diskAreaMeasure :=
      ((hf_sq_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := Complex.diskAreaMeasure))).indicator
        hE_meas).integral_prod_right'
    have heq : localBergmanMeanSq f = (ball (0 : ℂ) 1).indicator
        (fun w ↦ (diskDistToBoundary w)⁻¹ ^ 2 *
          ∫ u, E.indicator (fun p : ℂ × ℂ ↦ ‖f p.2‖ ^ 2) (w, u) ∂Complex.diskAreaMeasure) := by
      ext w; by_cases hw : w ∈ ball (0 : ℂ) 1
      · rw [localBergmanMeanSq_apply_of_mem f hw, indicator_of_mem hw,
          hslice_ind w hw (fun u ↦ ‖f u‖ ^ 2), integral_indicator measurableSet_ball]
      · rw [localBergmanMeanSq_apply_of_notMem f hw, indicator_of_notMem hw]
    rw [heq]; exact (h1.aestronglyMeasurable.mul h2).indicator measurableSet_ball
  have hB_int : Integrable (localBergmanMeanSq f) Complex.diskAreaMeasure := by
    refine ⟨hB_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w ↦ localBergmanMeanSq_nonneg f w)]
    exact htonelli.trans_lt ENNReal.ofReal_lt_top
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htonelli
  rw [← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun w ↦ localBergmanMeanSq_nonneg f w) hB_meas,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  exact ⟨hB_int, hreal⟩

/-- Global $L^2$ bound $\int_{\mathbb{D}} B_f(w)^2\,\mathrm{d}A(w) \le \frac{9}{16}\|f\|_2^2$
(Lemma 3.2, `\label{eq:Bglobal}`). -/
theorem integral_localBergmanMeanSq_le (f : Complex.DiskBergmanSpace 2) :
    ∫ w, localBergmanMeanSq f w ∂Complex.diskAreaMeasure ≤ (9 / 16 : ℝ) * ‖f‖ ^ 2 :=
  (integrable_localBergmanMeanSq_aux f).2

private noncomputable def affineZoom (w : ℂ) (ξ : ℂ) : ℂ :=
  w + ((diskDistToBoundary w / 4 : ℝ) : ℂ) * ξ

private lemma affineZoom_mapsTo_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    MapsTo (affineZoom w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro ξ hξ
  have hδ : 0 < diskDistToBoundary w := diskDistToBoundary_pos hw
  apply ball_diskDistToBoundary_subset hw (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  rw [mem_ball_iff_norm]; dsimp only [affineZoom]
  rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg (by positivity)]
  have hξ1 : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ
  nlinarith

private lemma affineZoom_image_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    affineZoom w '' ball (0 : ℂ) 1 = Metric.ball w (diskDistToBoundary w / 4) := by
  have hδ : 0 < diskDistToBoundary w := diskDistToBoundary_pos hw
  have hr : 0 < diskDistToBoundary w / 4 := by positivity
  ext u; constructor
  · rintro ⟨ξ, hξ, rfl⟩
    rw [mem_ball_iff_norm]; dsimp only [affineZoom]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hr.le]
    nlinarith [mem_ball_zero_iff.mp hξ]
  · intro hu
    refine ⟨((4 / diskDistToBoundary w : ℝ) : ℂ) * (u - w), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (by positivity)]
      have hdist : ‖u - w‖ < diskDistToBoundary w / 4 := mem_ball_iff_norm.mp hu
      rw [div_mul_eq_mul_div, div_lt_one hδ]; linarith
    · dsimp only [affineZoom]
      rw [← mul_assoc, ← Complex.ofReal_mul]
      have h1 : diskDistToBoundary w / 4 * (4 / diskDistToBoundary w) = 1 := by
        field_simp [hδ.ne']
      rw [h1, Complex.ofReal_one, one_mul, add_sub_cancel]

private lemma measurableEmbedding_affineZoom {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    MeasurableEmbedding (affineZoom w) := by
  have hδ : 0 < diskDistToBoundary w := diskDistToBoundary_pos hw
  have hne : ((diskDistToBoundary w / 4 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  exact ((Homeomorph.mulLeft₀ _ hne).trans (Homeomorph.addLeft w)).measurableEmbedding

private lemma map_affineZoom_volume {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Measure.map (affineZoom w) volume =
      ENNReal.ofReal ((diskDistToBoundary w / 4) ^ 2)⁻¹ • volume := by
  have hδ : 0 < diskDistToBoundary w := diskDistToBoundary_pos hw
  have hr : diskDistToBoundary w / 4 ≠ 0 := by positivity
  have hdecomp : affineZoom w =
      (fun z : ℂ ↦ w + z) ∘ (fun ξ : ℂ ↦ (diskDistToBoundary w / 4) • ξ) := by
    ext ξ; dsimp only [affineZoom, Function.comp_apply]; rw [Complex.real_smul]
  have hm_add : Measurable (fun z : ℂ ↦ w + z) := measurable_const_add w
  have hm_smul : Measurable (fun ξ : ℂ ↦ (diskDistToBoundary w / 4) • ξ) :=
    (continuous_const_smul (diskDistToBoundary w / 4)).measurable
  have hmap1 : Measure.map ((fun z : ℂ ↦ w + z) ∘ (fun ξ : ℂ ↦ (diskDistToBoundary w / 4) • ξ))
      volume = Measure.map (fun z : ℂ ↦ w + z)
        (Measure.map (fun ξ : ℂ ↦ (diskDistToBoundary w / 4) • ξ) volume) :=
    (Measure.map_map hm_add hm_smul).symm
  rw [hdecomp, hmap1, Measure.map_addHaar_smul volume hr, Complex.finrank_real_complex,
    abs_of_pos (inv_pos.mpr (pow_pos (by positivity) 2)),
    Measure.map_smul, (measurePreserving_add_left volume w).map_eq]
  exact hm_add.aemeasurable

private lemma diskBergmanSpace_zoom_norm (f : Complex.DiskBergmanSpace 2) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ h : Complex.DiskBergmanSpace 2,
      (∀ ξ ∈ ball (0 : ℂ) 1, h ξ = f (affineZoom w ξ)) ∧
      ‖h‖ = 4 * localBergmanMean f w := by
  have hδ : 0 < diskDistToBoundary w := diskDistToBoundary_pos hw
  let g : ℂ → ℂ := (ball (0 : ℂ) 1).indicator (fun ξ ↦ f (affineZoom w ξ))
  have hdiff_zoom : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := by
    refine (f.differentiableOn.comp ?_ (affineZoom_mapsTo_ball hw)).congr
      fun ξ hξ ↦ indicator_of_mem hξ _
    intro ξ _; exact ((differentiableAt_id.const_mul _).const_add _).differentiableWithinAt
  have hpre : (affineZoom w) ⁻¹' Metric.ball w (diskDistToBoundary w / 4) = ball (0 : ℂ) 1 := by
    rw [← affineZoom_image_ball hw,
      (measurableEmbedding_affineZoom hw).injective.preimage_image]
  have hsub_quarter : Metric.ball w (diskDistToBoundary w / 4) ⊆ ball (0 : ℂ) 1 := by
    simpa [div_eq_inv_mul] using ball_diskDistToBoundary_subset hw (by norm_num) (by norm_num)
  have hf_sq_vol : IntegrableOn (fun u : ℂ ↦ ‖f u‖ ^ 2)
      (Metric.ball w (diskDistToBoundary w / 4)) volume := by
    have hf_ball : IntegrableOn (fun u : ℂ ↦ ‖f u‖ ^ 2) (ball (0 : ℂ) 1) volume := by
      rw [← Complex.integrable_diskAreaMeasure_iff]; simpa using f.integrable_norm_rpow
    exact hf_ball.mono_set hsub_quarter
  have hg_sq_eq : ∀ ξ : ℂ, ‖g ξ‖ ^ 2 =
      ((affineZoom w) ⁻¹' Metric.ball w (diskDistToBoundary w / 4)).indicator
        (fun z ↦ ‖f (affineZoom w z)‖ ^ 2) ξ := fun ξ ↦ by
    rw [hpre]
    by_cases hξ : ξ ∈ ball (0 : ℂ) 1
    · dsimp only [g]; rw [indicator_of_mem hξ, indicator_of_mem hξ]
    · dsimp only [g]; rw [indicator_of_notMem hξ, norm_zero, sq, mul_zero, indicator_of_notMem hξ]
  have hint_map : ∫ u in Metric.ball w (diskDistToBoundary w / 4), ‖f u‖ ^ 2 ∂volume =
      (diskDistToBoundary w / 4) ^ 2 * ∫ ξ, ‖g ξ‖ ^ 2 ∂volume := by
    have hfm_map : AEStronglyMeasurable
        ((Metric.ball w (diskDistToBoundary w / 4)).indicator (fun u ↦ ‖f u‖ ^ 2))
        (Measure.map (affineZoom w) volume) := by
      rw [map_affineZoom_volume hw]
      exact (hf_sq_vol.integrable_indicator measurableSet_ball).aestronglyMeasurable.smul_measure _
    have hmap := MeasureTheory.integral_map
      (measurableEmbedding_affineZoom hw).measurable.aemeasurable hfm_map
    rw [map_affineZoom_volume hw, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _))] at hmap
    have hcongr : ∫ ξ, (Metric.ball w (diskDistToBoundary w / 4)).indicator
        (fun u ↦ ‖f u‖ ^ 2) (affineZoom w ξ) ∂volume = ∫ ξ, ‖g ξ‖ ^ 2 ∂volume :=
      integral_congr_ae (Eventually.of_forall fun ξ ↦ by dsimp only; rw [hg_sq_eq ξ]; rfl)
    have hmap' : ∫ u, (Metric.ball w (diskDistToBoundary w / 4)).indicator
        (fun u ↦ ‖f u‖ ^ 2) u ∂volume =
        (diskDistToBoundary w / 4) ^ 2 * ∫ ξ, ‖g ξ‖ ^ 2 ∂volume := by
      rw [← hcongr, ← hmap]; field_simp [(by positivity : (diskDistToBoundary w / 4) ≠ 0)]
    rw [← integral_indicator measurableSet_ball, hmap']
  have hg_sq_int : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) volume := by
    have hcomp : ((affineZoom w) ⁻¹' Metric.ball w (diskDistToBoundary w / 4) |>.indicator
        (fun z ↦ ‖f (affineZoom w z)‖ ^ 2)) =
        ((Metric.ball w (diskDistToBoundary w / 4)).indicator (fun u ↦ ‖f u‖ ^ 2)) ∘
          affineZoom w :=
      funext fun z ↦ by
        by_cases h : affineZoom w z ∈ Metric.ball w (diskDistToBoundary w / 4) <;> simp [h]
    have h1 : Integrable ((affineZoom w) ⁻¹' Metric.ball w (diskDistToBoundary w / 4) |>.indicator
        (fun z ↦ ‖f (affineZoom w z)‖ ^ 2)) volume := by
      rw [hcomp, ← (measurableEmbedding_affineZoom hw).integrable_map_iff, map_affineZoom_volume hw,
        integrable_smul_measure]
      · exact hf_sq_vol.integrable_indicator measurableSet_ball
      · simp [(by positivity : (diskDistToBoundary w / 4) ≠ 0)]
      · exact ENNReal.ofReal_ne_top
    exact h1.congr (Eventually.of_forall fun ξ ↦ (hg_sq_eq ξ).symm)
  have hg_meas : AEStronglyMeasurable g Complex.diskAreaMeasure :=
    Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn hdiff_zoom.continuousOn
  have hg_memLp : MemLp g (ENNReal.ofReal 2) Complex.diskAreaMeasure := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num, memLp_two_iff_integrable_sq_norm hg_meas,
      Complex.integrable_diskAreaMeasure_iff]
    exact hg_sq_int.integrableOn
  let h : Complex.DiskBergmanSpace 2 :=
    Complex.DiskBergmanSpace.mkOfDifferentiableOn 2 g hdiff_zoom hg_memLp
  have hh_apply : ∀ ξ ∈ ball (0 : ℂ) 1, h ξ = f (affineZoom w ξ) := fun ξ hξ ↦ by
    dsimp only [h]
    rw [Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 _ hdiff_zoom hg_memLp hξ]
    dsimp only [g]; rw [indicator_of_mem hξ]
  have hh_norm_sq : ‖h‖ ^ 2 = 16 * localBergmanMeanSq f w := by
    have hnorm2 : ‖h‖ ^ (2 : ℝ) = ∫ ξ, ‖h ξ‖ ^ (2 : ℝ) ∂Complex.diskAreaMeasure :=
      h.norm_rpow_eq_integral
    norm_cast at hnorm2
    have hind_g : (ball (0 : ℂ) 1).indicator (fun ξ ↦ ‖f (affineZoom w ξ)‖ ^ 2) =
        fun ξ ↦ ‖g ξ‖ ^ 2 := funext fun ξ ↦ by
      dsimp only [g]
      by_cases hξ : ξ ∈ ball (0 : ℂ) 1
      · rw [indicator_of_mem hξ, indicator_of_mem hξ]
      · rw [indicator_of_notMem hξ, indicator_of_notMem hξ, norm_zero, sq, mul_zero]
    rw [hnorm2, Complex.integral_diskAreaMeasure_eq, smul_eq_mul,
      setIntegral_congr_fun measurableSet_ball (fun ξ hξ ↦ by rw [hh_apply ξ hξ]),
      ← integral_indicator measurableSet_ball, hind_g,
      localBergmanMeanSq_apply_of_mem f hw,
      Complex.setIntegral_diskAreaMeasure_eq measurableSet_ball, smul_eq_mul,
      inter_eq_left.mpr hsub_quarter, hint_map]
    field_simp [hδ.ne', Real.pi_pos.ne']; ring
  refine ⟨h, hh_apply, ?_⟩
  have hsq : ‖h‖ ^ 2 = (4 * localBergmanMean f w) ^ 2 := by
    rw [hh_norm_sq, mul_pow, sq_localBergmanMean]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg h) (mul_nonneg (by norm_num) (localBergmanMean_nonneg f w))).mp hsq

/-- Interior Cauchy and derivative bound on `Metric.closedBall w (diskDistToBoundary w / 8)`
(Lemma 3.2, `\label{eq:derivative}`). -/
theorem norm_add_diskDistToBoundary_mul_norm_deriv_le (f : Complex.DiskBergmanSpace 2) {w v : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hv : v ∈ Metric.closedBall w (diskDistToBoundary w / 8)) :
    ‖f v‖ + diskDistToBoundary w * ‖deriv f v‖ ≤ 152 * localBergmanMean f w := by
  have hδ : 0 < diskDistToBoundary w := diskDistToBoundary_pos hw
  have h4B : 0 ≤ 4 * localBergmanMean f w :=
    mul_nonneg (by norm_num) (localBergmanMean_nonneg f w)
  obtain ⟨h, hh_eq, hh_norm⟩ := diskBergmanSpace_zoom_norm f hw
  have heval_bound : ∀ ζ ∈ ball (0 : ℂ) 1,
      ‖h ζ‖ ≤ (1 - ‖ζ‖ ^ 2)⁻¹ * (4 * localBergmanMean f w) := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have hden_pos : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    have hev := Complex.DiskBergmanSpace.norm_eval_le h hζ
    rw [show -(2 / (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one] at hev
    exact hev.trans (mul_le_mul_of_nonneg_left hh_norm.le (inv_nonneg.mpr hden_pos.le))
  let ξ₀ : ℂ := ((4 / diskDistToBoundary w : ℝ) : ℂ) * (v - w)
  have hξ₀_norm : ‖ξ₀‖ ≤ 1 / 2 := by
    dsimp only [ξ₀]; rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
    have hv_dist : ‖v - w‖ ≤ diskDistToBoundary w / 8 := mem_closedBall_iff_norm.mp hv
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hδ (by norm_num)]; linarith
  have hξ₀_ball : ξ₀ ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (hξ₀_norm.trans_lt (by norm_num))
  have haz_ξ₀ : affineZoom w ξ₀ = v := by
    dsimp only [affineZoom, ξ₀]; rw [← mul_assoc, ← Complex.ofReal_mul]
    have h1 : diskDistToBoundary w / 4 * (4 / diskDistToBoundary w) = 1 := by field_simp [hδ.ne']
    rw [h1, Complex.ofReal_one, one_mul, add_sub_cancel]
  have hfv_bound : ‖f v‖ ≤ (16 / 3 : ℝ) * localBergmanMean f w := by
    rw [← haz_ξ₀, ← hh_eq ξ₀ hξ₀_ball]
    have hden_ge : (3 / 4 : ℝ) ≤ 1 - ‖ξ₀‖ ^ 2 := by nlinarith [norm_nonneg ξ₀]
    have hinv_le : (1 - ‖ξ₀‖ ^ 2)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    calc ‖h ξ₀‖ ≤ (1 - ‖ξ₀‖ ^ 2)⁻¹ * (4 * localBergmanMean f w) := heval_bound ξ₀ hξ₀_ball
      _ ≤ (4 / 3) * (4 * localBergmanMean f w) := mul_le_mul_of_nonneg_right hinv_le h4B
      _ = (16 / 3 : ℝ) * localBergmanMean f w := by ring
  have hsphere_bound : ∀ ζ ∈ Metric.sphere ξ₀ (1 / 4 : ℝ),
      ‖h ζ‖ ≤ (64 / 7 : ℝ) * localBergmanMean f w := by
    intro ζ hζ
    have hdist : ‖ζ - ξ₀‖ = 1 / 4 := mem_sphere_iff_norm.mp hζ
    have hζ_norm : ‖ζ‖ ≤ 3 / 4 := by
      calc ‖ζ‖ = ‖(ζ - ξ₀) + ξ₀‖ := by ring_nf
        _ ≤ ‖ζ - ξ₀‖ + ‖ξ₀‖ := norm_add_le _ _
        _ ≤ 3 / 4 := by linarith
    have hζ_ball : ζ ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (hζ_norm.trans_lt (by norm_num))
    have hden_ge : (7 / 16 : ℝ) ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    have hinv_le : (1 - ‖ζ‖ ^ 2)⁻¹ ≤ 16 / 7 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    calc ‖h ζ‖ ≤ (1 - ‖ζ‖ ^ 2)⁻¹ * (4 * localBergmanMean f w) := heval_bound ζ hζ_ball
      _ ≤ (16 / 7) * (4 * localBergmanMean f w) := mul_le_mul_of_nonneg_right hinv_le h4B
      _ = (64 / 7 : ℝ) * localBergmanMean f w := by ring
  have hclosed_sub : Metric.closedBall ξ₀ (1 / 4 : ℝ) ⊆ ball (0 : ℂ) 1 := by
    intro ζ hζ
    have hdist : ‖ζ - ξ₀‖ ≤ 1 / 4 := mem_closedBall_iff_norm.mp hζ
    rw [mem_ball_zero_iff]
    calc ‖ζ‖ = ‖(ζ - ξ₀) + ξ₀‖ := by ring_nf
      _ ≤ ‖ζ - ξ₀‖ + ‖ξ₀‖ := norm_add_le _ _
      _ < 1 := by linarith
  have hderiv_h : ‖deriv h ξ₀‖ ≤ (256 / 7 : ℝ) * localBergmanMean f w := by
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0 : ℝ) < 1 / 4)
      (h.differentiableOn.diffContOnCl_ball hclosed_sub) hsphere_bound
    linarith
  have hchain : deriv h ξ₀ = ((diskDistToBoundary w / 4 : ℝ) : ℂ) * deriv f v := by
    have hev_nhds : h =ᶠ[𝓝 ξ₀] fun ξ ↦ f (affineZoom w ξ) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hξ₀_ball) hh_eq
    have hf_at : DifferentiableAt ℂ f v :=
      f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds
        (haz_ξ₀ ▸ affineZoom_mapsTo_ball hw hξ₀_ball))
    have haz_at : HasDerivAt (affineZoom w) ((diskDistToBoundary w / 4 : ℝ) : ℂ) ξ₀ := by
      have h1 : HasDerivAt (fun ξ : ℂ ↦ w + ((diskDistToBoundary w / 4 : ℝ) : ℂ) * ξ)
          (((diskDistToBoundary w / 4 : ℝ) : ℂ) * 1) ξ₀ :=
        ((hasDerivAt_id ξ₀).const_mul ((diskDistToBoundary w / 4 : ℝ) : ℂ)).const_add w
      rwa [mul_one] at h1
    have hcomp_deriv : HasDerivAt (fun ξ ↦ f (affineZoom w ξ))
        (deriv f v * ((diskDistToBoundary w / 4 : ℝ) : ℂ)) ξ₀ := by
      have h2 := (haz_ξ₀ ▸ hf_at.hasDerivAt).comp ξ₀ haz_at
      rwa [haz_ξ₀] at h2
    rw [hev_nhds.deriv_eq, hcomp_deriv.deriv, mul_comm]
  have hderiv_f : diskDistToBoundary w * ‖deriv f v‖ ≤ (1024 / 7 : ℝ) * localBergmanMean f w := by
    have hnorm_chain : ‖deriv h ξ₀‖ = (diskDistToBoundary w / 4) * ‖deriv f v‖ := by
      rw [hchain, norm_mul, Complex.norm_of_nonneg (by positivity)]
    linarith [localBergmanMean_nonneg f w]
  linarith [localBergmanMean_nonneg f w]

private lemma norm_sub_le_two_mul_rho_mul_diskDistToBoundary {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hz : z ∈ bergmanPseudoDisk w ρ) :
    ‖z - w‖ ≤ 2 * ρ * diskDistToBoundary w := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hzb : z ∈ ball (0 : ℂ) 1 := (mem_bergmanPseudoDisk_iff.mp hz).1
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hzb
  let u : ℂ := Complex.mobiusInvolution w z
  have hu_lt : ‖u‖ < ρ := (mem_bergmanPseudoDisk_iff.mp hz).2
  have hu1 : ‖u‖ < 1 := hu_lt.trans (hρ1.trans_lt (by norm_num))
  have hz_eq : z = Complex.mobiusInvolution w u :=
    (Complex.mobiusInvolution_involutive hw1 hz1.le).symm
  have hden : 1 - star w * u ≠ 0 := Complex.one_sub_star_mul_ne_zero hw1 hu1.le
  have hdiff_eq : z - w = -u * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 - star w * u) := by
    rw [hz_eq, Complex.mobiusInvolution_def]
    have hmul : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj']; push_cast; rfl
    rw [div_sub' hden]; congr 1
    calc w - u - (1 - star w * u) * w = -u + u * (star w * w) := by ring
      _ = -u + u * ((‖w‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
      _ = -u * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hδ : 0 < diskDistToBoundary w := diskDistToBoundary_pos hw
  have hden_ge : 1 - ρ ≤ ‖1 - star w * u‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (star w * u)
    rw [norm_one, norm_mul, norm_star] at h
    nlinarith [norm_nonneg w, norm_nonneg u]
  rw [hdiff_eq, norm_div, norm_mul, norm_neg, ← diskDistToBoundary_def,
    Complex.norm_of_nonneg hδ.le, div_le_iff₀ (by linarith)]
  have hnum_le : ‖u‖ * diskDistToBoundary w ≤ ρ * diskDistToBoundary w :=
    mul_le_mul_of_nonneg_right hu_lt.le hδ.le
  have hden_mul : ρ * diskDistToBoundary w ≤ 2 * ρ * diskDistToBoundary w * ‖1 - star w * u‖ := by
    nlinarith [mul_nonneg hρ0.le hδ.le]
  exact hnum_le.trans hden_mul

/-- Pointwise bound `‖f z‖ + ‖f w‖ ≤ 304 * localBergmanMean f w` on `bergmanPseudoDisk w ρ` for
`0 < ρ ≤ 1 / 32` (Lemma 3.2, `\label{eq:Bpoint}`). -/
theorem norm_add_norm_le_localBergmanMean (f : Complex.DiskBergmanSpace 2) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ bergmanPseudoDisk w ρ) :
    ‖f z‖ + ‖f w‖ ≤ 304 * localBergmanMean f w := by
  have hδ : 0 < diskDistToBoundary w := diskDistToBoundary_pos hw
  have hzw := norm_sub_le_two_mul_rho_mul_diskDistToBoundary hw hρ0 hρ1 hz
  have hz_mem : z ∈ Metric.closedBall w (diskDistToBoundary w / 8) := by
    rw [mem_closedBall_iff_norm]; nlinarith
  have hw_mem : w ∈ Metric.closedBall w (diskDistToBoundary w / 8) :=
    mem_closedBall_self (div_nonneg hδ.le (by norm_num))
  have h1 := norm_add_diskDistToBoundary_mul_norm_deriv_le f hw hz_mem
  have h2 := norm_add_diskDistToBoundary_mul_norm_deriv_le f hw hw_mem
  have h1' : ‖f z‖ ≤ 152 * localBergmanMean f w := by nlinarith [norm_nonneg (deriv f z)]
  have h2' : ‖f w‖ ≤ 152 * localBergmanMean f w := by nlinarith [norm_nonneg (deriv f w)]
  linarith

/-- Oscillation bound `‖f z - f w‖ ≤ 304 * ρ * localBergmanMean f w` on `bergmanPseudoDisk w ρ`
for `0 < ρ ≤ 1 / 32` (Lemma 3.2, `\label{eq:Bosc}`). -/
theorem norm_sub_le_mul_localBergmanMean (f : Complex.DiskBergmanSpace 2) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ bergmanPseudoDisk w ρ) :
    ‖f z - f w‖ ≤ 304 * ρ * localBergmanMean f w := by
  have hδ : 0 < diskDistToBoundary w := diskDistToBoundary_pos hw
  have hzw := norm_sub_le_two_mul_rho_mul_diskDistToBoundary hw hρ0 hρ1 hz
  have hseg_sub : segment ℝ w z ⊆ Metric.closedBall w (diskDistToBoundary w / 8) := by
    intro v hv
    rw [segment_eq_image] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    rw [mem_closedBall_iff_norm]
    have heq : (1 - t) • w + t • z - w = t • (z - w) := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [heq, norm_smul, Real.norm_of_nonneg ht.1]
    have h1 : t * ‖z - w‖ ≤ 1 * ‖z - w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    nlinarith
  have hclosed_sub : Metric.closedBall w (diskDistToBoundary w / 8) ⊆ ball (0 : ℂ) 1 := by
    intro v hv
    have hv_dist : ‖v - w‖ ≤ diskDistToBoundary w / 8 := mem_closedBall_iff_norm.mp hv
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hδ_le : diskDistToBoundary w ≤ 2 * (1 - ‖w‖) := by
      rw [diskDistToBoundary_def]; nlinarith [norm_nonneg w]
    rw [mem_ball_zero_iff]
    calc ‖v‖ = ‖(v - w) + w‖ := by ring_nf
      _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ diskDistToBoundary w / 8 + ‖w‖ := by linarith
      _ < 1 := by linarith
  have hmvi := (convex_segment w z).norm_image_sub_le_of_norm_deriv_le
    (C := 152 * localBergmanMean f w / diskDistToBoundary w)
    (fun v hv ↦ f.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (hclosed_sub (hseg_sub hv))))
    (fun v hv ↦ by
      have hb := norm_add_diskDistToBoundary_mul_norm_deriv_le f hw (hseg_sub hv)
      rw [le_div_iff₀ hδ, mul_comm]
      linarith [norm_nonneg (f v)])
    (left_mem_segment ℝ w z) (right_mem_segment ℝ w z)
  calc ‖f z - f w‖
      ≤ (152 * localBergmanMean f w / diskDistToBoundary w) * ‖z - w‖ := hmvi
    _ ≤ (152 * localBergmanMean f w / diskDistToBoundary w) * (2 * ρ * diskDistToBoundary w) :=
        mul_le_mul_of_nonneg_left hzw
          (div_nonneg (mul_nonneg (by norm_num) (localBergmanMean_nonneg f w)) hδ.le)
    _ = 304 * ρ * localBergmanMean f w := by field_simp [hδ.ne']; ring

end LocalOscillation

/-! ### 3. Toeplitz Norm Approximation (`\label{lem:approx}`) -/

section ToeplitzApproximation

private lemma aestronglyMeasurable_symmBergmanKernel_prod {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    AEStronglyMeasurable (fun p : ℂ × ℂ ↦ symmBergmanKernel ρ p.1 p.2)
      (Complex.diskAreaMeasure.prod Complex.diskAreaMeasure) := by
  let S : Set (ℂ × ℂ) :=
    (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) ∩
      {p : ℂ × ℂ | ‖Complex.mobiusInvolution p.1 p.2‖ < ρ}
  have hS : MeasurableSet S := by
    have hcont : ContinuousOn (fun p : ℂ × ℂ ↦ ‖Complex.mobiusInvolution p.1 p.2‖)
        (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) := by
      simp_rw [Complex.mobiusInvolution_def]
      exact (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) ↦
          Complex.one_sub_star_mul_ne_zero (mem_ball_zero_iff.mp hp.1)
            (mem_ball_zero_iff.mp hp.2).le).norm
    exact (hcont.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball) isOpen_Iio).measurableSet
  have hR : Measurable (fun z : ℂ ↦ (TauCeti.pseudoHyperbolicRadius z ρ ^ 2)⁻¹) := by
    simp_rw [TauCeti.pseudoHyperbolicRadius_def]; fun_prop
  refine ((hR.comp measurable_fst).indicator hS).aestronglyMeasurable.congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := Complex.diskAreaMeasure)
    (ν := Complex.diskAreaMeasure)).tendsto_ae.eventually Complex.ae_mem_ball_diskAreaMeasure]
    with p hp1
  by_cases hp : p ∈ S
  · rw [symmBergmanKernel_apply_of_mem ρ ⟨hp.1.2, hp.2⟩, indicator_of_mem hp, Function.comp_apply,
      diskAreaMeasure_real_bergmanPseudoDisk hp.1.1 hρ0 hρ1]
  · have hp2 : p.2 ∉ bergmanPseudoDisk p.1 ρ := fun h ↦ hp ⟨⟨hp1, h.1⟩, h.2⟩
    rw [symmBergmanKernel_apply_of_notMem ρ hp2, indicator_of_notMem hp]

private lemma aestronglyMeasurable_symmBergmanKernel_left {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    AEStronglyMeasurable (fun z ↦ symmBergmanKernel ρ z w) Complex.diskAreaMeasure := by
  have hmeas_inv : Measurable (fun z : ℂ ↦ (TauCeti.pseudoHyperbolicRadius z ρ ^ 2)⁻¹) := by
    simp_rw [TauCeti.pseudoHyperbolicRadius_def]; fun_prop
  refine (hmeas_inv.indicator (measurableSet_bergmanPseudoDisk w ρ)).aestronglyMeasurable.congr ?_
  filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
  by_cases hzw : z ∈ bergmanPseudoDisk w ρ
  · rw [symmBergmanKernel_apply_of_mem ρ ((mem_bergmanPseudoDisk_comm hw hz).mp hzw),
      indicator_of_mem hzw, diskAreaMeasure_real_bergmanPseudoDisk hz hρ0 hρ1]
  · have hwz : w ∉ bergmanPseudoDisk z ρ := fun h ↦
      hzw ((mem_bergmanPseudoDisk_comm hw hz).mpr h)
    rw [symmBergmanKernel_apply_of_notMem ρ hwz, indicator_of_notMem hzw]

private lemma integrable_symmBergmanKernel_left {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Integrable (fun z ↦ symmBergmanKernel ρ z w) Complex.diskAreaMeasure := by
  let Cw : ℝ := (1 - ρ)⁻¹ ^ 4 * (Complex.diskAreaMeasure.real (bergmanPseudoDisk w ρ))⁻¹
  refine Integrable.mono'
    ((integrableOn_const (hs := measure_ne_top _ _) (C := Cw)).integrable_indicator
      (measurableSet_bergmanPseudoDisk w ρ))
    (aestronglyMeasurable_symmBergmanKernel_left hρ0 hρ1 hw) ?_
  filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
  rw [Real.norm_of_nonneg (symmBergmanKernel_nonneg ρ z w)]
  by_cases hzw : z ∈ bergmanPseudoDisk w ρ
  · rw [indicator_of_mem hzw,
      symmBergmanKernel_apply_of_mem ρ ((mem_bergmanPseudoDisk_comm hw hz).mp hzw)]
    have hAw_pos := diskAreaMeasure_real_bergmanPseudoDisk_pos hw hρ0 hρ1
    have hAz_pos := diskAreaMeasure_real_bergmanPseudoDisk_pos hz hρ0 hρ1
    obtain ⟨_, hhi⟩ := pseudoDiskArea_ratio_bounds hw hρ0 hρ1 hzw
    calc (Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ))⁻¹
        = (Complex.diskAreaMeasure.real (bergmanPseudoDisk w ρ) /
            Complex.diskAreaMeasure.real (bergmanPseudoDisk z ρ)) *
            (Complex.diskAreaMeasure.real (bergmanPseudoDisk w ρ))⁻¹ := by
            field_simp [hAw_pos.ne', hAz_pos.ne']
      _ ≤ Cw := mul_le_mul_of_nonneg_right hhi (inv_nonneg.mpr hAw_pos.le)
  · have hwz : w ∉ bergmanPseudoDisk z ρ := fun h ↦ hzw ((mem_bergmanPseudoDisk_comm hw hz).mpr h)
    rw [symmBergmanKernel_apply_of_notMem ρ hwz, indicator_of_notMem hzw]

private lemma integrable_and_norm_integral_symmBergmanKernel_mul_le {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 32) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {Φ : ℂ → ℂ}
    (hΦ_meas : AEStronglyMeasurable Φ Complex.diskAreaMeasure) {M : ℝ} (hM0 : 0 ≤ M)
    (hΦ_bound : ∀ z ∈ ball (0 : ℂ) 1, z ∈ bergmanPseudoDisk w ρ → ‖Φ z‖ ≤ M) :
    Integrable (fun z ↦ ((symmBergmanKernel ρ z w : ℝ) : ℂ) * Φ z) Complex.diskAreaMeasure ∧
      ‖∫ z, ((symmBergmanKernel ρ z w : ℝ) : ℂ) * Φ z ∂Complex.diskAreaMeasure‖ ≤ 2 * M := by
  have hρ_lt : ρ < 1 := hρ1.trans_lt (by norm_num)
  have hKw := integrable_symmBergmanKernel_left hρ0 hρ_lt hw
  have hK_sm : AEStronglyMeasurable (fun z ↦ ((symmBergmanKernel ρ z w : ℝ) : ℂ))
      Complex.diskAreaMeasure :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_symmBergmanKernel_left hρ0 hρ_lt hw)
  have hae : ∀ᵐ z ∂Complex.diskAreaMeasure,
      ‖((symmBergmanKernel ρ z w : ℝ) : ℂ) * Φ z‖ ≤ symmBergmanKernel ρ z w * M := by
    filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (symmBergmanKernel_nonneg ρ z w)]
    by_cases hzw : z ∈ bergmanPseudoDisk w ρ
    · exact mul_le_mul_of_nonneg_left (hΦ_bound z hz hzw) (symmBergmanKernel_nonneg ρ z w)
    · have hwz : w ∉ bergmanPseudoDisk z ρ := fun h ↦
        hzw ((mem_bergmanPseudoDisk_comm hw hz).mpr h)
      rw [symmBergmanKernel_apply_of_notMem ρ hwz, zero_mul, zero_mul]
  refine ⟨(hKw.mul_const M).mono' (hK_sm.mul hΦ_meas) hae, ?_⟩
  calc ‖∫ z, ((symmBergmanKernel ρ z w : ℝ) : ℂ) * Φ z ∂Complex.diskAreaMeasure‖
      ≤ ∫ z, symmBergmanKernel ρ z w * M ∂Complex.diskAreaMeasure :=
        norm_integral_le_of_norm_le (hKw.mul_const M) hae
    _ = bergmanMassFun ρ w * M := by rw [integral_mul_const, bergmanMassFun_def]
    _ ≤ 2 * M := mul_le_mul_of_nonneg_right (bergmanMassFun_mem_Icc hw hρ0 hρ1).2 hM0

private lemma inner_bergmanToeplitz_bergmanDiskAvg_eq (φ : Lp ℂ ∞ Complex.diskAreaMeasure)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (f g : Complex.DiskBergmanSpace 2) :
    ⟪g, Complex.DiskBergmanSpace.bergmanToeplitz (bergmanDiskAvg ρ hρ0 hρ1 φ) f⟫_ℂ =
      ∫ w, φ w * (∫ z, ((symmBergmanKernel ρ z w : ℝ) : ℂ) * (f z * star (g z))
        ∂Complex.diskAreaMeasure) ∂Complex.diskAreaMeasure := by
  rw [Complex.DiskBergmanSpace.inner_bergmanToeplitz_apply]
  have houter :
      ∫ z, (bergmanDiskAvg ρ hρ0 hρ1 φ) z * f z * star (g z) ∂Complex.diskAreaMeasure =
      ∫ z, ∫ w, φ w * ((symmBergmanKernel ρ z w : ℝ) : ℂ) * (f z * star (g z))
        ∂Complex.diskAreaMeasure ∂Complex.diskAreaMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [bergmanDiskAvg_coeFn_ae ρ hρ0 hρ1 φ,
      Complex.ae_mem_ball_diskAreaMeasure] with z havg hz
    rw [havg, bergmanDiskAvgFun_apply_of_mem ρ φ hz,
      ← integral_indicator (measurableSet_bergmanPseudoDisk z ρ), mul_assoc,
      ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    by_cases hw : w ∈ bergmanPseudoDisk z ρ
    · rw [indicator_of_mem hw, symmBergmanKernel_apply_of_mem ρ hw, Complex.ofReal_inv]; ring
    · rw [indicator_of_notMem hw, symmBergmanKernel_apply_of_notMem ρ hw, Complex.ofReal_zero]; ring
  rw [houter]
  let H : ℂ × ℂ → ℂ := fun p ↦
    φ p.2 * ((symmBergmanKernel ρ p.1 p.2 : ℝ) : ℂ) * (f p.1 * star (g p.1))
  have hK_sm := aestronglyMeasurable_symmBergmanKernel_prod hρ0 hρ1
  have hf2 : MemLp f 2 Complex.diskAreaMeasure := by simpa using f.memLp
  have hg2 : MemLp g 2 Complex.diskAreaMeasure := by simpa using g.memLp
  have hH_meas : AEStronglyMeasurable H (Complex.diskAreaMeasure.prod Complex.diskAreaMeasure) := by
    have h1 := (Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := Complex.diskAreaMeasure))
    have h2 := Complex.continuous_ofReal.comp_aestronglyMeasurable hK_sm
    have h3 := (hf2.aestronglyMeasurable.mul
      hg2.aestronglyMeasurable.star).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := Complex.diskAreaMeasure)
        (ν := Complex.diskAreaMeasure))
    exact (h1.mul h2).mul h3
  have hfg_int : Integrable (fun z ↦ ‖f z‖ * ‖g z‖) Complex.diskAreaMeasure := by
    simpa [norm_mul] using (hf2.integrable_mul hg2).norm
  have hH_fin : HasFiniteIntegral H (Complex.diskAreaMeasure.prod Complex.diskAreaMeasure) := by
    rw [HasFiniteIntegral, lintegral_prod _ hH_meas.eNorm]
    have hinner : ∀ z ∈ ball (0 : ℂ) 1,
        ∫⁻ w, ‖H (z, w)‖ₑ ∂Complex.diskAreaMeasure ≤
          ENNReal.ofReal (‖φ‖ * (‖f z‖ * ‖g z‖)) := by
      intro z hz
      have hdom : ∀ᵐ w ∂Complex.diskAreaMeasure,
          ‖H (z, w)‖ₑ ≤
            ENNReal.ofReal (‖φ‖ * (‖f z‖ * ‖g z‖) * symmBergmanKernel ρ z w) := by
        filter_upwards [Lp.ae_norm_le_norm_top φ] with w hφw
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [H]
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (symmBergmanKernel_nonneg ρ z w), norm_mul, norm_star]
        have hstep : ‖φ w‖ * symmBergmanKernel ρ z w * (‖f z‖ * ‖g z‖) ≤
            ‖φ‖ * symmBergmanKernel ρ z w * (‖f z‖ * ‖g z‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hφw (symmBergmanKernel_nonneg ρ z w)) (by positivity)
        linarith [show ‖φ‖ * symmBergmanKernel ρ z w * (‖f z‖ * ‖g z‖) =
          ‖φ‖ * (‖f z‖ * ‖g z‖) * symmBergmanKernel ρ z w by ring]
      have hint_w : Integrable (fun w ↦ symmBergmanKernel ρ z w) Complex.diskAreaMeasure := by
        simp_rw [symmBergmanKernel_def]
        exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
          (measurableSet_bergmanPseudoDisk z ρ)
      calc ∫⁻ w, ‖H (z, w)‖ₑ ∂Complex.diskAreaMeasure
          ≤ ∫⁻ w, ENNReal.ofReal (‖φ‖ * (‖f z‖ * ‖g z‖) * symmBergmanKernel ρ z w)
              ∂Complex.diskAreaMeasure := lintegral_mono_ae hdom
        _ = ENNReal.ofReal (∫ w, ‖φ‖ * (‖f z‖ * ‖g z‖) * symmBergmanKernel ρ z w
              ∂Complex.diskAreaMeasure) :=
            (ofReal_integral_eq_lintegral_ofReal (hint_w.const_mul _)
              (Eventually.of_forall fun w ↦
                mul_nonneg (by positivity) (symmBergmanKernel_nonneg ρ z w))).symm
        _ = ENNReal.ofReal (‖φ‖ * (‖f z‖ * ‖g z‖)) := by
            rw [integral_const_mul, integral_symmBergmanKernel hz hρ0 hρ1, mul_one]
    calc ∫⁻ z, ∫⁻ w, ‖H (z, w)‖ₑ ∂Complex.diskAreaMeasure ∂Complex.diskAreaMeasure
        ≤ ∫⁻ z, ENNReal.ofReal (‖φ‖ * (‖f z‖ * ‖g z‖)) ∂Complex.diskAreaMeasure :=
          lintegral_mono_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ hinner z hz)
      _ = ∫⁻ z, ‖‖φ‖ * (‖f z‖ * ‖g z‖)‖ₑ ∂Complex.diskAreaMeasure :=
          lintegral_congr fun z ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      _ < ⊤ := (hfg_int.const_mul ‖φ‖).hasFiniteIntegral
  rw [MeasureTheory.integral_integral_swap (f := fun z w ↦ H (z, w)) ⟨hH_meas, hH_fin⟩]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [H]; ring

private lemma memLp_localBergmanMean (u : Complex.DiskBergmanSpace 2) :
    MemLp (localBergmanMean u) 2 Complex.diskAreaMeasure := by
  have hu_int := (integrable_localBergmanMeanSq_aux u).1
  have hdef : localBergmanMean u = fun w ↦ Real.sqrt (localBergmanMeanSq u w) :=
    funext (localBergmanMean_def u)
  rw [hdef, memLp_two_iff_integrable_sq_norm
    (Real.continuous_sqrt.comp_aestronglyMeasurable hu_int.aestronglyMeasurable)]
  simpa [Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (localBergmanMeanSq_nonneg u _)] using hu_int

private lemma integrable_localBergmanMean_mul (f g : Complex.DiskBergmanSpace 2) :
    Integrable (fun w ↦ localBergmanMean f w * localBergmanMean g w) Complex.diskAreaMeasure :=
  (memLp_localBergmanMean f).integrable_mul (memLp_localBergmanMean g)

private lemma integral_localBergmanMean_mul_le (f g : Complex.DiskBergmanSpace 2) :
    ∫ w, localBergmanMean f w * localBergmanMean g w ∂Complex.diskAreaMeasure ≤
      (9 / 16 : ℝ) * ‖f‖ * ‖g‖ := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_localBergmanMean f) (memLp_localBergmanMean g)
  simp_rw [sq_localBergmanMean] at hcs
  have hprod_le :
      (∫ w, localBergmanMeanSq f w ∂Complex.diskAreaMeasure) *
        (∫ w, localBergmanMeanSq g w ∂Complex.diskAreaMeasure) ≤
      ((9 / 16 : ℝ) * ‖f‖ * ‖g‖) ^ 2 := by
    calc (∫ w, localBergmanMeanSq f w ∂Complex.diskAreaMeasure) *
            (∫ w, localBergmanMeanSq g w ∂Complex.diskAreaMeasure)
        ≤ ((9 / 16 : ℝ) * ‖f‖ ^ 2) * ((9 / 16 : ℝ) * ‖g‖ ^ 2) :=
          mul_le_mul (integral_localBergmanMeanSq_le f) (integral_localBergmanMeanSq_le g)
            (integral_nonneg fun w ↦ localBergmanMeanSq_nonneg g w) (by positivity)
      _ = ((9 / 16 : ℝ) * ‖f‖ * ‖g‖) ^ 2 := by ring
  have hnonneg : 0 ≤ ∫ w, localBergmanMean f w * localBergmanMean g w ∂Complex.diskAreaMeasure :=
    integral_nonneg fun w ↦ mul_nonneg (localBergmanMean_nonneg f w) (localBergmanMean_nonneg g w)
  exact (sq_le_sq₀ hnonneg (by positivity)).mp (hcs.trans hprod_le)

/-- Lemma 3.3 (`\label{lem:approx}`, `\label{eq:normapprox}`): there is an absolute constant
`C > 0` such that `‖T_φ - T_{M_ρ φ}‖ ≤ C * ρ * ‖φ‖_∞` for all `φ ∈ L^∞(𝔻)` and all
`0 < ρ ≤ 1 / 32`. -/
theorem norm_bergmanToeplitz_sub_bergmanDiskAvg_le :
    ∃ C > (0 : ℝ), ∀ (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {ρ : ℝ} (hρ0 : 0 < ρ)
      (hρ1 : ρ ≤ 1 / 32),
      ‖Complex.DiskBergmanSpace.bergmanToeplitz φ -
        Complex.DiskBergmanSpace.bergmanToeplitz
          (bergmanDiskAvg ρ hρ0 (hρ1.trans_lt (by norm_num)) φ)‖ ≤ C * ρ * ‖φ‖ := by
  refine ⟨207941, by norm_num, fun φ {ρ} hρ0 hρ1 ↦ ?_⟩
  have hρ_lt : ρ < 1 := hρ1.trans_lt (by norm_num)
  let T : Complex.DiskBergmanSpace 2 →L[ℂ] Complex.DiskBergmanSpace 2 :=
    Complex.DiskBergmanSpace.bergmanToeplitz (bergmanDiskAvg ρ hρ0 hρ_lt φ) -
      Complex.DiskBergmanSpace.bergmanToeplitz φ
  rw [norm_sub_rev]
  change ‖T‖ ≤ 207941 * ρ * ‖φ‖
  refine ContinuousLinearMap.opNorm_le_bound T (by positivity) fun f ↦ ?_
  have hform : ∀ g : Complex.DiskBergmanSpace 2,
      ‖⟪g, T f⟫_ℂ‖ ≤ 207941 * ρ * ‖φ‖ * ‖f‖ * ‖g‖ := by
    intro g
    have hf2 : MemLp f 2 Complex.diskAreaMeasure := by simpa using f.memLp
    have hg2 : MemLp g 2 Complex.diskAreaMeasure := by simpa using g.memLp
    have hfg_meas : AEStronglyMeasurable (fun z ↦ f z * star (g z)) Complex.diskAreaMeasure :=
      hf2.aestronglyMeasurable.mul hg2.aestronglyMeasurable.star
    have hfg_int : Integrable (fun w ↦ ‖f w‖ * ‖g w‖) Complex.diskAreaMeasure := by
      simpa [norm_mul] using (hf2.integrable_mul hg2).norm
    have hK_sm := aestronglyMeasurable_symmBergmanKernel_prod hρ0 hρ_lt
    have hprod_sm : AEStronglyMeasurable
        (fun p : ℂ × ℂ ↦ ((symmBergmanKernel ρ p.1 p.2 : ℝ) : ℂ) * (f p.1 * star (g p.1)))
        (Complex.diskAreaMeasure.prod Complex.diskAreaMeasure) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hK_sm).mul
        (hfg_meas.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst (μ := Complex.diskAreaMeasure)
            (ν := Complex.diskAreaMeasure)))
    have hsm_inner : AEStronglyMeasurable
        (fun w ↦ ∫ z, ((symmBergmanKernel ρ z w : ℝ) : ℂ) * (f z * star (g z))
          ∂Complex.diskAreaMeasure) Complex.diskAreaMeasure :=
      hprod_sm.prod_swap.integral_prod_right'
    have h_inner_aux : ∀ w ∈ ball (0 : ℂ) 1,
        Integrable (fun z ↦ ((symmBergmanKernel ρ z w : ℝ) : ℂ) * (f z * star (g z)))
          Complex.diskAreaMeasure ∧
        ‖∫ z, ((symmBergmanKernel ρ z w : ℝ) : ℂ) * (f z * star (g z))
          ∂Complex.diskAreaMeasure‖ ≤
        2 * (304 ^ 2 * (localBergmanMean f w * localBergmanMean g w)) := by
      intro w hw
      refine integrable_and_norm_integral_symmBergmanKernel_mul_le hρ0 hρ1 hw hfg_meas
        (mul_nonneg (by norm_num)
          (mul_nonneg (localBergmanMean_nonneg f w) (localBergmanMean_nonneg g w)))
        fun z _ hzw ↦ ?_
      have hf_pt := norm_add_norm_le_localBergmanMean f hρ0 hρ1 hw hzw
      have hg_pt := norm_add_norm_le_localBergmanMean g hρ0 hρ1 hw hzw
      have hfz_le : ‖f z‖ ≤ 304 * localBergmanMean f w := by linarith [norm_nonneg (f w)]
      have hgz_le : ‖g z‖ ≤ 304 * localBergmanMean g w := by linarith [norm_nonneg (g w)]
      rw [norm_mul, norm_star]
      nlinarith [norm_nonneg (f z), norm_nonneg (g z)]
    have h_int1 : Integrable (fun w ↦ φ w * (∫ z, ((symmBergmanKernel ρ z w : ℝ) : ℂ) *
        (f z * star (g z)) ∂Complex.diskAreaMeasure)) Complex.diskAreaMeasure := by
      refine Integrable.mono'
        ((integrable_localBergmanMean_mul f g).const_mul (2 * 304 ^ 2 * ‖φ‖))
        ((Lp.aestronglyMeasurable φ).mul hsm_inner) ?_
      filter_upwards [Lp.ae_norm_le_norm_top φ, Complex.ae_mem_ball_diskAreaMeasure] with w hφw hw
      rw [norm_mul]
      have h1 := mul_le_mul hφw (h_inner_aux w hw).2 (norm_nonneg _) (norm_nonneg φ)
      linarith [show ‖φ‖ * (2 * (304 ^ 2 * (localBergmanMean f w * localBergmanMean g w))) =
        2 * 304 ^ 2 * ‖φ‖ * (localBergmanMean f w * localBergmanMean g w) by ring]
    have h_int2 : Integrable (fun w ↦ φ w * (f w * star (g w))) Complex.diskAreaMeasure := by
      refine Integrable.mono' (hfg_int.const_mul ‖φ‖) ((Lp.aestronglyMeasurable φ).mul hfg_meas) ?_
      filter_upwards [Lp.ae_norm_le_norm_top φ] with w hφw
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right hφw (by positivity)
    have hinner_diff : ⟪g, T f⟫_ℂ =
        ∫ w, φ w * ((∫ z, ((symmBergmanKernel ρ z w : ℝ) : ℂ) * (f z * star (g z))
          ∂Complex.diskAreaMeasure) - f w * star (g w)) ∂Complex.diskAreaMeasure := by
      dsimp only [T]
      rw [sub_apply, inner_sub_right, inner_bergmanToeplitz_bergmanDiskAvg_eq φ hρ0 hρ_lt f g,
        Complex.DiskBergmanSpace.inner_bergmanToeplitz_apply,
        show (∫ z, φ z * f z * star (g z) ∂Complex.diskAreaMeasure) =
          ∫ w, φ w * (f w * star (g w)) ∂Complex.diskAreaMeasure from
          integral_congr_ae (Eventually.of_forall fun w ↦ by ring),
        ← integral_sub h_int1 h_int2]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only; ring
    rw [hinner_diff]
    have hdom_w : ∀ᵐ w ∂Complex.diskAreaMeasure,
        ‖φ w * ((∫ z, ((symmBergmanKernel ρ z w : ℝ) : ℂ) * (f z * star (g z))
          ∂Complex.diskAreaMeasure) - f w * star (g w))‖ ≤
        4 * 304 ^ 2 * ρ * ‖φ‖ * (localBergmanMean f w * localBergmanMean g w) +
          5 * ρ * ‖φ‖ * (‖f w‖ * ‖g w‖) := by
      filter_upwards [Lp.ae_norm_le_norm_top φ, Complex.ae_mem_ball_diskAreaMeasure] with w hφw hw
      have hKw := integrable_symmBergmanKernel_left hρ0 hρ_lt hw
      have hnn_B : 0 ≤ localBergmanMean f w * localBergmanMean g w :=
        mul_nonneg (localBergmanMean_nonneg f w) (localBergmanMean_nonneg g w)
      have hdecomp :
          (∫ z, ((symmBergmanKernel ρ z w : ℝ) : ℂ) * (f z * star (g z))
            ∂Complex.diskAreaMeasure) - f w * star (g w) =
          (∫ z, ((symmBergmanKernel ρ z w : ℝ) : ℂ) * (f z * star (g z) - f w * star (g w))
            ∂Complex.diskAreaMeasure) +
          ((bergmanMassFun ρ w - 1 : ℝ) : ℂ) * (f w * star (g w)) := by
        have hint_b : Integrable (fun z ↦ ((symmBergmanKernel ρ z w : ℝ) : ℂ) * (f w * star (g w)))
            Complex.diskAreaMeasure :=
          hKw.ofReal.mul_const (f w * star (g w))
        have hconst_int :
            ∫ z, ((symmBergmanKernel ρ z w : ℝ) : ℂ) * (f w * star (g w))
              ∂Complex.diskAreaMeasure =
            ((bergmanMassFun ρ w : ℝ) : ℂ) * (f w * star (g w)) := by
          rw [integral_mul_const]; congr 1; exact integral_ofReal
        have hsub_eq := integral_sub (h_inner_aux w hw).1 hint_b
        simp only [← mul_sub] at hsub_eq
        rw [hsub_eq, hconst_int, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      have hterm1 :
          ‖∫ z, ((symmBergmanKernel ρ z w : ℝ) : ℂ) * (f z * star (g z) - f w * star (g w))
            ∂Complex.diskAreaMeasure‖ ≤
          4 * 304 ^ 2 * ρ * (localBergmanMean f w * localBergmanMean g w) := by
        have haux := (integrable_and_norm_integral_symmBergmanKernel_mul_le hρ0 hρ1 hw
          (hfg_meas.sub (aestronglyMeasurable_const (b := f w * star (g w))))
          (mul_nonneg (mul_nonneg (by norm_num) hρ0.le) hnn_B)
          (M := 2 * 304 ^ 2 * ρ * (localBergmanMean f w * localBergmanMean g w))
          fun z _ hzw ↦ ?_).2
        · simp only [Pi.sub_apply] at haux; linarith
        · simp only [Pi.sub_apply]
          have hf_pt := norm_add_norm_le_localBergmanMean f hρ0 hρ1 hw hzw
          have hg_pt := norm_add_norm_le_localBergmanMean g hρ0 hρ1 hw hzw
          have hf_osc := norm_sub_le_mul_localBergmanMean f hρ0 hρ1 hw hzw
          have hg_osc := norm_sub_le_mul_localBergmanMean g hρ0 hρ1 hw hzw
          have hfw_le : ‖f w‖ ≤ 304 * localBergmanMean f w := by linarith [norm_nonneg (f z)]
          have hgz_le : ‖g z‖ ≤ 304 * localBergmanMean g w := by linarith [norm_nonneg (g w)]
          have hsplit : f z * star (g z) - f w * star (g w) =
              (f z - f w) * star (g z) + f w * star (g z - g w) := by rw [star_sub]; ring
          have htri1 : ‖f z * star (g z) - f w * star (g w)‖ ≤
              ‖f z - f w‖ * ‖g z‖ + ‖f w‖ * ‖g z - g w‖ := by
            rw [hsplit]
            exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_star, norm_mul, norm_star])
          nlinarith [norm_nonneg (f z - f w), norm_nonneg (g z - g w),
            norm_nonneg (f w), norm_nonneg (g z)]
      have hterm2 :
          ‖((bergmanMassFun ρ w - 1 : ℝ) : ℂ) * (f w * star (g w))‖ ≤
          5 * ρ * (‖f w‖ * ‖g w‖) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_right (abs_bergmanMassFun_sub_one_le hw hρ0 hρ1) (by positivity)
      rw [norm_mul, hdecomp]
      have htri : ‖(∫ z, ((symmBergmanKernel ρ z w : ℝ) : ℂ) * (f z * star (g z) - f w * star (g w))
          ∂Complex.diskAreaMeasure) + ((bergmanMassFun ρ w - 1 : ℝ) : ℂ) * (f w * star (g w))‖ ≤
          4 * 304 ^ 2 * ρ * (localBergmanMean f w * localBergmanMean g w) +
            5 * ρ * (‖f w‖ * ‖g w‖) :=
        (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
      have hmul := mul_le_mul hφw htri (norm_nonneg _) (norm_nonneg φ)
      linarith [show ‖φ‖ * (4 * 304 ^ 2 * ρ * (localBergmanMean f w * localBergmanMean g w) +
          5 * ρ * (‖f w‖ * ‖g w‖)) =
        4 * 304 ^ 2 * ρ * ‖φ‖ * (localBergmanMean f w * localBergmanMean g w) +
          5 * ρ * ‖φ‖ * (‖f w‖ * ‖g w‖) by ring]
    have hcs_fg : ∫ w, ‖f w‖ * ‖g w‖ ∂Complex.diskAreaMeasure ≤ ‖f‖ * ‖g‖ := by
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf2.norm hg2.norm
      have hf_sq : ∫ w, ‖f w‖ ^ 2 ∂Complex.diskAreaMeasure = ‖f‖ ^ 2 := by
        have h := f.norm_rpow_eq_integral; norm_cast at h; exact h.symm
      have hg_sq : ∫ w, ‖g w‖ ^ 2 ∂Complex.diskAreaMeasure = ‖g‖ ^ 2 := by
        have h := g.norm_rpow_eq_integral; norm_cast at h; exact h.symm
      rw [hf_sq, hg_sq] at hcs
      exact (sq_le_sq₀ (integral_nonneg fun w ↦ by positivity) (by positivity)).mp
        (hcs.trans_eq (by ring))
    have hint_dom_w : Integrable
        (fun w ↦ 4 * 304 ^ 2 * ρ * ‖φ‖ * (localBergmanMean f w * localBergmanMean g w) +
          5 * ρ * ‖φ‖ * (‖f w‖ * ‖g w‖)) Complex.diskAreaMeasure :=
      ((integrable_localBergmanMean_mul f g).const_mul _).add (hfg_int.const_mul _)
    have hfinal := norm_integral_le_of_norm_le hint_dom_w hdom_w
    rw [integral_add ((integrable_localBergmanMean_mul f g).const_mul _) (hfg_int.const_mul _),
      integral_const_mul, integral_const_mul] at hfinal
    have hb1 := mul_le_mul_of_nonneg_left (integral_localBergmanMean_mul_le f g)
      (by positivity : 0 ≤ 4 * 304 ^ 2 * ρ * ‖φ‖)
    have hb2 := mul_le_mul_of_nonneg_left hcs_fg (by positivity : 0 ≤ 5 * ρ * ‖φ‖)
    linarith [show 4 * 304 ^ 2 * ρ * ‖φ‖ * ((9 / 16 : ℝ) * ‖f‖ * ‖g‖) +
      5 * ρ * ‖φ‖ * (‖f‖ * ‖g‖) = 207941 * ρ * ‖φ‖ * ‖f‖ * ‖g‖ by ring]
  by_cases hTf : T f = 0
  · rw [hTf, norm_zero]; positivity
  · have hpos : 0 < ‖T f‖ := norm_pos_iff.mpr hTf
    have hsq : ‖T f‖ ^ 2 ≤ (207941 * ρ * ‖φ‖ * ‖f‖) * ‖T f‖ := by
      calc ‖T f‖ ^ 2 = (⟪T f, T f⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) (T f)).symm
        _ ≤ ‖⟪T f, T f⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ 207941 * ρ * ‖φ‖ * ‖f‖ * ‖T f‖ := hform (T f)
    nlinarith

end ToeplitzApproximation

/-! ### 4. Boundary-Vanishing Compactness (`\label{lem:vanishing}`) and Theorem 1.1
`(ii) ⇒ (iii) ⇒ (i)` -/

section VanishingCompactness

/-- Lemma 3.4 (`\label{lem:vanishing}`): if `ψ ∈ L^∞(𝔻)` vanishes essentially as `|z| → 1⁻`,
then `T_ψ` is compact on `A²(𝔻)`. -/
theorem isCompactOperator_bergmanToeplitz_of_vanishing
    {ψ : Lp ℂ ∞ Complex.diskAreaMeasure}
    (hψ : ∀ ε > 0, ∃ R < 1, ∀ᵐ z ∂Complex.diskAreaMeasure, R < ‖z‖ → ‖ψ z‖ ≤ ε) :
    IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz ψ) :=
  Complex.DiskBergmanSpace.isCompactOperator_bergmanToeplitz_of_tendsto_essSup_zero hψ

/-- Implication `(ii) ⇒ (iii)` of Theorem 1.1: if Bergman metric disk averages vanish at the
boundary for every fixed radius `r > 0`, then they vanish along the explicit sequence
`r j = 1 / (j + 1) → 0⁺`. -/
theorem exists_seq_tendsto_bergmanMetricAvgFun_zero (φ : Lp ℂ ∞ Complex.diskAreaMeasure)
    (h : ∀ r > 0, Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r φ a)
      diskUnitBoundaryFilter (𝓝 0)) :
    ∃ r : ℕ → ℝ, (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ j, Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun (r j) φ a)
        diskUnitBoundaryFilter (𝓝 0) :=
  ⟨fun j : ℕ ↦ 1 / ((j : ℝ) + 1), fun j ↦ by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat, fun j ↦ h (1 / ((j : ℝ) + 1)) (by positivity)⟩

/-- Implication `(iii) ⇒ (i)` of Theorem 1.1: if there exists a sequence `r : ℕ → ℝ` with
`∀ j, 0 < r j` and `Tendsto r atTop (𝓝 0)` such that for every `j`,
`Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun (r j) φ a) diskUnitBoundaryFilter (𝓝 0)`,
then `IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ)`. -/
theorem isCompactOperator_bergmanToeplitz_of_exists_seq_vanishing
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {r : ℕ → ℝ} (hr_pos : ∀ j, 0 < r j)
    (hr_tendsto : Tendsto r atTop (𝓝 0))
    (hvanish : ∀ j, Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun (r j) φ a)
      diskUnitBoundaryFilter (𝓝 0)) :
    IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ) := by
  let ρ : ℕ → ℝ := fun j ↦ Real.tanh (r j)
  have hρ0 : ∀ j, 0 < ρ j := fun j ↦ by
    dsimp only [ρ]
    rw [Real.tanh_eq]
    have hlt : Real.exp (-r j) < Real.exp (r j) := Real.exp_lt_exp.mpr (by linarith [hr_pos j])
    exact div_pos (sub_pos.mpr hlt) (by positivity)
  have hρ1 : ∀ j, ρ j < 1 := fun j ↦ Real.tanh_lt_one (r j)
  have hρ_tendsto : Tendsto ρ atTop (𝓝 0) := by
    have hcont : Continuous Real.tanh := by
      have heq : Real.tanh = fun x : ℝ ↦
          (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) :=
        funext Real.tanh_eq
      rw [heq]
      exact (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).div₀
        (Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg))
        fun x ↦ by positivity
    have hcomp := (hcont.tendsto 0).comp hr_tendsto
    rw [Real.tanh_zero] at hcomp
    exact hcomp
  let ψ : ℕ → Lp ℂ ∞ Complex.diskAreaMeasure := fun j ↦ bergmanDiskAvg (ρ j) (hρ0 j) (hρ1 j) φ
  have hψ_compact : ∀ j, IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz (ψ j)) := by
    intro j
    refine isCompactOperator_bergmanToeplitz_of_vanishing fun ε hε ↦ ?_
    obtain ⟨R, hR, hRa⟩ :=
      (tendsto_diskUnitBoundaryFilter_iff.mp (hvanish j)) (ε / 2) (half_pos hε)
    refine ⟨R, hR.2, ?_⟩
    filter_upwards [bergmanDiskAvg_coeFn_ae (ρ j) (hρ0 j) (hρ1 j) φ,
      Complex.ae_mem_ball_diskAreaMeasure] with z hz_avg hz_ball hzR
    have h_eq : (ψ j) z = bergmanMetricAvgFun (r j) φ (⟨z, hz_ball⟩ : ball (0 : ℂ) 1) := by
      rw [hz_avg, bergmanMetricAvgFun_eq_bergmanDiskAvgFun (r j) φ hz_ball]
    rw [h_eq]
    have hlt := hRa ⟨z, hz_ball⟩ hzR
    rw [dist_zero_right] at hlt
    exact hlt.le.trans (half_le_self hε.le)
  obtain ⟨C, hC0, happrox⟩ := norm_bergmanToeplitz_sub_bergmanDiskAvg_le
  have htendsto_op :
      Tendsto (fun j ↦ Complex.DiskBergmanSpace.bergmanToeplitz (ψ j)) atTop
        (𝓝 (Complex.DiskBergmanSpace.bergmanToeplitz φ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev_small : ∀ᶠ j in atTop, ρ j ≤ 1 / 32 :=
      hρ_tendsto.eventually (Iic_mem_nhds (by norm_num))
    have hev_bound : ∀ᶠ j in atTop, C * ρ j * ‖φ‖ < ε := by
      have hlim : Tendsto (fun j ↦ C * ρ j * ‖φ‖) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds.mul hρ_tendsto).mul tendsto_const_nhds)
      exact hlim.eventually (Iio_mem_nhds hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_small.and hev_bound)
    refine ⟨N, fun j hj ↦ ?_⟩
    obtain ⟨hρ_le, hbound⟩ := hN j hj
    rw [dist_comm, dist_eq_norm]
    exact (happrox φ (hρ0 j) hρ_le).trans_lt hbound
  have hclosed : IsClosed
      {T : Complex.DiskBergmanSpace 2 →L[ℂ] Complex.DiskBergmanSpace 2 | IsCompactOperator T} :=
    isClosed_setOfPred_isCompactOperator
  exact hclosed.mem_of_tendsto htendsto_op (Eventually.of_forall hψ_compact)

/-- Combined implication `(ii) ⇒ (i)` of Theorem 1.1: if Bergman metric disk averages vanish at
the boundary for every fixed radius `r > 0`, then `T_φ` is compact on `A²(𝔻)`. -/
theorem isCompactOperator_bergmanToeplitz_of_forall_radius_vanishing
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure)
    (h : ∀ r > 0, Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r φ a)
      diskUnitBoundaryFilter (𝓝 0)) :
    IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ) := by
  obtain ⟨r, hr_pos, hr_tendsto, hvanish⟩ := exists_seq_tendsto_bergmanMetricAvgFun_zero φ h
  exact isCompactOperator_bergmanToeplitz_of_exists_seq_vanishing φ hr_pos hr_tendsto hvanish

end VanishingCompactness

end Papers.arxiv_2609_24614
