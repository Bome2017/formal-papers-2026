module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, Vitaly Volpert,
   "Solvability of a class of integro-differential equations with Laplace and bi-Laplace
   operators", arXiv:2603.07804, https://arxiv.org/abs/2603.07804v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_07804/README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Spherical Estimates, Radius Optimization, and Nemytskii Calculus

This module formalizes the radial Fourier-resolvent estimates, the elementary radius optimization
lemma, the $C^2(I)$ nonlinearity framework, and the fundamental-theorem-of-calculus Nemytskii
bounds from Vitali Vougalter and Vitaly Volpert,
*"Solvability of a class of integro-differential equations with Laplace and bi-Laplace operators"*
(`arXiv:2603.07804v1`), proved under standard Lean axioms.

## Main declarations

* `unitSphereMeasure`, `unitSphereMeasure_pos`, `integral_ball_inv_norm_rpow_four`,
  `fourier_resolvent_split_bound`: spherical surface area $|S^d|$, polar-coordinate evaluation of
  $\int_{|p| < R} |p|^{-4}\,\mathrm{d}p$, and the low/high-frequency Fourier resolvent split
  bound.
* `radialOptFn`, `radialOptRadius`, `radialOptRadius_pos`, `radialOptFn_min_val`,
  `radialOptFn_ge_min`: exact minimization of $\varphi(R) = \alpha R^{d-4} + R^{-4}$ on
  $(0, \infty)$ at $R^* = (4 / (\alpha (d - 4)))^{1/d}$ (`Lemma 1.4`).
* `targetInterval`, `supNormOn`, `c2IntervalNorm`, `IsAdmissibleNonlinearity`: the target
  interval $I = [-R, R]$, the $C^2(I)$ norm, the ball $D_M$, and the admissibility conditions on
  the nonlinearity $g$ (`Assumption 1.2`).
* Pointwise and $L^1$/$L^2$ Nemytskii composition estimates, together with
  `erratum_lines_701_702_counterexample` exhibiting the sign
  cancellation at lines 701–702 of `valnbi.tex` and the sharp symmetric bound via $|a| + |b|$.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform InnerProductSpace

namespace Papers.arxiv_2603_07804

/-! ### 1. Unit sphere measure `|S^d|` and radial `‖p‖^{-4}` integrals -/

/-- Surface area $|S^d|$ of the unit sphere in $\mathbb{R}^d$, defined as the total mass of
`volume.toSphere` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def unitSphereMeasure (d : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ

/-- Definitional unfolding of `unitSphereMeasure`. -/
theorem unitSphereMeasure_def (d : ℕ) :
    unitSphereMeasure d =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ :=
  rfl

/-- In every dimension $d \ge 1$, the unit sphere measure $|S^d|$ is strictly positive. -/
theorem unitSphereMeasure_pos {d : ℕ} (hd : 1 ≤ d) : 0 < unitSphereMeasure d := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
      MeasureTheory.measure_ball_lt_top.ne
  have hpolar := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
    (E := EuclideanSpace ℝ (Fin d)) (μ := volume) (R := 1)
  rw [finrank_euclideanSpace_fin, ← unitSphereMeasure_def] at hpolar
  have hrad_nonneg : 0 ≤ ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (d - 1) :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦ pow_nonneg hs.1.le _
  exact pos_of_mul_pos_right (hpolar.symm ▸ hball_pos) hrad_nonneg

/-- Evaluation of $\int_{|p| < R} \|p\|^{-4}\,\mathrm{d}p = |S^d| R^{d-4}/(d-4)$ in dimension
$d \ge 5$ for $R > 0$. -/
theorem integral_ball_inv_norm_rpow_four {d : ℕ} (hd : 5 ≤ d) {R : ℝ} (hR : 0 < R) :
    ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖p‖ ^ (-4 : ℝ) =
      unitSphereMeasure d * R ^ ((d : ℝ) - 4) / ((d : ℝ) - 4) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hd_real : (5 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hexp_gt : (-1 : ℝ) < (d : ℝ) - 5 := by linarith
  have hrad_eq : ∀ s ∈ Set.Ioo (0 : ℝ) R,
      s ^ (d - 1) * s ^ (-4 : ℝ) = s ^ ((d : ℝ) - 5) := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    rw [← Real.rpow_natCast s (d - 1), ← Real.rpow_add hs_pos,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    congr 1
    ring
  have hint_Ioo : IntegrableOn (fun s : ℝ ↦ s ^ (d - 1) • s ^ (-4 : ℝ)) (Set.Ioo 0 R) := by
    have h1 : IntervalIntegrable (fun s : ℝ ↦ s ^ ((d : ℝ) - 5)) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' hexp_gt
    have h2 : IntegrableOn (fun s : ℝ ↦ s ^ ((d : ℝ) - 5)) (Set.Ioo 0 R) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mp h1
    refine h2.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    rw [smul_eq_mul, hrad_eq s hs]
  have hint_ball : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖p‖ ^ (-4 : ℝ))
      (Metric.ball 0 R) volume := by
    have h := (TauCeti.integrableOn_fun_norm_sub_addHaar
      (E := EuclideanSpace ℝ (Fin d)) (μ := volume) (f := fun y : ℝ ↦ y ^ (-4 : ℝ))
      (c := 0) (r := R)).mpr (by simpa [finrank_euclideanSpace_fin] using hint_Ioo)
    simpa only [sub_zero] using h
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball, finrank_euclideanSpace_fin]
  have hinner : ∀ s ∈ Set.Ioo (0 : ℝ) R,
      s ^ (d - 1) • ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖s • (θ : EuclideanSpace ℝ (Fin d))‖ ^ (-4 : ℝ) ∂volume.toSphere =
      unitSphereMeasure d * s ^ ((d : ℝ) - 5) := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    have hconst : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖s • (θ : EuclideanSpace ℝ (Fin d))‖ ^ (-4 : ℝ) = s ^ (-4 : ℝ) := by
      intro θ
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs_pos.le]
    simp_rw [hconst]
    rw [integral_const, smul_eq_mul, smul_eq_mul, ← unitSphereMeasure_def,
      ← mul_assoc, mul_comm (s ^ (d - 1)), mul_assoc, hrad_eq s hs]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl hexp_gt)]
  have hexp4 : (d : ℝ) - 5 + 1 = (d : ℝ) - 4 := by ring
  rw [hexp4, Real.zero_rpow (by linarith), sub_zero, mul_div_assoc]

/-- Pointwise $L^\infty$ bound for the angular-frequency Bochner–Fourier transform of a real
integrable function on $\mathbb{R}^d$. -/
theorem norm_bochnerFourier_ofReal_le {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume)
    (p : EuclideanSpace ℝ (Fin d)) :
    ‖MeasureTheory.bochnerFourier (fun x ↦ (f x : ℂ)) p‖ ≤
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ x, |f x| := by
  rw [MeasureTheory.bochnerFourier_apply, finrank_euclideanSpace_fin, norm_smul]
  have hpi_pos : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [Real.norm_of_nonneg hpi_pos.le]
  gcongr
  refine (norm_integral_le_of_norm_le hf.abs (.of_forall fun x ↦ ?_))
  rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp : ‖Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hexp, one_mul]

private theorem continuous_bochnerFourier_ofReal {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    Continuous (MeasureTheory.bochnerFourier (fun x ↦ (f x : ℂ))) := by
  have hcont_int : Continuous fun p : EuclideanSpace ℝ (Fin d) ↦
      ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ) := by
    refine continuous_of_dominated (bound := fun x ↦ |f x|)
      (fun p ↦ ?_) (fun p ↦ .of_forall fun x ↦ ?_) hf.abs (.of_forall fun x ↦ ?_)
    · have hcont_exp : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) := by fun_prop
      exact hcont_exp.aestronglyMeasurable.smul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    · rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp : ‖Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
        rw [Complex.norm_exp]
        simp
      rw [hexp, one_mul]
    · fun_prop
  have hsmul : Continuous fun p : EuclideanSpace ℝ (Fin d) ↦
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
        ∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ) :=
    hcont_int.const_smul ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ)
  convert hsmul using 1
  ext p
  rw [MeasureTheory.bochnerFourier_apply, finrank_euclideanSpace_fin]

private theorem rpow_neg_half_sq {d : ℕ} :
    ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [← Real.rpow_natCast ((2 * Real.pi) ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hpi]
  congr 1
  push_cast
  ring

private theorem norm_pow_four_le_denom {E : Type*} [SeminormedAddCommGroup E] (p : E) :
    ‖p‖ ^ 4 ≤ (‖p‖ ^ 2 + ‖p‖ ^ 4) ^ 2 := by
  have h1 : 0 ≤ ‖p‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖p‖ ^ 4 := pow_nonneg (norm_nonneg _) 4
  nlinarith [sq_nonneg (‖p‖ ^ 2)]

/-- Frequency-splitting Fourier resolvent bound: splitting $\mathbb{R}^d$ into $\{|p| < R\}$ and
$\{|p| \ge R\}$ bounds $(2\pi)^d \int_{\mathbb{R}^d}
\frac{|\widehat{\mathcal{K}}(p)|^2 |\widehat{G}(p)|^2}{(|p|^2 + |p|^4)^2}\,\mathrm{d}p$ in terms of
$\|\mathcal{K}\|_{L^1}$, $\|G\|_{L^1}$, $\|G\|_{L^2}$, $|S^d|$, and $R > 0$. -/
theorem fourier_resolvent_split_bound {d : ℕ} (hd : 5 ≤ d) {R : ℝ} (hR : 0 < R)
    {K G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Integrable K volume) (hG : Integrable G volume) (hG₂ : MemLp G 2 volume) :
    let Khat := MeasureTheory.bochnerFourier (fun x ↦ (K x : ℂ))
    let Ghat := MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ))
    (2 * Real.pi) ^ (d : ℝ) *
        ∫ p : EuclideanSpace ℝ (Fin d),
          (‖Khat p‖ ^ 2 * ‖Ghat p‖ ^ 2) / (‖p‖ ^ 2 + ‖p‖ ^ 4) ^ 2 ≤
      (∫ x, |K x|) ^ 2 *
        (unitSphereMeasure d * (∫ x, |G x|) ^ 2 * R ^ ((d : ℝ) - 4) /
            ((2 * Real.pi) ^ (d : ℝ) * ((d : ℝ) - 4)) +
          (∫ x, G x ^ 2) / R ^ 4) := by
  dsimp only
  let Khat := MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin d) ↦ (K x : ℂ))
  let Ghat := MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin d) ↦ (G x : ℂ))
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ (‖Khat p‖ ^ 2 * ‖Ghat p‖ ^ 2) / (‖p‖ ^ 2 + ‖p‖ ^ 4) ^ 2
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hd_real : (5 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hK_sq : ∀ p : EuclideanSpace ℝ (Fin d),
      ‖Khat p‖ ^ 2 ≤ (2 * Real.pi) ^ (-(d : ℝ)) * (∫ x, |K x|) ^ 2 := by
    intro p
    have h1 := norm_bochnerFourier_ofReal_le hK p
    have h2 : ‖Khat p‖ ^ 2 ≤ ((2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ x, |K x|) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hpi_pos.le _)
          (integral_nonneg fun x ↦ abs_nonneg _))]; exact h1)
    rwa [mul_pow, rpow_neg_half_sq] at h2
  have hG_sq : ∀ p : EuclideanSpace ℝ (Fin d),
      ‖Ghat p‖ ^ 2 ≤ (2 * Real.pi) ^ (-(d : ℝ)) * (∫ x, |G x|) ^ 2 := by
    intro p
    have h1 := norm_bochnerFourier_ofReal_le hG p
    have h2 : ‖Ghat p‖ ^ 2 ≤ ((2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ x, |G x|) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hpi_pos.le _)
          (integral_nonneg fun x ↦ abs_nonneg _))]; exact h1)
    rwa [mul_pow, rpow_neg_half_sq] at h2
  have hΦ_meas : AEStronglyMeasurable Φ volume := by
    have hc1 : Continuous Khat := continuous_bochnerFourier_ofReal hK
    have hc2 : Continuous Ghat := continuous_bochnerFourier_ofReal hG
    have hnum_cont : Continuous fun p : EuclideanSpace ℝ (Fin d) ↦
        ‖Khat p‖ ^ 2 * ‖Ghat p‖ ^ 2 := by fun_prop
    have hden_cont : Continuous fun p : EuclideanSpace ℝ (Fin d) ↦
        (‖p‖ ^ 2 + ‖p‖ ^ 4) ^ 2 := by fun_prop
    exact (hnum_cont.aemeasurable.div hden_cont.aemeasurable).aestronglyMeasurable
  set C_ball : ℝ :=
    ((2 * Real.pi) ^ (-(d : ℝ)) * (∫ x, |K x|) ^ 2) *
      ((2 * Real.pi) ^ (-(d : ℝ)) * (∫ x, |G x|) ^ 2)
  have hC_ball_nonneg : 0 ≤ C_ball := by positivity
  have hΦ_ball_bound : ∀ p : EuclideanSpace ℝ (Fin d), p ≠ 0 → Φ p ≤ C_ball * ‖p‖ ^ (-4 : ℝ) := by
    intro p hp
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hp4_pos : 0 < ‖p‖ ^ 4 := pow_pos hp_pos 4
    have hden : ‖p‖ ^ 4 ≤ (‖p‖ ^ 2 + ‖p‖ ^ 4) ^ 2 := norm_pow_four_le_denom p
    have hnum : ‖Khat p‖ ^ 2 * ‖Ghat p‖ ^ 2 ≤ C_ball :=
      mul_le_mul (hK_sq p) (hG_sq p) (sq_nonneg _) (by positivity)
    have hdiv : (‖Khat p‖ ^ 2 * ‖Ghat p‖ ^ 2) / (‖p‖ ^ 2 + ‖p‖ ^ 4) ^ 2 ≤ C_ball / ‖p‖ ^ 4 :=
      div_le_div₀ (by positivity) hnum hp4_pos hden
    have hrpow4 : (‖p‖ ^ 4)⁻¹ = ‖p‖ ^ (-4 : ℝ) := by
      rw [← Real.rpow_natCast ‖p‖ 4, ← Real.rpow_neg hp_pos.le]
      norm_num
    rw [div_eq_mul_inv C_ball, hrpow4] at hdiv
    exact hdiv
  have hint_ball_rpow : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖p‖ ^ (-4 : ℝ))
      (Metric.ball 0 R) volume := by
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
    have hexp_gt : (-1 : ℝ) < (d : ℝ) - 5 := by linarith
    have h1 : IntegrableOn (fun s : ℝ ↦ s ^ ((d : ℝ) - 5)) (Set.Ioo 0 R) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mp
        (intervalIntegral.intervalIntegrable_rpow' hexp_gt)
    have h2 : IntegrableOn (fun s : ℝ ↦ s ^ (d - 1) • s ^ (-4 : ℝ)) (Set.Ioo 0 R) := by
      refine h1.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
      rw [smul_eq_mul, ← Real.rpow_natCast s (d - 1),
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, ← Real.rpow_add hs.1]
      ring_nf
    have h3 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖p - 0‖ ^ (-4 : ℝ))
        (Metric.ball 0 R) volume :=
      (TauCeti.integrableOn_fun_norm_sub_addHaar
        (E := EuclideanSpace ℝ (Fin d)) (μ := volume) (f := fun y : ℝ ↦ y ^ (-4 : ℝ))
        (c := 0) (r := R)).mpr (by simpa [finrank_euclideanSpace_fin] using h2)
    simpa only [sub_zero] using h3
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hΦ_int_ball : IntegrableOn Φ (Metric.ball 0 R) volume := by
    refine (hint_ball_rpow.const_mul C_ball).mono' hΦ_meas.restrict ?_
    have hnull : ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ ∈ ae volume :=
      compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))
    filter_upwards [ae_restrict_of_ae hnull] with p hp
    rw [Real.norm_of_nonneg (by positivity)]
    exact hΦ_ball_bound p hp
  have hGc_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (G x : ℂ)) volume := hG.ofReal
  have hGc_two : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ (G x : ℂ)) 2 volume := hG₂.ofReal
  have hGhat_sq_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖Ghat p‖ ^ 2) volume :=
    (hGc_int.memLp_bochnerFourier_two hGc_two).norm.integrable_sq
  set C_out : ℝ := ((2 * Real.pi) ^ (-(d : ℝ)) * (∫ x, |K x|) ^ 2) / R ^ 4
  have hΦ_out_bound : ∀ p ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
      Φ p ≤ C_out * ‖Ghat p‖ ^ 2 := by
    intro p hp
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hp
    have hR4_pos : 0 < R ^ 4 := pow_pos hR 4
    have hden : R ^ 4 ≤ (‖p‖ ^ 2 + ‖p‖ ^ 4) ^ 2 :=
      le_trans (pow_le_pow_left₀ hR.le hp 4) (norm_pow_four_le_denom p)
    have hnum : ‖Khat p‖ ^ 2 * ‖Ghat p‖ ^ 2 ≤
        ((2 * Real.pi) ^ (-(d : ℝ)) * (∫ x, |K x|) ^ 2) * ‖Ghat p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hK_sq p) (sq_nonneg _)
    calc Φ p ≤ (((2 * Real.pi) ^ (-(d : ℝ)) * (∫ x, |K x|) ^ 2) * ‖Ghat p‖ ^ 2) / R ^ 4 :=
          div_le_div₀ (by positivity) hnum hR4_pos hden
      _ = C_out * ‖Ghat p‖ ^ 2 := by ring
  have hΦ_int_compl : IntegrableOn Φ (Metric.ball 0 R)ᶜ volume := by
    refine (hGhat_sq_int.const_mul C_out).integrableOn.mono' hΦ_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with p hp
    rw [Real.norm_of_nonneg (by positivity)]
    exact hΦ_out_bound p hp
  have hPhi_int : Integrable Φ volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)]
    exact hΦ_int_ball.union hΦ_int_compl
  have hsplit : ∫ p : EuclideanSpace ℝ (Fin d), Φ p =
      (∫ p in Metric.ball 0 R, Φ p) + (∫ p in (Metric.ball 0 R)ᶜ, Φ p) :=
    (integral_add_compl measurableSet_ball hPhi_int).symm
  have h_ball_est : ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, Φ p ≤
      C_ball * (unitSphereMeasure d * R ^ ((d : ℝ) - 4) / ((d : ℝ) - 4)) := by
    have hmono : ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, Φ p ≤
        ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, C_ball * ‖p‖ ^ (-4 : ℝ) := by
      refine setIntegral_mono_ae_restrict hΦ_int_ball (hint_ball_rpow.const_mul C_ball) ?_
      have hnull : ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ ∈ ae volume :=
        compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))
      filter_upwards [ae_restrict_of_ae hnull] with p hp
      exact hΦ_ball_bound p hp
    rw [integral_const_mul, integral_ball_inv_norm_rpow_four hd hR] at hmono
    exact hmono
  have h_compl_est : ∫ p in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, Φ p ≤
      C_out * ∫ x : EuclideanSpace ℝ (Fin d), G x ^ 2 := by
    have hmono : ∫ p in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, Φ p ≤
        ∫ p in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, C_out * ‖Ghat p‖ ^ 2 := by
      refine setIntegral_mono_ae_restrict hΦ_int_compl
        (hGhat_sq_int.const_mul C_out).integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with p hp
      exact hΦ_out_bound p hp
    have hle_univ : ∫ p in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, C_out * ‖Ghat p‖ ^ 2 ≤
        ∫ p : EuclideanSpace ℝ (Fin d), C_out * ‖Ghat p‖ ^ 2 :=
      setIntegral_le_integral (hGhat_sq_int.const_mul C_out)
        (.of_forall fun p ↦ by positivity)
    rw [integral_const_mul (μ := volume),
      hGc_int.integral_norm_sq_bochnerFourier_eq hGc_two] at hle_univ
    have hsq : ∫ x : EuclideanSpace ℝ (Fin d), ‖(G x : ℂ)‖ ^ 2 =
        ∫ x : EuclideanSpace ℝ (Fin d), G x ^ 2 := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [sq_abs]
    rw [hsq] at hle_univ
    exact hmono.trans hle_univ
  have hcancel : (2 * Real.pi) ^ (d : ℝ) * (2 * Real.pi) ^ (-(d : ℝ)) = 1 := by
    rw [← Real.rpow_add hpi_pos, add_neg_cancel, Real.rpow_zero]
  have hneg_inv : (2 * Real.pi) ^ (-(d : ℝ)) = ((2 * Real.pi) ^ (d : ℝ))⁻¹ :=
    Real.rpow_neg hpi_pos.le (d : ℝ)
  calc (2 * Real.pi) ^ (d : ℝ) * ∫ p : EuclideanSpace ℝ (Fin d), Φ p
      = (2 * Real.pi) ^ (d : ℝ) *
          ((∫ p in Metric.ball 0 R, Φ p) + (∫ p in (Metric.ball 0 R)ᶜ, Φ p)) := by
        rw [hsplit]
    _ ≤ (2 * Real.pi) ^ (d : ℝ) *
          (C_ball * (unitSphereMeasure d * R ^ ((d : ℝ) - 4) / ((d : ℝ) - 4)) +
            C_out * ∫ x : EuclideanSpace ℝ (Fin d), G x ^ 2) := by
        gcongr
    _ = (∫ x, |K x|) ^ 2 *
          (unitSphereMeasure d * (∫ x, |G x|) ^ 2 * R ^ ((d : ℝ) - 4) /
              ((2 * Real.pi) ^ (d : ℝ) * ((d : ℝ) - 4)) +
            (∫ x, G x ^ 2) / R ^ 4) := by
        dsimp only [C_ball, C_out]
        calc (2 * Real.pi) ^ (d : ℝ) *
              (((2 * Real.pi) ^ (-(d : ℝ)) * (∫ x, |K x|) ^ 2) *
                  ((2 * Real.pi) ^ (-(d : ℝ)) * (∫ x, |G x|) ^ 2) *
                  (unitSphereMeasure d * R ^ ((d : ℝ) - 4) / ((d : ℝ) - 4)) +
                ((2 * Real.pi) ^ (-(d : ℝ)) * (∫ x, |K x|) ^ 2) / R ^ 4 *
                  ∫ x : EuclideanSpace ℝ (Fin d), G x ^ 2)
            = ((2 * Real.pi) ^ (d : ℝ) * (2 * Real.pi) ^ (-(d : ℝ))) *
                (∫ x, |K x|) ^ 2 *
                ((2 * Real.pi) ^ (-(d : ℝ)) *
                    (unitSphereMeasure d * (∫ x, |G x|) ^ 2 * R ^ ((d : ℝ) - 4) /
                      ((d : ℝ) - 4)) +
                  (∫ x, G x ^ 2) / R ^ 4) := by ring
          _ = (∫ x, |K x|) ^ 2 *
                (unitSphereMeasure d * (∫ x, |G x|) ^ 2 * R ^ ((d : ℝ) - 4) /
                    ((2 * Real.pi) ^ (d : ℝ) * ((d : ℝ) - 4)) +
                  (∫ x, G x ^ 2) / R ^ 4) := by
              rw [hcancel, one_mul, hneg_inv]
              field_simp

/-! ### 2. Radius optimization (`Lemma 1.4`) -/

/-- Objective function $\varphi(R) = \alpha R^{d - 4} + R^{-4}$ minimized over $R \in (0, \infty)$
in the Fourier frequency-splitting bound. -/
@[expose]
def radialOptFn (d : ℕ) (α R : ℝ) : ℝ :=
  α * R ^ ((d : ℝ) - 4) + R ^ (-4 : ℝ)

/-- Definitional unfolding of `radialOptFn`. -/
theorem radialOptFn_def (d : ℕ) (α R : ℝ) :
    radialOptFn d α R = α * R ^ ((d : ℝ) - 4) + R ^ (-4 : ℝ) :=
  rfl

/-- Optimal splitting radius $R^* = (4 / (\alpha (d - 4)))^{1/d}$ minimizing `radialOptFn d α`. -/
@[expose]
def radialOptRadius (d : ℕ) (α : ℝ) : ℝ :=
  (4 / (α * ((d : ℝ) - 4))) ^ ((1 : ℝ) / (d : ℝ))

/-- For $d \ge 5$ and $\alpha > 0$, the optimal radius $R^*$ is strictly positive. -/
theorem radialOptRadius_pos {d : ℕ} (hd : 5 ≤ d) {α : ℝ} (hα : 0 < α) :
    0 < radialOptRadius d α := by
  have hd_real : (5 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  exact Real.rpow_pos_of_pos (div_pos (by norm_num) (mul_pos hα (by linarith))) _

/-- Exact minimum value $\varphi(R^*) = (\alpha/4)^{4/d} \frac{d}{(d-4)^{(d-4)/d}}$ of
`radialOptFn d α` at $R = R^*$. -/
theorem radialOptFn_min_val {d : ℕ} (hd : 5 ≤ d) {α : ℝ} (hα : 0 < α) :
    radialOptFn d α (radialOptRadius d α) =
      (α / 4) ^ ((4 : ℝ) / (d : ℝ)) *
        ((d : ℝ) / ((d : ℝ) - 4) ^ (((d : ℝ) - 4) / (d : ℝ))) := by
  have hd_real : (5 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd4_pos : (0 : ℝ) < (d : ℝ) - 4 := by linarith
  set c : ℝ := 4 / (α * ((d : ℝ) - 4))
  have hc_pos : 0 < c := div_pos (by norm_num) (mul_pos hα hd4_pos)
  have hR_pow1 : radialOptRadius d α ^ ((d : ℝ) - 4) = c ^ (((d : ℝ) - 4) / (d : ℝ)) := by
    dsimp only [radialOptRadius]
    rw [← Real.rpow_mul hc_pos.le]
    congr 1
    ring
  have hR_pow2 : radialOptRadius d α ^ (-4 : ℝ) = c ^ (-(4 : ℝ) / (d : ℝ)) := by
    dsimp only [radialOptRadius]
    rw [← Real.rpow_mul hc_pos.le]
    congr 1
    ring
  have hc1 : c ^ (((d : ℝ) - 4) / (d : ℝ)) =
      (4 : ℝ) ^ (((d : ℝ) - 4) / (d : ℝ)) *
        (α ^ (((d : ℝ) - 4) / (d : ℝ)))⁻¹ *
        (((d : ℝ) - 4) ^ (((d : ℝ) - 4) / (d : ℝ)))⁻¹ := by
    dsimp only [c]
    rw [Real.div_rpow (by norm_num) (mul_pos hα hd4_pos).le,
      Real.mul_rpow hα.le hd4_pos.le, div_eq_mul_inv, mul_inv, mul_assoc]
  have hc2 : c ^ (-(4 : ℝ) / (d : ℝ)) =
      (α / 4) ^ ((4 : ℝ) / (d : ℝ)) * ((d : ℝ) - 4) ^ ((4 : ℝ) / (d : ℝ)) := by
    have hneg_exp : -(4 : ℝ) / (d : ℝ) = -((4 : ℝ) / (d : ℝ)) := by ring
    rw [hneg_exp, Real.rpow_neg hc_pos.le, ← Real.inv_rpow hc_pos.le]
    dsimp only [c]
    have hinv : (4 / (α * ((d : ℝ) - 4)))⁻¹ = (α / 4) * ((d : ℝ) - 4) := by field_simp
    rw [hinv, Real.mul_rpow (div_pos hα (by norm_num)).le hd4_pos.le]
  have hα_term : α * ((4 : ℝ) ^ (((d : ℝ) - 4) / (d : ℝ)) *
      (α ^ (((d : ℝ) - 4) / (d : ℝ)))⁻¹) =
      4 * (α / 4) ^ ((4 : ℝ) / (d : ℝ)) := by
    have hα_exp : α * (α ^ (((d : ℝ) - 4) / (d : ℝ)))⁻¹ = α ^ ((4 : ℝ) / (d : ℝ)) := by
      rw [← Real.rpow_neg hα.le]
      nth_rw 1 [← Real.rpow_one α]
      rw [← Real.rpow_add hα]
      congr 1
      field_simp [hd_pos.ne']
      ring
    have h4_exp : (4 : ℝ) ^ (((d : ℝ) - 4) / (d : ℝ)) =
        4 * ((4 : ℝ) ^ ((4 : ℝ) / (d : ℝ)))⁻¹ := by
      have hexp : ((d : ℝ) - 4) / (d : ℝ) = 1 - (4 : ℝ) / (d : ℝ) := by
        field_simp [hd_pos.ne']
      rw [hexp, Real.rpow_sub (by norm_num : (0 : ℝ) < 4), div_eq_mul_inv]
      norm_num
    calc α * ((4 : ℝ) ^ (((d : ℝ) - 4) / (d : ℝ)) * (α ^ (((d : ℝ) - 4) / (d : ℝ)))⁻¹)
        = (α * (α ^ (((d : ℝ) - 4) / (d : ℝ)))⁻¹) *
            (4 : ℝ) ^ (((d : ℝ) - 4) / (d : ℝ)) := by ring
      _ = α ^ ((4 : ℝ) / (d : ℝ)) * (4 * ((4 : ℝ) ^ ((4 : ℝ) / (d : ℝ)))⁻¹) := by
          rw [hα_exp, h4_exp]
      _ = 4 * (α ^ ((4 : ℝ) / (d : ℝ)) / (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))) := by
          rw [div_eq_mul_inv]
          ring
      _ = 4 * (α / 4) ^ ((4 : ℝ) / (d : ℝ)) := by
          rw [← Real.div_rpow hα.le (by norm_num : (0 : ℝ) ≤ 4)]
  have hd4_term : ((d : ℝ) - 4) ^ ((4 : ℝ) / (d : ℝ)) =
      ((d : ℝ) - 4) * (((d : ℝ) - 4) ^ (((d : ℝ) - 4) / (d : ℝ)))⁻¹ := by
    rw [← Real.rpow_neg hd4_pos.le]
    nth_rw 2 [← Real.rpow_one ((d : ℝ) - 4)]
    rw [← Real.rpow_add hd4_pos]
    congr 1
    field_simp [hd_pos.ne']
    ring
  dsimp only [radialOptFn]
  rw [hR_pow1, hR_pow2, hc1, hc2, ← mul_assoc, hα_term, hd4_term]
  rw [div_eq_mul_inv]
  have hd_split : (4 : ℝ) + ((d : ℝ) - 4) = (d : ℝ) := by ring
  calc 4 * (α / 4) ^ ((4 : ℝ) / (d : ℝ)) *
          (((d : ℝ) - 4) ^ (((d : ℝ) - 4) / (d : ℝ)))⁻¹ +
        (α / 4) ^ ((4 : ℝ) / (d : ℝ)) *
          (((d : ℝ) - 4) * (((d : ℝ) - 4) ^ (((d : ℝ) - 4) / (d : ℝ)))⁻¹)
      = (α / 4) ^ ((4 : ℝ) / (d : ℝ)) *
          ((4 + ((d : ℝ) - 4)) * (((d : ℝ) - 4) ^ (((d : ℝ) - 4) / (d : ℝ)))⁻¹) := by ring
    _ = (α / 4) ^ ((4 : ℝ) / (d : ℝ)) *
          ((d : ℝ) * (((d : ℝ) - 4) ^ (((d : ℝ) - 4) / (d : ℝ)))⁻¹) := by rw [hd_split]

private theorem hasDerivAt_radialOptFn {d : ℕ} {α x : ℝ} (hx : 0 < x) :
    HasDerivAt (radialOptFn d α)
      (α * ((d : ℝ) - 4) * x ^ ((d : ℝ) - 5) - 4 * x ^ (-5 : ℝ)) x := by
  have hd1 := Real.hasDerivAt_rpow_const (p := (d : ℝ) - 4) (Or.inl hx.ne')
  have hd2 := Real.hasDerivAt_rpow_const (p := (-4 : ℝ)) (Or.inl hx.ne')
  have hcomb := (hd1.const_mul α).add hd2
  have he1 : (d : ℝ) - 4 - 1 = (d : ℝ) - 5 := by ring
  have he2 : (-4 : ℝ) - 1 = (-5 : ℝ) := by norm_num
  have hderiv_eq : α * (((d : ℝ) - 4) * x ^ ((d : ℝ) - 4 - 1)) + (-4) * x ^ ((-4 : ℝ) - 1) =
      α * ((d : ℝ) - 4) * x ^ ((d : ℝ) - 5) - 4 * x ^ (-5 : ℝ) := by
    rw [he1, he2]
    ring
  rw [← hderiv_eq]
  exact hcomb

private theorem deriv_radialOptFn_factor {d : ℕ} {α x : ℝ} (hx : 0 < x) :
    deriv (radialOptFn d α) x =
      x ^ (-5 : ℝ) * (α * ((d : ℝ) - 4) * x ^ (d : ℝ) - 4) := by
  rw [(hasDerivAt_radialOptFn (d := d) (α := α) hx).deriv]
  have hpow : x ^ (-5 : ℝ) * x ^ (d : ℝ) = x ^ ((d : ℝ) - 5) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  calc α * ((d : ℝ) - 4) * x ^ ((d : ℝ) - 5) - 4 * x ^ (-5 : ℝ)
      = α * ((d : ℝ) - 4) * (x ^ (-5 : ℝ) * x ^ (d : ℝ)) - 4 * x ^ (-5 : ℝ) := by rw [hpow]
    _ = x ^ (-5 : ℝ) * (α * ((d : ℝ) - 4) * x ^ (d : ℝ) - 4) := by ring

/-- Global optimality on $(0, \infty)$: for $d \ge 5$, $\alpha > 0$, and every $R > 0$,
$\varphi(R^*) \le \varphi(R)$. -/
theorem radialOptFn_ge_min {d : ℕ} (hd : 5 ≤ d) {α : ℝ} (hα : 0 < α) {R : ℝ} (hR : 0 < R) :
    radialOptFn d α (radialOptRadius d α) ≤ radialOptFn d α R := by
  have hd_real : (5 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd4_pos : (0 : ℝ) < (d : ℝ) - 4 := by linarith
  set R_star := radialOptRadius d α
  have hR_star_pos : 0 < R_star := radialOptRadius_pos hd hα
  have hR_star_pow : R_star ^ (d : ℝ) = 4 / (α * ((d : ℝ) - 4)) := by
    dsimp only [R_star, radialOptRadius]
    have hc_pos : 0 < 4 / (α * ((d : ℝ) - 4)) := div_pos (by norm_num) (mul_pos hα hd4_pos)
    rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  have hcont : ContinuousOn (radialOptFn d α) (Set.Ioi (0 : ℝ)) := by
    intro x hx
    exact (hasDerivAt_radialOptFn hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (radialOptFn d α) (Set.Ioi (0 : ℝ)) :=
    fun x hx ↦ (hasDerivAt_radialOptFn hx).differentiableAt.differentiableWithinAt
  rcases le_total R R_star with hle | hge
  · have hanti : AntitoneOn (radialOptFn d α) (Set.Ioc 0 R_star) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 R_star)
        (hcont.mono Set.Ioc_subset_Ioi_self) ?_ ?_
      · rw [interior_Ioc]
        exact hdiff.mono Set.Ioo_subset_Ioi_self
      · rw [interior_Ioc]
        intro x hx
        rw [deriv_radialOptFn_factor hx.1]
        have hx_pow : x ^ (d : ℝ) ≤ 4 / (α * ((d : ℝ) - 4)) := by
          rw [← hR_star_pow]
          exact Real.rpow_le_rpow hx.1.le hx.2.le hd_pos.le
        have hfac : α * ((d : ℝ) - 4) * x ^ (d : ℝ) - 4 ≤ 0 := by
          have := mul_le_mul_of_nonneg_left hx_pow (mul_pos hα hd4_pos).le
          rw [mul_div_cancel₀ _ (mul_pos hα hd4_pos).ne'] at this
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hx.1.le _) hfac
    exact hanti ⟨hR, hle⟩ ⟨hR_star_pos, le_rfl⟩ hle
  · have hmono : MonotoneOn (radialOptFn d α) (Set.Ici R_star) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici R_star)
        (hcont.mono (Set.Ici_subset_Ioi.mpr hR_star_pos)) ?_ ?_
      · rw [interior_Ici]
        exact hdiff.mono (Set.Ioi_subset_Ioi hR_star_pos.le)
      · rw [interior_Ici]
        intro x hx
        have hx_pos : 0 < x := hR_star_pos.trans hx
        rw [deriv_radialOptFn_factor hx_pos]
        have hx_pow : 4 / (α * ((d : ℝ) - 4)) ≤ x ^ (d : ℝ) := by
          rw [← hR_star_pow]
          exact Real.rpow_le_rpow hR_star_pos.le hx.le hd_pos.le
        have hfac : 0 ≤ α * ((d : ℝ) - 4) * x ^ (d : ℝ) - 4 := by
          have := mul_le_mul_of_nonneg_left hx_pow (mul_pos hα hd4_pos).le
          rw [mul_div_cancel₀ _ (mul_pos hα hd4_pos).ne'] at this
          linarith
        exact mul_nonneg (Real.rpow_nonneg hx_pos.le _) hfac
    exact hmono le_rfl hge hge

/-! ### 3. Target interval `I`, `C²(I)` norm, ball `D_M`, and Assumption 1.2 -/

/-- Symmetric closed interval $I = [-R, R]$ on which the nonlinearity $g$ is controlled. -/
@[expose]
def targetInterval (R : ℝ) : Set ℝ :=
  Set.Icc (-R) R

/-- Definitional unfolding of `targetInterval`. -/
theorem targetInterval_def (R : ℝ) : targetInterval R = Set.Icc (-R) R :=
  rfl

/-- Supremum norm $\|h\|_{C(s)} = \sup_{z \in s} |h(z)|$ of a scalar function on
$s \subseteq \mathbb{R}$. -/
@[expose]
def supNormOn (s : Set ℝ) (h : ℝ → ℝ) : ℝ :=
  sSup ((fun z ↦ |h z|) '' s)

/-- Definitional unfolding of `supNormOn`. -/
theorem supNormOn_def (s : Set ℝ) (h : ℝ → ℝ) :
    supNormOn s h = sSup ((fun z ↦ |h z|) '' s) :=
  rfl

/-- $C^2(s)$ norm $\|g\|_{C^2(s)} = \|g\|_{C(s)} + \|g'\|_{C(s)} + \|g''\|_{C(s)}$. -/
@[expose]
def c2IntervalNorm (s : Set ℝ) (g : ℝ → ℝ) : ℝ :=
  supNormOn s g + supNormOn s (derivWithin g s) +
    supNormOn s (derivWithin (derivWithin g s) s)

/-- Definitional unfolding of `c2IntervalNorm`. -/
theorem c2IntervalNorm_def (s : Set ℝ) (g : ℝ → ℝ) :
    c2IntervalNorm s g =
      supNormOn s g + supNormOn s (derivWithin g s) +
        supNormOn s (derivWithin (derivWithin g s) s) :=
  rfl

/-- The supremum norm on any set is nonnegative. -/
theorem supNormOn_nonneg (s : Set ℝ) (h : ℝ → ℝ) : 0 ≤ supNormOn s h :=
  Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact abs_nonneg _)

/-- The $C^2(s)$ norm on any set is nonnegative. -/
theorem c2IntervalNorm_nonneg (s : Set ℝ) (g : ℝ → ℝ) : 0 ≤ c2IntervalNorm s g := by
  have h0 := supNormOn_nonneg s g
  have h1 := supNormOn_nonneg s (derivWithin g s)
  have h2 := supNormOn_nonneg s (derivWithin (derivWithin g s) s)
  rw [c2IntervalNorm_def]
  linarith

private theorem supNormOn_congr {s : Set ℝ} {h₁ h₂ : ℝ → ℝ} (hh : Set.EqOn h₁ h₂ s) :
    supNormOn s h₁ = supNormOn s h₂ :=
  congrArg sSup (Set.image_congr fun _ hz ↦ congrArg abs (hh hz))

/-- Since $0 \in (-R, R) \subseteq [-R, R]$ for $R > 0$, the within-interval derivative at $0$
agrees with the ordinary derivative `deriv g 0`. -/
theorem derivWithin_Icc_zero {R : ℝ} (hR : 0 < R) (g : ℝ → ℝ) :
    derivWithin g (Set.Icc (-R) R) 0 = deriv g 0 :=
  derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith) hR)

/-- When $g \in C^2(\mathbb{R})$ globally and $R > 0$, `c2IntervalNorm (Set.Icc (-R) R) g`
agrees with the sum of supremum norms of $g$, `deriv g`, and `deriv (deriv g)` on $[-R, R]$. -/
theorem c2IntervalNorm_Icc_eq_global {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    c2IntervalNorm (Set.Icc (-R) R) g =
      supNormOn (Set.Icc (-R) R) g + supNormOn (Set.Icc (-R) R) (deriv g) +
        supNormOn (Set.Icc (-R) R) (deriv (deriv g)) := by
  set s : Set ℝ := Set.Icc (-R) R
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hd1 : Set.EqOn (derivWithin g s) (deriv g) s := fun z hz ↦
    (hg.differentiable two_ne_zero z).derivWithin (hs z hz)
  have hg' : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hd2 : Set.EqOn (derivWithin (derivWithin g s) s) (deriv (deriv g)) s := by
    intro z hz
    rw [derivWithin_congr hd1 (hd1 hz)]
    exact (hg'.differentiable one_ne_zero z).derivWithin (hs z hz)
  rw [c2IntervalNorm_def, supNormOn_congr hd1, supNormOn_congr hd2]

/-- For a function $h$ continuous on $[-R, R]$, $|h(z)| \le \|h\|_{C([-R, R])}$ at every
$z \in [-R, R]$. -/
theorem abs_le_supNormOn {R : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc (-R) R))
    {z : ℝ} (hz : z ∈ Set.Icc (-R) R) :
    |h z| ≤ supNormOn (Set.Icc (-R) R) h :=
  le_csSup (isCompact_Icc.bddAbove_image hh.abs) (Set.mem_image_of_mem _ hz)

/-- Pointwise bound $|g(z)| \le \|g\|_{C^2([-R, R])}$ for a $C^2$ function $g$ on $[-R, R]$. -/
theorem abs_le_c2IntervalNorm {R : ℝ} (_hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R)) {z : ℝ} (hz : z ∈ Set.Icc (-R) R) :
    |g z| ≤ c2IntervalNorm (Set.Icc (-R) R) g := by
  have h0 := abs_le_supNormOn hg.continuousOn hz
  have h1 := supNormOn_nonneg (Set.Icc (-R) R) (derivWithin g (Set.Icc (-R) R))
  have h2 := supNormOn_nonneg (Set.Icc (-R) R)
    (derivWithin (derivWithin g (Set.Icc (-R) R)) (Set.Icc (-R) R))
  dsimp only [c2IntervalNorm]
  linarith

/-- Pointwise bound $|g'(z)| \le \|g\|_{C^2([-R, R])}$ for a $C^2$ function $g$ on $[-R, R]$. -/
theorem abs_deriv_le_c2IntervalNorm {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R)) {z : ℝ} (hz : z ∈ Set.Icc (-R) R) :
    |derivWithin g (Set.Icc (-R) R) z| ≤ c2IntervalNorm (Set.Icc (-R) R) g := by
  set s : Set ℝ := Set.Icc (-R) R
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have h0 := supNormOn_nonneg s g
  have h1 := abs_le_supNormOn (hg.continuousOn_derivWithin hs one_le_two) hz
  have h2 := supNormOn_nonneg s (derivWithin (derivWithin g s) s)
  dsimp only [c2IntervalNorm]
  linarith

/-- Pointwise bound $|g''(z)| \le \|g\|_{C^2([-R, R])}$ for a $C^2$ function $g$ on $[-R, R]$. -/
theorem abs_deriv_deriv_le_c2IntervalNorm {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R)) {z : ℝ} (hz : z ∈ Set.Icc (-R) R) :
    |derivWithin (derivWithin g (Set.Icc (-R) R)) (Set.Icc (-R) R) z| ≤
      c2IntervalNorm (Set.Icc (-R) R) g := by
  set s : Set ℝ := Set.Icc (-R) R
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hg' : ContDiffOn ℝ 1 (derivWithin g s) s := hg.derivWithin hs (by norm_num)
  have h0 := supNormOn_nonneg s g
  have h1 := supNormOn_nonneg s (derivWithin g s)
  have h2 := abs_le_supNormOn (hg'.continuousOn_derivWithin hs le_rfl) hz
  dsimp only [c2IntervalNorm]
  linarith

/-- Admissibility conditions on the nonlinearity $g : \mathbb{R} \to \mathbb{R}$ (`Assumption 1.2`
and `\label{M}`): $M > 0$, $g \in C^2(s)$, $g(0) = g'(0) = 0$, $\|g\|_{C^2(s)} \le M$,
and $g$ does not vanish identically on $s$. -/
@[expose]
def IsAdmissibleNonlinearity (s : Set ℝ) (M : ℝ) (g : ℝ → ℝ) : Prop :=
  0 < M ∧ ContDiffOn ℝ 2 g s ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
    c2IntervalNorm s g ≤ M ∧ ∃ z ∈ s, g z ≠ 0

/-- Characterization of `IsAdmissibleNonlinearity`. -/
theorem isAdmissibleNonlinearity_iff (s : Set ℝ) (M : ℝ) (g : ℝ → ℝ) :
    IsAdmissibleNonlinearity s M g ↔
      0 < M ∧ ContDiffOn ℝ 2 g s ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
        c2IntervalNorm s g ≤ M ∧ ∃ z ∈ s, g z ≠ 0 :=
  Iff.rfl

/-! ### 4. FTC pointwise and `L¹`/`L²` Nemytskii bounds -/

private theorem integral_derivWithin_eq_sub_of_le {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc (-R) R)) {a b : ℝ}
    (ha : a ∈ Set.Icc (-R) R) (hb : b ∈ Set.Icc (-R) R) (hba : b ≤ a) :
    ∫ z in b..a, derivWithin f (Set.Icc (-R) R) z = f a - f b := by
  set s : Set ℝ := Set.Icc (-R) R
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hsub : Set.Icc b a ⊆ s := Set.Icc_subset_Icc hb.1 ha.2
  have hcont : ContinuousOn f (Set.Icc b a) := hf.continuousOn.mono hsub
  have hcont_deriv : ContinuousOn (derivWithin f s) (Set.uIcc b a) := by
    rw [Set.uIcc_of_le hba]
    exact (hf.continuousOn_derivWithin hs le_rfl).mono hsub
  have hderiv : ∀ z ∈ Set.Ioo b a, HasDerivAt f (derivWithin f s z) z := by
    intro z hz
    have hmem_s : s ∈ nhds z := Icc_mem_nhds (lt_of_le_of_lt hb.1 hz.1) (lt_of_lt_of_le hz.2 ha.2)
    have hz_s : z ∈ s := mem_of_mem_nhds hmem_s
    exact (hf.differentiableOn one_ne_zero z hz_s).hasDerivWithinAt.hasDerivAt hmem_s
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hba hcont hderiv
    hcont_deriv.intervalIntegrable

private lemma abs_integral_derivWithin_le_c2IntervalNorm_mul_sub {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R)) {a b : ℝ}
    (ha : a ∈ Set.Icc (-R) R) (hb : b ∈ Set.Icc (-R) R) (hba : b ≤ a) :
    |∫ z in b..a, derivWithin g (Set.Icc (-R) R) z| ≤
      c2IntervalNorm (Set.Icc (-R) R) g * (a - b) := by
  set s : Set ℝ := Set.Icc (-R) R
  set C := c2IntervalNorm s g
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hcont_deriv : ContinuousOn (derivWithin g s) s := hg.continuousOn_derivWithin hs one_le_two
  have h1 := intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (f := derivWithin g s) hba
  have hsub : Set.uIcc b a ⊆ s := by
    rw [Set.uIcc_of_le hba]
    exact Set.Icc_subset_Icc hb.1 ha.2
  have h2 : ∫ z in b..a, |derivWithin g s z| ≤ ∫ _ in b..a, C := by
    refine intervalIntegral.integral_mono_on hba
      (hcont_deriv.mono hsub).abs.intervalIntegrable intervalIntegrable_const fun z hz ↦ ?_
    exact abs_deriv_le_c2IntervalNorm hR hg (hsub (Set.uIcc_of_le hba ▸ hz))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h2
  exact h1.trans h2

private lemma abs_sub_le_integral_abs_derivWithin_of_le {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R)) {a b : ℝ}
    (ha : a ∈ Set.Icc (-R) R) (hb : b ∈ Set.Icc (-R) R) (hba : b ≤ a) :
    |g a - g b| ≤ ∫ z in b..a, |derivWithin g (Set.Icc (-R) R) z| := by
  rw [← integral_derivWithin_eq_sub_of_le hR (hg.of_le one_le_two) ha hb hba]
  exact intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := derivWithin g (Set.Icc (-R) R)) hba

private theorem abs_derivWithin_le_c2IntervalNorm_mul_abs {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R)) (hdg0 : deriv g 0 = 0)
    {z : ℝ} (hz : z ∈ Set.Icc (-R) R) :
    |derivWithin g (Set.Icc (-R) R) z| ≤ c2IntervalNorm (Set.Icc (-R) R) g * |z| := by
  set s : Set ℝ := Set.Icc (-R) R
  set C := c2IntervalNorm s g
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hg1 : ContDiffOn ℝ 1 (derivWithin g s) s := hg.derivWithin hs (by norm_num)
  have hcont_deriv2 : ContinuousOn (derivWithin (derivWithin g s) s) s :=
    hg1.continuousOn_derivWithin hs le_rfl
  have hz0_s : (0 : ℝ) ∈ s := ⟨by linarith, hR.le⟩
  have hdg_zero : derivWithin g s 0 = 0 := by rw [derivWithin_Icc_zero hR, hdg0]
  rcases le_total 0 z with hz0 | hz0
  · have hftc : derivWithin g s z = ∫ t in (0 : ℝ)..z, derivWithin (derivWithin g s) s t := by
      have h := integral_derivWithin_eq_sub_of_le hR hg1 hz hz0_s hz0
      linarith
    rw [hftc, abs_of_nonneg hz0]
    have h1 := intervalIntegral.abs_integral_le_integral_abs
      (μ := volume) (f := derivWithin (derivWithin g s) s) hz0
    have hsub : Set.uIcc 0 z ⊆ s := by
      rw [Set.uIcc_of_le hz0]
      exact Set.Icc_subset_Icc hz0_s.1 hz.2
    have h2 : ∫ t in (0 : ℝ)..z, |derivWithin (derivWithin g s) s t| ≤ ∫ _ in (0 : ℝ)..z, C := by
      refine intervalIntegral.integral_mono_on hz0
        (hcont_deriv2.mono hsub).abs.intervalIntegrable
        intervalIntegrable_const fun t ht ↦ ?_
      exact abs_deriv_deriv_le_c2IntervalNorm hR hg (hsub (Set.uIcc_of_le hz0 ▸ ht))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at h2
    exact h1.trans h2
  · have hftc : derivWithin g s z = -(∫ t in z..0, derivWithin (derivWithin g s) s t) := by
      have h := integral_derivWithin_eq_sub_of_le hR hg1 hz0_s hz hz0
      linarith
    rw [hftc, abs_neg, abs_of_nonpos hz0]
    have h1 := intervalIntegral.abs_integral_le_integral_abs
      (μ := volume) (f := derivWithin (derivWithin g s) s) hz0
    have hsub : Set.uIcc z 0 ⊆ s := by
      rw [Set.uIcc_of_le hz0]
      exact Set.Icc_subset_Icc hz.1 hz0_s.2
    have h2 : ∫ t in z..0, |derivWithin (derivWithin g s) s t| ≤ ∫ _ in z..0, C := by
      refine intervalIntegral.integral_mono_on hz0
        (hcont_deriv2.mono hsub).abs.intervalIntegrable
        intervalIntegrable_const fun t ht ↦ ?_
      exact abs_deriv_deriv_le_c2IntervalNorm hR hg (hsub (Set.uIcc_of_le hz0 ▸ ht))
    rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub, mul_comm] at h2
    exact h1.trans h2

/-- First-order pointwise FTC bound $|g(y)| \le \|g\|_{C^2([-R, R])} |y|$ for $y \in [-R, R]$. -/
theorem abs_le_c2IntervalNorm_mul_abs {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R)) (hg0 : g 0 = 0)
    {y : ℝ} (hy : y ∈ Set.Icc (-R) R) :
    |g y| ≤ c2IntervalNorm (Set.Icc (-R) R) g * |y| := by
  set s : Set ℝ := Set.Icc (-R) R
  have hg1 : ContDiffOn ℝ 1 g s := hg.of_le one_le_two
  have hy0_s : (0 : ℝ) ∈ s := ⟨by linarith, hR.le⟩
  rcases le_total 0 y with hy0 | hy0
  · have hftc : g y = ∫ z in (0 : ℝ)..y, derivWithin g s z := by
      have h := integral_derivWithin_eq_sub_of_le hR hg1 hy hy0_s hy0
      linarith
    rw [hftc, abs_of_nonneg hy0]
    simpa only [sub_zero] using
      abs_integral_derivWithin_le_c2IntervalNorm_mul_sub hR hg hy hy0_s hy0
  · have hftc : g y = -(∫ z in y..0, derivWithin g s z) := by
      have h := integral_derivWithin_eq_sub_of_le hR hg1 hy0_s hy hy0
      linarith
    rw [hftc, abs_neg, abs_of_nonpos hy0]
    simpa only [zero_sub] using
      abs_integral_derivWithin_le_c2IntervalNorm_mul_sub hR hg hy0_s hy hy0

/-- First-order pointwise FTC bound $|g(y)| \le M |y|$ for $y \in [-R, R]$ when
$\|g\|_{C^2([-R, R])} \le M$. -/
theorem abs_le_mul_abs {R M : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R)) (hg0 : g 0 = 0)
    (hM : c2IntervalNorm (Set.Icc (-R) R) g ≤ M)
    {y : ℝ} (hy : y ∈ Set.Icc (-R) R) :
    |g y| ≤ M * |y| :=
  (abs_le_c2IntervalNorm_mul_abs hR hg hg0 hy).trans
    (mul_le_mul_of_nonneg_right hM (abs_nonneg y))

/-- Second-order pointwise FTC bound $|g(y)| \le \frac{1}{2} \|g\|_{C^2([-R, R])} y^2$ for
$y \in [-R, R]$ when $g(0) = g'(0) = 0$. -/
theorem abs_le_half_c2IntervalNorm_mul_sq {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R)) (hg0 : g 0 = 0) (hdg0 : deriv g 0 = 0)
    {y : ℝ} (hy : y ∈ Set.Icc (-R) R) :
    |g y| ≤ (1 / 2 : ℝ) * c2IntervalNorm (Set.Icc (-R) R) g * y ^ 2 := by
  set s : Set ℝ := Set.Icc (-R) R
  set C := c2IntervalNorm s g
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hcont_deriv : ContinuousOn (derivWithin g s) s := hg.continuousOn_derivWithin hs one_le_two
  have hy0_s : (0 : ℝ) ∈ s := ⟨by linarith, hR.le⟩
  rcases le_total 0 y with hy0 | hy0
  · have h1 : |g y| ≤ ∫ z in (0 : ℝ)..y, |derivWithin g s z| := by
      simpa [hg0] using abs_sub_le_integral_abs_derivWithin_of_le hR hg hy hy0_s hy0
    have hsub : Set.uIcc 0 y ⊆ s := Set.uIcc_of_le hy0 ▸ Set.Icc_subset_Icc hy0_s.1 hy.2
    have h2 : ∫ z in (0 : ℝ)..y, |derivWithin g s z| ≤ ∫ z in (0 : ℝ)..y, C * z := by
      refine intervalIntegral.integral_mono_on hy0 (hcont_deriv.mono hsub).abs.intervalIntegrable
        ((continuous_const.mul continuous_id).intervalIntegrable 0 y) fun z hz ↦ ?_
      have hle := abs_derivWithin_le_c2IntervalNorm_mul_abs hR hg hdg0
        (hsub (Set.uIcc_of_le hy0 ▸ hz))
      rwa [abs_of_nonneg hz.1] at hle
    rw [intervalIntegral.integral_const_mul, integral_id] at h2
    have hcalc : C * ((y ^ 2 - 0 ^ 2) / 2) = (1 / 2 : ℝ) * C * y ^ 2 := by ring
    exact h1.trans (hcalc ▸ h2)
  · have h1 : |g y| ≤ ∫ z in y..0, |derivWithin g s z| := by
      simpa [hg0] using abs_sub_le_integral_abs_derivWithin_of_le hR hg hy0_s hy hy0
    have hsub : Set.uIcc y 0 ⊆ s := Set.uIcc_of_le hy0 ▸ Set.Icc_subset_Icc hy.1 hy0_s.2
    have h2 : ∫ z in y..0, |derivWithin g s z| ≤ ∫ z in y..0, C * (-z) := by
      refine intervalIntegral.integral_mono_on hy0 (hcont_deriv.mono hsub).abs.intervalIntegrable
        ((continuous_const.mul continuous_id.neg).intervalIntegrable y 0) fun z hz ↦ ?_
      have hle := abs_derivWithin_le_c2IntervalNorm_mul_abs hR hg hdg0
        (hsub (Set.uIcc_of_le hy0 ▸ hz))
      rwa [abs_of_nonpos hz.2] at hle
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_id] at h2
    have hcalc : C * -((0 ^ 2 - y ^ 2) / 2) = (1 / 2 : ℝ) * C * y ^ 2 := by ring
    exact h1.trans (hcalc ▸ h2)

/-- Second-order pointwise FTC bound $|g(y)| \le \frac{M}{2} y^2$ for $y \in [-R, R]$ when
$\|g\|_{C^2([-R, R])} \le M$. -/
theorem abs_le_half_mul_sq {R M : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R)) (hg0 : g 0 = 0) (hdg0 : deriv g 0 = 0)
    (hM : c2IntervalNorm (Set.Icc (-R) R) g ≤ M)
    {y : ℝ} (hy : y ∈ Set.Icc (-R) R) :
    |g y| ≤ (M / 2) * y ^ 2 := by
  have h := (abs_le_half_c2IntervalNorm_mul_sq hR hg hg0 hdg0 hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num)) (sq_nonneg y))
  linarith [show (1 / 2 : ℝ) * M * y ^ 2 = (M / 2) * y ^ 2 by ring]

private theorem abs_sub_le_c2IntervalNorm_mul_abs_sub_of_le {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R))
    {a b : ℝ} (ha : a ∈ Set.Icc (-R) R) (hb : b ∈ Set.Icc (-R) R) (hba : b ≤ a) :
    |g a - g b| ≤ c2IntervalNorm (Set.Icc (-R) R) g * |a - b| := by
  rw [← integral_derivWithin_eq_sub_of_le hR (hg.of_le one_le_two) ha hb hba,
    abs_of_nonneg (sub_nonneg.mpr hba)]
  exact abs_integral_derivWithin_le_c2IntervalNorm_mul_sub hR hg ha hb hba

/-- First-order difference FTC bound $|g(a) - g(b)| \le \|g\|_{C^2([-R, R])} |a - b|$ for
$a, b \in [-R, R]$. -/
theorem abs_sub_le_c2IntervalNorm_mul_abs_sub {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R))
    {a b : ℝ} (ha : a ∈ Set.Icc (-R) R) (hb : b ∈ Set.Icc (-R) R) :
    |g a - g b| ≤ c2IntervalNorm (Set.Icc (-R) R) g * |a - b| := by
  rcases le_total b a with hba | hab
  · exact abs_sub_le_c2IntervalNorm_mul_abs_sub_of_le hR hg ha hb hba
  · rw [abs_sub_comm (g a), abs_sub_comm a]
    exact abs_sub_le_c2IntervalNorm_mul_abs_sub_of_le hR hg hb ha hab

/-- First-order difference FTC bound $|g(a) - g(b)| \le M |a - b|$ for $a, b \in [-R, R]$. -/
theorem abs_sub_le_mul_abs_sub {R M : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R)) (hM : c2IntervalNorm (Set.Icc (-R) R) g ≤ M)
    {a b : ℝ} (ha : a ∈ Set.Icc (-R) R) (hb : b ∈ Set.Icc (-R) R) :
    |g a - g b| ≤ M * |a - b| :=
  (abs_sub_le_c2IntervalNorm_mul_abs_sub hR hg ha hb).trans
    (mul_le_mul_of_nonneg_right hM (abs_nonneg _))

private theorem intervalIntegral_abs_le_half_sub_mul_add_abs {a b : ℝ} (hba : b ≤ a) :
    ∫ z in b..a, |z| ≤ (1 / 2 : ℝ) * |a - b| * (|a| + |b|) := by
  rw [abs_of_nonneg (sub_nonneg.mpr hba)]
  rcases le_total 0 b with hb0 | hb0
  · have ha0 : 0 ≤ a := hb0.trans hba
    have hcongr : ∫ z in b..a, |z| = ∫ z in b..a, z :=
      intervalIntegral.integral_congr fun z hz ↦ by
        rw [Set.uIcc_of_le hba] at hz
        exact abs_of_nonneg (hb0.trans hz.1)
    rw [hcongr, integral_id, abs_of_nonneg ha0, abs_of_nonneg hb0]
    linarith [show (a ^ 2 - b ^ 2) / 2 = (1 / 2 : ℝ) * (a - b) * (a + b) by ring]
  · rcases le_total a 0 with ha0 | ha0
    · have hcongr : ∫ z in b..a, |z| = ∫ z in b..a, (-z) :=
        intervalIntegral.integral_congr fun z hz ↦ by
          rw [Set.uIcc_of_le hba] at hz
          exact abs_of_nonpos (hz.2.trans ha0)
      rw [hcongr, intervalIntegral.integral_neg, integral_id, abs_of_nonpos ha0,
        abs_of_nonpos hb0]
      linarith [show -((a ^ 2 - b ^ 2) / 2) = (1 / 2 : ℝ) * (a - b) * (-a + -b) by ring]
    · have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (continuous_abs.intervalIntegrable b 0) (continuous_abs.intervalIntegrable 0 a)).symm
      have hleft : ∫ z in b..0, |z| = -((0 ^ 2 - b ^ 2) / 2) := by
        have hc : ∫ z in b..0, |z| = ∫ z in b..0, (-z) :=
          intervalIntegral.integral_congr fun z hz ↦ by
            rw [Set.uIcc_of_le hb0] at hz
            exact abs_of_nonpos hz.2
        rw [hc, intervalIntegral.integral_neg, integral_id]
      have hright : ∫ z in (0 : ℝ)..a, |z| = (a ^ 2 - 0 ^ 2) / 2 := by
        have hc : ∫ z in (0 : ℝ)..a, |z| = ∫ z in (0 : ℝ)..a, z :=
          intervalIntegral.integral_congr fun z hz ↦ by
            rw [Set.uIcc_of_le ha0] at hz
            exact abs_of_nonneg hz.1
        rw [hc, integral_id]
      rw [hsplit, hleft, hright, abs_of_nonneg ha0, abs_of_nonpos hb0]
      nlinarith [sq_nonneg a, sq_nonneg b]

private theorem abs_sub_le_half_c2IntervalNorm_mul_abs_sub_mul_add_abs_of_le
    {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R))
    (hdg0 : deriv g 0 = 0)
    {a b : ℝ} (ha : a ∈ Set.Icc (-R) R) (hb : b ∈ Set.Icc (-R) R) (hba : b ≤ a) :
    |g a - g b| ≤
      (1 / 2 : ℝ) * c2IntervalNorm (Set.Icc (-R) R) g * |a - b| * (|a| + |b|) := by
  set s : Set ℝ := Set.Icc (-R) R
  set C := c2IntervalNorm s g
  have hC_nonneg : 0 ≤ C := c2IntervalNorm_nonneg s g
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hg1 : ContDiffOn ℝ 1 g s := hg.of_le one_le_two
  have hcont_deriv : ContinuousOn (derivWithin g s) s := hg.continuousOn_derivWithin hs one_le_two
  rw [← integral_derivWithin_eq_sub_of_le hR hg1 ha hb hba]
  have h1 := intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (f := derivWithin g s) hba
  have hsub : Set.uIcc b a ⊆ s := by
    rw [Set.uIcc_of_le hba]
    exact Set.Icc_subset_Icc hb.1 ha.2
  have h2 : ∫ z in b..a, |derivWithin g s z| ≤ ∫ z in b..a, C * |z| := by
    refine intervalIntegral.integral_mono_on hba
      (hcont_deriv.mono hsub).abs.intervalIntegrable
      ((continuous_const.mul continuous_abs).intervalIntegrable b a) fun z hz ↦ ?_
    exact abs_derivWithin_le_c2IntervalNorm_mul_abs hR hg hdg0 (hsub (Set.uIcc_of_le hba ▸ hz))
  rw [intervalIntegral.integral_const_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left (intervalIntegral_abs_le_half_sub_mul_add_abs hba) hC_nonneg
  calc |∫ z in b..a, derivWithin g s z|
      ≤ C * ∫ z in b..a, |z| := h1.trans h2
    _ ≤ C * ((1 / 2 : ℝ) * |a - b| * (|a| + |b|)) := h3
    _ = (1 / 2 : ℝ) * C * |a - b| * (|a| + |b|) := by ring

/-- Symmetric second-order difference FTC bound
$|g(a) - g(b)| \le \frac{1}{2} \|g\|_{C^2([-R, R])} |a - b| (|a| + |b|)$ for $a, b \in [-R, R]$
when $g'(0) = 0$, repairing the sign cancellation in `valnbi.tex` lines 701–702. -/
theorem abs_sub_le_half_c2IntervalNorm_mul_abs_sub_mul_add_abs
    {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R))
    (hdg0 : deriv g 0 = 0)
    {a b : ℝ} (ha : a ∈ Set.Icc (-R) R) (hb : b ∈ Set.Icc (-R) R) :
    |g a - g b| ≤
      (1 / 2 : ℝ) * c2IntervalNorm (Set.Icc (-R) R) g * |a - b| * (|a| + |b|) := by
  rcases le_total b a with hba | hab
  · exact abs_sub_le_half_c2IntervalNorm_mul_abs_sub_mul_add_abs_of_le hR hg hdg0 ha hb hba
  · rw [abs_sub_comm (g a), abs_sub_comm a, add_comm |a|]
    exact abs_sub_le_half_c2IntervalNorm_mul_abs_sub_mul_add_abs_of_le hR hg hdg0 hb ha hab

/-- Symmetric second-order difference FTC bound
$|g(a) - g(b)| \le \frac{M}{2} |a - b| (|a| + |b|)$ for $a, b \in [-R, R]$. -/
theorem abs_sub_le_half_mul_abs_sub_mul_add_abs
    {R M : ℝ} (hR : 0 < R) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R))
    (hdg0 : deriv g 0 = 0)
    (hM : c2IntervalNorm (Set.Icc (-R) R) g ≤ M)
    {a b : ℝ} (ha : a ∈ Set.Icc (-R) R) (hb : b ∈ Set.Icc (-R) R) :
    |g a - g b| ≤ (M / 2) * |a - b| * (|a| + |b|) := by
  have h := (abs_sub_le_half_c2IntervalNorm_mul_abs_sub_mul_add_abs hR hg hdg0 ha hb).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num)) (abs_nonneg _))
      (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  linarith [show (1 / 2 : ℝ) * M * |a - b| * (|a| + |b|) = (M / 2) * |a - b| * (|a| + |b|) by ring]

private theorem deriv_sub_zero_eq_zero {R : ℝ} (hR : 0 < R) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiffOn ℝ 2 g₁ (Set.Icc (-R) R)) (hg₂ : ContDiffOn ℝ 2 g₂ (Set.Icc (-R) R))
    (hdg₁0 : deriv g₁ 0 = 0) (hdg₂0 : deriv g₂ 0 = 0) :
    deriv (g₁ - g₂) 0 = 0 := by
  have h0_nhds : Set.Icc (-R) R ∈ nhds (0 : ℝ) := Icc_mem_nhds (by linarith) hR
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := mem_of_mem_nhds h0_nhds
  have hd₁ : DifferentiableAt ℝ g₁ 0 :=
    (hg₁.differentiableOn two_ne_zero 0 h0_mem).differentiableAt h0_nhds
  have hd₂ : DifferentiableAt ℝ g₂ 0 :=
    (hg₂.differentiableOn two_ne_zero 0 h0_mem).differentiableAt h0_nhds
  rw [deriv_sub hd₁ hd₂]
  simp [hdg₁0, hdg₂0]

/-- First-order difference bound between two nonlinearities $g_1, g_2$ with $g_1(0) = g_2(0) = 0$:
$|g_1(y) - g_2(y)| \le \|g_1 - g_2\|_{C^2([-R, R])} |y|$ for $y \in [-R, R]$. -/
theorem abs_sub_fun_le_c2IntervalNorm_mul_abs {R : ℝ} (hR : 0 < R) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiffOn ℝ 2 g₁ (Set.Icc (-R) R)) (hg₂ : ContDiffOn ℝ 2 g₂ (Set.Icc (-R) R))
    (hg₁0 : g₁ 0 = 0) (hg₂0 : g₂ 0 = 0)
    {y : ℝ} (hy : y ∈ Set.Icc (-R) R) :
    |g₁ y - g₂ y| ≤ c2IntervalNorm (Set.Icc (-R) R) (g₁ - g₂) * |y| :=
  abs_le_c2IntervalNorm_mul_abs hR (hg₁.sub hg₂) (by simp [hg₁0, hg₂0]) hy

/-- Second-order difference bound between two nonlinearities $g_1, g_2$ with
$g_1(0) = g_2(0) = g_1'(0) = g_2'(0) = 0$:
$|g_1(y) - g_2(y)| \le \frac{1}{2} \|g_1 - g_2\|_{C^2([-R, R])} y^2$ for $y \in [-R, R]$. -/
theorem abs_sub_fun_le_half_c2IntervalNorm_mul_sq {R : ℝ} (hR : 0 < R) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiffOn ℝ 2 g₁ (Set.Icc (-R) R)) (hg₂ : ContDiffOn ℝ 2 g₂ (Set.Icc (-R) R))
    (hg₁0 : g₁ 0 = 0) (hg₂0 : g₂ 0 = 0)
    (hdg₁0 : deriv g₁ 0 = 0) (hdg₂0 : deriv g₂ 0 = 0)
    {y : ℝ} (hy : y ∈ Set.Icc (-R) R) :
    |g₁ y - g₂ y| ≤ (1 / 2 : ℝ) * c2IntervalNorm (Set.Icc (-R) R) (g₁ - g₂) * y ^ 2 :=
  abs_le_half_c2IntervalNorm_mul_sq hR (hg₁.sub hg₂) (by simp [hg₁0, hg₂0])
    (deriv_sub_zero_eq_zero hR hg₁ hg₂ hdg₁0 hdg₂0) hy

/-- Cauchy–Schwarz inequality on $L^2(\mathbb{R}^d)$ in integral form:
$\int_{\mathbb{R}^d} |u(x)| |v(x)|\,\mathrm{d}x \le \|u\|_{L^2} \|v\|_{L^2}$. -/
theorem integral_abs_mul_le_sqrt_mul_sqrt {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ∫ x, |u x| * |v x| ≤ Real.sqrt (∫ x, u x ^ 2) * Real.sqrt (∫ x, v x ^ 2) := by
  have h2 : (ENNReal.ofReal (2 : ℝ)) = 2 := by norm_num
  have hu_abs : MemLp (fun x ↦ |u x|) (ENNReal.ofReal (2 : ℝ)) volume := by
    rw [h2]
    exact hu.abs
  have hv_abs : MemLp (fun x ↦ |v x|) (ENNReal.ofReal (2 : ℝ)) volume := by
    rw [h2]
    exact hv.abs
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two
    (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ ↦ abs_nonneg _)
    hu_abs hv_abs
  have hu_sq : ∫ x, |u x| ^ (2 : ℝ) = ∫ x, u x ^ 2 := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.rpow_two, sq_abs]
  have hv_sq : ∫ x, |v x| ^ (2 : ℝ) = ∫ x, v x ^ 2 := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.rpow_two, sq_abs]
  rw [hu_sq, hv_sq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hholder
  exact hholder

private theorem integrable_sq_of_memLp_two {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLp u 2 volume) :
    Integrable (fun x ↦ u x ^ 2) volume :=
  hu.integrable_sq

private theorem aestronglyMeasurable_comp_of_continuousOn_Icc {d : ℕ} {R : ℝ} (hR : 0 < R)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-R) R))
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : AEStronglyMeasurable w volume)
    (hwR : ∀ᵐ x, w x ∈ Set.Icc (-R) R) :
    AEStronglyMeasurable (fun x ↦ g (w x)) volume := by
  have hle : (-R : ℝ) ≤ R := by linarith
  let g_clamp : ℝ → ℝ := fun z ↦ g (Set.projIcc (-R) R hle z : ℝ)
  have hg_cont : Continuous g_clamp :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun z ↦ (Set.projIcc (-R) R hle z).2
  refine (hg_cont.comp_aestronglyMeasurable hw).congr ?_
  filter_upwards [hwR] with x hx
  simp only [g_clamp, Set.projIcc_of_mem hle hx]

/-- $L^2(\mathbb{R}^d)$ membership and norm bound for the Nemytskii operator $x \mapsto g(w(x))$. -/
theorem nemytskii_memLp_two_and_integral_sq_le {d : ℕ} {R M : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R)) (hg0 : g 0 = 0)
    (hM : c2IntervalNorm (Set.Icc (-R) R) g ≤ M)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : MemLp w 2 volume)
    (hwR : ∀ᵐ x, w x ∈ Set.Icc (-R) R) :
    MemLp (fun x ↦ g (w x)) 2 volume ∧
      ∫ x, (g (w x)) ^ 2 ≤ M ^ 2 * ∫ x, w x ^ 2 := by
  have hmeas : AEStronglyMeasurable (fun x ↦ g (w x)) volume :=
    aestronglyMeasurable_comp_of_continuousOn_Icc hR hg.continuousOn hw.aestronglyMeasurable hwR
  have hmem : MemLp (fun x ↦ g (w x)) 2 volume := by
    refine (hw.norm.const_mul M).mono' hmeas ?_
    filter_upwards [hwR] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_le_mul_abs hR hg hg0 hM hx
  refine ⟨hmem, ?_⟩
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_sq_of_memLp_two hmem)
    ((integrable_sq_of_memLp_two hw).const_mul (M ^ 2)) ?_
  filter_upwards [hwR] with x hx
  have hpt := abs_le_mul_abs hR hg hg0 hM hx
  have hsq : |g (w x)| ^ 2 ≤ (M * |w x|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hpt 2
  simpa only [sq_abs, mul_pow] using hsq

/-- $L^1(\mathbb{R}^d)$ Nemytskii bound:
$\|g(w)\|_{L^1(\mathbb{R}^d)} \le \frac{M}{2} \|w\|_{L^2(\mathbb{R}^d)}^2$. -/
theorem nemytskii_integrable_and_integral_abs_le {d : ℕ} {R M : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R)) (hg0 : g 0 = 0) (hdg0 : deriv g 0 = 0)
    (hM : c2IntervalNorm (Set.Icc (-R) R) g ≤ M)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : MemLp w 2 volume)
    (hwR : ∀ᵐ x, w x ∈ Set.Icc (-R) R) :
    Integrable (fun x ↦ g (w x)) volume ∧
      ∫ x, |g (w x)| ≤ (M / 2) * ∫ x, w x ^ 2 := by
  have hmeas : AEStronglyMeasurable (fun x ↦ g (w x)) volume :=
    aestronglyMeasurable_comp_of_continuousOn_Icc hR hg.continuousOn hw.aestronglyMeasurable hwR
  have hw_sq : Integrable (fun x ↦ w x ^ 2) volume := integrable_sq_of_memLp_two hw
  have hint : Integrable (fun x ↦ g (w x)) volume := by
    refine (hw_sq.const_mul (M / 2)).mono' hmeas ?_
    filter_upwards [hwR] with x hx
    rw [Real.norm_eq_abs]
    exact abs_le_half_mul_sq hR hg hg0 hdg0 hM hx
  refine ⟨hint, ?_⟩
  rw [← integral_const_mul]
  refine integral_mono_ae hint.abs (hw_sq.const_mul (M / 2)) ?_
  filter_upwards [hwR] with x hx
  exact abs_le_half_mul_sq hR hg hg0 hdg0 hM hx

/-- $L^2(\mathbb{R}^d)$ difference bound for the Nemytskii operator:
$\|g(w_1) - g(w_2)\|_{L^2(\mathbb{R}^d)}^2 \le M^2 \|w_1 - w_2\|_{L^2(\mathbb{R}^d)}^2$. -/
theorem nemytskii_sub_memLp_two_and_integral_sq_le {d : ℕ} {R M : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R)) (hM : c2IntervalNorm (Set.Icc (-R) R) g ≤ M)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw₁ : MemLp w₁ 2 volume) (hw₂ : MemLp w₂ 2 volume)
    (hw₁R : ∀ᵐ x, w₁ x ∈ Set.Icc (-R) R) (hw₂R : ∀ᵐ x, w₂ x ∈ Set.Icc (-R) R) :
    MemLp (fun x ↦ g (w₁ x) - g (w₂ x)) 2 volume ∧
      ∫ x, (g (w₁ x) - g (w₂ x)) ^ 2 ≤ M ^ 2 * ∫ x, (w₁ x - w₂ x) ^ 2 := by
  have hmeas : AEStronglyMeasurable (fun x ↦ g (w₁ x) - g (w₂ x)) volume :=
    (aestronglyMeasurable_comp_of_continuousOn_Icc hR hg.continuousOn
        hw₁.aestronglyMeasurable hw₁R).sub
      (aestronglyMeasurable_comp_of_continuousOn_Icc hR hg.continuousOn
        hw₂.aestronglyMeasurable hw₂R)
  have hdiff_mem : MemLp (fun x ↦ w₁ x - w₂ x) 2 volume := hw₁.sub hw₂
  have hmem : MemLp (fun x ↦ g (w₁ x) - g (w₂ x)) 2 volume := by
    refine (hdiff_mem.norm.const_mul M).mono' hmeas ?_
    filter_upwards [hw₁R, hw₂R] with x hx₁ hx₂
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_sub_le_mul_abs_sub hR hg hM hx₁ hx₂
  refine ⟨hmem, ?_⟩
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_sq_of_memLp_two hmem)
    ((integrable_sq_of_memLp_two hdiff_mem).const_mul (M ^ 2)) ?_
  filter_upwards [hw₁R, hw₂R] with x hx₁ hx₂
  have hpt := abs_sub_le_mul_abs_sub hR hg hM hx₁ hx₂
  have hsq : |g (w₁ x) - g (w₂ x)| ^ 2 ≤ (M * |w₁ x - w₂ x|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hpt 2
  simpa only [sq_abs, mul_pow] using hsq

/-- $L^1(\mathbb{R}^d)$ Nemytskii contraction bound:
$\|g(w_1) - g(w_2)\|_{L^1} \le \frac{M}{2} \|w_1 - w_2\|_{L^2} (\|w_1\|_{L^2} + \|w_2\|_{L^2})$. -/
theorem nemytskii_sub_integrable_and_integral_abs_le {d : ℕ} {R M : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-R) R)) (hdg0 : deriv g 0 = 0)
    (hM : c2IntervalNorm (Set.Icc (-R) R) g ≤ M)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw₁ : MemLp w₁ 2 volume) (hw₂ : MemLp w₂ 2 volume)
    (hw₁R : ∀ᵐ x, w₁ x ∈ Set.Icc (-R) R) (hw₂R : ∀ᵐ x, w₂ x ∈ Set.Icc (-R) R) :
    Integrable (fun x ↦ g (w₁ x) - g (w₂ x)) volume ∧
      ∫ x, |g (w₁ x) - g (w₂ x)| ≤
        (M / 2) * Real.sqrt (∫ x, (w₁ x - w₂ x) ^ 2) *
          (Real.sqrt (∫ x, w₁ x ^ 2) + Real.sqrt (∫ x, w₂ x ^ 2)) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ g (w₁ x) - g (w₂ x)) volume :=
    (aestronglyMeasurable_comp_of_continuousOn_Icc hR hg.continuousOn
        hw₁.aestronglyMeasurable hw₁R).sub
      (aestronglyMeasurable_comp_of_continuousOn_Icc hR hg.continuousOn
        hw₂.aestronglyMeasurable hw₂R)
  have hdiff_mem : MemLp (fun x ↦ w₁ x - w₂ x) 2 volume := hw₁.sub hw₂
  have hint_p1 : Integrable (fun x ↦ |w₁ x - w₂ x| * |w₁ x|) volume :=
    hdiff_mem.norm.integrable_mul hw₁.norm
  have hint_p2 : Integrable (fun x ↦ |w₁ x - w₂ x| * |w₂ x|) volume :=
    hdiff_mem.norm.integrable_mul hw₂.norm
  have hdom : Integrable (fun x ↦ (M / 2) * (|w₁ x - w₂ x| * |w₁ x| + |w₁ x - w₂ x| * |w₂ x|))
      volume :=
    (hint_p1.add hint_p2).const_mul (M / 2)
  have hint : Integrable (fun x ↦ g (w₁ x) - g (w₂ x)) volume := by
    refine hdom.mono' hmeas ?_
    filter_upwards [hw₁R, hw₂R] with x hx₁ hx₂
    rw [Real.norm_eq_abs]
    have hpt := abs_sub_le_half_mul_abs_sub_mul_add_abs hR hg hdg0 hM hx₁ hx₂
    linarith [show (M / 2) * |w₁ x - w₂ x| * (|w₁ x| + |w₂ x|) =
      (M / 2) * (|w₁ x - w₂ x| * |w₁ x| + |w₁ x - w₂ x| * |w₂ x|) by ring]
  refine ⟨hint, ?_⟩
  have hmono : ∫ x, |g (w₁ x) - g (w₂ x)| ≤
      ∫ x, (M / 2) * (|w₁ x - w₂ x| * |w₁ x| + |w₁ x - w₂ x| * |w₂ x|) := by
    refine integral_mono_ae hint.abs hdom ?_
    filter_upwards [hw₁R, hw₂R] with x hx₁ hx₂
    have hpt := abs_sub_le_half_mul_abs_sub_mul_add_abs hR hg hdg0 hM hx₁ hx₂
    linarith [show (M / 2) * |w₁ x - w₂ x| * (|w₁ x| + |w₂ x|) =
      (M / 2) * (|w₁ x - w₂ x| * |w₁ x| + |w₁ x - w₂ x| * |w₂ x|) by ring]
  rw [integral_const_mul, integral_add hint_p1 hint_p2] at hmono
  have hcs1 := integral_abs_mul_le_sqrt_mul_sqrt hdiff_mem hw₁
  have hcs2 := integral_abs_mul_le_sqrt_mul_sqrt hdiff_mem hw₂
  have hM_nonneg : 0 ≤ M / 2 := by
    have h0 := c2IntervalNorm_nonneg (Set.Icc (-R) R) g
    linarith
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add hcs1 hcs2) hM_nonneg
  calc ∫ x, |g (w₁ x) - g (w₂ x)|
      ≤ (M / 2) * ((∫ x, |w₁ x - w₂ x| * |w₁ x|) + ∫ x, |w₁ x - w₂ x| * |w₂ x|) := hmono
    _ ≤ (M / 2) * (Real.sqrt (∫ x, (w₁ x - w₂ x) ^ 2) * Real.sqrt (∫ x, w₁ x ^ 2) +
          Real.sqrt (∫ x, (w₁ x - w₂ x) ^ 2) * Real.sqrt (∫ x, w₂ x ^ 2)) := hcomb
    _ = (M / 2) * Real.sqrt (∫ x, (w₁ x - w₂ x) ^ 2) *
          (Real.sqrt (∫ x, w₁ x ^ 2) + Real.sqrt (∫ x, w₂ x ^ 2)) := by ring

/-- $L^2(\mathbb{R}^d)$ and $L^1(\mathbb{R}^d)$ continuity bounds for $g \mapsto g \circ w$:
$\|g_1(w) - g_2(w)\|_{L^2}^2 \le \|g_1 - g_2\|_{C^2(I)}^2 \|w\|_{L^2}^2$ and
$\|g_1(w) - g_2(w)\|_{L^1} \le \frac{1}{2} \|g_1 - g_2\|_{C^2(I)} \|w\|_{L^2}^2$. -/
theorem nemytskii_sub_fun_bounds {d : ℕ} {R : ℝ} (hR : 0 < R) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiffOn ℝ 2 g₁ (Set.Icc (-R) R)) (hg₂ : ContDiffOn ℝ 2 g₂ (Set.Icc (-R) R))
    (hg₁0 : g₁ 0 = 0) (hg₂0 : g₂ 0 = 0)
    (hdg₁0 : deriv g₁ 0 = 0) (hdg₂0 : deriv g₂ 0 = 0)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : MemLp w 2 volume)
    (hwR : ∀ᵐ x, w x ∈ Set.Icc (-R) R) :
    MemLp (fun x ↦ g₁ (w x) - g₂ (w x)) 2 volume ∧
      Integrable (fun x ↦ g₁ (w x) - g₂ (w x)) volume ∧
      ∫ x, (g₁ (w x) - g₂ (w x)) ^ 2 ≤
        (c2IntervalNorm (Set.Icc (-R) R) (g₁ - g₂)) ^ 2 * ∫ x, w x ^ 2 ∧
      ∫ x, |g₁ (w x) - g₂ (w x)| ≤
        (1 / 2 : ℝ) * c2IntervalNorm (Set.Icc (-R) R) (g₁ - g₂) * ∫ x, w x ^ 2 := by
  have hd0 : deriv (g₁ - g₂) 0 = 0 := deriv_sub_zero_eq_zero hR hg₁ hg₂ hdg₁0 hdg₂0
  have h1 := nemytskii_memLp_two_and_integral_sq_le hR (hg₁.sub hg₂) (by simp [hg₁0, hg₂0])
    le_rfl hw hwR
  have h2 := nemytskii_integrable_and_integral_abs_le hR (hg₁.sub hg₂) (by simp [hg₁0, hg₂0])
    hd0 le_rfl hw hwR
  refine ⟨h1.1, h2.1, h1.2, ?_⟩
  have h2' : ∫ x, |g₁ (w x) - g₂ (w x)| ≤
      c2IntervalNorm (Set.Icc (-R) R) (g₁ - g₂) / 2 * ∫ x, w x ^ 2 := h2.2
  linarith [h2', show c2IntervalNorm (Set.Icc (-R) R) (g₁ - g₂) / 2 * ∫ x, w x ^ 2 =
    (1 / 2 : ℝ) * c2IntervalNorm (Set.Icc (-R) R) (g₁ - g₂) * ∫ x, w x ^ 2 by ring]

/-- Pointwise counterexample to the intermediate inequality at lines 701–702 of `valnbi.tex`:
for the admissible cubic nonlinearity $g(z) = z^3$ on $I = [-1, 1]$ (with $M = 10$) and
$a = -1/2, b = 1/2 \in I$, the printed upper bound
$\frac{1}{2} \|g''\|_{C(I)} |(b - a)(a + b)|$ vanishes while $|g(b) - g(a)| = 1/4 > 0$. -/
theorem erratum_lines_701_702_counterexample :
    let g : ℝ → ℝ := fun z ↦ z ^ 3
    let a : ℝ := -(1 / 2 : ℝ)
    let b : ℝ := (1 / 2 : ℝ)
    IsAdmissibleNonlinearity (Set.Icc (-1) 1) 10 g ∧
      a ∈ Set.Icc (-1) 1 ∧ b ∈ Set.Icc (-1) 1 ∧
      (1 / 2 : ℝ) * supNormOn (Set.Icc (-1) 1) (deriv (deriv g)) * |(b - a) * (a + b)| = 0 ∧
      |g b - g a| = 1 / 4 ∧
      (1 / 2 : ℝ) * supNormOn (Set.Icc (-1) 1) (deriv (deriv g)) * |(b - a) * (a + b)| <
        |g b - g a| := by
  set g : ℝ → ℝ := fun z ↦ z ^ 3
  set a : ℝ := -(1 / 2 : ℝ)
  set b : ℝ := (1 / 2 : ℝ)
  have hg : ContDiff ℝ 2 g := by dsimp only [g]; fun_prop
  have hderiv1 : deriv g = fun z ↦ 3 * z ^ 2 := by
    ext z
    have h : HasDerivAt g (3 * z ^ 2) z := by
      convert hasDerivAt_pow 3 z using 1
    exact h.deriv
  have hderiv2 : deriv (deriv g) = fun z ↦ 6 * z := by
    rw [hderiv1]
    ext z
    have h : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (6 * z) z := by
      convert (hasDerivAt_pow 2 z).const_mul 3 using 1
      ring
    exact h.deriv
  have hsup0 : supNormOn (Set.Icc (-1) 1) g ≤ 1 := by
    refine csSup_le ⟨|g 0|, 0, by norm_num, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have habs : |z| ≤ 1 := abs_le.mpr hz
    dsimp only [g]
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg z) habs
  have hsup1 : supNormOn (Set.Icc (-1) 1) (deriv g) ≤ 3 := by
    refine csSup_le ⟨|deriv g 0|, 0, by norm_num, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have habs : |z| ≤ 1 := abs_le.mpr hz
    dsimp only
    rw [hderiv1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
    nlinarith [pow_le_one₀ (n := 2) (abs_nonneg z) habs]
  have hsup2 : supNormOn (Set.Icc (-1) 1) (deriv (deriv g)) ≤ 6 := by
    refine csSup_le ⟨|deriv (deriv g) 0|, 0, by norm_num, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have habs : |z| ≤ 1 := abs_le.mpr hz
    dsimp only
    rw [hderiv2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith
  have hadm : IsAdmissibleNonlinearity (Set.Icc (-1) 1) 10 g := by
    refine ⟨by norm_num, hg.contDiffOn, by norm_num [g], ?_, ?_,
      ⟨1, by norm_num, by norm_num [g]⟩⟩
    · rw [hderiv1]
      norm_num
    · rw [c2IntervalNorm_Icc_eq_global (by norm_num : (0 : ℝ) < 1) hg]
      linarith
  have hab_zero : |(b - a) * (a + b)| = 0 := by
    dsimp only [a, b]
    norm_num
  have hval : |g b - g a| = 1 / 4 := by
    dsimp only [g, a, b]
    norm_num
  refine ⟨hadm, by norm_num [a], by norm_num [b], ?_, hval, ?_⟩
  · rw [hab_zero, mul_zero]
  · rw [hab_zero, mul_zero, hval]
    norm_num

end Papers.arxiv_2603_07804
