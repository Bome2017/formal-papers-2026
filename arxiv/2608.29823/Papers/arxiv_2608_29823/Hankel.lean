/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen-Cung, Binh T. Nguyen,
   "Inertia-Sensitive Kreiss Bounds for $J$-Selfadjoint Matrices", arXiv:2608.29823 (v1),
   https://arxiv.org/abs/2608.29823. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29823.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff

/-!
# Boundary Fourier Formula and Symbol Norm Bound for Hankel Operators

Formalizes the first part of Section 3 of `arXiv:2608.29823v1`
(*Inertia-Sensitive Kreiss Bounds for $J$-Selfadjoint Matrices*), establishing the boundary
Fourier representation (`\eqref{eq:hankel-fourier-coefficient}`) and the symbol operator-norm
bound (`\eqref{eq:hankel-operator-norm}`): for a Hankel operator $H = [b_{i+j}]_{i,j \ge 0}$ on
$\ell^2(\mathbb{N}_0)$ whose generating function $F(w) = \sum_{m \ge 0} b_m w^m$ extends
continuously to $\overline{\mathbb{D}}$,
$$
b_m = \frac{1}{2\pi}\int_0^{2\pi} F(e^{\mathrm{i}t})e^{-\mathrm{i}mt}\,dt
\qquad\text{and}\qquad
\lVert H \rVert \le \max_{|w|=1} |F(w)|.
$$

## Main declarations

- `Papers.arxiv_2608_29823.hankel_fourier_coeff`: boundary Fourier representation
  (`\eqref{eq:hankel-fourier-coefficient}`) of $b_m$.
- `Papers.arxiv_2608_29823.circleMaxNorm`: maximum modulus $\max_{|w|=1} |F(w)|$.
- `Papers.arxiv_2608_29823.hankel_opNorm_le`: symbol norm bound $\lVert H \rVert \le M$
  (`\eqref{eq:hankel-operator-norm}`).

## Source correspondence

- `main.tex` (`arXiv:2608.29823v1`):
  - : `hankel_fourier_coeff`.
  - : `hankel_opNorm_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Real
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2608_29823

/-! ### Part 1: Boundary Fourier Formula and Operator Norm Bound -/

private lemma hasFPowerSeriesOnBall_hankelGenFun (H : Ell2 →L[ℂ] Ell2) :
    HasFPowerSeriesOnBall (hankelGenFun H) (FormalMultilinearSeries.ofScalars ℂ (hankelSeq H))
      0 (1 : ℝ≥0) where
  r_le := by
    refine FormalMultilinearSeries.le_radius_of_bound _ ‖H (stdBasis 0)‖ fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, hankelSeq_apply]
    simpa [mul_one] using lp.norm_apply_le_norm (p := 2) (by norm_num) (H (stdBasis 0)) n
  r_pos := zero_lt_one
  hasSum := fun {y} hy ↦ by
    have hy' : ‖y‖ < 1 := by
      have hcoe : (‖y‖ₑ : ℝ≥0∞) < ((1 : ℝ≥0) : ℝ≥0∞) := by simpa using hy
      exact NNReal.coe_lt_coe.mp (eNorm_lt_coe.mp hcoe)
    have hsum := (summable_hankelSeq_mul_pow H hy').of_norm.hasSum
    rw [hankelGenFun_def, zero_add]
    refine hsum.congr_fun fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

private lemma diffContOnCl_of_extension {H : Ell2 →L[ℂ] Ell2} {F : ℂ → ℂ}
    (hF_cont : ContinuousOn F (closedBall 0 1))
    (hF_eq : ∀ w ∈ ball (0 : ℂ) 1, F w = hankelGenFun H w) :
    DiffContOnCl ℂ F (ball 0 1) := by
  have han : AnalyticOnNhd ℂ (hankelGenFun H) (ball (0 : ℂ) 1) := by
    have h1 := (hasFPowerSeriesOnBall_hankelGenFun H).analyticOnNhd
    have heb : Metric.eball (0 : ℂ) (((1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = ball (0 : ℂ) 1 := by
      rw [Metric.eball_coe]
      norm_num
    rwa [← heb]
  have hdiff_gen : DifferentiableOn ℂ (hankelGenFun H) (ball 0 1) := han.differentiableOn
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · exact (hdiff_gen z hz).congr (fun w hw ↦ hF_eq w hw) (hF_eq z hz)
  · rw [closure_ball (0 : ℂ) one_ne_zero]
    exact hF_cont

private lemma hankel_fourier_coeff_radius {H : Ell2 →L[ℂ] Ell2} {F : ℂ → ℂ}
    (hdiff : DiffContOnCl ℂ F (ball 0 1))
    (hF_eq : ∀ w ∈ ball (0 : ℂ) 1, F w = hankelGenFun H w)
    (m : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (r : ℂ) ^ m * hankelSeq H m =
      (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        F (circleMap 0 r t) * Complex.exp (-((m : ℂ) * t * I)) := by
  let R : ℝ≥0 := ⟨r, hr0.le⟩
  have hR0 : (0 : ℝ≥0) < R := hr0
  have hps_F : HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 r) 0 (R : ℝ≥0∞) := by
    change HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 (R : ℝ)) 0 (R : ℝ≥0∞)
    exact DiffContOnCl.hasFPowerSeriesOnBall (hdiff.mono (Metric.ball_subset_ball hr1.le)) hR0
  have hps_gen : HasFPowerSeriesOnBall F
      (FormalMultilinearSeries.ofScalars ℂ (hankelSeq H)) 0 (R : ℝ≥0∞) := by
    have hsub : (R : ℝ≥0∞) ≤ ((1 : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr (Subtype.mk_le_mk.mpr hr1.le)
    refine ((hasFPowerSeriesOnBall_hankelGenFun H).mono (ENNReal.coe_pos.mpr hR0)
      hsub).congr fun w hw ↦ ?_
    have hw_eb : w ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := hw
    rw [Metric.eball_coe] at hw_eb
    have hw1 : w ∈ ball (0 : ℂ) 1 := Metric.ball_subset_ball hr1.le hw_eb
    exact (hF_eq w hw1).symm
  have hser := (hps_F.hasFPowerSeriesAt).eq_formalMultilinearSeries hps_gen.hasFPowerSeriesAt
  have hcoeff : (cauchyPowerSeries F 0 r).coeff m = hankelSeq H m := by
    rw [hser, FormalMultilinearSeries.coeff_ofScalars]
  rw [TauCeti.coeff_cauchyPowerSeries F 0 hr0.ne' m] at hcoeff
  rw [← hcoeff, smul_eq_mul]
  have hint_eq : (∫ θ in (0 : ℝ)..2 * π,
      circleMap 0 r θ ^ (-(m : ℤ)) • F (circleMap 0 r θ)) =
      ((r : ℂ) ^ m)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        F (circleMap 0 r t) * Complex.exp (-((m : ℂ) * t * I)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hexp_mul : ((r : ℂ) * Complex.exp (↑t * I)) ^ (m : ℤ) =
        (r : ℂ) ^ m * Complex.exp (↑m * (↑t * I)) := by
      rw [zpow_natCast, mul_pow, ← Complex.exp_nat_mul]
    have hexp_neg : (Complex.exp (↑m * (↑t * I)))⁻¹ = Complex.exp (-((m : ℂ) * ↑t * I)) := by
      rw [← Complex.exp_neg, mul_assoc]
    calc circleMap 0 r t ^ (-(m : ℤ)) • F (circleMap 0 r t)
      _ = ((r : ℂ) * Complex.exp (↑t * I)) ^ (-(m : ℤ)) * F (circleMap 0 r t) := by
          simp [circleMap]
      _ = ((r : ℂ) ^ m * Complex.exp (↑m * (↑t * I)))⁻¹ * F (circleMap 0 r t) := by
          rw [zpow_neg, hexp_mul]
      _ = ((r : ℂ) ^ m)⁻¹ * (F (circleMap 0 r t) * Complex.exp (-((m : ℂ) * ↑t * I))) := by
          rw [mul_inv, hexp_neg]; ring
  rw [hint_eq]
  have hrm : (r : ℂ) ^ m ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr hr0.ne')
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hrm, hpi]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring_nf

/-- Boundary Fourier representation (`\eqref{eq:hankel-fourier-coefficient}`):
if $F$ extends $F_H$ continuously to $\overline{\mathbb{D}}$, then
$b_m = \frac{1}{2\pi} \int_0^{2\pi} F(e^{it}) e^{-imt} \, dt$. -/
theorem hankel_fourier_coeff {H : Ell2 →L[ℂ] Ell2} {F : ℂ → ℂ}
    (hF_cont : ContinuousOn F (closedBall 0 1))
    (hF_eq : ∀ w ∈ ball (0 : ℂ) 1, F w = hankelGenFun H w) (m : ℕ) :
    hankelSeq H m =
      (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, F (Complex.exp (t * I)) *
        Complex.exp (-((m : ℂ) * t * I)) := by
  have hdiff : DiffContOnCl ℂ F (ball 0 1) := diffContOnCl_of_extension hF_cont hF_eq
  have hlhs : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ m * hankelSeq H m) (𝓝[<] (1 : ℝ))
      (𝓝 (hankelSeq H m)) := by
    have hcont : Continuous fun r : ℝ ↦ (r : ℂ) ^ m * hankelSeq H m := by fun_prop
    simpa using (hcont.continuousWithinAt (s := Set.Iio 1) (x := 1)).tendsto
  have hF_unif : TendstoUniformlyOn
      (fun (r : ℝ) (t : ℝ) ↦ F (circleMap 0 r t) * Complex.exp (-((m : ℂ) * t * I)))
      (fun (t : ℝ) ↦ F (circleMap 0 1 t) * Complex.exp (-((m : ℂ) * t * I)))
      (𝓝[<] (1 : ℝ)) (Set.uIcc (0 : ℝ) (2 * π)) := by
    have huc : UniformContinuousOn F (closedBall (0 : ℂ) 1) :=
      (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hF_cont
    rw [Metric.uniformContinuousOn_iff] at huc
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ0, hδ⟩ := huc ε hε
    have hnhds : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ioo (1 - min δ 1) 1 :=
      Ioo_mem_nhdsLT (sub_lt_self 1 (lt_min hδ0 zero_lt_one))
    filter_upwards [hnhds] with r ⟨hr_lo, hr_hi⟩ t _
    have hr_nonneg : 0 ≤ r := by linarith [min_le_right δ 1]
    have hmem1 : circleMap 0 1 t ∈ closedBall (0 : ℂ) 1 := by simp [circleMap]
    have hmem2 : circleMap 0 r t ∈ closedBall (0 : ℂ) 1 := by
      simp only [mem_closedBall, dist_zero_right, circleMap, zero_add, norm_mul,
        Complex.norm_real, norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hr_nonneg]
      exact hr_hi.le
    have hdist : dist (circleMap 0 1 t) (circleMap 0 r t) < δ := by
      rw [dist_eq_norm, circleMap, circleMap, zero_add, zero_add, ← sub_mul, norm_mul,
        norm_exp_ofReal_mul_I, mul_one]
      have hsub_eq : ((1 : ℝ) : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) := by push_cast; rfl
      rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr_hi)]
      linarith [min_le_left δ 1]
    have hFdist := hδ (circleMap 0 1 t) hmem1 (circleMap 0 r t) hmem2 hdist
    rw [dist_eq_norm] at hFdist ⊢
    rw [← sub_mul, norm_mul]
    have hexp : ‖Complex.exp (-((m : ℂ) * t * I))‖ = 1 := by
      have harg : -((m : ℂ) * (t : ℂ) * I) = (((-(m : ℝ) * t : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
    exact hFdist
  have hcont_r : ∀ᶠ r : ℝ in 𝓝[<] 1,
      ContinuousOn (fun t : ℝ ↦ F (circleMap 0 r t) * Complex.exp (-((m : ℂ) * t * I)))
        (Set.uIcc (0 : ℝ) (2 * π)) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
    refine hF_cont.comp (continuous_circleMap 0 r).continuousOn fun t _ ↦ ?_
    simp [circleMap, abs_of_nonneg hr0.le, hr1.le]
  have hrhs_int := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (μ := volume) hcont_r hF_unif
  have hrhs : Tendsto
      (fun r : ℝ ↦ (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        F (circleMap 0 r t) * Complex.exp (-((m : ℂ) * t * I)))
      (𝓝[<] (1 : ℝ))
      (𝓝 ((2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        F (Complex.exp (t * I)) * Complex.exp (-((m : ℂ) * t * I)))) := by
    have h := hrhs_int.const_mul (2 * π : ℂ)⁻¹
    simpa [circleMap] using h
  have heq : (fun r : ℝ ↦ (r : ℂ) ^ m * hankelSeq H m) =ᶠ[𝓝[<] (1 : ℝ)]
      (fun r : ℝ ↦ (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        F (circleMap 0 r t) * Complex.exp (-((m : ℂ) * t * I))) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    exact hankel_fourier_coeff_radius hdiff hF_eq m hr0 hr1
  exact tendsto_nhds_unique (hlhs.congr' heq) hrhs

/-- Maximum modulus on the unit circle for a function continuous on the closed unit disk. -/
noncomputable def circleMaxNorm (F : ℂ → ℂ) : ℝ :=
  sSup ((fun w : ℂ ↦ ‖F w‖) '' sphere (0 : ℂ) 1)

/-- Definitional expansion of `circleMaxNorm`. -/
theorem circleMaxNorm_def (F : ℂ → ℂ) :
    circleMaxNorm F = sSup ((fun w : ℂ ↦ ‖F w‖) '' sphere (0 : ℂ) 1) := rfl

private lemma circleMaxNorm_nonneg {F : ℂ → ℂ} : 0 ≤ circleMaxNorm F :=
  Real.sSup_nonneg' ⟨‖F 1‖, ⟨1, by simp, rfl⟩, norm_nonneg _⟩

private lemma norm_le_circleMaxNorm {F : ℂ → ℂ}
    (hF_cont : ContinuousOn F (closedBall 0 1)) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    ‖F w‖ ≤ circleMaxNorm F := by
  have hcomp : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖F z‖) (sphere (0 : ℂ) 1) :=
    continuous_norm.comp_continuousOn (hF_cont.mono sphere_subset_closedBall)
  have hbdd : BddAbove ((fun z : ℂ ↦ ‖F z‖) '' sphere (0 : ℂ) 1) :=
    (hcomp.image_of_continuousOn hcont).bddAbove
  exact le_csSup hbdd ⟨w, hw, rfl⟩

private lemma parseval_finset_fourier (x : ℕ → ℂ) (n : ℕ) (g : ℕ → ℤ)
    (hg_inj : Function.Injective g) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        ‖∑ j ∈ Finset.range n, x j * @fourier (2 * π) (g j) (t : AddCircle (2 * π))‖ ^ 2 =
      ∑ j ∈ Finset.range n, ‖x j‖ ^ 2 := by
  have h2pi : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let Xfun : AddCircle (2 * π) → ℂ := fun θ ↦ ∑ j ∈ Finset.range n, x j * @fourier (2 * π) (g j) θ
  have hX_cont : Continuous Xfun :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (map_continuous (@fourier (2 * π) (g j)))
  let Xmap : C(AddCircle (2 * π), ℂ) := ⟨Xfun, hX_cont⟩
  let fLp := ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := 2 * π)) ℂ Xmap
  have hcoe_f : (fLp : AddCircle (2 * π) → ℂ) =ᵐ[AddCircle.haarAddCircle] Xfun :=
    ContinuousMap.coeFn_toLp (AddCircle.haarAddCircle (T := 2 * π)) Xmap
  have hinner_haar :
      ‖fLp‖ ^ 2 = ∫ θ : AddCircle (2 * π), ‖Xfun θ‖ ^ 2 ∂AddCircle.haarAddCircle := by
    have hnorm : ‖fLp‖ ^ 2 = (⟪fLp, fLp⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hnorm, MeasureTheory.L2.inner_def]
    have hint_re := integral_re (𝕜 := ℂ) (L2.integrable_inner fLp fLp)
    have hint_eq :
        (∫ a : AddCircle (2 * π), ⟪(fLp : AddCircle (2 * π) → ℂ) a,
          (fLp : AddCircle (2 * π) → ℂ) a⟫_ℂ ∂AddCircle.haarAddCircle).re =
        ∫ θ : AddCircle (2 * π), ‖(fLp : AddCircle (2 * π) → ℂ) θ‖ ^ 2
          ∂AddCircle.haarAddCircle := by
      calc (∫ a : AddCircle (2 * π), ⟪(fLp : AddCircle (2 * π) → ℂ) a,
              (fLp : AddCircle (2 * π) → ℂ) a⟫_ℂ ∂AddCircle.haarAddCircle).re
        _ = ∫ a : AddCircle (2 * π), RCLike.re ⟪(fLp : AddCircle (2 * π) → ℂ) a,
              (fLp : AddCircle (2 * π) → ℂ) a⟫_ℂ ∂AddCircle.haarAddCircle := hint_re.symm
        _ = ∫ θ : AddCircle (2 * π), ‖(fLp : AddCircle (2 * π) → ℂ) θ‖ ^ 2
              ∂AddCircle.haarAddCircle := by
            refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
            dsimp only
            rw [inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]
            norm_cast
    have hae :
        (fun θ : AddCircle (2 * π) ↦ ‖(fLp : AddCircle (2 * π) → ℂ) θ‖ ^ 2) =ᵐ[
          AddCircle.haarAddCircle]
        fun θ ↦ ‖Xfun θ‖ ^ 2 := by
      filter_upwards [hcoe_f] with θ hθ
      rw [hθ]
    exact hint_eq.trans (integral_congr_ae hae)
  have hCeq : Xmap = ∑ j ∈ Finset.range n, x j • @fourier (2 * π) (g j) := by
    ext θ
    simp [Xmap, Xfun, smul_eq_mul]
  have hf_sum : fLp = ∑ j ∈ Finset.range n, x j • fourierLp (T := 2 * π) 2 (g j) := by
    change ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := 2 * π)) ℂ Xmap = _
    rw [hCeq, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
  have horth := (@orthonormal_fourier (2 * π) h2pi)
  have hnorm_sum : ‖fLp‖ ^ 2 = ∑ j ∈ Finset.range n, ‖x j‖ ^ 2 := by
    rw [hf_sum]
    have h_inner_eq : ⟪∑ j ∈ Finset.range n, x j • fourierLp (T := 2 * π) 2 (g j),
        ∑ j ∈ Finset.range n, x j • fourierLp (T := 2 * π) 2 (g j)⟫_ℂ =
        ∑ j ∈ Finset.range n, ((‖x j‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_sum]
      simp_rw [sum_inner, inner_smul_left, inner_smul_right]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_eq_single j]
      · have hunit : ‖fourierLp (T := 2 * π) 2 (g j)‖ = 1 := horth.1 (g j)
        rw [inner_self_eq_norm_sq_to_K, hunit]
        simp [Complex.conj_mul']
      · intro k _ hkj
        rw [horth.2 (hg_inj.ne hkj), mul_zero, mul_zero]
      · intro hjn; exact absurd hj hjn
    have hre := congrArg Complex.re h_inner_eq
    have hlhs_re : ‖∑ j ∈ Finset.range n, x j • fourierLp (T := 2 * π) 2 (g j)‖ ^ 2 =
        (⟪∑ j ∈ Finset.range n, x j • fourierLp (T := 2 * π) 2 (g j),
          ∑ j ∈ Finset.range n, x j • fourierLp (T := 2 * π) 2 (g j)⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hlhs_re, hre]
    simp only [Complex.re_sum, Complex.ofReal_re]
  have hhaar_int : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, ‖Xfun t‖ ^ 2 =
      ∫ θ : AddCircle (2 * π), ‖Xfun θ‖ ^ 2 ∂AddCircle.haarAddCircle := by
    rw [AddCircle.integral_haarAddCircle, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← AddCircle.integral_preimage (2 * π) 0 (fun θ ↦ ‖Xfun θ‖ ^ 2), zero_add, smul_eq_mul]
  linarith [hinner_haar, hnorm_sum, hhaar_int]

/-- Symbol operator-norm bound (`\eqref{eq:hankel-operator-norm}`):
$\|H\| \le \max_{|w|=1} |F(w)|$. -/
theorem hankel_opNorm_le {H : Ell2 →L[ℂ] Ell2} {F : ℂ → ℂ}
    (hH : IsHankelOperator H) (hF_cont : ContinuousOn F (closedBall 0 1))
    (hF_eq : ∀ w ∈ ball (0 : ℂ) 1, F w = hankelGenFun H w) :
    ‖H‖ ≤ circleMaxNorm F := by
  have hseq := (isHankelOperator_iff_hankelSeq H).mp hH
  set M := circleMaxNorm F
  have hM0 : 0 ≤ M := circleMaxNorm_nonneg
  have hfin_bound : ∀ (n m : ℕ) (x y : Ell2),
      ‖⟪∑ i ∈ Finset.range m, y i • stdBasis i, H (∑ j ∈ Finset.range n, x j • stdBasis j)⟫_ℂ‖ ≤
        M * ‖x‖ * ‖y‖ := by
    intro n m x y
    let xN : Ell2 := ∑ j ∈ Finset.range n, x j • stdBasis j
    let yM : Ell2 := ∑ i ∈ Finset.range m, y i • stdBasis i
    have hinner : ⟪yM, H xN⟫_ℂ =
        (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
          F (Complex.exp (t * I)) *
            (∑ j ∈ Finset.range n, x j * Complex.exp (-((j : ℂ) * t * I))) *
            (∑ i ∈ Finset.range m, star (y i) * Complex.exp (-((i : ℂ) * t * I))) := by
      have hconv : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range n,
          star (y i) * (x j * ⟪stdBasis i, H (stdBasis j)⟫_ℂ) =
            (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
              F (Complex.exp (t * I)) *
                (x j * Complex.exp (-((j : ℂ) * t * I))) *
                (star (y i) * Complex.exp (-((i : ℂ) * t * I))) := by
        intro i _ j _
        rw [hseq i j, hankel_fourier_coeff hF_cont hF_eq (i + j)]
        have hint : (∫ t in (0 : ℝ)..2 * π,
            F (Complex.exp (t * I)) * (x j * Complex.exp (-((j : ℂ) * t * I))) *
              (star (y i) * Complex.exp (-((i : ℂ) * t * I)))) =
            (star (y i) * x j) * ∫ t in (0 : ℝ)..2 * π,
              F (Complex.exp (t * I)) * Complex.exp (-(((i + j : ℕ) : ℂ) * t * I)) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          have hexp : Complex.exp (-((j : ℂ) * t * I)) * Complex.exp (-((i : ℂ) * t * I)) =
              Complex.exp (-(((i + j : ℕ) : ℂ) * t * I)) := by
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          calc F (Complex.exp (t * I)) * (x j * Complex.exp (-((j : ℂ) * t * I))) *
                (star (y i) * Complex.exp (-((i : ℂ) * t * I)))
            _ = (star (y i) * x j) * (F (Complex.exp (t * I)) *
                  (Complex.exp (-((j : ℂ) * t * I)) * Complex.exp (-((i : ℂ) * t * I)))) := by
                ring
            _ = (star (y i) * x j) *
                  (F (Complex.exp (t * I)) * Complex.exp (-(((i + j : ℕ) : ℂ) * t * I))) := by
                rw [hexp]
        rw [hint]
        ring
      have hint_item : ∀ i j : ℕ, IntervalIntegrable (fun t : ℝ ↦
          F (Complex.exp (t * I)) * (x j * Complex.exp (-((j : ℂ) * t * I))) *
            (star (y i) * Complex.exp (-((i : ℂ) * t * I)))) volume 0 (2 * π) := by
        intro i j
        refine ContinuousOn.intervalIntegrable ?_
        refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
        · refine hF_cont.comp (Continuous.continuousOn (by fun_prop)) fun t _ ↦ ?_
          simp [Complex.norm_exp_ofReal_mul_I]
        · exact Continuous.continuousOn (by fun_prop)
        · exact Continuous.continuousOn (by fun_prop)
      have hLHS : ⟪yM, H xN⟫_ℂ =
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
            star (y i) * (x j * ⟪stdBasis i, H (stdBasis j)⟫_ℂ) := by
        simp only [yM, xN, map_sum, map_smul, inner_sum, sum_inner, inner_smul_left,
          inner_smul_right]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← RCLike.star_def]
        ring
      calc ⟪yM, H xN⟫_ℂ
        _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
              star (y i) * (x j * ⟪stdBasis i, H (stdBasis j)⟫_ℂ) := hLHS
        _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
              (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
                F (Complex.exp (t * I)) * (x j * Complex.exp (-((j : ℂ) * t * I))) *
                  (star (y i) * Complex.exp (-((i : ℂ) * t * I))) := by
            refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hconv i hi j hj
        _ = (2 * π : ℂ)⁻¹ * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
              ∫ t in (0 : ℝ)..2 * π,
                F (Complex.exp (t * I)) * (x j * Complex.exp (-((j : ℂ) * t * I))) *
                  (star (y i) * Complex.exp (-((i : ℂ) * t * I))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
        _ = (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
              F (Complex.exp (t * I)) *
                (∑ j ∈ Finset.range n, x j * Complex.exp (-((j : ℂ) * t * I))) *
                (∑ i ∈ Finset.range m, star (y i) * Complex.exp (-((i : ℂ) * t * I))) := by
            congr 1
            have hint1 : ∀ i ∈ Finset.range m,
                (∑ j ∈ Finset.range n, ∫ t in (0 : ℝ)..2 * π,
                  F (Complex.exp (t * I)) * (x j * Complex.exp (-((j : ℂ) * t * I))) *
                    (star (y i) * Complex.exp (-((i : ℂ) * t * I)))) =
                  ∫ t in (0 : ℝ)..2 * π, ∑ j ∈ Finset.range n,
                    F (Complex.exp (t * I)) * (x j * Complex.exp (-((j : ℂ) * t * I))) *
                      (star (y i) * Complex.exp (-((i : ℂ) * t * I))) := by
              intro i _
              exact (intervalIntegral.integral_finsetSum fun j _ ↦ hint_item i j).symm
            rw [Finset.sum_congr rfl hint1]
            rw [← intervalIntegral.integral_finsetSum]
            · refine intervalIntegral.integral_congr fun t _ ↦ ?_
              simp only [Finset.mul_sum, Finset.sum_mul]
            · intro i _
              have hs := IntervalIntegrable.sum (Finset.range n) fun j _ ↦ hint_item i j
              convert hs using 1
              ext t
              simp only [Finset.sum_apply]
    let Xfun : AddCircle (2 * π) → ℂ := fun θ ↦
      ∑ j ∈ Finset.range n, x j * @fourier (2 * π) (-j) θ
    let Yfun : AddCircle (2 * π) → ℂ := fun θ ↦
      ∑ i ∈ Finset.range m, y i * @fourier (2 * π) i θ
    have hX_val : ∀ t : ℝ, Xfun t =
        ∑ j ∈ Finset.range n, x j * Complex.exp (-((j : ℂ) * t * I)) := by
      intro t
      simp only [Xfun, fourier_coe_apply, Int.cast_neg, Int.cast_natCast]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi]
    have hY_val : ∀ t : ℝ, star (Yfun t) =
        ∑ i ∈ Finset.range m, star (y i) * Complex.exp (-((i : ℂ) * t * I)) := by
      intro t
      simp only [Yfun, map_sum, map_mul, fourier_coe_apply, Int.cast_natCast, RCLike.star_def,
        ← Complex.exp_conj]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp only [map_div₀, map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      push_cast
      field_simp [hpi]
    have h2pi : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
    have hX_cont : Continuous Xfun :=
      continuous_finsetSum _ fun j _ ↦ continuous_const.mul (map_continuous (@fourier (2 * π) (-j)))
    have hY_cont : Continuous Yfun :=
      continuous_finsetSum _ fun i _ ↦ continuous_const.mul (map_continuous (@fourier (2 * π) i))
    have hF_bd : ∀ t ∈ Set.Icc (0 : ℝ) (2 * π),
        ‖F (Complex.exp (t * I)) *
            (∑ j ∈ Finset.range n, x j * Complex.exp (-((j : ℂ) * t * I))) *
            (∑ i ∈ Finset.range m, star (y i) * Complex.exp (-((i : ℂ) * t * I)))‖ ≤
          M * (‖Xfun t‖ * ‖Yfun t‖) := by
      intro t _
      rw [← hX_val t, ← hY_val t, norm_mul, norm_mul]
      have hstar : ‖star (Yfun ↑t)‖ = ‖Yfun ↑t‖ := norm_star (Yfun ↑t)
      rw [hstar, mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      exact norm_le_circleMaxNorm hF_cont (by simp [Complex.norm_exp_ofReal_mul_I])
    have hint_le : ‖∫ t in (0 : ℝ)..2 * π,
        F (Complex.exp (t * I)) *
          (∑ j ∈ Finset.range n, x j * Complex.exp (-((j : ℂ) * t * I))) *
          (∑ i ∈ Finset.range m, star (y i) * Complex.exp (-((i : ℂ) * t * I)))‖ ≤
        M * ∫ t in (0 : ℝ)..2 * π, ‖Xfun t‖ * ‖Yfun t‖ := by
      rw [← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_ ?_ hF_bd
      · refine ContinuousOn.intervalIntegrable (ContinuousOn.norm ?_)
        refine ContinuousOn.mul (ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop)))
          (Continuous.continuousOn (by fun_prop))
        refine hF_cont.comp (Continuous.continuousOn (by fun_prop)) fun t _ ↦ ?_
        simp [Complex.norm_exp_ofReal_mul_I]
      · exact (continuous_const.mul ((hX_cont.comp (AddCircle.continuous_mk' (2 * π))).norm.mul
          (hY_cont.comp (AddCircle.continuous_mk' (2 * π))).norm)).intervalIntegrable 0 (2 * π)
    have hCS_haar : (∫ θ : AddCircle (2 * π), ‖Xfun θ‖ * ‖Yfun θ‖ ∂AddCircle.haarAddCircle) ≤
        (∫ θ : AddCircle (2 * π), ‖Xfun θ‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (1 / 2 : ℝ) *
          (∫ θ : AddCircle (2 * π), ‖Yfun θ‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (1 / 2 : ℝ) := by
      have hp2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
      have hp_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      have hX_mem : MemLp Xfun (ENNReal.ofReal 2) AddCircle.haarAddCircle := by
        rw [← hp_eq]
        exact ContinuousMap.memLp (μ := AddCircle.haarAddCircle (T := 2 * π)) (p := 2) ℂ
          ⟨Xfun, hX_cont⟩
      have hY_mem : MemLp Yfun (ENNReal.ofReal 2) AddCircle.haarAddCircle := by
        rw [← hp_eq]
        exact ContinuousMap.memLp (μ := AddCircle.haarAddCircle (T := 2 * π)) (p := 2) ℂ
          ⟨Yfun, hY_cont⟩
      have hpq : (2 : ℝ).HolderConjugate 2 :=
        Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      simpa using integral_mul_norm_le_Lp_mul_Lq hpq hX_mem hY_mem
    have hhaar_X : (∫ θ : AddCircle (2 * π), ‖Xfun θ‖ ^ 2 ∂AddCircle.haarAddCircle) =
        ∑ j ∈ Finset.range n, ‖x j‖ ^ 2 := by
      have hp := parseval_finset_fourier x n (fun j : ℕ ↦ -(j : ℤ)) (fun a b h ↦ by
        have h1 : (a : ℤ) = (b : ℤ) := neg_inj.mp h
        exact Int.ofNat.inj h1)
      have hhaar_eqX : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, ‖Xfun t‖ ^ 2 =
          ∫ θ : AddCircle (2 * π), ‖Xfun θ‖ ^ 2 ∂AddCircle.haarAddCircle := by
        rw [AddCircle.integral_haarAddCircle, intervalIntegral.integral_of_le Real.two_pi_pos.le,
          ← AddCircle.integral_preimage (2 * π) 0 (fun θ ↦ ‖Xfun θ‖ ^ 2), zero_add, smul_eq_mul]
      rw [← hhaar_eqX]
      simpa [Xfun] using hp
    have hhaar_Y : (∫ θ : AddCircle (2 * π), ‖Yfun θ‖ ^ 2 ∂AddCircle.haarAddCircle) =
        ∑ i ∈ Finset.range m, ‖y i‖ ^ 2 := by
      have hp := parseval_finset_fourier y m (fun i : ℕ ↦ (i : ℤ)) fun a b h ↦ Int.ofNat.inj h
      have hhaar_eqY : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, ‖Yfun t‖ ^ 2 =
          ∫ θ : AddCircle (2 * π), ‖Yfun θ‖ ^ 2 ∂AddCircle.haarAddCircle := by
        rw [AddCircle.integral_haarAddCircle, intervalIntegral.integral_of_le Real.two_pi_pos.le,
          ← AddCircle.integral_preimage (2 * π) 0 (fun θ ↦ ‖Yfun θ‖ ^ 2), zero_add, smul_eq_mul]
      rw [← hhaar_eqY]
      simpa [Yfun] using hp
    have hsum_x_le : ∑ j ∈ Finset.range n, ‖x j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hs := lp.hasSum_norm (p := 2) (by norm_num) x
      have hs2 : HasSum (fun j : ℕ ↦ ‖x j‖ ^ 2) (‖x‖ ^ 2) := by
        simpa [ENNReal.toReal_ofNat] using hs
      exact hs2.summable.sum_le_tsum (Finset.range n) (fun _ _ ↦ sq_nonneg _) |>.trans_eq
        hs2.tsum_eq
    have hsum_y_le : ∑ i ∈ Finset.range m, ‖y i‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have hs := lp.hasSum_norm (p := 2) (by norm_num) y
      have hs2 : HasSum (fun i : ℕ ↦ ‖y i‖ ^ 2) (‖y‖ ^ 2) := by
        simpa [ENNReal.toReal_ofNat] using hs
      exact hs2.summable.sum_le_tsum (Finset.range m) (fun _ _ ↦ sq_nonneg _) |>.trans_eq
        hs2.tsum_eq
    have hhaar_eq : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, ‖Xfun t‖ * ‖Yfun t‖ =
        ∫ θ : AddCircle (2 * π), ‖Xfun θ‖ * ‖Yfun θ‖ ∂AddCircle.haarAddCircle := by
      rw [AddCircle.integral_haarAddCircle, intervalIntegral.integral_of_le Real.two_pi_pos.le,
        ← AddCircle.integral_preimage (2 * π) 0 (fun θ ↦ ‖Xfun θ‖ * ‖Yfun θ‖), zero_add,
        smul_eq_mul]
    rw [hinner, norm_mul, norm_inv]
    have h2pi_norm : ‖(2 * (π : ℂ))‖ = 2 * π := by
      have hc : (2 * (π : ℂ)) = (((2 * π : ℝ) : ℂ)) := by push_cast; rfl
      rw [hc, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
    rw [h2pi_norm]
    calc (2 * π)⁻¹ * ‖∫ t in (0 : ℝ)..2 * π,
            F (Complex.exp (t * I)) *
              (∑ j ∈ Finset.range n, x j * Complex.exp (-((j : ℂ) * t * I))) *
              (∑ i ∈ Finset.range m, star (y i) * Complex.exp (-((i : ℂ) * t * I)))‖
      _ ≤ (2 * π)⁻¹ * (M * ∫ t in (0 : ℝ)..2 * π, ‖Xfun t‖ * ‖Yfun t‖) := by
          gcongr
      _ = M * ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, ‖Xfun t‖ * ‖Yfun t‖) := by ring
      _ = M * ∫ θ : AddCircle (2 * π), ‖Xfun θ‖ * ‖Yfun θ‖ ∂AddCircle.haarAddCircle := by
          rw [hhaar_eq]
      _ ≤ M * ((∫ θ : AddCircle (2 * π), ‖Xfun θ‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (1 / 2 : ℝ) *
            (∫ θ : AddCircle (2 * π), ‖Yfun θ‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (1 / 2 : ℝ)) := by
          gcongr
      _ ≤ M * ((‖x‖ ^ 2) ^ (1 / 2 : ℝ) * (‖y‖ ^ 2) ^ (1 / 2 : ℝ)) := by
          gcongr <;> linarith [hhaar_X, hhaar_Y]
      _ = M * ‖x‖ * ‖y‖ := by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg x),
            Real.sqrt_sq (norm_nonneg y)]
          ring
  refine ContinuousLinearMap.opNorm_le_bound H hM0 fun x ↦ ?_
  by_cases hHx : H x = 0
  · rw [hHx, norm_zero]
    exact mul_nonneg hM0 (norm_nonneg x)
  have hall_y : ∀ y : Ell2, ‖⟪y, H x⟫_ℂ‖ ≤ M * ‖x‖ * ‖y‖ := by
    intro y
    have hsx : HasSum (fun j : ℕ ↦ x j • stdBasis j) x := by
      have hs := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top x
      refine hs.congr_fun fun j ↦ ?_
      rw [stdBasis_def, ← lp.single_smul, smul_eq_mul, mul_one]
    have hsy : HasSum (fun i : ℕ ↦ y i • stdBasis i) y := by
      have hs := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top y
      refine hs.congr_fun fun i ↦ ?_
      rw [stdBasis_def, ← lp.single_smul, smul_eq_mul, mul_one]
    have hten_m : ∀ n : ℕ, ‖⟪y, H (∑ j ∈ Finset.range n, x j • stdBasis j)⟫_ℂ‖ ≤ M * ‖x‖ * ‖y‖ := by
      intro n
      have hlim : Tendsto (fun m : ℕ ↦ ‖⟪∑ i ∈ Finset.range m, y i • stdBasis i,
          H (∑ j ∈ Finset.range n, x j • stdBasis j)⟫_ℂ‖) atTop
          (𝓝 ‖⟪y, H (∑ j ∈ Finset.range n, x j • stdBasis j)⟫_ℂ‖) := by
        have ht1 : Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range m, y i • stdBasis i) atTop (𝓝 y) :=
          hsy.tendsto_sum_nat
        have hcont_fn : Continuous fun v : Ell2 ↦
            ‖⟪v, H (∑ j ∈ Finset.range n, x j • stdBasis j)⟫_ℂ‖ :=
          (continuous_id.inner continuous_const).norm
        exact hcont_fn.continuousAt.tendsto.comp ht1
      exact le_of_tendsto hlim (Eventually.of_forall fun m ↦ hfin_bound n m x y)
    have hlim_n : Tendsto (fun n : ℕ ↦ ‖⟪y, H (∑ j ∈ Finset.range n, x j • stdBasis j)⟫_ℂ‖) atTop
        (𝓝 ‖⟪y, H x⟫_ℂ‖) := by
      have ht1 : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, x j • stdBasis j) atTop (𝓝 x) :=
        hsx.tendsto_sum_nat
      have hcont_fn : Continuous fun v : Ell2 ↦ ‖⟪y, H v⟫_ℂ‖ :=
        (continuous_const.inner H.continuous).norm
      exact hcont_fn.continuousAt.tendsto.comp ht1
    exact le_of_tendsto hlim_n (Eventually.of_forall hten_m)
  have hHx_spec := hall_y (H x)
  rw [inner_self_eq_norm_sq_to_K, norm_pow] at hHx_spec
  have hnorm_sq : ‖((‖H x‖ : ℝ) : ℂ)‖ ^ 2 = ‖H x‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (H x))]
  change ‖((‖H x‖ : ℝ) : ℂ)‖ ^ 2 ≤ M * ‖x‖ * ‖H x‖ at hHx_spec
  rw [hnorm_sq] at hHx_spec
  have hpos : 0 < ‖H x‖ := norm_pos_iff.mpr hHx
  nlinarith

end Papers.arxiv_2608_29823
