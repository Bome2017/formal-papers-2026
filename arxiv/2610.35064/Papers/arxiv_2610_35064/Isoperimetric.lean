module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Yu Ye, Xiao-Liu Wang, "Type-II
   Singularities of Immersed Locally Convex Curves Evolving under Generalized Anisotropic Gage
   Area-Preserving Flows with Slow Curvature Speeds", arXiv:2610.35064,
   https://arxiv.org/abs/2610.35064. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35064.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Generalized Isoperimetric Inequality for Immersed Closed Plane Curves

Hurwitz's Fourier-series proof of the classical isoperimetric inequality `L² ≥ 4π |A|` for closed
plane curves of rotation index `m ≥ 1` and its application to uniform positive length lower bounds
along area-preserving anisotropic Gage flows (`A(0) ≠ 0 ⇒ inf_{0 ≤ t < T} L(t) > 0`).

## Main declarations

* `Papers.«arxiv-2610.35064».cartesianSignedArea`: Cartesian algebraic signed area
  `(1/2) ∫_0^{2π} (x(t) y'(t) - y(t) x'(t)) dt` of a `2π`-periodic plane curve.
* `Papers.«arxiv-2610.35064».isoperimetric_ineq_cartesian`: generalized isoperimetric inequality
  `4π |A(Y)| ≤ L(Y)²` for any `C¹` `2π`-periodic plane curve `Y`.
* `Papers.«arxiv-2610.35064».isoperimetric_ineq_closed_plane_curve`: Osserman's generalized
  isoperimetric inequality `4π |A(X)| ≤ L(X)²` for `2mπ`-periodic plane curves parametrized by
  tangential angle (`X'(θ) = ρ(θ) T(θ)` with `ρ(θ) ≥ 0`).
* `Papers.«arxiv-2610.35064».curveLength_ge_two_sqrt_pi_abs_area`: equivalent length lower bound
  `2 √(π |A(X)|) ≤ L(X)` (strictly positive when `A(X) ≠ 0`).
* `Papers.«arxiv-2610.35064».AnisotropicGageFlow.length_lower_bound_of_area_ne_zero`: uniform
  positive length lower bound `∃ l₀ > 0, ∀ t ∈ [0, T), l₀ ≤ L(t)` when `A(t) = A(0) ≠ 0`.

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`).
* Section 1.2 (line 262) and Proof of Theorem 1.3 (`\ref{thm:finite}`, lines 1057–1065), citing
  Osserman (1978).

-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Real

/-! ### Cartesian algebraic signed area and coordinate derivatives -/

/-- Cartesian algebraic signed area `(1/2) ∫_0^{2π} (x(t) y'(t) - y(t) x'(t)) dt` of a
`2π`-periodic plane curve `Y : ℝ → EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def cartesianSignedArea (Y : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(2 * Real.pi),
    (Y t 0 * deriv (fun s ↦ Y s 1) t - Y t 1 * deriv (fun s ↦ Y s 0) t)

theorem cartesianSignedArea_def (Y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    cartesianSignedArea Y =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (Y t 0 * deriv (fun s ↦ Y s 1) t - Y t 1 * deriv (fun s ↦ Y s 0) t) := rfl

private lemma continuous_coord {Y : ℝ → EuclideanSpace ℝ (Fin 2)} (hY : ContDiff ℝ 1 Y)
    (i : Fin 2) :
    Continuous (fun t ↦ Y t i) :=
  (EuclideanSpace.proj i).continuous.comp hY.continuous

private lemma hasDerivAt_coord {Y : ℝ → EuclideanSpace ℝ (Fin 2)} (hY : ContDiff ℝ 1 Y)
    (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s ↦ Y s i) (deriv Y t i) t := by
  have hd : HasDerivAt Y (deriv Y t) t := (hY.differentiable one_ne_zero t).hasDerivAt
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hd

private lemma deriv_coord_eq {Y : ℝ → EuclideanSpace ℝ (Fin 2)} (hY : ContDiff ℝ 1 Y)
    (i : Fin 2) (t : ℝ) :
    deriv (fun s ↦ Y s i) t = deriv Y t i :=
  (hasDerivAt_coord hY i t).deriv

private lemma continuous_deriv_coord {Y : ℝ → EuclideanSpace ℝ (Fin 2)} (hY : ContDiff ℝ 1 Y)
    (i : Fin 2) :
    Continuous (fun t ↦ deriv (fun s ↦ Y s i) t) :=
  ((EuclideanSpace.proj i).continuous.comp (hY.continuous_deriv le_rfl)).congr fun t ↦
    (deriv_coord_eq hY i t).symm

private lemma norm_deriv_sq_eq_coord {Y : ℝ → EuclideanSpace ℝ (Fin 2)} (hY : ContDiff ℝ 1 Y)
    (t : ℝ) :
    ‖deriv Y t‖ ^ 2 = deriv (fun s ↦ Y s 0) t ^ 2 + deriv (fun s ↦ Y s 1) t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two,
    deriv_coord_eq hY 0 t, deriv_coord_eq hY 1 t]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma periodic_deriv_curve {Y : ℝ → EuclideanSpace ℝ (Fin 2)} (hY : ContDiff ℝ 1 Y)
    {P : ℝ} (hper : Periodic Y P) :
    Periodic (deriv Y) P := by
  intro t
  have hshift : HasDerivAt (fun s : ℝ ↦ s + P) 1 t := by
    simpa using (hasDerivAt_id t).add_const P
  have hd : HasDerivAt (Y ∘ fun s ↦ s + P) ((1 : ℝ) • deriv Y (t + P)) t :=
    (hY.differentiable one_ne_zero (t + P)).hasDerivAt.scomp t hshift
  rw [one_smul] at hd
  have heq : (Y ∘ fun s ↦ s + P) = Y := funext hper
  rw [← hd.deriv, heq]

/-! ### Hurwitz's Fourier-series inequality on `[0, 2π]` -/

private def complexCurve (Z : ℝ → EuclideanSpace ℝ (Fin 2)) (σ : ℝ) : ℂ :=
  Complex.ofReal (Z σ 0) + Complex.I * Complex.ofReal (Z σ 1)

private def complexCurveDeriv (Z : ℝ → EuclideanSpace ℝ (Fin 2)) (σ : ℝ) : ℂ :=
  Complex.ofReal (deriv (fun s ↦ Z s 0) σ) +
    Complex.I * Complex.ofReal (deriv (fun s ↦ Z s 1) σ)

private lemma hasDerivAt_complexCurve {Z : ℝ → EuclideanSpace ℝ (Fin 2)} (hZ : ContDiff ℝ 1 Z)
    (σ : ℝ) :
    HasDerivAt (complexCurve Z) (complexCurveDeriv Z σ) σ := by
  have h0 : HasDerivAt (fun s ↦ Complex.ofReal (Z s 0))
      (Complex.ofReal (deriv (fun s ↦ Z s 0) σ)) σ := by
    have h0' := (hasDerivAt_coord hZ 0 σ).ofReal_comp
    rw [← deriv_coord_eq hZ 0 σ] at h0'
    exact h0'
  have h1 : HasDerivAt (fun s ↦ Complex.I * Complex.ofReal (Z s 1))
      (Complex.I * Complex.ofReal (deriv (fun s ↦ Z s 1) σ)) σ := by
    have h1' := (hasDerivAt_coord hZ 1 σ).ofReal_comp.const_mul Complex.I
    rw [← deriv_coord_eq hZ 1 σ] at h1'
    exact h1'
  exact h0.add h1

private lemma periodic_complexCurve {Z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hper : Periodic Z (2 * Real.pi)) :
    Periodic (complexCurve Z) (2 * Real.pi) := by
  intro σ
  simp [complexCurve, hper σ]

private lemma continuous_complexCurve {Z : ℝ → EuclideanSpace ℝ (Fin 2)} (hZ : ContDiff ℝ 1 Z) :
    Continuous (complexCurve Z) := by
  unfold complexCurve
  exact (Complex.continuous_ofReal.comp (continuous_coord hZ 0)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_coord hZ 1)))

private lemma continuous_complexCurveDeriv {Z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hZ : ContDiff ℝ 1 Z) :
    Continuous (complexCurveDeriv Z) := by
  unfold complexCurveDeriv
  exact (Complex.continuous_ofReal.comp (continuous_deriv_coord hZ 0)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_deriv_coord hZ 1)))

private lemma fourierCoeffOn_complexCurveDeriv {Z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hZ : ContDiff ℝ 1 Z) (hper : Periodic Z (2 * Real.pi)) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (complexCurveDeriv Z) n =
      Complex.I * (n : ℂ) * fourierCoeffOn Real.two_pi_pos (complexCurve Z) n := by
  by_cases hn : n = 0
  · subst hn
    have hftc : (∫ σ in (0 : ℝ)..(2 * Real.pi), complexCurveDeriv Z σ) =
        complexCurve Z (2 * Real.pi) - complexCurve Z 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun σ _ ↦ hasDerivAt_complexCurve hZ σ)
        ((continuous_complexCurveDeriv hZ).intervalIntegrable _ _)
    have hzero : complexCurve Z (2 * Real.pi) - complexCurve Z 0 = 0 := by
      have hp := periodic_complexCurve hper 0
      rw [zero_add] at hp
      exact sub_eq_zero.mpr hp
    simp [fourierCoeffOn_eq_integral, hftc, hzero]
  · have hibp := fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hn
      (fun σ _ ↦ hasDerivAt_complexCurve hZ σ)
      ((continuous_complexCurveDeriv hZ).intervalIntegrable _ _)
    have hzero : complexCurve Z (2 * Real.pi) - complexCurve Z 0 = 0 := by
      have hp := periodic_complexCurve hper 0
      rw [zero_add] at hp
      exact sub_eq_zero.mpr hp
    rw [hzero, mul_zero, zero_sub] at hibp
    simp only [Complex.ofReal_zero, sub_zero] at hibp
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hden : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ≠ 0 := by
      simp [hpi, hI, hnC]
    have h1 : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
        fourierCoeffOn Real.two_pi_pos (complexCurve Z) n =
        -(↑(2 * Real.pi) * fourierCoeffOn Real.two_pi_pos (complexCurveDeriv Z) n) := by
      rw [hibp]
      field_simp [hden]
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at h1
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero h2 hpi
    have h2eq : (2 * (Real.pi : ℂ)) * fourierCoeffOn Real.two_pi_pos (complexCurveDeriv Z) n =
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
          fourierCoeffOn Real.two_pi_pos (complexCurve Z) n := by
      apply neg_inj.mp
      calc -((2 * (Real.pi : ℂ)) * fourierCoeffOn Real.two_pi_pos (complexCurveDeriv Z) n)
          = (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
              fourierCoeffOn Real.two_pi_pos (complexCurve Z) n := h1.symm
        _ = -((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
              fourierCoeffOn Real.two_pi_pos (complexCurve Z) n) := by ring
    calc fourierCoeffOn Real.two_pi_pos (complexCurveDeriv Z) n
        = (2 * (Real.pi : ℂ))⁻¹ *
            ((2 * (Real.pi : ℂ)) * fourierCoeffOn Real.two_pi_pos (complexCurveDeriv Z) n) := by
          field_simp [h2pi_ne]
      _ = (2 * (Real.pi : ℂ))⁻¹ *
            ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
              fourierCoeffOn Real.two_pi_pos (complexCurve Z) n) := by
          rw [h2eq]
      _ = Complex.I * (n : ℂ) * fourierCoeffOn Real.two_pi_pos (complexCurve Z) n := by
          field_simp [h2pi_ne]

private lemma norm_sq_ofReal_add_I_mul_ofReal (a b : ℝ) :
    ‖Complex.ofReal a + Complex.I * Complex.ofReal b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, mul_comm Complex.I (Complex.ofReal b),
    Complex.normSq_add_mul_I]

private lemma norm_sq_complexCurveDeriv {Z : ℝ → EuclideanSpace ℝ (Fin 2)} (hZ : ContDiff ℝ 1 Z)
    (σ : ℝ) :
    ‖complexCurveDeriv Z σ‖ ^ 2 = ‖deriv Z σ‖ ^ 2 := by
  rw [complexCurveDeriv, norm_sq_ofReal_add_I_mul_ofReal, norm_deriv_sq_eq_coord hZ σ]

private lemma norm_sq_complexCurve_add_I_deriv {Z : ℝ → EuclideanSpace ℝ (Fin 2)} (σ : ℝ) :
    ‖complexCurve Z σ + Complex.I * complexCurveDeriv Z σ‖ ^ 2 =
      ‖complexCurve Z σ‖ ^ 2 + ‖complexCurveDeriv Z σ‖ ^ 2 -
        2 * (Z σ 0 * deriv (fun s ↦ Z s 1) σ - Z σ 1 * deriv (fun s ↦ Z s 0) σ) := by
  have heq : complexCurve Z σ + Complex.I * complexCurveDeriv Z σ =
      Complex.ofReal (Z σ 0 - deriv (fun s ↦ Z s 1) σ) +
        Complex.I * Complex.ofReal (Z σ 1 + deriv (fun s ↦ Z s 0) σ) := by
    simp only [complexCurve, complexCurveDeriv, Complex.ofReal_sub, Complex.ofReal_add]
    calc Complex.ofReal (Z σ 0) + Complex.I * Complex.ofReal (Z σ 1) +
          Complex.I * (Complex.ofReal (deriv (fun s ↦ Z s 0) σ) +
            Complex.I * Complex.ofReal (deriv (fun s ↦ Z s 1) σ))
        = Complex.ofReal (Z σ 0) +
            (Complex.I * Complex.I) * Complex.ofReal (deriv (fun s ↦ Z s 1) σ) +
            Complex.I * (Complex.ofReal (Z σ 1) + Complex.ofReal (deriv (fun s ↦ Z s 0) σ)) := by
          ring
      _ = (Complex.ofReal (Z σ 0) - Complex.ofReal (deriv (fun s ↦ Z s 1) σ)) +
            Complex.I * (Complex.ofReal (Z σ 1) + Complex.ofReal (deriv (fun s ↦ Z s 0) σ)) := by
          rw [Complex.I_mul_I]
          ring
  rw [heq, norm_sq_ofReal_add_I_mul_ofReal, complexCurve, norm_sq_ofReal_add_I_mul_ofReal,
    complexCurveDeriv, norm_sq_ofReal_add_I_mul_ofReal]
  ring

private lemma fourierCoeffOn_complexCurve_add_I_deriv {Z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hZ : ContDiff ℝ 1 Z) (hper : Periodic Z (2 * Real.pi)) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos
        (fun σ ↦ complexCurve Z σ + Complex.I * complexCurveDeriv Z σ) n =
      (1 - (n : ℂ)) * fourierCoeffOn Real.two_pi_pos (complexCurve Z) n := by
  have hfour : Continuous (fun σ : ℝ ↦ fourier (-n) (σ : AddCircle (2 * Real.pi - 0))) :=
    (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)
  have h1 : IntervalIntegrable
      (fun σ ↦ fourier (-n) (σ : AddCircle (2 * Real.pi - 0)) * complexCurve Z σ)
      volume 0 (2 * Real.pi) :=
    (hfour.mul (continuous_complexCurve hZ)).intervalIntegrable _ _
  have h2 : IntervalIntegrable
      (fun σ ↦ fourier (-n) (σ : AddCircle (2 * Real.pi - 0)) *
        (Complex.I * complexCurveDeriv Z σ))
      volume 0 (2 * Real.pi) :=
    (hfour.mul (continuous_const.mul (continuous_complexCurveDeriv hZ))).intervalIntegrable _ _
  have hadd : fourierCoeffOn Real.two_pi_pos
      (fun σ ↦ complexCurve Z σ + Complex.I * complexCurveDeriv Z σ) n =
      fourierCoeffOn Real.two_pi_pos (complexCurve Z) n +
        Complex.I * fourierCoeffOn Real.two_pi_pos (complexCurveDeriv Z) n := by
    simp only [fourierCoeffOn_eq_integral, smul_eq_mul, Complex.real_smul]
    have hdistrib : (∫ σ in (0 : ℝ)..(2 * Real.pi),
        fourier (-n) (σ : AddCircle (2 * Real.pi - 0)) *
          (complexCurve Z σ + Complex.I * complexCurveDeriv Z σ)) =
        (∫ σ in (0 : ℝ)..(2 * Real.pi),
          fourier (-n) (σ : AddCircle (2 * Real.pi - 0)) * complexCurve Z σ) +
        (∫ σ in (0 : ℝ)..(2 * Real.pi),
          fourier (-n) (σ : AddCircle (2 * Real.pi - 0)) *
            (Complex.I * complexCurveDeriv Z σ)) := by
      rw [← intervalIntegral.integral_add h1 h2]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      ring
    have hmul : (∫ σ in (0 : ℝ)..(2 * Real.pi),
        fourier (-n) (σ : AddCircle (2 * Real.pi - 0)) *
          (Complex.I * complexCurveDeriv Z σ)) =
        Complex.I * ∫ σ in (0 : ℝ)..(2 * Real.pi),
          fourier (-n) (σ : AddCircle (2 * Real.pi - 0)) * complexCurveDeriv Z σ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      ring
    rw [hdistrib, hmul]
    ring
  rw [hadd, fourierCoeffOn_complexCurveDeriv hZ hper n]
  calc fourierCoeffOn Real.two_pi_pos (complexCurve Z) n +
        Complex.I * (Complex.I * (n : ℂ) * fourierCoeffOn Real.two_pi_pos (complexCurve Z) n)
      = (1 + (Complex.I * Complex.I) * (n : ℂ)) *
          fourierCoeffOn Real.two_pi_pos (complexCurve Z) n := by ring
    _ = (1 - (n : ℂ)) * fourierCoeffOn Real.two_pi_pos (complexCurve Z) n := by
        rw [Complex.I_mul_I]
        ring

private lemma continuous_memLp_Ioc {g : ℝ → ℂ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
  (memLp_norm_iff hg.aestronglyMeasurable).mp
    ((MeasureTheory.memLp_two_iff_integrable_sq hg.norm.aestronglyMeasurable).mpr
      (hg.norm.pow 2).integrableOn_Ioc)

private lemma fourier_wirtinger_cartesian_bound {Z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hZ : ContDiff ℝ 1 Z) (hper : Periodic Z (2 * Real.pi)) :
    4 * Real.pi * |cartesianSignedArea Z| ≤
      2 * Real.pi * ∫ σ in (0 : ℝ)..(2 * Real.pi), ‖deriv Z σ‖ ^ 2 := by
  have h2pi := Real.two_pi_pos
  set c : ℤ → ℂ := fourierCoeffOn h2pi (complexCurve Z)
  have hf_cont := continuous_complexCurve hZ
  have hf'_cont := continuous_complexCurveDeriv hZ
  have hg_cont : Continuous (fun σ ↦ complexCurve Z σ + Complex.I * complexCurveDeriv Z σ) :=
    hf_cont.add (continuous_const.mul hf'_cont)
  have hsum0 := hasSum_sq_fourierCoeffOn h2pi (continuous_memLp_Ioc hf_cont)
  have hsum1_raw := hasSum_sq_fourierCoeffOn h2pi (continuous_memLp_Ioc hf'_cont)
  have hsum2_raw := hasSum_sq_fourierCoeffOn h2pi (continuous_memLp_Ioc hg_cont)
  have hterm1 : ∀ n : ℤ,
      ‖fourierCoeffOn h2pi (complexCurveDeriv Z) n‖ ^ 2 = (n : ℝ) ^ 2 * ‖c n‖ ^ 2 := by
    intro n
    dsimp only [c]
    rw [fourierCoeffOn_complexCurveDeriv hZ hper n, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast, mul_pow, sq_abs]
  have hterm2 : ∀ n : ℤ,
      ‖fourierCoeffOn h2pi
        (fun σ ↦ complexCurve Z σ + Complex.I * complexCurveDeriv Z σ) n‖ ^ 2 =
      (1 - (n : ℝ)) ^ 2 * ‖c n‖ ^ 2 := by
    intro n
    dsimp only [c]
    rw [fourierCoeffOn_complexCurve_add_I_deriv hZ hper n, norm_mul]
    have h1n : ‖(1 : ℂ) - (n : ℂ)‖ ^ 2 = (1 - (n : ℝ)) ^ 2 := by
      rw [show (1 : ℂ) - (n : ℂ) = ((1 - (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [mul_pow, h1n]
  have hsum1 : HasSum (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖c n‖ ^ 2)
      ((2 * Real.pi)⁻¹ * ∫ σ in (0 : ℝ)..(2 * Real.pi), ‖deriv Z σ‖ ^ 2) := by
    convert hsum1_raw using 1
    · funext n; exact (hterm1 n).symm
    · simp only [sub_zero, smul_eq_mul]
      congr 1
      exact intervalIntegral.integral_congr fun σ _ ↦ (norm_sq_complexCurveDeriv hZ σ).symm
  have hsum2 : HasSum (fun n : ℤ ↦ (1 - (n : ℝ)) ^ 2 * ‖c n‖ ^ 2)
      ((2 * Real.pi)⁻¹ * ∫ σ in (0 : ℝ)..(2 * Real.pi),
        ‖complexCurve Z σ + Complex.I * complexCurveDeriv Z σ‖ ^ 2) := by
    convert hsum2_raw using 1
    · funext n; exact (hterm2 n).symm
    · simp only [sub_zero, smul_eq_mul]
  have hint_f : IntervalIntegrable (fun σ ↦ ‖complexCurve Z σ‖ ^ 2) volume 0 (2 * Real.pi) :=
    (hf_cont.norm.pow 2).intervalIntegrable _ _
  have hint_f' :
      IntervalIntegrable (fun σ ↦ ‖complexCurveDeriv Z σ‖ ^ 2) volume 0 (2 * Real.pi) :=
    (hf'_cont.norm.pow 2).intervalIntegrable _ _
  have hint_area : IntervalIntegrable
      (fun σ ↦ Z σ 0 * deriv (fun s ↦ Z s 1) σ - Z σ 1 * deriv (fun s ↦ Z s 0) σ)
      volume 0 (2 * Real.pi) :=
    (((continuous_coord hZ 0).mul (continuous_deriv_coord hZ 1)).sub
      ((continuous_coord hZ 1).mul (continuous_deriv_coord hZ 0))).intervalIntegrable _ _
  have hint_expand : (∫ σ in (0 : ℝ)..(2 * Real.pi),
      ‖complexCurve Z σ + Complex.I * complexCurveDeriv Z σ‖ ^ 2) =
      (∫ σ in (0 : ℝ)..(2 * Real.pi), ‖complexCurve Z σ‖ ^ 2) +
        (∫ σ in (0 : ℝ)..(2 * Real.pi), ‖complexCurveDeriv Z σ‖ ^ 2) -
        4 * cartesianSignedArea Z := by
    have heq : (fun σ ↦ ‖complexCurve Z σ + Complex.I * complexCurveDeriv Z σ‖ ^ 2) =
        fun σ ↦ (‖complexCurve Z σ‖ ^ 2 + ‖complexCurveDeriv Z σ‖ ^ 2) -
          2 * (Z σ 0 * deriv (fun s ↦ Z s 1) σ - Z σ 1 * deriv (fun s ↦ Z s 0) σ) :=
      funext norm_sq_complexCurve_add_I_deriv
    rw [heq, intervalIntegral.integral_sub (hint_f.add hint_f') (hint_area.const_mul 2),
      intervalIntegral.integral_add hint_f hint_f', intervalIntegral.integral_const_mul]
    unfold cartesianSignedArea
    ring
  have htsum0 : ∑' n : ℤ, ‖c n‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ σ in (0 : ℝ)..(2 * Real.pi), ‖complexCurve Z σ‖ ^ 2 := by
    simpa [c] using hsum0.tsum_eq
  have htsum1 : ∑' n : ℤ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ σ in (0 : ℝ)..(2 * Real.pi), ‖deriv Z σ‖ ^ 2 :=
    hsum1.tsum_eq
  have htsum2 : ∑' n : ℤ, (1 - (n : ℝ)) ^ 2 * ‖c n‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ σ in (0 : ℝ)..(2 * Real.pi),
        ‖complexCurve Z σ + Complex.I * complexCurveDeriv Z σ‖ ^ 2 :=
    hsum2.tsum_eq
  have hs_lin : Summable (fun n : ℤ ↦ (n : ℝ) * ‖c n‖ ^ 2) := by
    have h_eq : (fun n : ℤ ↦ (n : ℝ) * ‖c n‖ ^ 2) =
        fun n : ℤ ↦ (1 / 2 : ℝ) •
          (‖c n‖ ^ 2 + (n : ℝ) ^ 2 * ‖c n‖ ^ 2 - (1 - (n : ℝ)) ^ 2 * ‖c n‖ ^ 2) := by
      funext n; simp [smul_eq_mul]; ring
    rw [h_eq]
    exact ((hsum0.summable.add hsum1.summable).sub hsum2.summable).const_smul (1 / 2 : ℝ)
  have htsum_id : (∑' n : ℤ, (1 - (n : ℝ)) ^ 2 * ‖c n‖ ^ 2) =
      (∑' n : ℤ, ‖c n‖ ^ 2) + (∑' n : ℤ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2) -
        2 * (∑' n : ℤ, (n : ℝ) * ‖c n‖ ^ 2) := by
    have heq : (fun n : ℤ ↦ (1 - (n : ℝ)) ^ 2 * ‖c n‖ ^ 2) =
        fun n : ℤ ↦ (‖c n‖ ^ 2 + (n : ℝ) ^ 2 * ‖c n‖ ^ 2) - 2 * ((n : ℝ) * ‖c n‖ ^ 2) := by
      funext n; ring
    rw [heq, (hsum0.summable.add hsum1.summable).tsum_sub (hs_lin.mul_left 2),
      hsum0.summable.tsum_add hsum1.summable, tsum_mul_left]
  have hderiv_int : (∫ σ in (0 : ℝ)..(2 * Real.pi), ‖complexCurveDeriv Z σ‖ ^ 2) =
      ∫ σ in (0 : ℝ)..(2 * Real.pi), ‖deriv Z σ‖ ^ 2 :=
    intervalIntegral.integral_congr fun σ _ ↦ norm_sq_complexCurveDeriv hZ σ
  have harea_tsum : (2 * Real.pi)⁻¹ * (2 * cartesianSignedArea Z) =
      ∑' n : ℤ, (n : ℝ) * ‖c n‖ ^ 2 := by
    rw [htsum2, hint_expand, hderiv_int, mul_sub, mul_add] at htsum_id
    rw [htsum0, htsum1] at htsum_id
    linarith
  have habs_le : |(2 * Real.pi)⁻¹ * (2 * cartesianSignedArea Z)| ≤
      ∑' n : ℤ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 := by
    rw [harea_tsum, ← Real.norm_eq_abs]
    calc ‖∑' n : ℤ, (n : ℝ) * ‖c n‖ ^ 2‖
        ≤ ∑' n : ℤ, ‖(n : ℝ) * ‖c n‖ ^ 2‖ := norm_tsum_le_tsum_norm hs_lin.norm
      _ ≤ ∑' n : ℤ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 := by
          refine hs_lin.norm.tsum_le_tsum (fun n ↦ ?_) hsum1.summable
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖c n‖)]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rcases eq_or_ne n 0 with rfl | hn0
          · simp
          · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
            calc |(n : ℝ)| = |(n : ℝ)| * 1 := (mul_one _).symm
              _ ≤ |(n : ℝ)| * |(n : ℝ)| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
              _ = (n : ℝ) ^ 2 := by rw [← sq, sq_abs]
  rw [htsum1, abs_mul, abs_of_pos (inv_pos.mpr h2pi), abs_mul, abs_of_pos two_pos] at habs_le
  have hmul_sq := mul_le_mul_of_nonneg_left habs_le (sq_nonneg (2 * Real.pi))
  have hpi_ne : (2 * Real.pi) ≠ 0 := h2pi.ne'
  calc 4 * Real.pi * |cartesianSignedArea Z|
      = (2 * Real.pi) ^ 2 * ((2 * Real.pi)⁻¹ * (2 * |cartesianSignedArea Z|)) := by
        field_simp [hpi_ne]
        ring
    _ ≤ (2 * Real.pi) ^ 2 *
          ((2 * Real.pi)⁻¹ * ∫ σ in (0 : ℝ)..(2 * Real.pi), ‖deriv Z σ‖ ^ 2) := hmul_sq
    _ = 2 * Real.pi * ∫ σ in (0 : ℝ)..(2 * Real.pi), ‖deriv Z σ‖ ^ 2 := by
        field_simp [hpi_ne]

/-! ### Regularized arc-length reparametrization and general `2π`-periodic inequality -/

private lemma cartesianSignedArea_reparam {Y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hY : ContDiff ℝ 1 Y) {τ τ' : ℝ → ℝ}
    (hτ : ∀ σ, HasDerivAt τ (τ' σ) σ) (hτ'_cont : Continuous τ')
    (hτ0 : τ 0 = 0) (hτ2pi : τ (2 * Real.pi) = 2 * Real.pi) :
    cartesianSignedArea (fun σ ↦ Y (τ σ)) = cartesianSignedArea Y := by
  unfold cartesianSignedArea
  congr 1
  set g : ℝ → ℝ := fun t ↦ Y t 0 * deriv (fun s ↦ Y s 1) t - Y t 1 * deriv (fun s ↦ Y s 0) t
  have hg_cont : Continuous g :=
    ((continuous_coord hY 0).mul (continuous_deriv_coord hY 1)).sub
      ((continuous_coord hY 1).mul (continuous_deriv_coord hY 0))
  have hintegrand : ∀ σ,
      Y (τ σ) 0 * deriv (fun s ↦ Y (τ s) 1) σ - Y (τ σ) 1 * deriv (fun s ↦ Y (τ s) 0) σ =
      g (τ σ) * τ' σ := by
    intro σ
    have hc0 : HasDerivAt ((fun s ↦ Y s 0) ∘ τ) (deriv Y (τ σ) 0 * τ' σ) σ :=
      (hasDerivAt_coord hY 0 (τ σ)).comp σ (hτ σ)
    change HasDerivAt (fun s ↦ Y (τ s) 0) (deriv Y (τ σ) 0 * τ' σ) σ at hc0
    have hc1 : HasDerivAt ((fun s ↦ Y s 1) ∘ τ) (deriv Y (τ σ) 1 * τ' σ) σ :=
      (hasDerivAt_coord hY 1 (τ σ)).comp σ (hτ σ)
    change HasDerivAt (fun s ↦ Y (τ s) 1) (deriv Y (τ σ) 1 * τ' σ) σ at hc1
    have hd0 : deriv (fun s ↦ Y (τ s) 0) σ = deriv (fun s ↦ Y s 0) (τ σ) * τ' σ := by
      rw [hc0.deriv]
      exact congrArg (· * τ' σ) (deriv_coord_eq hY 0 (τ σ)).symm
    have hd1 : deriv (fun s ↦ Y (τ s) 1) σ = deriv (fun s ↦ Y s 1) (τ σ) * τ' σ := by
      rw [hc1.deriv]
      exact congrArg (· * τ' σ) (deriv_coord_eq hY 1 (τ σ)).symm
    rw [hd0, hd1]
    dsimp only [g]
    ring
  rw [intervalIntegral.integral_congr fun σ _ ↦ hintegrand σ]
  have hcov := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := 2 * Real.pi) (f := τ) (f' := τ') (g := g)
    (fun σ _ ↦ hτ σ) hτ'_cont.continuousOn hg_cont
  rw [hτ0, hτ2pi] at hcov
  exact hcov

private lemma four_pi_abs_cartesianSignedArea_le_add_eps
    {Y : ℝ → EuclideanSpace ℝ (Fin 2)} (hY : ContDiff ℝ 1 Y) (hper : Periodic Y (2 * Real.pi))
    {ε : ℝ} (hε : 0 < ε) :
    4 * Real.pi * |cartesianSignedArea Y| ≤
      ((∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv Y t‖) + 2 * Real.pi * ε) ^ 2 := by
  have h2pi := Real.two_pi_pos
  set w : ℝ → ℝ := fun u ↦ ‖deriv Y u‖ + ε
  have hw_cont : Continuous w := (hY.continuous_deriv le_rfl).norm.add continuous_const
  have hw_pos : ∀ u, 0 < w u := fun u ↦ add_pos_of_nonneg_of_pos (norm_nonneg _) hε
  have hw_per : Periodic w (2 * Real.pi) := fun u ↦ by
    simp [w, periodic_deriv_curve hY hper u]
  set Lε : ℝ := ∫ u in (0 : ℝ)..(2 * Real.pi), w u
  have hLε_pos : 0 < Lε :=
    intervalIntegral.integral_pos h2pi hw_cont.continuousOn (fun u _ ↦ (hw_pos u).le)
      ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, hw_pos Real.pi⟩
  have hLε_eq : Lε = (∫ u in (0 : ℝ)..(2 * Real.pi), ‖deriv Y u‖) + 2 * Real.pi * ε := by
    dsimp only [Lε, w]
    rw [intervalIntegral.integral_add ((hY.continuous_deriv le_rfl).norm.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
    simp [smul_eq_mul]
  set s : ℝ → ℝ := fun t ↦ (2 * Real.pi / Lε) * ∫ u in (0 : ℝ)..t, w u
  have hs_deriv : ∀ t, HasDerivAt s ((2 * Real.pi / Lε) * w t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable _ _)
      (hw_cont.stronglyMeasurableAtFilter _ _) hw_cont.continuousAt).const_mul (2 * Real.pi / Lε)
  have hs_mono : StrictMono s := strictMono_of_deriv_pos fun t ↦ by
    rw [(hs_deriv t).deriv]
    exact mul_pos (div_pos h2pi hLε_pos) (hw_pos t)
  have hs_zero : s 0 = 0 := by simp [s]
  have hs_two_pi : s (2 * Real.pi) = 2 * Real.pi := by
    simp [s, Lε, div_mul_cancel₀ _ hLε_pos.ne']
  have hs_add_two_pi : ∀ t, s (t + 2 * Real.pi) = s t + 2 * Real.pi := by
    intro t
    have hadj : (∫ u in (0 : ℝ)..(t + 2 * Real.pi), w u) =
        (∫ u in (0 : ℝ)..t, w u) + ∫ u in t..(t + 2 * Real.pi), w u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hw_cont.intervalIntegrable _ _) (hw_cont.intervalIntegrable _ _)).symm
    have hper_int : (∫ u in t..(t + 2 * Real.pi), w u) = Lε := by
      have hp := hw_per.intervalIntegral_add_eq t 0
      simpa [Lε] using hp
    dsimp only [s]
    rw [hadj, hper_int, mul_add, div_mul_cancel₀ _ hLε_pos.ne']
  have hs_zsmul : ∀ n : ℤ, s ((n : ℝ) * (2 * Real.pi)) = (n : ℝ) * (2 * Real.pi) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp [hs_zero]
    | succ k ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, hs_add_two_pi, ih]
    | pred k ih =>
      have hstep := hs_add_two_pi (((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
      have harg : (((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi) =
          (((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) := by
        push_cast
        ring
      rw [harg, ih] at hstep
      have hrhs : (((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) =
          (((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      linarith
  have hs_cont : Continuous s :=
    continuous_iff_continuousAt.mpr fun t ↦ (hs_deriv t).differentiableAt.continuousAt
  have hs_surj : Function.Surjective s := by
    intro y
    set n : ℤ := ⌊y / (2 * Real.pi)⌋
    have hn_le : (n : ℝ) * (2 * Real.pi) ≤ y := by
      have h1 : (n : ℝ) ≤ y / (2 * Real.pi) := Int.floor_le _
      exact (le_div_iff₀ h2pi).mp h1
    have hy_le : y ≤ ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      have h1 : y / (2 * Real.pi) ≤ (n : ℝ) + 1 := (Int.lt_floor_add_one _).le
      push_cast
      exact (div_le_iff₀ h2pi).mp h1
    have hab : (n : ℝ) * (2 * Real.pi) ≤ ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) := le_trans hn_le hy_le
    have hy_mem : y ∈ Icc (s ((n : ℝ) * (2 * Real.pi)))
        (s (((n + 1 : ℤ) : ℝ) * (2 * Real.pi))) := by
      rw [hs_zsmul n, hs_zsmul (n + 1)]
      exact ⟨hn_le, hy_le⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hs_cont.continuousOn hy_mem
    exact ⟨t, ht⟩
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective s hs_mono hs_surj
  set τ : ℝ → ℝ := ⇑e.symm
  have hsτ : ∀ σ, s (τ σ) = σ := fun σ ↦ e.apply_symm_apply σ
  have hτs : ∀ t, τ (s t) = t := fun t ↦ e.symm_apply_apply t
  have hτ0 : τ 0 = 0 := by
    calc τ 0 = τ (s 0) := by rw [hs_zero]
      _ = 0 := hτs 0
  have hτ2pi : τ (2 * Real.pi) = 2 * Real.pi := by
    calc τ (2 * Real.pi) = τ (s (2 * Real.pi)) := by rw [hs_two_pi]
      _ = 2 * Real.pi := hτs (2 * Real.pi)
  have hτ_add_two_pi : ∀ σ, τ (σ + 2 * Real.pi) = τ σ + 2 * Real.pi := by
    intro σ
    apply e.injective
    change s (τ (σ + 2 * Real.pi)) = s (τ σ + 2 * Real.pi)
    rw [hsτ, hs_add_two_pi, hsτ]
  have hτ_cont : Continuous τ := e.symm.continuous
  set τ' : ℝ → ℝ := fun σ ↦ ((2 * Real.pi / Lε) * w (τ σ))⁻¹
  have hτ_deriv : ∀ σ, HasDerivAt τ (τ' σ) σ := fun σ ↦
    (hs_deriv (τ σ)).of_local_left_inverse hτ_cont.continuousAt
      (mul_ne_zero (div_pos h2pi hLε_pos).ne' (hw_pos (τ σ)).ne')
      (Filter.Eventually.of_forall hsτ)
  have hτ'_cont : Continuous τ' :=
    (continuous_const.mul (hw_cont.comp hτ_cont)).inv₀ fun σ ↦
      mul_ne_zero (div_pos h2pi hLε_pos).ne' (hw_pos (τ σ)).ne'
  have hτ_contDiff : ContDiff ℝ 1 τ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun σ ↦ (hτ_deriv σ).differentiableAt, ?_⟩
    have heq : deriv τ = τ' := funext fun σ ↦ (hτ_deriv σ).deriv
    rw [heq]
    exact hτ'_cont
  set Z : ℝ → EuclideanSpace ℝ (Fin 2) := fun σ ↦ Y (τ σ)
  have hZ_contDiff : ContDiff ℝ 1 Z := hY.comp hτ_contDiff
  have hZ_per : Periodic Z (2 * Real.pi) := fun σ ↦ by
    dsimp only [Z]
    rw [hτ_add_two_pi σ, hper (τ σ)]
  have hZ_deriv : ∀ σ, deriv Z σ = τ' σ • deriv Y (τ σ) := fun σ ↦
    ((hY.differentiable one_ne_zero (τ σ)).hasDerivAt.scomp σ (hτ_deriv σ)).deriv
  have hZ_norm_le : ∀ σ, ‖deriv Z σ‖ ≤ Lε / (2 * Real.pi) := by
    intro σ
    have hτ'_pos : 0 < τ' σ :=
      inv_pos.mpr (mul_pos (div_pos h2pi hLε_pos) (hw_pos (τ σ)))
    rw [hZ_deriv σ, norm_smul, Real.norm_of_nonneg hτ'_pos.le]
    dsimp only [τ']
    have hw_ge : ‖deriv Y (τ σ)‖ ≤ w (τ σ) := by
      dsimp only [w]
      linarith
    calc ((2 * Real.pi / Lε) * w (τ σ))⁻¹ * ‖deriv Y (τ σ)‖
        ≤ ((2 * Real.pi / Lε) * w (τ σ))⁻¹ * w (τ σ) :=
          mul_le_mul_of_nonneg_left hw_ge hτ'_pos.le
      _ = Lε / (2 * Real.pi) := by
          field_simp [h2pi.ne', hLε_pos.ne', (hw_pos (τ σ)).ne']
  have hZ_area : cartesianSignedArea Z = cartesianSignedArea Y :=
    cartesianSignedArea_reparam hY hτ_deriv hτ'_cont hτ0 hτ2pi
  have hwirt := fourier_wirtinger_cartesian_bound hZ_contDiff hZ_per
  rw [hZ_area] at hwirt
  have hint_bound : (∫ σ in (0 : ℝ)..(2 * Real.pi), ‖deriv Z σ‖ ^ 2) ≤
      (2 * Real.pi) * (Lε / (2 * Real.pi)) ^ 2 := by
    have hconst : (2 * Real.pi) * (Lε / (2 * Real.pi)) ^ 2 =
        ∫ _ in (0 : ℝ)..(2 * Real.pi), (Lε / (2 * Real.pi)) ^ 2 := by
      rw [intervalIntegral.integral_const]
      simp [smul_eq_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on h2pi.le
      ((hZ_contDiff.continuous_deriv le_rfl).norm.pow 2 |>.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun σ _ ↦ ?_
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (div_nonneg hLε_pos.le h2pi.le)]
      exact hZ_norm_le σ)
  calc 4 * Real.pi * |cartesianSignedArea Y|
      ≤ 2 * Real.pi * ∫ σ in (0 : ℝ)..(2 * Real.pi), ‖deriv Z σ‖ ^ 2 := hwirt
    _ ≤ 2 * Real.pi * ((2 * Real.pi) * (Lε / (2 * Real.pi)) ^ 2) :=
        mul_le_mul_of_nonneg_left hint_bound h2pi.le
    _ = Lε ^ 2 := by field_simp [h2pi.ne']
    _ = ((∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv Y t‖) + 2 * Real.pi * ε) ^ 2 := by
        rw [hLε_eq]

/-- Generalized isoperimetric inequality `4π |A(Y)| ≤ L(Y)²` for any `C¹` `2π`-periodic plane
curve `Y : ℝ → EuclideanSpace ℝ (Fin 2)`. -/
theorem isoperimetric_ineq_cartesian {Y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hY : ContDiff ℝ 1 Y) (hper : Periodic Y (2 * Real.pi)) :
    4 * Real.pi * |cartesianSignedArea Y| ≤
      (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv Y t‖) ^ 2 := by
  set L : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv Y t‖
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have h2pi := Real.two_pi_pos
  have hL_nn : 0 ≤ L := intervalIntegral.integral_nonneg h2pi.le fun t _ ↦ norm_nonneg _
  set C : ℝ := 4 * Real.pi * L + 4 * Real.pi ^ 2
  have hC_pos : 0 < C := by positivity
  set ε : ℝ := min 1 (δ / C)
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ hC_pos)
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_le_div : ε ≤ δ / C := min_le_right _ _
  have hbound := four_pi_abs_cartesianSignedArea_le_add_eps hY hper hε_pos
  have hquad : (L + 2 * Real.pi * ε) ^ 2 ≤ L ^ 2 + δ := by
    have h1 : (L + 2 * Real.pi * ε) ^ 2 =
        L ^ 2 + ε * (4 * Real.pi * L + 4 * Real.pi ^ 2 * ε) := by ring
    have h2 : 4 * Real.pi * L + 4 * Real.pi ^ 2 * ε ≤ C := by
      dsimp only [C]
      nlinarith [sq_nonneg Real.pi]
    have h3 : ε * (4 * Real.pi * L + 4 * Real.pi ^ 2 * ε) ≤ ε * C :=
      mul_le_mul_of_nonneg_left h2 hε_pos.le
    have h4 : ε * C ≤ δ := (le_div_iff₀ hC_pos).mp hε_le_div
    linarith
  exact le_trans hbound hquad

/-! ### Rescaling from `[0, 2mπ]` to `[0, 2π]` and tangential-angle curves -/

private lemma deriv_rescale {X : ℝ → EuclideanSpace ℝ (Fin 2)} (hX : ContDiff ℝ 1 X)
    (m : ℕ) (t : ℝ) :
    deriv (fun s ↦ X ((m : ℝ) * s)) t = (m : ℝ) • deriv X ((m : ℝ) * t) := by
  have hmul : HasDerivAt (fun s : ℝ ↦ (m : ℝ) * s) (m : ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (m : ℝ)
  have h1 : HasDerivAt (X ∘ fun s ↦ (m : ℝ) * s) ((m : ℝ) • deriv X ((m : ℝ) * t)) t :=
    (hX.differentiable one_ne_zero ((m : ℝ) * t)).hasDerivAt.scomp t hmul
  change HasDerivAt (fun s ↦ X ((m : ℝ) * s)) ((m : ℝ) • deriv X ((m : ℝ) * t)) t at h1
  exact h1.deriv

/-- Rescaling invariance of curve length: `L_m(X) = ∫_0^{2π} ‖(d/dt) X(mt)‖ dt` for `m ≥ 1`. -/
lemma curveLength_eq_rescaled {m : ℕ} (hm : 0 < m)
    {X : ℝ → EuclideanSpace ℝ (Fin 2)} (hX : ContDiff ℝ 1 X) :
    curveLength m X = ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (fun s ↦ X ((m : ℝ) * s)) t‖ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  change (∫ θ in (0 : ℝ)..period m, ‖deriv X θ‖) = _
  rw [period_def]
  have hcov := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := 2 * Real.pi) (f := fun t : ℝ ↦ (m : ℝ) * t) (f' := fun _ ↦ (m : ℝ))
    (g := fun θ ↦ ‖deriv X θ‖)
    (fun t _ ↦ by simpa using (hasDerivAt_id t).const_mul (m : ℝ))
    continuous_const.continuousOn
    (hX.continuous_deriv le_rfl).norm
  simp only [mul_zero, show (m : ℝ) * (2 * Real.pi) = 2 * (m : ℝ) * Real.pi by ring] at hcov
  rw [← hcov]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [deriv_rescale hX m t, norm_smul, Real.norm_of_nonneg hm_pos.le, mul_comm]
  rfl

/-- Agreement of tangential-angle `signedArea m X` with `cartesianSignedArea (fun t ↦ X (m * t))`
whenever `X'(θ) = ρ(θ) T(θ)` with `ρ(θ) ≥ 0`. -/
lemma signedArea_eq_cartesianSignedArea_rescaled {m : ℕ} (hm : 0 < m)
    {X : ℝ → EuclideanSpace ℝ (Fin 2)} (hX : ContDiff ℝ 1 X) {ρ : ℝ → ℝ}
    (hρ_nn : ∀ θ, 0 ≤ ρ θ) (hX_tan : ∀ θ, deriv X θ = ρ θ • unitTangent θ) :
    signedArea m X = cartesianSignedArea (fun t ↦ X ((m : ℝ) * t)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpoint : ∀ θ,
      inner ℝ (X θ) (innerNormal θ) * ‖deriv X θ‖ =
        -(X θ 0 * deriv (fun s ↦ X s 1) θ - X θ 1 * deriv (fun s ↦ X s 0) θ) := by
    intro θ
    have hnorm : ‖deriv X θ‖ = ρ θ := by
      rw [hX_tan θ, norm_smul, Real.norm_of_nonneg (hρ_nn θ), norm_unitTangent, mul_one]
    have hd0 : deriv (fun s ↦ X s 0) θ = ρ θ * Real.cos θ := by
      rw [deriv_coord_eq hX 0 θ, hX_tan θ]
      simp
    have hd1 : deriv (fun s ↦ X s 1) θ = ρ θ * Real.sin θ := by
      rw [deriv_coord_eq hX 1 θ, hX_tan θ]
      simp
    rw [hnorm, hd0, hd1, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [innerNormal_zero, innerNormal_one, RCLike.inner_apply, conj_trivial]
    ring
  set g : ℝ → ℝ := fun θ ↦ X θ 0 * deriv (fun s ↦ X s 1) θ - X θ 1 * deriv (fun s ↦ X s 0) θ
  have hg_cont : Continuous g :=
    ((continuous_coord hX 0).mul (continuous_deriv_coord hX 1)).sub
      ((continuous_coord hX 1).mul (continuous_deriv_coord hX 0))
  have hcov := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := 2 * Real.pi) (f := fun t : ℝ ↦ (m : ℝ) * t) (f' := fun _ ↦ (m : ℝ))
    (g := g)
    (fun t _ ↦ by simpa using (hasDerivAt_id t).const_mul (m : ℝ))
    continuous_const.continuousOn hg_cont
  simp only [mul_zero, show (m : ℝ) * (2 * Real.pi) = 2 * (m : ℝ) * Real.pi by ring] at hcov
  have hY_contDiff : ContDiff ℝ 1 (fun t ↦ X ((m : ℝ) * t)) :=
    hX.comp (contDiff_const.mul contDiff_id)
  have hres_int : (∫ t in (0 : ℝ)..(2 * Real.pi), (g ∘ fun t ↦ (m : ℝ) * t) t * (m : ℝ)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (X ((m : ℝ) * t) 0 * deriv (fun s ↦ X ((m : ℝ) * s) 1) t -
          X ((m : ℝ) * t) 1 * deriv (fun s ↦ X ((m : ℝ) * s) 0) t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hd0 : deriv (fun s ↦ X ((m : ℝ) * s) 0) t =
        deriv (fun s ↦ X s 0) ((m : ℝ) * t) * (m : ℝ) := by
      rw [deriv_coord_eq hY_contDiff 0 t, deriv_rescale hX m t, deriv_coord_eq hX 0 ((m : ℝ) * t)]
      simp [mul_comm]
    have hd1 : deriv (fun s ↦ X ((m : ℝ) * s) 1) t =
        deriv (fun s ↦ X s 1) ((m : ℝ) * t) * (m : ℝ) := by
      rw [deriv_coord_eq hY_contDiff 1 t, deriv_rescale hX m t, deriv_coord_eq hX 1 ((m : ℝ) * t)]
      simp [mul_comm]
    rw [hd0, hd1]
    dsimp only [Function.comp_apply, g]
    ring
  rw [cartesianSignedArea_def]
  change -(1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..period m, inner ℝ (X θ) (innerNormal θ) * ‖deriv X θ‖ = _
  rw [period_def]
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpoint θ, intervalIntegral.integral_neg]
  change -(1 / 2 : ℝ) * (-∫ θ in (0 : ℝ)..(2 * (m : ℝ) * Real.pi), g θ) = _
  rw [← hcov, hres_int]
  ring

/-- Osserman's generalized isoperimetric inequality `4π |A(X)| ≤ L(X)²` for any `C¹` `2mπ`-periodic
plane curve `X` (`m ≥ 1`) parametrized by tangential angle (`X'(θ) = ρ(θ) T(θ)` with
`ρ(θ) ≥ 0`). -/
theorem isoperimetric_ineq_closed_plane_curve {m : ℕ} (hm : 0 < m)
    {X : ℝ → EuclideanSpace ℝ (Fin 2)} (hX : ContDiff ℝ 1 X)
    (hper : Periodic X (period m)) {ρ : ℝ → ℝ}
    (hρ_nn : ∀ θ, 0 ≤ ρ θ) (hX_tan : ∀ θ, deriv X θ = ρ θ • unitTangent θ) :
    4 * Real.pi * |signedArea m X| ≤ (curveLength m X) ^ 2 := by
  set Y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ X ((m : ℝ) * t)
  have hY_contDiff : ContDiff ℝ 1 Y := hX.comp (contDiff_const.mul contDiff_id)
  have hY_per : Periodic Y (2 * Real.pi) := by
    intro t
    dsimp only [Y]
    have heq : (m : ℝ) * (t + 2 * Real.pi) = (m : ℝ) * t + period m := by
      rw [period_def]
      ring
    rw [heq, hper]
  rw [signedArea_eq_cartesianSignedArea_rescaled hm hX hρ_nn hX_tan,
    curveLength_eq_rescaled hm hX]
  exact isoperimetric_ineq_cartesian hY_contDiff hY_per

/-- Generalized isoperimetric inequality `4π |A(X)| ≤ L(X)²` specialized to immersed locally convex
curves `X'(θ) = (φ(θ) / v(θ)^{1/α}) T(θ)` with `v(θ) > 0`. -/
theorem isoperimetric_ineq_locally_convex {m : ℕ} (hm : 0 < m) (a : Anisotropy m) (α : ℝ)
    {X : ℝ → EuclideanSpace ℝ (Fin 2)} (hX : ContDiff ℝ 1 X)
    (hper : Periodic X (period m)) {v : ℝ → ℝ}
    (hv_pos : ∀ θ, 0 < v θ)
    (hX_tan : ∀ θ, deriv X θ = (a.φ θ / (v θ) ^ (1 / α)) • unitTangent θ) :
    4 * Real.pi * |signedArea m X| ≤ (curveLength m X) ^ 2 :=
  isoperimetric_ineq_closed_plane_curve hm hX hper
    (fun θ ↦ div_nonneg (a.φ_pos θ).le (Real.rpow_nonneg (hv_pos θ).le _)) hX_tan

/-- Equivalent square-root form `2 √(π |A(X)|) ≤ L(X)` of the generalized isoperimetric inequality,
with strict positivity `0 < 2 √(π |A(X)|)` whenever `signedArea m X ≠ 0`. -/
theorem curveLength_ge_two_sqrt_pi_abs_area {m : ℕ} (hm : 0 < m)
    {X : ℝ → EuclideanSpace ℝ (Fin 2)} (hX : ContDiff ℝ 1 X)
    (hper : Periodic X (period m)) {ρ : ℝ → ℝ}
    (hρ_nn : ∀ θ, 0 ≤ ρ θ) (hX_tan : ∀ θ, deriv X θ = ρ θ • unitTangent θ) :
    2 * Real.sqrt (Real.pi * |signedArea m X|) ≤ curveLength m X ∧
      (signedArea m X ≠ 0 → 0 < 2 * Real.sqrt (Real.pi * |signedArea m X|)) := by
  have hisop := isoperimetric_ineq_closed_plane_curve hm hX hper hρ_nn hX_tan
  have hL_nn : 0 ≤ curveLength m X :=
    intervalIntegral.integral_nonneg (period_nonneg m) fun θ _ ↦ norm_nonneg _
  have hsq : (2 * Real.sqrt (Real.pi * |signedArea m X|)) ^ 2 ≤ (curveLength m X) ^ 2 := by
    have hprod_nn : 0 ≤ Real.pi * |signedArea m X| :=
      mul_nonneg Real.pi_pos.le (abs_nonneg _)
    calc (2 * Real.sqrt (Real.pi * |signedArea m X|)) ^ 2
        = 4 * (Real.sqrt (Real.pi * |signedArea m X|)) ^ 2 := by ring
      _ = 4 * (Real.pi * |signedArea m X|) := by rw [Real.sq_sqrt hprod_nn]
      _ = 4 * Real.pi * |signedArea m X| := by ring
      _ ≤ (curveLength m X) ^ 2 := hisop
  refine ⟨?_, ?_⟩
  · nlinarith [Real.sqrt_nonneg (Real.pi * |signedArea m X|)]
  · intro hA
    have habs_pos : 0 < |signedArea m X| := abs_pos.mpr hA
    have hprod_pos : 0 < Real.pi * |signedArea m X| := mul_pos Real.pi_pos habs_pos
    exact mul_pos two_pos (Real.sqrt_pos.mpr hprod_pos)

/-! ### Uniform length lower bound along area-preserving Gage flows -/

namespace AnisotropicGageFlow

/-- Uniform positive length lower bound: if an `AnisotropicGageFlow` preserves signed area (`A(t) =
A(0)`) and `A(0) ≠ 0`, then `L(t) ≥ 2 √(π |A(0)|) > 0` for all `t ∈ [0, T)`. -/
theorem length_lower_bound_of_area_ne_zero {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T)
    (hA_pres : ∀ t ∈ Ico 0 T, flow.A t = flow.A 0)
    (hA0 : flow.A 0 ≠ 0) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t := by
  refine ⟨2 * Real.sqrt (Real.pi * |flow.A 0|), ?_, ?_⟩
  · exact mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (abs_pos.mpr hA0)))
  · intro t ht
    have hX_c1 : ContDiff ℝ 1 (fun θ ↦ flow.X θ t) :=
      (flow.X_slice_smooth ht).of_le (by simp)
    have hbound := (curveLength_ge_two_sqrt_pi_abs_area flow.hm hX_c1
      (flow.X_periodic t ht)
      (fun θ ↦ div_nonneg (a.φ_pos θ).le (Real.rpow_nonneg (flow.v_pos θ t ht).le _))
      (fun θ ↦ flow.X_tangent θ t ht)).1
    have hAt : signedArea m (fun θ ↦ flow.X θ t) = flow.A 0 := hA_pres t ht
    rw [hAt] at hbound
    rw [flow.L_eq_curveLength ht]
    exact hbound

end AnisotropicGageFlow

end Papers.arxiv_2610_35064

end
