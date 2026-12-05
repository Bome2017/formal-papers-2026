module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Generalized
   Coordinate Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring
   Model", arXiv:2610.29998 (v1), https://arxiv.org/abs/2610.29998v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29998.BesselModes
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Poisson Summation on the One-Particle Rapidity Lattice

Formalization of the one-particle rapidity-lattice Poisson summation formula in Section 4.3
(`\label{sec:Whittaker}`, Eq. `\label{eq:onePoisson}`) of Parameshwar R. Pasnoori, *Generalized
Coordinate Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring Model*
(`arXiv:2610.29998v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_29998.latticeMomentum`: discrete circle momentum $k_\ell = 2\pi\ell / L$.
* `Papers.arxiv_2610_29998.dampedHatSpinor_lattice_summable`: summability of the rapidity-lattice
  series for $\mathrm{Re}\, z > 0$.
* `Papers.arxiv_2610_29998.dampedBesselMode_summable`: summability of the dual momentum-mode
  Bessel series for $\mathrm{Re}\, z > 0$.
* `Papers.arxiv_2610_29998.dampedHatSpinor_poisson_summation`: exact Poisson summation identity
  relating the rapidity lattice sum and discrete momentum Bessel modes without a small-step limit.

## Source correspondence

Formalizes lines 1238--1244 of
`NewversionMT_JHEP.tex` (`arXiv:2610.29998v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29998

open Filter MeasureTheory Set
open scoped Real Topology FourierTransform

/-- Discrete spatial Fourier momentum $k_\ell = 2\pi \ell / L$ on a circle of length $L$. -/
noncomputable def latticeMomentum (L : ℝ) (ℓ : ℤ) : ℝ := 2 * Real.pi * (ℓ : ℝ) / L

theorem latticeMomentum_def (L : ℝ) (ℓ : ℤ) :
    latticeMomentum L ℓ = 2 * Real.pi * (ℓ : ℝ) / L := by rfl

private lemma rpow_neg_two_of_exp_neg_cosh {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) {u : ℝ}
    (hu : u ≠ 0) :
    Real.exp (-c * Real.cosh u + A * |u|) ≤
      4 * Real.exp ((A + 1) * (Real.log (2 * (A + 1) / c) - 1)) * |u| ^ (-2 : ℝ) := by
  have hcosh : Real.exp |u| ≤ 2 * Real.cosh u := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 u with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-u)]
    · rw [abs_of_neg h]; linarith [Real.exp_pos u]
  set a : ℝ := A + 1
  set M : ℝ := Real.log (2 * a / c)
  have hexpM : (c / 2) * Real.exp M = a := by
    rw [Real.exp_log (by positivity)]; field_simp [hc.ne']
  have h1 : 1 + (|u| - M) ≤ Real.exp |u| / Real.exp M := by
    rw [← Real.exp_sub]; linarith [Real.add_one_le_exp (|u| - M)]
  have h2 : a * (1 + (|u| - M)) ≤ (c / 2) * Real.exp |u| := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a)
    rwa [show a * (Real.exp |u| / Real.exp M) = (c / 2) * Real.exp |u| by
      rw [← hexpM]; field_simp [(Real.exp_pos M).ne']] at this
  have h4 : (c / 2) * Real.exp |u| ≤ c * Real.cosh u := by nlinarith
  have hexp1 : Real.exp (-c * Real.cosh u + A * |u|) ≤
      Real.exp (a * (M - 1)) * Real.exp (-|u|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp [a] at h2 ⊢; linarith)
  have hsq : |u| ^ 2 / 4 ≤ Real.exp |u| := by
    have hsq0 : (|u| / 2) ^ 2 ≤ Real.exp (|u| / 2) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg u, Real.exp_pos (|u| / 2)])
        (by linarith [Real.add_one_le_exp (|u| / 2)])
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (|u| / 2) = |u| by push_cast; ring] at hsq0
    nlinarith
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hexp2 : Real.exp (-|u|) ≤ 4 * |u| ^ (-2 : ℝ) := by
    rw [Real.exp_neg, Real.rpow_neg hu_pos.le, Real.rpow_two, ← div_eq_mul_inv,
      inv_le_iff_one_le_mul₀ (Real.exp_pos |u|)]
    calc (1 : ℝ) = |u| ^ 2 / 4 * (4 / |u| ^ 2) := by field_simp [hu_pos.ne']
      _ ≤ Real.exp |u| * (4 / |u| ^ 2) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = 4 / |u| ^ 2 * Real.exp |u| := mul_comm _ _
  calc Real.exp (-c * Real.cosh u + A * |u|)
      ≤ Real.exp (a * (M - 1)) * (4 * |u| ^ (-2 : ℝ)) :=
        hexp1.trans (mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos _).le)
    _ = 4 * Real.exp ((A + 1) * (Real.log (2 * (A + 1) / c) - 1)) * |u| ^ (-2 : ℝ) := by
      dsimp only [a, M]; ring

private lemma dampedHatSpinor_isBigO_cocompact (κ : ℝ) {z : ℂ} (hz : 0 < z.re)
    {p : ℝ} (hp : 0 < p) (x t : ℝ) (c : SpinorComp) :
    (fun u : ℝ ↦ dampedHatSpinor κ z (p * u) x t c) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  have hnorm : ∀ u : ℝ, ‖dampedHatSpinor κ z (p * u) x t c‖ ≤
      Real.exp (κ * t / 2) * Real.exp (-z.re * Real.cosh (p * u - κ * x) +
        (1 / 2 : ℝ) * |p * u - κ * x|) := fun u ↦ by
    have hre : (-z * (Real.cosh (p * u - κ * x) : ℂ)).re = -z.re * Real.cosh (p * u - κ * x) := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    have h1 : ((κ : ℂ) * (t : ℂ) / 2).re = κ * t / 2 := by
      rw [show (κ : ℂ) * (t : ℂ) / 2 = ((κ * t / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    cases c
    · rw [dampedHatSpinor_apply_R, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
        Complex.norm_exp, hre, h1, show (((p * u : ℝ) : ℂ) - (κ : ℂ) * (x : ℂ)) / 2 =
          (((p * u - κ * x) / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re, mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [le_abs_self (p * u - κ * x)])) (Real.exp_pos _).le
    · rw [dampedHatSpinor_apply_L, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_exp, Complex.norm_exp, Complex.norm_exp, hre, h1,
        show -(((p * u : ℝ) : ℂ) - (κ : ℂ) * (x : ℂ)) / 2 =
          ((-(p * u - κ * x) / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re, mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [neg_le_abs (p * u - κ * x)])) (Real.exp_pos _).le
  let R : ℝ := (2 * |κ * x| + 1) / p
  let C : ℝ := Real.exp (κ * t / 2) *
    (4 * Real.exp ((1 / 2 + 1) * (Real.log (2 * (1 / 2 + 1) / z.re) - 1))) * (2 / p) ^ 2
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_of_mem (isCompact_closedBall (0 : ℝ) R).compl_mem_cocompact
    fun u hu ↦ ?_⟩
  have huR : R < |u| := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] using hu
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at huR; linarith [(by positivity : 0 ≤ R)]
  have hw_lb : p / 2 * |u| ≤ |p * u - κ * x| := by
    have htri : p * |u| ≤ |p * u - κ * x| + |κ * x| := by
      calc p * |u| = |p * u| := by rw [abs_mul, abs_of_pos hp]
        _ = |(p * u - κ * x) + κ * x| := by ring_nf
        _ ≤ |p * u - κ * x| + |κ * x| := abs_add_le _ _
    have hR : p * R = 2 * |κ * x| + 1 := by dsimp only [R]; field_simp [hp.ne']
    linarith [mul_lt_mul_of_pos_left huR hp]
  have hw0 : p * u - κ * x ≠ 0 := fun h0 ↦ by
    have hpos : 0 < p / 2 * |u| := mul_pos (half_pos hp) (abs_pos.mpr hu0)
    rw [h0, abs_zero] at hw_lb; linarith
  have hbd := rpow_neg_two_of_exp_neg_cosh hz (by norm_num : (0 : ℝ) ≤ 1 / 2) hw0
  have hrpow : |p * u - κ * x| ^ (-2 : ℝ) ≤ (2 / p) ^ 2 * |u| ^ (-2 : ℝ) := by
    have hpos_w : 0 < |p * u - κ * x| := abs_pos.mpr hw0
    have hpos_u : 0 < |u| := abs_pos.mpr hu0
    rw [Real.rpow_neg hpos_w.le, Real.rpow_two, Real.rpow_neg hpos_u.le, Real.rpow_two]
    have hsq : (p / 2 * |u|) ^ 2 ≤ |p * u - κ * x| ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg (half_pos hp).le hpos_u.le, hpos_w]) hw_lb
    calc (|p * u - κ * x| ^ 2)⁻¹ ≤ ((p / 2 * |u|) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
      _ = (2 / p) ^ 2 * (|u| ^ 2)⁻¹ := by field_simp [hp.ne', hpos_u.ne']
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)]
  exact (hnorm u).trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left
    (hbd.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))) (Real.exp_pos _).le)
    (by dsimp only [C]; ring))

private lemma integrable_macdonald_affine {z : ℂ} (hz : 0 < z.re) (ν : ℂ) {p : ℝ} (hp : p ≠ 0)
    (a : ℝ) :
    Integrable (fun u : ℝ ↦ Complex.exp (-z * Complex.cosh ((p * u - a : ℝ) : ℂ) +
      ν * ((p * u - a : ℝ) : ℂ))) :=
  (((Complex.macdonaldKIntegrable_def ν z).mp
    (Complex.macdonaldKIntegrable_iff.mpr hz)).comp_sub_right a).comp_mul_left' hp

private lemma integrable_exp_mul_macdonald_affine {z : ℂ} (hz : 0 < z.re) (ν m : ℂ) {p : ℝ}
    (hp : p ≠ 0) (a : ℝ) :
    Integrable (fun u : ℝ ↦ Complex.exp (m * ((p * u - a : ℝ) : ℂ)) *
      Complex.exp (-z * Complex.cosh ((p * u - a : ℝ) : ℂ) + ν * ((p * u - a : ℝ) : ℂ))) := by
  simpa only [← Complex.exp_add, show ∀ w : ℂ, m * w + (-z * Complex.cosh w + ν * w) =
      -z * Complex.cosh w + (ν + m) * w from fun w ↦ by ring] using
    integrable_macdonald_affine hz (ν + m) hp a

private lemma dampedHatSpinor_deriv_and_integrable (κ : ℝ) {z : ℂ} (hz : 0 < z.re)
    {p : ℝ} (hp : p ≠ 0) (x t : ℝ) (c : SpinorComp) :
    let g : ℝ → ℂ := fun u ↦ dampedHatSpinor κ z (p * u) x t c
    Integrable g ∧ Differentiable ℝ g ∧ Integrable (deriv g) ∧
      Differentiable ℝ (deriv g) ∧ Integrable (deriv (deriv g)) := by
  intro g
  set a : ℝ := κ * x
  set σ : ℂ := match c with | .R => 1 / 2 | .L => -(1 / 2 : ℂ)
  set C : ℂ := match c with
    | .R => Complex.exp ((κ : ℂ) * (t : ℂ) / 2)
    | .L => -Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2)
  set E : ℝ → ℂ := fun u ↦
    Complex.exp (-z * (Real.cosh (p * u - a) : ℂ) + σ * ((p * u - a : ℝ) : ℂ))
  have hg_eq : g = fun u ↦ C * E u := funext fun u ↦ by
    dsimp only [g, C, E, σ, a]; cases c
    · rw [dampedHatSpinor_apply_R, show (((p * u : ℝ) : ℂ) - (κ : ℂ) * (x : ℂ)) / 2 =
          (1 / 2 : ℂ) * ((p * u - κ * x : ℝ) : ℂ) by push_cast; ring,
        mul_assoc, ← Complex.exp_add]; congr 2; ring
    · rw [dampedHatSpinor_apply_L, show -(((p * u : ℝ) : ℂ) - (κ : ℂ) * (x : ℂ)) / 2 =
          (-(1 / 2 : ℂ)) * ((p * u - κ * x : ℝ) : ℂ) by push_cast; ring,
        mul_assoc (-Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2)), ← Complex.exp_add]
      congr 2; ring
  have hv_has : ∀ u : ℝ, HasDerivAt (fun r : ℝ ↦ p * r - a) p u := fun u ↦ by
    simpa using ((hasDerivAt_id' u).const_mul p).sub_const a
  have hS_has : ∀ u : ℝ, HasDerivAt (fun r : ℝ ↦ (Real.sinh (p * r - a) : ℂ))
      ((p : ℂ) * (Real.cosh (p * u - a) : ℂ)) u := fun u ↦ by
    simpa [mul_comm] using (hv_has u).sinh.ofReal_comp
  have hE_has : ∀ u : ℝ, HasDerivAt E
      ((p : ℂ) * (σ - z * (Real.sinh (p * u - a) : ℂ)) * E u) u := fun u ↦
    (((hv_has u).cosh.ofReal_comp.const_mul (-z)).add
      ((hv_has u).ofReal_comp.const_mul σ)).cexp.congr_deriv (by
        dsimp only [Pi.add_apply, E]; push_cast; ring)
  have hg_has : ∀ u : ℝ, HasDerivAt g
      (C * (p : ℂ) * (σ - z * (Real.sinh (p * u - a) : ℂ)) * E u) u := fun u ↦ by
    rw [hg_eq]; exact ((hE_has u).const_mul C).congr_deriv (by ring)
  have hdg_eq : deriv g = fun u ↦
      C * (p : ℂ) * σ * E u - C * (p : ℂ) * z * ((Real.sinh (p * u - a) : ℂ) * E u) :=
    funext fun u ↦ by rw [(hg_has u).deriv]; ring
  have hdg_has : ∀ u : ℝ, HasDerivAt (deriv g)
      (C * (p : ℂ) * σ * ((p : ℂ) * (σ - z * (Real.sinh (p * u - a) : ℂ)) * E u) -
        C * (p : ℂ) * z * (((p : ℂ) * (Real.cosh (p * u - a) : ℂ)) * E u +
          (Real.sinh (p * u - a) : ℂ) *
            ((p : ℂ) * (σ - z * (Real.sinh (p * u - a) : ℂ)) * E u))) u := fun u ↦ by
    rw [hdg_eq]; exact ((hE_has u).const_mul _).sub (((hS_has u).mul (hE_has u)).const_mul _)
  have hd2g_eq : deriv (deriv g) = fun u ↦
      (C * (p : ℂ) ^ 2 * σ ^ 2) * E u -
      (2 * C * (p : ℂ) ^ 2 * σ * z) * ((Real.sinh (p * u - a) : ℂ) * E u) -
      (C * (p : ℂ) ^ 2 * z) * ((Real.cosh (p * u - a) : ℂ) * E u) +
      (C * (p : ℂ) ^ 2 * z ^ 2) * ((Real.sinh (p * u - a) : ℂ) ^ 2 * E u) :=
    funext fun u ↦ by rw [(hdg_has u).deriv]; ring
  have hE_int : Integrable E := by
    simpa only [E, Complex.ofReal_cosh] using integrable_macdonald_affine hz σ hp a
  have hexp_int : ∀ m : ℂ, Integrable (fun u ↦ Complex.exp (m * ((p * u - a : ℝ) : ℂ)) * E u) :=
    fun m ↦ by simpa only [E, Complex.ofReal_cosh] using
      integrable_exp_mul_macdonald_affine hz σ m hp a
  have hSE_int : Integrable (fun u ↦ (Real.sinh (p * u - a) : ℂ) * E u) := by
    rw [show (fun u ↦ (Real.sinh (p * u - a) : ℂ) * E u) =
        fun u ↦ (1 / 2 : ℂ) * (Complex.exp (1 * ((p * u - a : ℝ) : ℂ)) * E u) -
          (1 / 2 : ℂ) * (Complex.exp ((-1 : ℂ) * ((p * u - a : ℝ) : ℂ)) * E u) from
      funext fun u ↦ by rw [Complex.ofReal_sinh, Complex.sinh]; ring_nf]
    exact ((hexp_int 1).const_mul _).sub ((hexp_int (-1)).const_mul _)
  have hCE_int : Integrable (fun u ↦ (Real.cosh (p * u - a) : ℂ) * E u) := by
    rw [show (fun u ↦ (Real.cosh (p * u - a) : ℂ) * E u) =
        fun u ↦ (1 / 2 : ℂ) * (Complex.exp (1 * ((p * u - a : ℝ) : ℂ)) * E u) +
          (1 / 2 : ℂ) * (Complex.exp ((-1 : ℂ) * ((p * u - a : ℝ) : ℂ)) * E u) from
      funext fun u ↦ by rw [Complex.ofReal_cosh, Complex.cosh]; ring_nf]
    exact ((hexp_int 1).const_mul _).add ((hexp_int (-1)).const_mul _)
  have hS2E_int : Integrable (fun u ↦ (Real.sinh (p * u - a) : ℂ) ^ 2 * E u) := by
    rw [show (fun u ↦ (Real.sinh (p * u - a) : ℂ) ^ 2 * E u) =
        fun u ↦ (1 / 4 : ℂ) * (Complex.exp (2 * ((p * u - a : ℝ) : ℂ)) * E u) -
          (1 / 2 : ℂ) * E u +
          (1 / 4 : ℂ) * (Complex.exp ((-2 : ℂ) * ((p * u - a : ℝ) : ℂ)) * E u) from
      funext fun u ↦ by
        set w : ℂ := ((p * u - a : ℝ) : ℂ)
        rw [Complex.ofReal_sinh, Complex.sinh, div_pow, sub_sq,
          show Complex.exp w ^ 2 = Complex.exp (2 * w) by rw [sq, ← Complex.exp_add, two_mul],
          show Complex.exp (-w) ^ 2 = Complex.exp ((-2 : ℂ) * w) by
            rw [sq, ← Complex.exp_add]; congr 1; ring,
          show 2 * Complex.exp w * Complex.exp (-w) = 2 by
            rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]]
        ring]
    exact (((hexp_int 2).const_mul _).sub (hE_int.const_mul _)).add ((hexp_int (-2)).const_mul _)
  refine ⟨?_, fun u ↦ (hg_has u).differentiableAt, ?_, fun u ↦ (hdg_has u).differentiableAt, ?_⟩
  · rw [hg_eq]; exact hE_int.const_mul C
  · rw [hdg_eq]; exact (hE_int.const_mul _).sub (hSE_int.const_mul _)
  · rw [hd2g_eq]
    exact (((hE_int.const_mul _).sub (hSE_int.const_mul _)).sub (hCE_int.const_mul _)).add
      (hS2E_int.const_mul _)

private lemma fourier_dampedHatSpinor_isBigO_cocompact (κ : ℝ) {z : ℂ} (hz : 0 < z.re)
    {p : ℝ} (hp : p ≠ 0) (x t : ℝ) (c : SpinorComp) :
    𝓕 (fun u : ℝ ↦ dampedHatSpinor κ z (p * u) x t c) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  set g : ℝ → ℂ := fun u ↦ dampedHatSpinor κ z (p * u) x t c
  obtain ⟨hg_int, hg_diff, hdg_int, hdg_diff, hd2g_int⟩ :=
    dampedHatSpinor_deriv_and_integrable κ hz hp x t c
  have hfd1 := Real.fourier_deriv hg_int hg_diff hdg_int
  have hfd2 := Real.fourier_deriv hdg_int hdg_diff hd2g_int
  let M : ℝ := ∫ u : ℝ, ‖deriv (deriv g) u‖
  rw [Asymptotics.isBigO_iff]
  refine ⟨(4 * Real.pi ^ 2)⁻¹ * M,
    Filter.eventually_of_mem (isCompact_closedBall (0 : ℝ) 1).compl_mem_cocompact fun ξ hξ ↦ ?_⟩
  have hξ_gt : 1 < |ξ| := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] using hξ
  have hnorm_fd2 : ‖𝓕 (deriv (deriv g)) ξ‖ ≤ M :=
    Real.norm_fourier_le_integral_norm (deriv (deriv g)) ξ
  rw [show 𝓕 (deriv (deriv g)) ξ = (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 2 * 𝓕 g ξ by
      rw [congrFun hfd2 ξ, congrFun hfd1 ξ, smul_eq_mul, smul_eq_mul]; ring,
    norm_mul, norm_pow,
    show ‖2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)‖ ^ 2 = 4 * Real.pi ^ 2 * |ξ| ^ 2 by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      ring] at hnorm_fd2
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _),
    Real.rpow_neg (abs_nonneg ξ), Real.rpow_two]
  calc ‖𝓕 g ξ‖ ≤ M / (4 * Real.pi ^ 2 * |ξ| ^ 2) := (le_div_iff₀' (by positivity)).mpr hnorm_fd2
    _ = (4 * Real.pi ^ 2)⁻¹ * M * (|ξ| ^ 2)⁻¹ := by ring

private lemma fourier_dampedHatSpinor_at_neg_int {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    {z : ℂ} (hz : 0 < z.re) (x t : ℝ) (c : SpinorComp) (ℓ : ℤ) :
    𝓕 (fun u : ℝ ↦ dampedHatSpinor κ z (rapidityStep κ L * u) x t c) (-ℓ : ℤ) =
      (1 / (rapidityStep κ L : ℂ)) *
        dampedBesselModeSpinor κ (latticeMomentum L ℓ) z x t c := by
  set p : ℝ := rapidityStep κ L
  have hp : 0 < p := rapidityStep_pos hκ hL
  rw [Real.fourier_real_eq_integral_exp_smul,
    show (fun u : ℝ ↦
        Complex.exp (((-2 * Real.pi * u * ((-ℓ : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) •
          dampedHatSpinor κ z (p * u) x t c) =
      fun u : ℝ ↦
        Complex.exp (Complex.I * (latticeMomentum L ℓ : ℂ) * ((p * u : ℝ) : ℂ) / (κ : ℂ)) *
          dampedHatSpinor κ z (p * u) x t c from funext fun u ↦ by
      dsimp only [p]; rw [smul_eq_mul, latticeMomentum_def, rapidityStep_def]
      congr 2; push_cast; field_simp [hκ.ne', hL.ne'],
    MeasureTheory.Measure.integral_comp_mul_left
      (fun β : ℝ ↦ Complex.exp (Complex.I * (latticeMomentum L ℓ : ℂ) * (β : ℂ) / (κ : ℂ)) *
        dampedHatSpinor κ z β x t c) p,
    dampedFourierBeta_eq_macdonaldK hκ.ne' (latticeMomentum L ℓ) hz x t c,
    Complex.real_smul, abs_of_pos (inv_pos.mpr hp), Complex.ofReal_inv, one_div]

/-- Summability of the rapidity-lattice spinor series for $\kappa > 0$, $L > 0$, and
$\mathrm{Re}\, z > 0$. -/
theorem dampedHatSpinor_lattice_summable {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) {z : ℂ}
    (hz : 0 < z.re) (βtilde x t : ℝ) (c : SpinorComp) :
    Summable (fun n : ℤ ↦ dampedHatSpinor κ z (βtilde + rapidityStep κ L * (n : ℝ)) x t c) := by
  set p : ℝ := rapidityStep κ L
  have hp : 0 < p := rapidityStep_pos hκ hL
  rw [show (fun n : ℤ ↦ dampedHatSpinor κ z (βtilde + p * (n : ℝ)) x t c) =
      fun n : ℤ ↦ dampedHatSpinor κ z (p * (n : ℝ)) (x - βtilde / κ) t c from funext fun n ↦ by
    have heq : βtilde + p * (n : ℝ) - κ * x = p * (n : ℝ) - κ * (x - βtilde / κ) := by
      field_simp [hκ.ne']; ring
    have heqC : ((βtilde + p * (n : ℝ) : ℝ) : ℂ) - (κ : ℂ) * (x : ℂ) =
        ((p * (n : ℝ) : ℝ) : ℂ) - (κ : ℂ) * ((x - βtilde / κ : ℝ) : ℂ) := by exact_mod_cast heq
    cases c <;> [simp only [dampedHatSpinor_apply_R]; simp only [dampedHatSpinor_apply_L]] <;>
      rw [heq, heqC]]
  exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((dampedHatSpinor_isBigO_cocompact κ hz hp (x - βtilde / κ) t c).comp_tendsto
      Int.tendsto_coe_cofinite)

/-- Summability of the discrete-momentum Bessel mode series for $\kappa > 0$, $L > 0$, and
$\mathrm{Re}\, z > 0$. -/
theorem dampedBesselMode_summable {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) {z : ℂ} (hz : 0 < z.re)
    (βtilde x t : ℝ) (c : SpinorComp) :
    Summable (fun ℓ : ℤ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (βtilde : ℂ) / (rapidityStep κ L : ℂ)) *
        dampedBesselModeSpinor κ (latticeMomentum L ℓ) z x t c) := by
  set p : ℝ := rapidityStep κ L
  have hp : 0 < p := rapidityStep_pos hκ hL
  set g : ℝ → ℂ := fun u ↦ dampedHatSpinor κ z (p * u) x t c
  have hFg_norm : Summable (fun ℓ : ℤ ↦ ‖𝓕 g (-ℓ : ℤ)‖) := by
    refine summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) ?_
    simpa [Function.comp_def] using
      (((fourier_dampedHatSpinor_isBigO_cocompact κ hz hp.ne' x t c).comp_tendsto
        Int.tendsto_coe_cofinite).comp_tendsto (Equiv.neg ℤ).injective.tendsto_cofinite).norm_left
  have hprod_sum : Summable (fun ℓ : ℤ ↦
      Complex.exp (((-2 * Real.pi * (ℓ : ℝ) * βtilde / p : ℝ) : ℂ) * Complex.I) *
        𝓕 g (-ℓ : ℤ)) :=
    Summable.of_norm_bounded hFg_norm fun ℓ ↦ by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [show (fun ℓ : ℤ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (βtilde : ℂ) / (p : ℂ)) *
        dampedBesselModeSpinor κ (latticeMomentum L ℓ) z x t c) =
      fun ℓ : ℤ ↦ (p : ℂ) * (Complex.exp (((-2 * Real.pi * (ℓ : ℝ) * βtilde / p : ℝ) : ℂ) *
        Complex.I) * 𝓕 g (-ℓ : ℤ)) from funext fun ℓ ↦ by
    rw [show 𝓕 g (-ℓ : ℤ) = (1 / (p : ℂ)) *
        dampedBesselModeSpinor κ (latticeMomentum L ℓ) z x t c from
      fourier_dampedHatSpinor_at_neg_int hκ hL hz x t c ℓ,
      show Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (βtilde : ℂ) / (p : ℂ)) =
        Complex.exp (((-2 * Real.pi * (ℓ : ℝ) * βtilde / p : ℝ) : ℂ) * Complex.I) by
        congr 1; push_cast; ring]
    field_simp [Complex.ofReal_ne_zero.mpr hp.ne']]
  exact hprod_sum.mul_left (p : ℂ)

/-- **One-particle rapidity-lattice Poisson summation formula** (Eq. `eq:onePoisson`):
for $\kappa > 0$, $L > 0$, $p = \kappa L$, and $\mathrm{Re}\, z > 0$,
$\sum_{n \in \mathbb{Z}} \widehat f_{\widetilde\beta + pn}(x, t; z) =
\frac{1}{p} \sum_{\ell \in \mathbb{Z}} e^{-2\pi\mathrm{i}\ell\widetilde\beta / p}
\mathcal{F}_{k_\ell}(x, t; z)$ with $k_\ell = 2\pi \ell / L$. -/
theorem dampedHatSpinor_poisson_summation {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) {z : ℂ}
    (hz : 0 < z.re) (βtilde x t : ℝ) (c : SpinorComp) :
    (∑' n : ℤ, dampedHatSpinor κ z (βtilde + rapidityStep κ L * (n : ℝ)) x t c) =
      (1 / (rapidityStep κ L : ℂ)) *
        ∑' ℓ : ℤ,
          Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (βtilde : ℂ) /
            (rapidityStep κ L : ℂ)) *
          dampedBesselModeSpinor κ (latticeMomentum L ℓ) z x t c := by
  set p : ℝ := rapidityStep κ L
  have hp : 0 < p := rapidityStep_pos hκ hL
  set g : ℝ → ℂ := fun u ↦ dampedHatSpinor κ z (p * u) x t c
  have hg_cont : Continuous g := by
    dsimp only [g]
    cases c <;> [simp only [dampedHatSpinor_apply_R]; simp only [dampedHatSpinor_apply_L]] <;>
      fun_prop
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay hg_cont one_lt_two
    (dampedHatSpinor_isBigO_cocompact κ hz hp x t c)
    (fourier_dampedHatSpinor_isBigO_cocompact κ hz hp.ne' x t c) (βtilde / p)
  rw [show (∑' n : ℤ, dampedHatSpinor κ z (βtilde + p * (n : ℝ)) x t c) =
      ∑' n : ℤ, g (βtilde / p + (n : ℝ)) from tsum_congr fun n ↦ by
    dsimp only [g]; congr 1; field_simp [hp.ne'],
    hpoisson, ← Equiv.tsum_eq (Equiv.neg ℤ), ← tsum_mul_left]
  refine tsum_congr fun ℓ ↦ ?_
  rw [Equiv.neg_apply, show 𝓕 g (-ℓ : ℤ) = (1 / (p : ℂ)) *
      dampedBesselModeSpinor κ (latticeMomentum L ℓ) z x t c from
    fourier_dampedHatSpinor_at_neg_int hκ hL hz x t c ℓ, fourier_coe_apply,
    show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-ℓ : ℤ) : ℂ) *
      ((βtilde / p : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ℓ : ℂ) * (βtilde : ℂ) / (p : ℂ)) by
    congr 1; push_cast; ring]
  dsimp only [p]; ring

end Papers.arxiv_2610_29998
