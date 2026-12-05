module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenqi Jiang, Miranda Holmes-Cerfon, "A
   modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion",
   arXiv:2606.27259v1, https://arxiv.org/abs/2606.27259. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27259.WentzellComplex
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Right-Half-Plane Complex Resolvent for the Wentzell Half-Laplacian on `[0, L]`

This file constructs the explicit decaying-exponential Green's-function resolvent for
`wentzellComplexHalfLaplacian L κ βL γL hL` on
`{z : ℂ | wentzellResolventAbscissa L κ βL γL < z.re}` with uniform sectorial bound
`‖z • R(z)‖ ≤ 18`, for arbitrary `βL, γL : ℝ`, proved under standard Lean axioms
(`arXiv:2606.27259v1`).

## Main declarations

* `isResolventAt_wentzellComplex`: existence of a bounded two-sided resolvent `R` of
  `wentzellComplexHalfLaplacian` satisfying `‖z • R‖ ≤ 18` for `wentzellResolventAbscissa < z.re`.

## Source correspondence

* Section 3.5 of `main.tex` (lines 1495--1514,
  `remark:wentzell_extension_compact`).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace Papers.arxiv_2606_27259

private lemma contDiff_two_of_hasDerivAt_C {f f' f'' : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'') : ContDiff ℝ 2 f := by
  have hd : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have hd' : Differentiable ℝ f' := fun x => (hf' x).differentiableAt
  have h1 : deriv f = f' := funext fun x => (hf x).deriv
  have h2 : deriv f' = f'' := funext fun x => (hf' x).deriv
  rw [show (2 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) from rfl, contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · interval_cases m
    · simpa [iteratedDeriv_zero] using hd.continuous
    · simpa [iteratedDeriv_one, h1] using hd'.continuous
    · rwa [show iteratedDeriv 2 f = f'' by rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2]]
  · interval_cases m <;> [simpa [iteratedDeriv_zero] using hd;
      simpa [iteratedDeriv_one, h1] using hd']

private lemma hasDerivWithinAt_Icc_zero_and_one_C {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 L)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) :
    HasDerivWithinAt f (iteratedDerivWithin 1 f (Set.Icc 0 L) x) (Set.Icc 0 L) x ∧
      HasDerivWithinAt (iteratedDerivWithin 1 f (Set.Icc 0 L))
        (iteratedDerivWithin 2 f (Set.Icc 0 L) x) (Set.Icc 0 L) x :=
  ⟨by simpa [iteratedDerivWithin_zero, iteratedDerivWithin_one] using
      ((hf.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num)
        (uniqueDiffOn_Icc hL)) x hx).hasDerivWithinAt,
   by have h := ((hf.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
        (uniqueDiffOn_Icc hL)) x hx).hasDerivWithinAt
      rwa [← iteratedDerivWithin_succ] at h⟩

private def resJ1 {L : ℝ} (hL : 0 < L) (μ : ℂ) (g : C(Set.Icc (0 : ℝ) L, ℂ)) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..x, Complex.exp (μ * (t : ℂ)) * extIccC hL g t

private def resJ2 {L : ℝ} (hL : 0 < L) (μ : ℂ) (g : C(Set.Icc (0 : ℝ) L, ℂ)) (x : ℝ) : ℂ :=
  ∫ t in x..L, Complex.exp (-μ * (t : ℂ)) * extIccC hL g t

private def resUp {L : ℝ} (hL : 0 < L) (μ : ℂ) (g : C(Set.Icc (0 : ℝ) L, ℂ)) (x : ℝ) : ℂ :=
  (1 / μ) * (Complex.exp (-μ * (x : ℂ)) * resJ1 hL μ g x +
    Complex.exp (μ * (x : ℂ)) * resJ2 hL μ g x)

private def resUp' {L : ℝ} (hL : 0 < L) (μ : ℂ) (g : C(Set.Icc (0 : ℝ) L, ℂ)) (x : ℝ) : ℂ :=
  -(Complex.exp (-μ * (x : ℂ)) * resJ1 hL μ g x) +
    Complex.exp (μ * (x : ℂ)) * resJ2 hL μ g x

private lemma hasDerivAt_ofReal_exp (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
      (c * Complex.exp (c * (x : ℂ))) x := by
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  exact ((hid.const_mul c).cexp).congr_deriv (by ring)

private lemma hasDerivAt_resJ1 {L : ℝ} (hL : 0 < L) (μ : ℂ) (g : C(Set.Icc (0 : ℝ) L, ℂ))
    (x : ℝ) : HasDerivAt (resJ1 hL μ g) (Complex.exp (μ * (x : ℂ)) * extIccC hL g x) x := by
  have hc : Continuous (fun t : ℝ => Complex.exp (μ * (t : ℂ)) * extIccC hL g t) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (continuous_extIccC hL g)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma hasDerivAt_resJ2 {L : ℝ} (hL : 0 < L) (μ : ℂ) (g : C(Set.Icc (0 : ℝ) L, ℂ))
    (x : ℝ) :
    HasDerivAt (resJ2 hL μ g) (-(Complex.exp (-μ * (x : ℂ)) * extIccC hL g x)) x := by
  have hc : Continuous (fun t : ℝ => Complex.exp (-μ * (t : ℂ)) * extIccC hL g t) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (continuous_extIccC hL g)
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable x L)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma hasDerivAt_resUp {L : ℝ} (hL : 0 < L) {μ : ℂ} (hμ : μ ≠ 0)
    (g : C(Set.Icc (0 : ℝ) L, ℂ)) (x : ℝ) :
    HasDerivAt (resUp hL μ g) (resUp' hL μ g x) x := by
  have h1 := (hasDerivAt_ofReal_exp (-μ) x).mul (hasDerivAt_resJ1 hL μ g x)
  have h2 := (hasDerivAt_ofReal_exp μ x).mul (hasDerivAt_resJ2 hL μ g x)
  refine ((h1.add h2).const_mul (1 / μ)).congr_deriv ?_
  have hexp : Complex.exp (-μ * (x : ℂ)) * Complex.exp (μ * (x : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp' : Complex.exp (μ * (x : ℂ)) * Complex.exp (-μ * (x : ℂ)) = 1 := by
    rw [mul_comm]; exact hexp
  dsimp [resUp']
  calc (1 / μ) *
        (-μ * Complex.exp (-μ * (x : ℂ)) * resJ1 hL μ g x +
          Complex.exp (-μ * (x : ℂ)) * (Complex.exp (μ * (x : ℂ)) * extIccC hL g x) +
        (μ * Complex.exp (μ * (x : ℂ)) * resJ2 hL μ g x +
          Complex.exp (μ * (x : ℂ)) * -(Complex.exp (-μ * (x : ℂ)) * extIccC hL g x)))
      = (1 / μ) * (-μ * Complex.exp (-μ * (x : ℂ)) * resJ1 hL μ g x +
          (Complex.exp (-μ * (x : ℂ)) * Complex.exp (μ * (x : ℂ))) * extIccC hL g x +
          μ * Complex.exp (μ * (x : ℂ)) * resJ2 hL μ g x -
          (Complex.exp (μ * (x : ℂ)) * Complex.exp (-μ * (x : ℂ))) * extIccC hL g x) := by
        ring
    _ = (1 / μ) * (μ * (-(Complex.exp (-μ * (x : ℂ)) * resJ1 hL μ g x) +
          Complex.exp (μ * (x : ℂ)) * resJ2 hL μ g x)) := by
        rw [hexp, hexp']; ring
    _ = -(Complex.exp (-μ * (x : ℂ)) * resJ1 hL μ g x) +
          Complex.exp (μ * (x : ℂ)) * resJ2 hL μ g x := by field_simp [hμ]

private lemma hasDerivAt_resUp' {L : ℝ} (hL : 0 < L) {μ z : ℂ} (hμsq : μ ^ 2 = 2 * z)
    (g : C(Set.Icc (0 : ℝ) L, ℂ)) (x : ℝ) :
    HasDerivAt (resUp' hL μ g) (2 * z * resUp hL μ g x - 2 * extIccC hL g x) x := by
  have h1 := ((hasDerivAt_ofReal_exp (-μ) x).mul (hasDerivAt_resJ1 hL μ g x)).neg
  have h2 := (hasDerivAt_ofReal_exp μ x).mul (hasDerivAt_resJ2 hL μ g x)
  refine (h1.add h2).congr_deriv ?_
  have hexp : Complex.exp (-μ * (x : ℂ)) * Complex.exp (μ * (x : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp' : Complex.exp (μ * (x : ℂ)) * Complex.exp (-μ * (x : ℂ)) = 1 := by
    rw [mul_comm]; exact hexp
  by_cases hμ : μ = 0
  · subst hμ
    have hz0 : z = 0 := by
      have : (0 : ℂ) = 2 * z := by simpa using hμsq
      exact (mul_eq_zero.mp this.symm).resolve_left (by norm_num)
    subst hz0; simp [resUp]; ring
  · dsimp [resUp]
    calc -(-μ * Complex.exp (-μ * (x : ℂ)) * resJ1 hL μ g x +
          Complex.exp (-μ * (x : ℂ)) * (Complex.exp (μ * (x : ℂ)) * extIccC hL g x)) +
        (μ * Complex.exp (μ * (x : ℂ)) * resJ2 hL μ g x +
          Complex.exp (μ * (x : ℂ)) * -(Complex.exp (-μ * (x : ℂ)) * extIccC hL g x))
        = μ ^ 2 * ((1 / μ) * (Complex.exp (-μ * (x : ℂ)) * resJ1 hL μ g x +
            Complex.exp (μ * (x : ℂ)) * resJ2 hL μ g x)) -
          ((Complex.exp (-μ * (x : ℂ)) * Complex.exp (μ * (x : ℂ))) +
            (Complex.exp (μ * (x : ℂ)) * Complex.exp (-μ * (x : ℂ)))) * extIccC hL g x := by
          field_simp [hμ]; ring
      _ = _ := by rw [hμsq, hexp, hexp']; ring

private lemma norm_exp_resJ1_le {L : ℝ} (hL : 0 < L) {μ : ℂ} (hμre : 0 < μ.re)
    (g : C(Set.Icc (0 : ℝ) L, ℂ)) {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (-μ * (x : ℂ)) * resJ1 hL μ g x‖ ≤ ‖g‖ / μ.re := by
  have hint : Complex.exp (-μ * (x : ℂ)) * resJ1 hL μ g x =
      ∫ t in (0 : ℝ)..x, Complex.exp (-μ * ((x - t : ℝ) : ℂ)) * extIccC hL g t := by
    rw [resJ1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hint]
  have hbd : ∀ t ∈ Set.Icc 0 x,
      ‖Complex.exp (-μ * ((x - t : ℝ) : ℂ)) * extIccC hL g t‖ ≤
        ‖g‖ * Real.exp (μ.re * t - μ.re * x) := fun t _ => by
    rw [norm_mul, Complex.norm_exp]
    have hre : (-μ * ((x - t : ℝ) : ℂ)).re = μ.re * t - μ.re * x := by
      simp [Complex.mul_re]; ring
    rw [hre, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact norm_extIccC_le hL g t
  have hcont : Continuous (fun t => ‖g‖ * Real.exp (μ.re * t - μ.re * x)) :=
    continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub continuous_const))
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le hx
    (Filter.Eventually.of_forall fun t ht => hbd t ⟨ht.1.le, ht.2⟩)
    (hcont.intervalIntegrable (μ := volume) 0 x)
  have hderiv : ∀ t, HasDerivAt (fun s => (‖g‖ / μ.re) * Real.exp (μ.re * s - μ.re * x))
      (‖g‖ * Real.exp (μ.re * t - μ.re * x)) t := fun t => by
    have hd := (((hasDerivAt_id' t).const_mul μ.re).sub_const (μ.re * x)).exp.const_mul
      (‖g‖ / μ.re)
    refine hd.congr_deriv ?_
    field_simp [hμre.ne']
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable (μ := volume) 0 x)
  rw [hval] at hint_le
  simp only [mul_zero, zero_sub, sub_self, Real.exp_zero, mul_one] at hint_le
  have hnn : 0 ≤ (‖g‖ / μ.re) * Real.exp (-(μ.re * x)) :=
    mul_nonneg (div_nonneg (norm_nonneg _) hμre.le) (Real.exp_pos _).le
  linarith

private lemma norm_exp_resJ2_le {L : ℝ} (hL : 0 < L) {μ : ℂ} (hμre : 0 < μ.re)
    (g : C(Set.Icc (0 : ℝ) L, ℂ)) {x : ℝ} (hx : x ≤ L) :
    ‖Complex.exp (μ * (x : ℂ)) * resJ2 hL μ g x‖ ≤ ‖g‖ / μ.re := by
  have hint : Complex.exp (μ * (x : ℂ)) * resJ2 hL μ g x =
      ∫ t in x..L, Complex.exp (-μ * ((t - x : ℝ) : ℂ)) * extIccC hL g t := by
    rw [resJ2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hint]
  have hbd : ∀ t ∈ Set.Icc x L,
      ‖Complex.exp (-μ * ((t - x : ℝ) : ℂ)) * extIccC hL g t‖ ≤
        ‖g‖ * Real.exp (μ.re * x - μ.re * t) := fun t _ => by
    rw [norm_mul, Complex.norm_exp]
    have hre : (-μ * ((t - x : ℝ) : ℂ)).re = μ.re * x - μ.re * t := by
      simp [Complex.mul_re]; ring
    rw [hre, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact norm_extIccC_le hL g t
  have hcont : Continuous (fun t => ‖g‖ * Real.exp (μ.re * x - μ.re * t)) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.sub (continuous_const.mul continuous_id)))
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le hx
    (Filter.Eventually.of_forall fun t ht => hbd t ⟨ht.1.le, ht.2⟩)
    (hcont.intervalIntegrable (μ := volume) x L)
  have hderiv : ∀ t, HasDerivAt (fun s => -(‖g‖ / μ.re) * Real.exp (μ.re * x - μ.re * s))
      (‖g‖ * Real.exp (μ.re * x - μ.re * t)) t := fun t => by
    have hd := ((((hasDerivAt_id' t).const_mul μ.re).const_sub (μ.re * x)).exp).const_mul
      (-(‖g‖ / μ.re))
    refine hd.congr_deriv ?_
    field_simp [hμre.ne']
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable (μ := volume) x L)
  rw [hval] at hint_le
  simp only [sub_self, Real.exp_zero, mul_one] at hint_le
  have hnn : 0 ≤ (‖g‖ / μ.re) * Real.exp (μ.re * x - μ.re * L) :=
    mul_nonneg (div_nonneg (norm_nonneg _) hμre.le) (Real.exp_pos _).le
  linarith

private lemma norm_resUp_le {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : 0 < z.re)
    (g : C(Set.Icc (0 : ℝ) L, ℂ)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) :
    ‖resUp hL (cMu z) g x‖ ≤ (2 / ‖z‖) * ‖g‖ := by
  have hμre := cMu_re_pos hz
  have h1 := norm_exp_resJ1_le hL hμre g hx.1
  have h2 := norm_exp_resJ2_le hL hμre g hx.2
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hz (Complex.re_le_norm z)
  have hprod : ‖z‖ < ‖cMu z‖ * (cMu z).re := cMu_re_mul_norm_ge hz
  calc ‖resUp hL (cMu z) g x‖
      = (1 / ‖cMu z‖) * ‖Complex.exp (-cMu z * (x : ℂ)) * resJ1 hL (cMu z) g x +
          Complex.exp (cMu z * (x : ℂ)) * resJ2 hL (cMu z) g x‖ := by
        dsimp [resUp]; rw [norm_mul, norm_div, norm_one]
    _ ≤ (1 / ‖cMu z‖) * (‖g‖ / (cMu z).re + ‖g‖ / (cMu z).re) := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = 2 * ‖g‖ / (‖cMu z‖ * (cMu z).re) := by ring
    _ ≤ 2 * ‖g‖ / ‖z‖ := by gcongr
    _ = (2 / ‖z‖) * ‖g‖ := by ring

private lemma norm_resUp_endpoints_le {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : 0 < z.re)
    (g : C(Set.Icc (0 : ℝ) L, ℂ)) :
    ‖resUp hL (cMu z) g 0‖ ≤ (1 / ‖z‖) * ‖g‖ ∧
      ‖resUp hL (cMu z) g L‖ ≤ (1 / ‖z‖) * ‖g‖ := by
  have hμre := cMu_re_pos hz
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hz (Complex.re_le_norm z)
  have hprod : ‖z‖ < ‖cMu z‖ * (cMu z).re := cMu_re_mul_norm_ge hz
  refine ⟨?_, ?_⟩
  · have hj1 : resJ1 hL (cMu z) g 0 = 0 := intervalIntegral.integral_same
    calc ‖resUp hL (cMu z) g 0‖
        = (1 / ‖cMu z‖) * ‖Complex.exp (cMu z * ((0 : ℝ) : ℂ)) * resJ2 hL (cMu z) g 0‖ := by
          dsimp [resUp]; rw [hj1, mul_zero, zero_add, norm_mul, norm_div, norm_one]
      _ ≤ (1 / ‖cMu z‖) * (‖g‖ / (cMu z).re) := by
          gcongr; exact norm_exp_resJ2_le hL hμre g hL.le
      _ = ‖g‖ / (‖cMu z‖ * (cMu z).re) := by ring
      _ ≤ (1 / ‖z‖) * ‖g‖ := by rw [one_div_mul_eq_div]; gcongr
  · have hj2 : resJ2 hL (cMu z) g L = 0 := intervalIntegral.integral_same
    calc ‖resUp hL (cMu z) g L‖
        = (1 / ‖cMu z‖) * ‖Complex.exp (-cMu z * (L : ℂ)) * resJ1 hL (cMu z) g L‖ := by
          dsimp [resUp]; rw [hj2, mul_zero, add_zero, norm_mul, norm_div, norm_one]
      _ ≤ (1 / ‖cMu z‖) * (‖g‖ / (cMu z).re) := by
          gcongr; exact norm_exp_resJ1_le hL hμre g hL.le
      _ = ‖g‖ / (‖cMu z‖ * (cMu z).re) := by ring
      _ ≤ (1 / ‖z‖) * ‖g‖ := by rw [one_div_mul_eq_div]; gcongr

private def resCoeffA (L κ : ℝ) (z : ℂ) : ℂ :=
  ((cMu z - 2 * (κ : ℂ) * z) / (cMu z + 2 * (κ : ℂ) * z)) * Complex.exp (-cMu z * (L : ℂ))

private def resCoeffB (L βL γL : ℝ) (z : ℂ) : ℂ :=
  -((z - (βL : ℂ) * cMu z + (γL : ℂ)) / (z + (βL : ℂ) * cMu z + (γL : ℂ))) *
    Complex.exp (-cMu z * (L : ℂ))

private def resRhs0 {L : ℝ} (hL : 0 < L) (κ : ℝ) (z : ℂ) (g : C(Set.Icc (0 : ℝ) L, ℂ)) : ℂ :=
  ((cMu z - 2 * (κ : ℂ) * z) * resUp hL (cMu z) g 0 +
    2 * (κ : ℂ) * g ⟨0, Set.left_mem_Icc.mpr hL.le⟩) / (cMu z + 2 * (κ : ℂ) * z)

private def resRhsL {L : ℝ} (hL : 0 < L) (βL γL : ℝ) (z : ℂ)
    (g : C(Set.Icc (0 : ℝ) L, ℂ)) : ℂ :=
  -((z - (βL : ℂ) * cMu z + (γL : ℂ)) * resUp hL (cMu z) g L -
    g ⟨L, Set.right_mem_Icc.mpr hL.le⟩) / (z + (βL : ℂ) * cMu z + (γL : ℂ))

private def resC0 {L : ℝ} (hL : 0 < L) (κ βL γL : ℝ) (z : ℂ)
    (g : C(Set.Icc (0 : ℝ) L, ℂ)) : ℂ :=
  (resRhs0 hL κ z g + resCoeffA L κ z * resRhsL hL βL γL z g) /
    (1 - resCoeffA L κ z * resCoeffB L βL γL z)

private def resCL {L : ℝ} (hL : 0 < L) (κ βL γL : ℝ) (z : ℂ)
    (g : C(Set.Icc (0 : ℝ) L, ℂ)) : ℂ :=
  resCoeffB L βL γL z * resC0 hL κ βL γL z g + resRhsL hL βL γL z g

private def resFunC {L : ℝ} (hL : 0 < L) (κ βL γL : ℝ) (z : ℂ)
    (g : C(Set.Icc (0 : ℝ) L, ℂ)) (x : ℝ) : ℂ :=
  resUp hL (cMu z) g x +
    resC0 hL κ βL γL z g * Complex.exp (-cMu z * (x : ℂ)) +
    resCL hL κ βL γL z g * Complex.exp (-cMu z * ((L - x : ℝ) : ℂ))

private def resFunC' {L : ℝ} (hL : 0 < L) (κ βL γL : ℝ) (z : ℂ)
    (g : C(Set.Icc (0 : ℝ) L, ℂ)) (x : ℝ) : ℂ :=
  resUp' hL (cMu z) g x -
    cMu z * resC0 hL κ βL γL z g * Complex.exp (-cMu z * (x : ℂ)) +
    cMu z * resCL hL κ βL γL z g * Complex.exp (-cMu z * ((L - x : ℝ) : ℂ))

private lemma resCoeffs_bounds {L κ βL γL : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) {z : ℂ}
    (hz : wentzellResolventAbscissa L κ βL γL < z.re) (g : C(Set.Icc (0 : ℝ) L, ℂ)) :
    ‖resCoeffA L κ z‖ ≤ 1 / 8 ∧ ‖resCoeffB L βL γL z‖ ≤ 3 / 8 ∧
      1 / 2 ≤ ‖1 - resCoeffA L κ z * resCoeffB L βL γL z‖ ∧
      ‖resC0 hL κ βL γL z g‖ ≤ (8 / ‖z‖) * ‖g‖ ∧
      ‖resCL hL κ βL γL z g‖ ≤ (8 / ‖z‖) * ‖g‖ := by
  have hzre : 0 < z.re :=
    lt_of_lt_of_le (by linarith [wentzellResolventAbscissa_ge_32 L κ βL γL]) hz.le
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hzre (Complex.re_le_norm z)
  have hδ : ‖Complex.exp (-cMu z * (L : ℂ))‖ ≤ 1 / 8 := cMu_exp_neg_le hL hz
  have hsub := cMu_sub_le_add hκ hzre
  have hd0 := cMu_denom0_ne_zero hκ hz
  have hratioA : ‖(cMu z - 2 * (κ : ℂ) * z) / (cMu z + 2 * (κ : ℂ) * z)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hd0)]; exact hsub
  have ha : ‖resCoeffA L κ z‖ ≤ 1 / 8 := by
    dsimp [resCoeffA]; rw [norm_mul]
    exact (mul_le_mul hratioA hδ (norm_nonneg _) zero_le_one).trans (by norm_num)
  obtain ⟨hDL, hNL⟩ := cMu_wentzell_coeff_bounds hz
  have hDLne : 0 < ‖z + (βL : ℂ) * cMu z + (γL : ℂ)‖ := by linarith
  have hratioB :
      ‖-((z - (βL : ℂ) * cMu z + (γL : ℂ)) / (z + (βL : ℂ) * cMu z + (γL : ℂ)))‖ ≤ 3 := by
    rw [norm_neg, norm_div, div_le_iff₀ hDLne]; linarith
  have hb : ‖resCoeffB L βL γL z‖ ≤ 3 / 8 := by
    dsimp [resCoeffB]; rw [norm_mul]
    exact (mul_le_mul hratioB hδ (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hab : ‖resCoeffA L κ z * resCoeffB L βL γL z‖ ≤ 1 / 2 := by
    rw [norm_mul]; exact (mul_le_mul ha hb (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hdet : 1 / 2 ≤ ‖1 - resCoeffA L κ z * resCoeffB L βL γL z‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (resCoeffA L κ z * resCoeffB L βL γL z)
    rw [norm_one] at hrev; linarith
  obtain ⟨hup0, hupL⟩ := norm_resUp_endpoints_le hL hzre g
  have hr0 : ‖resRhs0 hL κ z g‖ ≤ (3 / ‖z‖) * ‖g‖ := by
    dsimp [resRhs0]
    rw [add_div, mul_div_right_comm]
    have ht1 : ‖(cMu z - 2 * (κ : ℂ) * z) / (cMu z + 2 * (κ : ℂ) * z) * resUp hL (cMu z) g 0‖ ≤
        (1 / ‖z‖) * ‖g‖ := by
      rw [norm_mul]
      exact (mul_le_mul hratioA hup0 (norm_nonneg _) zero_le_one).trans (by ring_nf; rfl)
    have ht2 : ‖2 * (κ : ℂ) * g ⟨0, Set.left_mem_Icc.mpr hL.le⟩ /
        (cMu z + 2 * (κ : ℂ) * z)‖ ≤ (2 / ‖z‖) * ‖g‖ := by
      rcases eq_or_lt_of_le hκ with rfl | hκpos
      · simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_div, norm_zero]
        positivity
      · have hden := cMu_denom0_lower hκpos hz
        rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hκpos.le, div_le_iff₀ (norm_pos_iff.mpr hd0)]
        calc 2 * κ * ‖g ⟨0, _⟩‖
            ≤ 2 * κ * ‖g‖ := by gcongr; exact g.norm_coe_le_norm _
          _ = (2 / ‖z‖ * ‖g‖) * (κ * ‖z‖) := by field_simp [hzpos.ne']
          _ ≤ (2 / ‖z‖ * ‖g‖) * ‖cMu z + 2 * (κ : ℂ) * z‖ := by gcongr
    calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ (1 / ‖z‖) * ‖g‖ + (2 / ‖z‖) * ‖g‖ := add_le_add ht1 ht2
      _ = (3 / ‖z‖) * ‖g‖ := by ring
  have hrL : ‖resRhsL hL βL γL z g‖ ≤ (5 / ‖z‖) * ‖g‖ := by
    dsimp [resRhsL]
    rw [norm_div, norm_neg, div_le_iff₀ hDLne]
    have hnum : ‖(z - (βL : ℂ) * cMu z + (γL : ℂ)) * resUp hL (cMu z) g L -
        g ⟨L, Set.right_mem_Icc.mpr hL.le⟩‖ ≤ (5 / 2 : ℝ) * ‖g‖ := by
      have h1 : ‖(z - (βL : ℂ) * cMu z + (γL : ℂ)) * resUp hL (cMu z) g L‖ ≤
          (3 / 2 : ℝ) * ‖g‖ := by
        rw [norm_mul]
        calc ‖z - (βL : ℂ) * cMu z + (γL : ℂ)‖ * ‖resUp hL (cMu z) g L‖
            ≤ ((3 / 2 : ℝ) * ‖z‖) * ((1 / ‖z‖) * ‖g‖) :=
              mul_le_mul hNL hupL (norm_nonneg _) (by positivity)
          _ = (3 / 2 : ℝ) * ‖g‖ := by field_simp [hzpos.ne']
      calc ‖_ - _‖ ≤ _ + _ := norm_sub_le _ _
        _ ≤ (3 / 2 : ℝ) * ‖g‖ + ‖g‖ := add_le_add h1 (g.norm_coe_le_norm _)
        _ = (5 / 2 : ℝ) * ‖g‖ := by ring
    calc ‖_ - _‖ ≤ (5 / 2 : ℝ) * ‖g‖ := hnum
      _ = (5 / ‖z‖) * ‖g‖ * ((1 / 2 : ℝ) * ‖z‖) := by field_simp [hzpos.ne']
      _ ≤ (5 / ‖z‖) * ‖g‖ * ‖z + (βL : ℂ) * cMu z + (γL : ℂ)‖ := by gcongr
  have hc0 : ‖resC0 hL κ βL γL z g‖ ≤ (8 / ‖z‖) * ‖g‖ := by
    dsimp [resC0]
    rw [norm_div, div_le_iff₀ (by linarith)]
    have hnum : ‖resRhs0 hL κ z g + resCoeffA L κ z * resRhsL hL βL γL z g‖ ≤
        (4 / ‖z‖) * ‖g‖ := by
      calc ‖_ + _‖ ≤ ‖resRhs0 hL κ z g‖ + ‖resCoeffA L κ z‖ * ‖resRhsL hL βL γL z g‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ (3 / ‖z‖) * ‖g‖ + (1 / 8) * ((5 / ‖z‖) * ‖g‖) :=
            add_le_add hr0 (mul_le_mul ha hrL (norm_nonneg _) (by norm_num))
        _ = (29 / 8 : ℝ) * ((1 / ‖z‖) * ‖g‖) := by ring
        _ ≤ 4 * ((1 / ‖z‖) * ‖g‖) := by
            have : 0 ≤ (1 / ‖z‖) * ‖g‖ := by positivity
            gcongr; norm_num
        _ = (4 / ‖z‖) * ‖g‖ := by ring
    calc ‖_ + _‖ ≤ (4 / ‖z‖) * ‖g‖ := hnum
      _ = (8 / ‖z‖) * ‖g‖ * (1 / 2) := by ring
      _ ≤ (8 / ‖z‖) * ‖g‖ * ‖1 - resCoeffA L κ z * resCoeffB L βL γL z‖ := by gcongr
  have hcL : ‖resCL hL κ βL γL z g‖ ≤ (8 / ‖z‖) * ‖g‖ := by
    dsimp [resCL]
    calc ‖resCoeffB L βL γL z * resC0 hL κ βL γL z g + resRhsL hL βL γL z g‖
        ≤ ‖resCoeffB L βL γL z‖ * ‖resC0 hL κ βL γL z g‖ + ‖resRhsL hL βL γL z g‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ (3 / 8) * ((8 / ‖z‖) * ‖g‖) + (5 / ‖z‖) * ‖g‖ :=
          add_le_add (mul_le_mul hb hc0 (norm_nonneg _) (by norm_num)) hrL
      _ = (8 / ‖z‖) * ‖g‖ := by ring
  exact ⟨ha, hb, hdet, hc0, hcL⟩

private lemma resFunC_hasDerivAt {L : ℝ} (hL : 0 < L) {κ βL γL : ℝ} {z : ℂ}
    (g : C(Set.Icc (0 : ℝ) L, ℂ)) (x : ℝ) :
    HasDerivAt (resFunC hL κ βL γL z g) (resFunC' hL κ βL γL z g x) x := by
  have h1 := hasDerivAt_resUp hL (cMu_ne_zero z) g x
  have h2 := (hasDerivAt_ofReal_exp (-cMu z) x).const_mul (resC0 hL κ βL γL z g)
  have h3 : HasDerivAt (fun t : ℝ => resCL hL κ βL γL z g *
        Complex.exp (-cMu z * ((L - t : ℝ) : ℂ)))
      (cMu z * resCL hL κ βL γL z g * Complex.exp (-cMu z * ((L - x : ℝ) : ℂ))) x := by
    have hsub : HasDerivAt (fun t : ℝ => ((L - t : ℝ) : ℂ)) (-1 : ℂ) x :=
      by simpa using ((hasDerivAt_id x).const_sub L).ofReal_comp
    exact (((hsub.const_mul (-cMu z)).cexp).const_mul (resCL hL κ βL γL z g)).congr_deriv
      (by ring)
  exact ((h1.add h2).add h3).congr_deriv (by dsimp [resFunC']; ring)

private lemma resFunC'_hasDerivAt {L : ℝ} (hL : 0 < L) {κ βL γL : ℝ} {z : ℂ} (hz : 0 < z.re)
    (g : C(Set.Icc (0 : ℝ) L, ℂ)) (x : ℝ) :
    HasDerivAt (resFunC' hL κ βL γL z g)
      (2 * z * resFunC hL κ βL γL z g x - 2 * extIccC hL g x) x := by
  have hμsq := cMu_sq hz
  have h1 := hasDerivAt_resUp' hL hμsq g x
  have h2 := (hasDerivAt_ofReal_exp (-cMu z) x).const_mul (cMu z * resC0 hL κ βL γL z g)
  have h3 : HasDerivAt (fun t : ℝ => cMu z * resCL hL κ βL γL z g *
        Complex.exp (-cMu z * ((L - t : ℝ) : ℂ)))
      (cMu z ^ 2 * resCL hL κ βL γL z g * Complex.exp (-cMu z * ((L - x : ℝ) : ℂ))) x := by
    have hsub : HasDerivAt (fun t : ℝ => ((L - t : ℝ) : ℂ)) (-1 : ℂ) x :=
      by simpa using ((hasDerivAt_id x).const_sub L).ofReal_comp
    exact (((hsub.const_mul (-cMu z)).cexp).const_mul (cMu z * resCL hL κ βL γL z g)).congr_deriv
      (by ring)
  refine ((h1.sub h2).add h3).congr_deriv ?_
  dsimp [resFunC]
  calc 2 * z * resUp hL (cMu z) g x - 2 * extIccC hL g x -
        cMu z * resC0 hL κ βL γL z g * (-cMu z * Complex.exp (-cMu z * (x : ℂ))) +
        cMu z ^ 2 * resCL hL κ βL γL z g * Complex.exp (-cMu z * ((L - x : ℝ) : ℂ))
      = 2 * z * resUp hL (cMu z) g x - 2 * extIccC hL g x +
        cMu z ^ 2 * resC0 hL κ βL γL z g * Complex.exp (-cMu z * (x : ℂ)) +
        cMu z ^ 2 * resCL hL κ βL γL z g * Complex.exp (-cMu z * ((L - x : ℝ) : ℂ)) := by ring
    _ = _ := by rw [hμsq]; ring

private lemma resFunC_contDiff {L : ℝ} (hL : 0 < L) {κ βL γL : ℝ} {z : ℂ} (hz : 0 < z.re)
    (g : C(Set.Icc (0 : ℝ) L, ℂ)) : ContDiff ℝ 2 (resFunC hL κ βL γL z g) :=
  contDiff_two_of_hasDerivAt_C (resFunC_hasDerivAt hL g) (resFunC'_hasDerivAt hL hz g)
    ((continuous_const.mul (continuous_iff_continuousAt.mpr fun x =>
      (resFunC_hasDerivAt hL g x).continuousAt)).sub
      (continuous_const.mul (continuous_extIccC hL g)))

private def resCMC {L : ℝ} (hL : 0 < L) (κ βL γL : ℝ) {z : ℂ} (hz : 0 < z.re)
    (g : C(Set.Icc (0 : ℝ) L, ℂ)) : C(Set.Icc (0 : ℝ) L, ℂ) :=
  ⟨fun x => resFunC hL κ βL γL z g x.1,
    (resFunC_contDiff hL hz g).continuous.comp continuous_subtype_val⟩

private lemma resFunC_add {L : ℝ} (hL : 0 < L) (κ βL γL : ℝ) (z : ℂ)
    (g₁ g₂ : C(Set.Icc (0 : ℝ) L, ℂ)) (x : ℝ) :
    resFunC hL κ βL γL z (g₁ + g₂) x =
      resFunC hL κ βL γL z g₁ x + resFunC hL κ βL γL z g₂ x := by
  have hj1 : resJ1 hL (cMu z) (g₁ + g₂) = fun y =>
      resJ1 hL (cMu z) g₁ y + resJ1 hL (cMu z) g₂ y := by
    ext y
    have hi (g : C(Set.Icc (0 : ℝ) L, ℂ)) :
        IntervalIntegrable (fun t => Complex.exp (cMu z * (t : ℂ)) * extIccC hL g t)
          volume 0 y :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (continuous_extIccC hL g)).intervalIntegrable 0 y
    simp only [resJ1, extIccC_add, Pi.add_apply, mul_add]
    exact intervalIntegral.integral_add (hi g₁) (hi g₂)
  have hj2 : resJ2 hL (cMu z) (g₁ + g₂) = fun y =>
      resJ2 hL (cMu z) g₁ y + resJ2 hL (cMu z) g₂ y := by
    ext y
    have hi (g : C(Set.Icc (0 : ℝ) L, ℂ)) :
        IntervalIntegrable (fun t => Complex.exp (-cMu z * (t : ℂ)) * extIccC hL g t)
          volume y L :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (continuous_extIccC hL g)).intervalIntegrable y L
    simp only [resJ2, extIccC_add, Pi.add_apply, mul_add]
    exact intervalIntegral.integral_add (hi g₁) (hi g₂)
  have hup (y : ℝ) : resUp hL (cMu z) (g₁ + g₂) y =
      resUp hL (cMu z) g₁ y + resUp hL (cMu z) g₂ y := by
    dsimp [resUp]; rw [hj1, hj2]; dsimp; ring
  have hr0 : resRhs0 hL κ z (g₁ + g₂) = resRhs0 hL κ z g₁ + resRhs0 hL κ z g₂ := by
    simp only [resRhs0, hup, ContinuousMap.add_apply]; ring
  have hrL : resRhsL hL βL γL z (g₁ + g₂) = resRhsL hL βL γL z g₁ + resRhsL hL βL γL z g₂ := by
    simp only [resRhsL, hup, ContinuousMap.add_apply]; ring
  have hc0 : resC0 hL κ βL γL z (g₁ + g₂) = resC0 hL κ βL γL z g₁ + resC0 hL κ βL γL z g₂ := by
    dsimp [resC0]; rw [hr0, hrL]; ring
  have hcL : resCL hL κ βL γL z (g₁ + g₂) = resCL hL κ βL γL z g₁ + resCL hL κ βL γL z g₂ := by
    dsimp [resCL]; rw [hc0, hrL]; ring
  dsimp [resFunC]; rw [hup x, hc0, hcL]; ring

private lemma resFunC_smul {L : ℝ} (hL : 0 < L) (κ βL γL : ℝ) (z c : ℂ)
    (g : C(Set.Icc (0 : ℝ) L, ℂ)) (x : ℝ) :
    resFunC hL κ βL γL z (c • g) x = c * resFunC hL κ βL γL z g x := by
  have hj1 (y : ℝ) : resJ1 hL (cMu z) (c • g) y = c * resJ1 hL (cMu z) g y := by
    simp only [resJ1, extIccC_smul]
    rw [show (fun t : ℝ => Complex.exp (cMu z * (t : ℂ)) * (c * extIccC hL g t)) =
      fun t : ℝ => c • (Complex.exp (cMu z * (t : ℂ)) * extIccC hL g t) from
      funext fun _ => by simp [smul_eq_mul]; ring]
    exact intervalIntegral.integral_smul c _
  have hj2 (y : ℝ) : resJ2 hL (cMu z) (c • g) y = c * resJ2 hL (cMu z) g y := by
    simp only [resJ2, extIccC_smul]
    rw [show (fun t : ℝ => Complex.exp (-cMu z * (t : ℂ)) * (c * extIccC hL g t)) =
      fun t : ℝ => c • (Complex.exp (-cMu z * (t : ℂ)) * extIccC hL g t) from
      funext fun _ => by simp [smul_eq_mul]; ring]
    exact intervalIntegral.integral_smul c _
  have hup (y : ℝ) : resUp hL (cMu z) (c • g) y = c * resUp hL (cMu z) g y := by
    dsimp [resUp]; rw [hj1 y, hj2 y]; ring
  have hr0 : resRhs0 hL κ z (c • g) = c * resRhs0 hL κ z g := by
    simp only [resRhs0, hup, ContinuousMap.smul_apply, smul_eq_mul]; ring
  have hrL : resRhsL hL βL γL z (c • g) = c * resRhsL hL βL γL z g := by
    simp only [resRhsL, hup, ContinuousMap.smul_apply, smul_eq_mul]; ring
  have hc0 : resC0 hL κ βL γL z (c • g) = c * resC0 hL κ βL γL z g := by
    dsimp [resC0]; rw [hr0, hrL]; ring
  have hcL : resCL hL κ βL γL z (c • g) = c * resCL hL κ βL γL z g := by
    dsimp [resCL]; rw [hc0, hrL]; ring
  dsimp [resFunC]; rw [hup x, hc0, hcL]; ring

private lemma resCMC_mem_domain {L : ℝ} (hL : 0 < L) (κ βL γL : ℝ) (hκ : 0 ≤ κ) {z : ℂ}
    (hz : wentzellResolventAbscissa L κ βL γL < z.re) (g : C(Set.Icc (0 : ℝ) L, ℂ)) :
    resCMC hL κ βL γL
        (lt_of_lt_of_le (by linarith [wentzellResolventAbscissa_ge_32 L κ βL γL]) hz.le)
        g ∈ (wentzellComplexHalfLaplacian L κ βL γL hL).domain := by
  have hzre : 0 < z.re :=
    lt_of_lt_of_le (by linarith [wentzellResolventAbscissa_ge_32 L κ βL γL]) hz.le
  have hs := uniqueDiffOn_Icc hL
  have h0m := Set.left_mem_Icc.mpr hL.le; have hLm := Set.right_mem_Icc.mpr hL.le
  have hcd := resFunC_contDiff hL (κ := κ) (βL := βL) (γL := γL) hzre g
  have d1 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) :
      iteratedDerivWithin 1 (resFunC hL κ βL γL z g) (Set.Icc 0 L) x =
        resFunC' hL κ βL γL z g x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hs (hcd.contDiffAt.of_le one_le_two) hx,
      iteratedDeriv_one, (resFunC_hasDerivAt hL g x).deriv]
  have d2 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) :
      iteratedDerivWithin 2 (resFunC hL κ βL γL z g) (Set.Icc 0 L) x =
        2 * z * resFunC hL κ βL γL z g x - 2 * extIccC hL g x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hs hcd.contDiffAt hx, iteratedDeriv_succ,
      iteratedDeriv_one, show deriv (resFunC hL κ βL γL z g) = resFunC' hL κ βL γL z g from
        funext fun y => (resFunC_hasDerivAt hL g y).deriv,
      (resFunC'_hasDerivAt hL hzre g x).deriv]
  obtain ⟨_, _, hdet, _, _⟩ := resCoeffs_bounds hL hκ hz g
  have hdet0 : 1 - resCoeffA L κ z * resCoeffB L βL γL z ≠ 0 :=
    norm_pos_iff.mp (by linarith)
  have hd0 := cMu_denom0_ne_zero hκ hz
  obtain ⟨hDL, _⟩ := cMu_wentzell_coeff_bounds hz
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hzre (Complex.re_le_norm z)
  have hDL0 : z + (βL : ℂ) * cMu z + (γL : ℂ) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hDL)
  have hsys0 : resC0 hL κ βL γL z g - resCoeffA L κ z * resCL hL κ βL γL z g =
      resRhs0 hL κ z g := by
    dsimp [resCL, resC0]; field_simp [hdet0]; ring
  have hsysL : resCL hL κ βL γL z g - resCoeffB L βL γL z * resC0 hL κ βL γL z g =
      resRhsL hL βL γL z g := by dsimp [resCL]; ring
  refine mem_wentzellComplex_of_contDiffOn (fun x hx => by rw [extIccC_apply hL _ hx]; rfl)
    hcd.contDiffOn ?_ ?_
  · rw [d1 h0m, d2 h0m, extIccC_apply hL g h0m]
    have hj1 : resJ1 hL (cMu z) g 0 = 0 := intervalIntegral.integral_same
    have hup0' : resUp' hL (cMu z) g 0 = cMu z * resUp hL (cMu z) g 0 := by
      dsimp [resUp, resUp']; rw [hj1]; simp [field, cMu_ne_zero z]
    have hA_mul : (cMu z + 2 * (κ : ℂ) * z) * resCoeffA L κ z =
        (cMu z - 2 * (κ : ℂ) * z) * Complex.exp (-cMu z * (L : ℂ)) := by
      dsimp [resCoeffA]; rw [mul_left_comm, ← mul_assoc, div_mul_cancel₀ _ hd0]
    have hr0_mul : (cMu z + 2 * (κ : ℂ) * z) * resRhs0 hL κ z g =
        (cMu z - 2 * (κ : ℂ) * z) * resUp hL (cMu z) g 0 + 2 * (κ : ℂ) * g ⟨0, h0m⟩ := by
      dsimp [resRhs0]; exact mul_div_cancel₀ _ hd0
    have h0eq : resFunC' hL κ βL γL z g 0 -
        (κ : ℂ) * (2 * z * resFunC hL κ βL γL z g 0 - 2 * g ⟨0, h0m⟩) = 0 := by
      calc resFunC' hL κ βL γL z g 0 -
            (κ : ℂ) * (2 * z * resFunC hL κ βL γL z g 0 - 2 * g ⟨0, h0m⟩)
          = -((cMu z + 2 * (κ : ℂ) * z) * resC0 hL κ βL γL z g -
              ((cMu z + 2 * (κ : ℂ) * z) * resCoeffA L κ z) * resCL hL κ βL γL z g -
              (cMu z + 2 * (κ : ℂ) * z) * resRhs0 hL κ z g) := by
            dsimp [resFunC, resFunC']
            rw [hup0', hA_mul, hr0_mul]
            simp only [mul_zero, sub_zero, Complex.exp_zero, mul_one]
            ring
        _ = -((cMu z + 2 * (κ : ℂ) * z) *
              ((resC0 hL κ βL γL z g - resCoeffA L κ z * resCL hL κ βL γL z g) -
                resRhs0 hL κ z g)) := by ring
        _ = 0 := by rw [hsys0, sub_self, mul_zero, neg_zero]
    exact sub_eq_zero.mp h0eq
  · rw [d1 hLm, d2 hLm, extIccC_apply hL g hLm]
    have hj2 : resJ2 hL (cMu z) g L = 0 := intervalIntegral.integral_same
    have hupL' : resUp' hL (cMu z) g L = -cMu z * resUp hL (cMu z) g L := by
      dsimp [resUp, resUp']; rw [hj2]; simp [field, cMu_ne_zero z]
    have hB_mul : (z + (βL : ℂ) * cMu z + (γL : ℂ)) * resCoeffB L βL γL z =
        -(z - (βL : ℂ) * cMu z + (γL : ℂ)) * Complex.exp (-cMu z * (L : ℂ)) := by
      dsimp [resCoeffB]
      rw [mul_left_comm, ← mul_assoc, neg_mul, div_mul_cancel₀ _ hDL0]
    have hrL_mul : (z + (βL : ℂ) * cMu z + (γL : ℂ)) * resRhsL hL βL γL z g =
        -((z - (βL : ℂ) * cMu z + (γL : ℂ)) * resUp hL (cMu z) g L - g ⟨L, hLm⟩) := by
      dsimp [resRhsL]; exact mul_div_cancel₀ _ hDL0
    calc (1 / 2 : ℂ) * (2 * z * resFunC hL κ βL γL z g L - 2 * g ⟨L, hLm⟩) +
          (βL : ℂ) * resFunC' hL κ βL γL z g L + (γL : ℂ) * resFunC hL κ βL γL z g L
        = (z + (βL : ℂ) * cMu z + (γL : ℂ)) * resCL hL κ βL γL z g -
            ((z + (βL : ℂ) * cMu z + (γL : ℂ)) * resCoeffB L βL γL z) * resC0 hL κ βL γL z g -
            (z + (βL : ℂ) * cMu z + (γL : ℂ)) * resRhsL hL βL γL z g := by
          dsimp [resFunC, resFunC']
          rw [hupL', hB_mul, hrL_mul]
          simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
          ring
      _ = (z + (βL : ℂ) * cMu z + (γL : ℂ)) *
            ((resCL hL κ βL γL z g - resCoeffB L βL γL z * resC0 hL κ βL γL z g) -
              resRhsL hL βL γL z g) := by ring
      _ = 0 := by rw [hsysL, sub_self, mul_zero]

private lemma resCMC_rightInv {L : ℝ} (hL : 0 < L) (κ βL γL : ℝ) (hκ : 0 ≤ κ) {z : ℂ}
    (hz : wentzellResolventAbscissa L κ βL γL < z.re) (g : C(Set.Icc (0 : ℝ) L, ℂ)) :
    z • resCMC hL κ βL γL
        (lt_of_lt_of_le (by linarith [wentzellResolventAbscissa_ge_32 L κ βL γL]) hz.le) g -
        wentzellComplexHalfLaplacian L κ βL γL hL
          ⟨_, resCMC_mem_domain hL κ βL γL hκ hz g⟩ = g := by
  have hzre : 0 < z.re :=
    lt_of_lt_of_le (by linarith [wentzellResolventAbscissa_ge_32 L κ βL γL]) hz.le
  have hs := uniqueDiffOn_Icc hL
  have hcd := resFunC_contDiff hL (κ := κ) (βL := βL) (γL := γL) hzre g
  ext x
  have heq : Set.EqOn (extIccC hL (resCMC hL κ βL γL hzre g))
      (resFunC hL κ βL γL z g) (Set.Icc 0 L) := fun y hy => by rw [extIccC_apply hL _ hy]; rfl
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
    wentzellComplexHalfLaplacian_apply]
  rw [iteratedDerivWithin_congr heq x.2, iteratedDerivWithin_eq_iteratedDeriv hs hcd.contDiffAt x.2,
    iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (resFunC hL κ βL γL z g) = resFunC' hL κ βL γL z g from
      funext fun y => (resFunC_hasDerivAt hL g y).deriv,
    (resFunC'_hasDerivAt hL hzre g x.1).deriv]
  change z * resFunC hL κ βL γL z g x.1 -
    (1 / 2 : ℂ) * (2 * z * resFunC hL κ βL γL z g x.1 - 2 * extIccC hL g x.1) = g x
  rw [extIccC_apply hL g x.2]; ring

private lemma resFunC_norm_le {L : ℝ} (hL : 0 < L) (κ βL γL : ℝ) (hκ : 0 ≤ κ) {z : ℂ}
    (hz : wentzellResolventAbscissa L κ βL γL < z.re) (g : C(Set.Icc (0 : ℝ) L, ℂ)) :
    ‖z‖ * ‖resCMC hL κ βL γL
      (lt_of_lt_of_le (by linarith [wentzellResolventAbscissa_ge_32 L κ βL γL]) hz.le) g‖ ≤
      18 * ‖g‖ := by
  have hzre : 0 < z.re :=
    lt_of_lt_of_le (by linarith [wentzellResolventAbscissa_ge_32 L κ βL γL]) hz.le
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hzre (Complex.re_le_norm z)
  obtain ⟨_, _, _, hc0, hcL⟩ := resCoeffs_bounds hL hκ hz g
  have hμre := cMu_re_pos hzre
  have hnorm : ‖resCMC hL κ βL γL hzre g‖ ≤ (18 / ‖z‖) * ‖g‖ := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    change ‖resFunC hL κ βL γL z g x.1‖ ≤ (18 / ‖z‖) * ‖g‖
    have hexp0 : ‖Complex.exp (-cMu z * (x.1 : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre : (-cMu z * (x.1 : ℂ)).re = -(cMu z).re * x.1 := by simp [Complex.mul_re]
      rw [hre]; exact Real.exp_le_one_iff.mpr (by nlinarith [x.2.1])
    have hexpL : ‖Complex.exp (-cMu z * ((L - x.1 : ℝ) : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre : (-cMu z * ((L - x.1 : ℝ) : ℂ)).re = -(cMu z).re * (L - x.1) := by
        simp [Complex.mul_re]
      rw [hre]; exact Real.exp_le_one_iff.mpr (by nlinarith [x.2.2])
    have hup := norm_resUp_le hL hzre g x.2
    dsimp [resFunC]
    calc ‖_ + _ + _‖ ≤ ‖resUp hL (cMu z) g x.1‖ +
          ‖resC0 hL κ βL γL z g‖ * ‖Complex.exp (-cMu z * (x.1 : ℂ))‖ +
          ‖resCL hL κ βL γL z g‖ * ‖Complex.exp (-cMu z * ((L - x.1 : ℝ) : ℂ))‖ := by
          exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
            (by rw [norm_mul, norm_mul])
      _ ≤ (2 / ‖z‖) * ‖g‖ + (8 / ‖z‖) * ‖g‖ * 1 + (8 / ‖z‖) * ‖g‖ * 1 := by gcongr
      _ = (18 / ‖z‖) * ‖g‖ := by ring
  calc ‖z‖ * ‖resCMC hL κ βL γL hzre g‖ ≤ ‖z‖ * ((18 / ‖z‖) * ‖g‖) := by gcongr
    _ = 18 * ‖g‖ := by field_simp [hzpos.ne']

private lemma isConst_of_hasDerivWithinAt_zero_C {L : ℝ} (hL : 0 < L) {h : ℝ → ℂ}
    (hh : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivWithinAt h 0 (Set.Icc 0 L) x)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) : h x = h 0 := by
  have hmvt := (convex_Icc (0 : ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun y hy => hh y hy) (fun _ _ => by rw [norm_zero]) (Set.left_mem_Icc.mpr hL.le) hx
  rw [zero_mul] at hmvt
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hmvt (norm_nonneg _)))

private lemma wentzellComplex_inj {L κ βL γL : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) {z : ℂ}
    (hz : wentzellResolventAbscissa L κ βL γL < z.re)
    (d : (wentzellComplexHalfLaplacian L κ βL γL hL).domain)
    (hdiff : z • d.1 - wentzellComplexHalfLaplacian L κ βL γL hL d = 0) : d.1 = 0 := by
  have hzre : 0 < z.re :=
    lt_of_lt_of_le (by linarith [wentzellResolventAbscissa_ge_32 L κ βL γL]) hz.le
  let D := extIccC hL d.1
  let D' := iteratedDerivWithin 1 D (Set.Icc 0 L)
  let D'' := iteratedDerivWithin 2 D (Set.Icc 0 L)
  have hd_mem := (mem_wentzellComplexHalfLaplacian_domain_iff L κ βL γL hL d.1).mp d.2
  have hd_ode : ∀ x ∈ Set.Icc (0 : ℝ) L, D'' x = 2 * z * D x := fun x hx => by
    have hev := congrArg (fun f : C(Set.Icc (0 : ℝ) L, ℂ) => f ⟨x, hx⟩) hdiff
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      wentzellComplexHalfLaplacian_apply, ContinuousMap.zero_apply] at hev
    rw [← extIccC_apply hL d.1 hx] at hev
    change z * D x - (1 / 2 : ℂ) * D'' x = 0 at hev
    linear_combination -2 * hev
  have hd_deriv (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) :=
    hasDerivWithinAt_Icc_zero_and_one_C hL hd_mem.1 hx
  let μ := cMu z
  have hμsq : μ ^ 2 = 2 * z := cMu_sq hzre
  have hμne : μ ≠ 0 := cMu_ne_zero z
  let h₁ : ℝ → ℂ := fun t => Complex.exp (-μ * (t : ℂ)) * (μ * D t + D' t)
  let h₂ : ℝ → ℂ := fun t => Complex.exp (μ * (t : ℂ)) * (μ * D t - D' t)
  have hh₁ : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivWithinAt h₁ 0 (Set.Icc 0 L) x := fun x hx => by
    have he := (hasDerivAt_ofReal_exp (-μ) x).hasDerivWithinAt (s := Set.Icc 0 L)
    have hl := ((hd_deriv x hx).1.const_mul μ).add (hd_deriv x hx).2
    refine (he.mul hl).congr_deriv ?_
    change (-μ * Complex.exp (-μ * (x : ℂ))) * (μ * D x + D' x) +
      Complex.exp (-μ * (x : ℂ)) * (μ * D' x + D'' x) = 0
    rw [hd_ode x hx]
    calc (-μ * Complex.exp (-μ * (x : ℂ))) * (μ * D x + D' x) +
          Complex.exp (-μ * (x : ℂ)) * (μ * D' x + 2 * z * D x)
        = Complex.exp (-μ * (x : ℂ)) * ((2 * z - μ ^ 2) * D x) := by ring
      _ = 0 := by rw [hμsq, sub_self, zero_mul, mul_zero]
  have hh₂ : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivWithinAt h₂ 0 (Set.Icc 0 L) x := fun x hx => by
    have he := (hasDerivAt_ofReal_exp μ x).hasDerivWithinAt (s := Set.Icc 0 L)
    have hl := ((hd_deriv x hx).1.const_mul μ).sub (hd_deriv x hx).2
    refine (he.mul hl).congr_deriv ?_
    change (μ * Complex.exp (μ * (x : ℂ))) * (μ * D x - D' x) +
      Complex.exp (μ * (x : ℂ)) * (μ * D' x - D'' x) = 0
    rw [hd_ode x hx]
    calc (μ * Complex.exp (μ * (x : ℂ))) * (μ * D x - D' x) +
          Complex.exp (μ * (x : ℂ)) * (μ * D' x - 2 * z * D x)
        = Complex.exp (μ * (x : ℂ)) * ((μ ^ 2 - 2 * z) * D x) := by ring
      _ = 0 := by rw [hμsq, sub_self, zero_mul, mul_zero]
  have h₁_const (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) : h₁ x = h₁ 0 :=
    isConst_of_hasDerivWithinAt_zero_C hL hh₁ hx
  have h₂_const (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) : h₂ x = h₂ L := by
    rw [isConst_of_hasDerivWithinAt_zero_C hL hh₂ hx,
      (isConst_of_hasDerivWithinAt_zero_C hL hh₂ (Set.right_mem_Icc.mpr hL.le)).symm]
  let d₀ := h₂ L / (2 * μ)
  let dL := h₁ 0 * Complex.exp (μ * (L : ℂ)) / (2 * μ)
  have hD_form (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) :
      D x = d₀ * Complex.exp (-μ * (x : ℂ)) + dL * Complex.exp (-μ * ((L - x : ℝ) : ℂ)) ∧
      D' x = -μ * d₀ * Complex.exp (-μ * (x : ℂ)) +
        μ * dL * Complex.exp (-μ * ((L - x : ℝ) : ℂ)) := by
    have hLexp : Complex.exp (μ * (L : ℂ)) * Complex.exp (-μ * ((L - x : ℝ) : ℂ)) =
        Complex.exp (μ * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he1 : Complex.exp (-μ * (x : ℂ)) * Complex.exp (μ * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -μ * (x : ℂ) + μ * (x : ℂ) = 0 by ring, Complex.exp_zero]
    have he2 : Complex.exp (μ * (x : ℂ)) * Complex.exp (-μ * (x : ℂ)) = 1 := by
      rw [mul_comm, he1]
    have e1 : μ * D x + D' x = h₁ 0 * Complex.exp (μ * (x : ℂ)) := by
      calc μ * D x + D' x
          = (Complex.exp (-μ * (x : ℂ)) * Complex.exp (μ * (x : ℂ))) * (μ * D x + D' x) := by
            rw [he1, one_mul]
        _ = h₁ x * Complex.exp (μ * (x : ℂ)) := by dsimp only [h₁]; ring
        _ = h₁ 0 * Complex.exp (μ * (x : ℂ)) := by rw [h₁_const x hx]
    have e2 : μ * D x - D' x = h₂ L * Complex.exp (-μ * (x : ℂ)) := by
      calc μ * D x - D' x
          = (Complex.exp (μ * (x : ℂ)) * Complex.exp (-μ * (x : ℂ))) * (μ * D x - D' x) := by
            rw [he2, one_mul]
        _ = h₂ x * Complex.exp (-μ * (x : ℂ)) := by dsimp only [h₂]; ring
        _ = h₂ L * Complex.exp (-μ * (x : ℂ)) := by rw [h₂_const x hx]
    have hμ_div : μ / (2 * μ) = 1 / 2 := by
      calc μ / (2 * μ) = (1 * μ) / (2 * μ) := by rw [one_mul]
        _ = 1 / 2 := mul_div_mul_right 1 2 hμne
    refine ⟨?_, ?_⟩
    · have hsum : 2 * μ * D x = h₁ 0 * Complex.exp (μ * (x : ℂ)) +
          h₂ L * Complex.exp (-μ * (x : ℂ)) := by linear_combination e1 + e2
      have hdiv : (2 * μ * D x) / (2 * μ) = D x :=
        mul_div_cancel_left₀ (D x) (mul_ne_zero two_ne_zero hμne)
      rw [← hdiv, hsum]
      dsimp only [d₀, dL]
      calc (h₁ 0 * Complex.exp (μ * (x : ℂ)) + h₂ L * Complex.exp (-μ * (x : ℂ))) / (2 * μ)
          = (h₂ L / (2 * μ)) * Complex.exp (-μ * (x : ℂ)) +
              (h₁ 0 * (Complex.exp (μ * (L : ℂ)) * Complex.exp (-μ * ((L - x : ℝ) : ℂ)))) /
                (2 * μ) := by rw [hLexp]; ring
        _ = _ := by ring
    · have hdsub : 2 * D' x = h₁ 0 * Complex.exp (μ * (x : ℂ)) -
          h₂ L * Complex.exp (-μ * (x : ℂ)) := by linear_combination e1 - e2
      have ht1 : -μ * d₀ * Complex.exp (-μ * (x : ℂ)) =
          -(1 / 2 : ℂ) * (h₂ L * Complex.exp (-μ * (x : ℂ))) := by
        calc -μ * (h₂ L / (2 * μ)) * Complex.exp (-μ * (x : ℂ))
            = -(μ / (2 * μ)) * (h₂ L * Complex.exp (-μ * (x : ℂ))) := by ring
          _ = -(1 / 2 : ℂ) * (h₂ L * Complex.exp (-μ * (x : ℂ))) := by rw [hμ_div]
      have ht2 : μ * dL * Complex.exp (-μ * ((L - x : ℝ) : ℂ)) =
          (1 / 2 : ℂ) * (h₁ 0 * Complex.exp (μ * (x : ℂ))) := by
        calc μ * (h₁ 0 * Complex.exp (μ * (L : ℂ)) / (2 * μ)) *
              Complex.exp (-μ * ((L - x : ℝ) : ℂ))
            = (μ / (2 * μ)) * (h₁ 0 *
                (Complex.exp (μ * (L : ℂ)) * Complex.exp (-μ * ((L - x : ℝ) : ℂ)))) := by ring
          _ = (1 / 2 : ℂ) * (h₁ 0 * Complex.exp (μ * (x : ℂ))) := by rw [hμ_div, hLexp]
      rw [ht1, ht2]
      linear_combination hdsub / 2
  have h0m := Set.left_mem_Icc.mpr hL.le; have hLm := Set.right_mem_Icc.mpr hL.le
  have hbc0 : D' 0 = (κ : ℂ) * (2 * z * D 0) := by
    have h := hd_mem.2.1
    change D' 0 = (κ : ℂ) * D'' 0 at h
    rw [hd_ode 0 h0m] at h; exact h
  have hbcL : (1 / 2 : ℂ) * (2 * z * D L) + (βL : ℂ) * D' L + (γL : ℂ) * D L = 0 := by
    have h := hd_mem.2.2
    change (1 / 2 : ℂ) * D'' L + (βL : ℂ) * D' L + (γL : ℂ) * d.1 ⟨L, hLm⟩ = 0 at h
    change (1 / 2 : ℂ) * (2 * z * D L) + (βL : ℂ) * D' L + (γL : ℂ) * D L = 0
    rw [hd_ode L hLm, ← extIccC_apply hL d.1 hLm] at h; exact h
  obtain ⟨_, _, hdet, _, _⟩ := resCoeffs_bounds hL hκ hz (0 : C(Set.Icc (0 : ℝ) L, ℂ))
  have hdet0 : 1 - resCoeffA L κ z * resCoeffB L βL γL z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd0_ne := cMu_denom0_ne_zero hκ hz
  obtain ⟨hDL, _⟩ := cMu_wentzell_coeff_bounds hz
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hzre (Complex.re_le_norm z)
  have hDL0 : z + (βL : ℂ) * μ + (γL : ℂ) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hDL)
  have hA_mul : (μ + 2 * (κ : ℂ) * z) * resCoeffA L κ z =
      (μ - 2 * (κ : ℂ) * z) * Complex.exp (-μ * (L : ℂ)) := by
    dsimp [resCoeffA, μ]; rw [mul_left_comm, ← mul_assoc, div_mul_cancel₀ _ hd0_ne]
  have hB_mul : (z + (βL : ℂ) * μ + (γL : ℂ)) * resCoeffB L βL γL z =
      -(z - (βL : ℂ) * μ + (γL : ℂ)) * Complex.exp (-μ * (L : ℂ)) := by
    dsimp [resCoeffB, μ]
    rw [mul_left_comm, ← mul_assoc, neg_mul, div_mul_cancel₀ _ hDL0]
  have heqA : d₀ - resCoeffA L κ z * dL = 0 := by
    obtain ⟨hD0, hD'0⟩ := hD_form 0 h0m
    rw [hD0, hD'0] at hbc0
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.exp_zero, mul_one] at hbc0
    have hmul : (μ + 2 * (κ : ℂ) * z) * (d₀ - resCoeffA L κ z * dL) = 0 := by
      calc (μ + 2 * (κ : ℂ) * z) * (d₀ - resCoeffA L κ z * dL)
          = (μ + 2 * (κ : ℂ) * z) * d₀ - ((μ + 2 * (κ : ℂ) * z) * resCoeffA L κ z) * dL := by
            ring
        _ = (μ + 2 * (κ : ℂ) * z) * d₀ -
            ((μ - 2 * (κ : ℂ) * z) * Complex.exp (-μ * (L : ℂ))) * dL := by rw [hA_mul]
        _ = 0 := by linear_combination -hbc0
    exact (mul_eq_zero.mp hmul).resolve_left hd0_ne
  have heqB : dL - resCoeffB L βL γL z * d₀ = 0 := by
    obtain ⟨hDLv, hD'Lv⟩ := hD_form L hLm
    rw [hDLv, hD'Lv] at hbcL
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hbcL
    have hmul : (z + (βL : ℂ) * μ + (γL : ℂ)) * (dL - resCoeffB L βL γL z * d₀) = 0 := by
      calc (z + (βL : ℂ) * μ + (γL : ℂ)) * (dL - resCoeffB L βL γL z * d₀)
          = (z + (βL : ℂ) * μ + (γL : ℂ)) * dL -
            ((z + (βL : ℂ) * μ + (γL : ℂ)) * resCoeffB L βL γL z) * d₀ := by ring
        _ = (z + (βL : ℂ) * μ + (γL : ℂ)) * dL +
            (z - (βL : ℂ) * μ + (γL : ℂ)) * Complex.exp (-μ * (L : ℂ)) * d₀ := by
            rw [hB_mul]; ring
        _ = 0 := by linear_combination hbcL
    exact (mul_eq_zero.mp hmul).resolve_left hDL0
  have hd0_zero : d₀ = 0 := by
    have hprod : (1 - resCoeffA L κ z * resCoeffB L βL γL z) * d₀ = 0 := by
      linear_combination heqA + resCoeffA L κ z * heqB
    exact (mul_eq_zero.mp hprod).resolve_left hdet0
  have hdL_zero : dL = 0 := by linear_combination heqB + resCoeffB L βL γL z * hd0_zero
  ext x
  rw [← extIccC_apply hL d.1 x.2]
  change D x.1 = 0
  rw [(hD_form x.1 x.2).1, hd0_zero, hdL_zero]
  simp

/-- Existence of a bounded complex resolvent for `wentzellComplexHalfLaplacian` with
`‖z • R‖ ≤ 18` on the right half-plane `wentzellResolventAbscissa L κ βL γL < z.re`. -/
theorem isResolventAt_wentzellComplex {L κ βL γL : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ)
    {z : ℂ} (hz : wentzellResolventAbscissa L κ βL γL < z.re) :
    ∃ R : C(Set.Icc (0 : ℝ) L, ℂ) →L[ℂ] C(Set.Icc (0 : ℝ) L, ℂ),
      LinearPMap.IsResolventAt (wentzellComplexHalfLaplacian L κ βL γL hL) z R ∧
      ‖z • R‖ ≤ 18 := by
  have hzre : 0 < z.re :=
    lt_of_lt_of_le (by linarith [wentzellResolventAbscissa_ge_32 L κ βL γL]) hz.le
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hzre (Complex.re_le_norm z)
  let Lmap : C(Set.Icc (0 : ℝ) L, ℂ) →ₗ[ℂ] C(Set.Icc (0 : ℝ) L, ℂ) :=
    { toFun := resCMC hL κ βL γL hzre
      map_add' := fun g₁ g₂ => by ext x; exact resFunC_add hL κ βL γL z g₁ g₂ x.1
      map_smul' := fun c g => by ext x; exact resFunC_smul hL κ βL γL z c g x.1 }
  let R : C(Set.Icc (0 : ℝ) L, ℂ) →L[ℂ] C(Set.Icc (0 : ℝ) L, ℂ) :=
    LinearMap.mkContinuous Lmap (18 / ‖z‖) fun g => by
      have hbd := resFunC_norm_le hL κ βL γL hκ hz g
      calc ‖Lmap g‖ = ‖resCMC hL κ βL γL hzre g‖ := rfl
        _ ≤ 18 * ‖g‖ / ‖z‖ := (le_div_iff₀' hzpos).mpr hbd
        _ = (18 / ‖z‖) * ‖g‖ := by ring
  have hmem (g : C(Set.Icc (0 : ℝ) L, ℂ)) :
      R g ∈ (wentzellComplexHalfLaplacian L κ βL γL hL).domain :=
    resCMC_mem_domain hL κ βL γL hκ hz g
  have hright (g : C(Set.Icc (0 : ℝ) L, ℂ)) :
      z • R g - wentzellComplexHalfLaplacian L κ βL γL hL ⟨R g, hmem g⟩ = g :=
    resCMC_rightInv hL κ βL γL hκ hz g
  refine ⟨R, ⟨hmem, hright, fun d => ?_⟩, ?_⟩
  · let y : C(Set.Icc (0 : ℝ) L, ℂ) :=
      z • d.1 - wentzellComplexHalfLaplacian L κ βL γL hL d
    let diff : (wentzellComplexHalfLaplacian L κ βL γL hL).domain :=
      ⟨R y, hmem y⟩ - d
    have hdiff : z • diff.1 - wentzellComplexHalfLaplacian L κ βL γL hL diff = 0 := by
      have hr := hright y
      have hmap := (wentzellComplexHalfLaplacian L κ βL γL hL).map_sub ⟨R y, hmem y⟩ d
      change z • (R y - d.1) - _ = 0
      rw [hmap, smul_sub]
      calc (z • R y - z • d.1) -
            (wentzellComplexHalfLaplacian L κ βL γL hL ⟨R y, hmem y⟩ -
              wentzellComplexHalfLaplacian L κ βL γL hL d)
          = (z • R y - wentzellComplexHalfLaplacian L κ βL γL hL ⟨R y, hmem y⟩) - y := by
            dsimp only [y]; abel
        _ = 0 := by rw [hr, sub_self]
    exact sub_eq_zero.mp (wentzellComplex_inj hL hκ hz diff hdiff)
  · rw [norm_smul]
    calc ‖z‖ * ‖R‖ ≤ ‖z‖ * (18 / ‖z‖) := by
          gcongr; exact LinearMap.mkContinuous_norm_le _ (by positivity) _
      _ = 18 := by field_simp [hzpos.ne']

end Papers.arxiv_2606_27259

end
