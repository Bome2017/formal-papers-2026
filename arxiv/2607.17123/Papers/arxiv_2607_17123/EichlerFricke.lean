module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, "A Modular Form Proof of
   the Irrationality of $ζ\left(3\right)$", arXiv:2607.17123, https://arxiv.org/abs/2607.17123.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.ModularForms.LFunction
public import Mathlib.NumberTheory.ModularForms.QExpansion

import PaperLib.Analysis.Complex.IsolatedSingularity
import PaperLib.NumberTheory.ModularForms.EisensteinLFunction
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import TauCeti.NumberTheory.ModularForms.LFunction.Basic

/-!
# Eichler Integrals, Completed L-Functions, and the Fricke Relation

This module formalizes Proposition 2 (`\label{prop: h formula in terms of d}`) of
Pang Ern Thang's *A Modular Form Proof of the Irrationality of $\zeta(3)$*, together with the
associated completed Mellin L-function `mellinLambda` and uncompleted L-function `eichlerL`,
their entire continuations, functional equation, central vanishing, Dirichlet series
identification, and bridge to Mathlib's `ModularForm.L`.

## Main definitions

* `Papers.«arxiv-2607.17123».frickeInv`: the Fricke involution `τ ↦ -1 / (N * τ)` on `ℍ`.
* `Papers.«arxiv-2607.17123».imagUpper`: the pure imaginary embedding `y ↦ i * y` into `ℍ`.
* `Papers.«arxiv-2607.17123».fourierSeriesF`: Fourier series `F(τ) = ∑_{n ≥ 1} a_n q^n`.
* `Papers.«arxiv-2607.17123».eichlerSeries`: Eichler series
  `f(τ) = ∑_{n ≥ 1} (a_n / n^(k-1)) q^n`.
* `Papers.«arxiv-2607.17123».mellinLambda`: completed Mellin L-function `Λ(F, s)`.
* `Papers.«arxiv-2607.17123».eichlerL`: analytic L-function `L(F, s)` defined everywhere via
  `mellinLambda`.
* `Papers.«arxiv-2607.17123».eichlerH`: polynomial-corrected Eichler integral `h(τ)`.
* `Papers.«arxiv-2607.17123».eichlerD`: central term `D` (zero for odd `k`, `L(F, k/2)` term
  for even `k`).

## Main results

* `Papers.«arxiv-2607.17123».differentiable_mellinLambda` and
  `Papers.«arxiv-2607.17123».differentiable_eichlerL`: entireness of `Λ(F, s)` and `L(F, s)`.
* `Papers.«arxiv-2607.17123».mellinLambda_functional_equation`: `Λ(F, s) = ε Λ(F, k - s)`.
* `Papers.«arxiv-2607.17123».eichlerL_half_eq_zero_of_even_neg_one`: `L(F, k/2) = 0` when `k` is
  even and `ε = -1`.
* `Papers.«arxiv-2607.17123».eichlerL_eq_LSeries`: `eichlerL a N s = LSeries a s` in the domain
  of absolute convergence with `0 < s.re`.
* `Papers.«arxiv-2607.17123».eichlerFricke_relation`: the Fricke transformation law for
  `eichlerH` and `eichlerD`.
* `Papers.«arxiv-2607.17123».eichlerL_eq_modularForm_L`: identification with `ModularForm.L` for
  modular forms vanishing at `∞` and `0`.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Real Topology UpperHalfPlane

namespace Papers.arxiv_2607_17123

/-! ### 1. Definitions and Basic API -/

/-- The Fricke involution `τ ↦ -1 / (N * τ)` on the upper half-plane (for `1 ≤ N`). -/
def frickeInv (N : ℕ) (τ : ℍ) : ℍ :=
  UpperHalfPlane.ofComplex (-1 / ((N : ℂ) * τ))

theorem frickeInv_def (N : ℕ) :
    frickeInv N = fun τ : ℍ ↦ UpperHalfPlane.ofComplex (-1 / ((N : ℂ) * τ)) := (rfl)

theorem frickeInv_apply (N : ℕ) (τ : ℍ) :
    frickeInv N τ = UpperHalfPlane.ofComplex (-1 / ((N : ℂ) * τ)) := (rfl)

private lemma im_frickeInv_pos {N : ℕ} (hN : 1 ≤ N) (τ : ℍ) :
    0 < (-1 / ((N : ℂ) * τ)).im := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hnsτ : Complex.normSq (τ : ℂ) ≠ 0 := (Complex.normSq_pos.mpr τ.ne_zero).ne'
  have him : (-1 / ((N : ℂ) * τ)).im =
      ((N : ℝ) * τ.im) / Complex.normSq ((N : ℂ) * τ) := by
    simp only [neg_div, Complex.neg_im, Complex.div_im, Complex.one_im, Complex.one_re,
      Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, zero_div, Complex.normSq_mul, Complex.normSq_natCast]
    field_simp [hN0, hnsτ]
    simp only [zero_mul, add_zero, zero_sub, neg_neg]
    rfl
  rw [him]
  have hns : 0 < Complex.normSq ((N : ℂ) * τ) :=
    Complex.normSq_pos.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) τ.ne_zero)
  positivity

theorem coe_frickeInv {N : ℕ} (hN : 1 ≤ N) (τ : ℍ) :
    (frickeInv N τ : ℂ) = -1 / ((N : ℂ) * τ) := by
  rw [frickeInv_apply, UpperHalfPlane.ofComplex_apply_of_im_pos (im_frickeInv_pos hN τ),
    UpperHalfPlane.coe_mk]

/-- The pure imaginary upper half-plane point `i * y` (for `0 < y`). -/
def imagUpper (y : ℝ) : ℍ :=
  UpperHalfPlane.ofComplex (Complex.I * y)

theorem imagUpper_def :
    imagUpper = fun y : ℝ ↦ UpperHalfPlane.ofComplex (Complex.I * y) := (rfl)

theorem imagUpper_apply (y : ℝ) :
    imagUpper y = UpperHalfPlane.ofComplex (Complex.I * y) := (rfl)

theorem coe_imagUpper {y : ℝ} (hy : 0 < y) :
    (imagUpper y : ℂ) = Complex.I * y := by
  have him : 0 < (Complex.I * y).im := by simp [hy]
  rw [imagUpper_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him, UpperHalfPlane.coe_mk]

theorem frickeInv_imagUpper {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : 0 < y) :
    frickeInv N (imagUpper y) = imagUpper (1 / (N * y)) := by
  apply UpperHalfPlane.ext
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [coe_frickeInv hN, coe_imagUpper hy, coe_imagUpper (by positivity)]
  push_cast
  field_simp [hN0, hy0]
  simp [Complex.I_sq]

/-- Fourier series `F(τ) = ∑_{n=1}^∞ a_n q^n` with `q = exp (2πiτ)`. -/
def fourierSeriesF (a : ℕ → ℂ) (τ : ℍ) : ℂ :=
  ∑' n : ℕ+, a n * Function.Periodic.qParam 1 τ ^ (n : ℕ)

theorem fourierSeriesF_def :
    fourierSeriesF = fun (a : ℕ → ℂ) (τ : ℍ) ↦
      ∑' n : ℕ+, a n * Function.Periodic.qParam 1 τ ^ (n : ℕ) := (rfl)

@[simp]
theorem fourierSeriesF_apply (a : ℕ → ℂ) (τ : ℍ) :
    fourierSeriesF a τ = ∑' n : ℕ+, a n * Function.Periodic.qParam 1 τ ^ (n : ℕ) := (rfl)

/-- Eichler integral series `f(τ) = ∑_{n=1}^∞ (a_n / n^(k-1)) q^n` with `q = exp (2πiτ)`. -/
def eichlerSeries (a : ℕ → ℂ) (k : ℕ) (τ : ℍ) : ℂ :=
  ∑' n : ℕ+, (a n / (n : ℂ) ^ (k - 1)) * Function.Periodic.qParam 1 τ ^ (n : ℕ)

theorem eichlerSeries_def :
    eichlerSeries = fun (a : ℕ → ℂ) (k : ℕ) (τ : ℍ) ↦
      ∑' n : ℕ+, (a n / (n : ℂ) ^ (k - 1)) * Function.Periodic.qParam 1 τ ^ (n : ℕ) := (rfl)

@[simp]
theorem eichlerSeries_apply (a : ℕ → ℂ) (k : ℕ) (τ : ℍ) :
    eichlerSeries a k τ =
      ∑' n : ℕ+, (a n / (n : ℂ) ^ (k - 1)) * Function.Periodic.qParam 1 τ ^ (n : ℕ) := (rfl)

theorem eichlerSeries_one (a : ℕ → ℂ) (τ : ℍ) :
    eichlerSeries a 1 τ = fourierSeriesF a τ := by
  simp [eichlerSeries_apply, fourierSeriesF_apply]

/-- Completed Mellin L-function `Λ(F, s) = N^(s/2) ∫₀^∞ F(iy) y^(s-1) dy`. -/
def mellinLambda (a : ℕ → ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (s / 2) *
    ∫ y in Set.Ioi (0 : ℝ), fourierSeriesF a (imagUpper y) * (y : ℂ) ^ (s - 1)

theorem mellinLambda_def :
    mellinLambda = fun (a : ℕ → ℂ) (N : ℕ) (s : ℂ) ↦ (N : ℂ) ^ (s / 2) *
      ∫ y in Set.Ioi (0 : ℝ), fourierSeriesF a (imagUpper y) * (y : ℂ) ^ (s - 1) := (rfl)

theorem mellinLambda_apply (a : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    mellinLambda a N s = (N : ℂ) ^ (s / 2) *
      ∫ y in Set.Ioi (0 : ℝ), fourierSeriesF a (imagUpper y) * (y : ℂ) ^ (s - 1) := (rfl)

/-- Analytic L-function `L(F, s) = N^(-s/2) (2π)^s Γ(s)⁻¹ Λ(F, s)`. -/
def eichlerL (a : ℕ → ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (-s / 2) * (2 * Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ * mellinLambda a N s

theorem eichlerL_def :
    eichlerL = fun (a : ℕ → ℂ) (N : ℕ) (s : ℂ) ↦
      (N : ℂ) ^ (-s / 2) * (2 * Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ *
        mellinLambda a N s := (rfl)

theorem eichlerL_apply (a : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    eichlerL a N s =
      (N : ℂ) ^ (-s / 2) * (2 * Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ *
        mellinLambda a N s := (rfl)

/-- Polynomial-corrected Eichler integral `h(τ)` of Proposition 2. -/
def eichlerH (a : ℕ → ℂ) (k N : ℕ) (τ : ℍ) : ℂ :=
  eichlerSeries a k τ -
    ∑ r ∈ Finset.range ((k - 1) / 2),
      (eichlerL a N (k - r - 1) / (r.factorial : ℂ)) * (2 * Real.pi * Complex.I * (τ : ℂ)) ^ r

theorem eichlerH_def :
    eichlerH = fun (a : ℕ → ℂ) (k N : ℕ) (τ : ℍ) ↦ eichlerSeries a k τ -
      ∑ r ∈ Finset.range ((k - 1) / 2),
        (eichlerL a N (k - r - 1) / (r.factorial : ℂ)) *
          (2 * Real.pi * Complex.I * (τ : ℂ)) ^ r := (rfl)

theorem eichlerH_apply (a : ℕ → ℂ) (k N : ℕ) (τ : ℍ) :
    eichlerH a k N τ = eichlerSeries a k τ -
      ∑ r ∈ Finset.range ((k - 1) / 2),
        (eichlerL a N (k - r - 1) / (r.factorial : ℂ)) *
          (2 * Real.pi * Complex.I * (τ : ℂ)) ^ r := (rfl)

/-- Central correction term `D` of Proposition 2 (`0` for odd `k`, central `L(F, k/2)` term for
even `k`). -/
def eichlerD (a : ℕ → ℂ) (k N : ℕ) (τ : ℍ) : ℂ :=
  if k % 2 = 0 then
    (eichlerL a N ((k : ℂ) / 2) / ((k / 2 - 1).factorial : ℂ)) *
      (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (k / 2 - 1)
  else 0

theorem eichlerD_def :
    eichlerD = fun (a : ℕ → ℂ) (k N : ℕ) (τ : ℍ) ↦ if k % 2 = 0 then
      (eichlerL a N ((k : ℂ) / 2) / ((k / 2 - 1).factorial : ℂ)) *
        (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (k / 2 - 1)
    else 0 := (rfl)

theorem eichlerD_apply (a : ℕ → ℂ) (k N : ℕ) (τ : ℍ) :
    eichlerD a k N τ = if k % 2 = 0 then
      (eichlerL a N ((k : ℂ) / 2) / ((k / 2 - 1).factorial : ℂ)) *
        (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (k / 2 - 1)
    else 0 := (rfl)

theorem eichlerD_of_odd {a : ℕ → ℂ} {k N : ℕ} (hk : ¬ Even k) (τ : ℍ) :
    eichlerD a k N τ = 0 := by
  rw [eichlerD_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (Nat.even_iff.mpr h) hk

theorem eichlerD_of_even {a : ℕ → ℂ} {k N : ℕ} (hk : Even k) (τ : ℍ) :
    eichlerD a k N τ =
      (eichlerL a N ((k : ℂ) / 2) / ((k / 2 - 1).factorial : ℂ)) *
        (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (k / 2 - 1) := by
  rw [eichlerD_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.even_iff.mp hk) h

/-! ### 2. Power-Series Analyticity and Exponential Decay -/

private def natEquivPNat : ℕ ≃ ℕ+ where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun n := n - 1
  left_inv n := Nat.add_sub_cancel n 1
  right_inv n := PNat.eq (Nat.sub_add_cancel n.pos)

private lemma natEquivPNat_coe (n : ℕ) : (natEquivPNat n : ℕ) = n + 1 := (rfl)

private lemma sqrt_nat_cpow {N : ℕ} (hN : 1 ≤ N) (w : ℂ) :
    (Real.sqrt N : ℂ) ^ w = (N : ℂ) ^ (w / 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : (Real.sqrt N : ℂ) = (N : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hNpos.le]
    push_cast
    rfl
  have him : (Complex.log (N : ℂ)).im = 0 := by
    rw [Complex.log_im, ← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg hNpos.le]
  rw [h1, ← Complex.cpow_mul]
  · congr 1
    push_cast
    ring
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him]
    simp [Real.pi_pos]
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him]
    simp [Real.pi_pos.le]

private lemma qParam_one_imagUpper {y : ℝ} (hy : 0 < y) :
    Function.Periodic.qParam 1 (imagUpper y) = (Real.exp (-2 * Real.pi * y) : ℂ) := by
  rw [Function.Periodic.qParam, coe_imagUpper hy, Complex.ofReal_one, div_one,
    Complex.ofReal_exp]
  congr 1
  push_cast
  calc
    2 * (Real.pi : ℂ) * Complex.I * (Complex.I * y)
        = 2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * y := by ring
    _ = -2 * (Real.pi : ℂ) * y := by rw [Complex.I_mul_I]; ring

private lemma qParam_one_imagUpper_pow {y : ℝ} (hy : 0 < y) (n : ℕ) :
    Function.Periodic.qParam 1 (imagUpper y) ^ n =
      (Real.exp (-2 * Real.pi * (n : ℝ) * y) : ℂ) := by
  rw [qParam_one_imagUpper hy, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
  congr 2
  ring

private lemma bound_of_summable_pnat {f : ℕ+ → ℂ} (hf : Summable f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ+, ‖f n‖ ≤ C := by
  have hlim : Tendsto (fun m : ℕ ↦ ‖f (natEquivPNat m)‖) atTop (𝓝 0) := by
    simpa using (hf.comp_injective natEquivPNat.injective).tendsto_atTop_zero.norm
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨M, hM⟩ := hlim 1 zero_lt_one
  let S : Finset ℕ := Finset.range (M + 1)
  have hne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
  let C : ℝ := max 1 (S.sup' hne fun m ↦ ‖f (natEquivPNat m)‖)
  refine ⟨C, le_trans zero_le_one (le_max_left _ _), fun n ↦ ?_⟩
  let m : ℕ := natEquivPNat.symm n
  have hm : natEquivPNat m = n := natEquivPNat.apply_symm_apply n
  rw [← hm]
  rcases lt_or_ge m M with hlt | hge
  · exact le_trans (Finset.le_sup' (fun k ↦ ‖f (natEquivPNat k)‖)
      (Finset.mem_range.mpr (hlt.trans (Nat.lt_succ_self M)))) (le_max_right _ _)
  · have hdist := hM m hge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact le_trans hdist.le (le_max_left _ _)

private lemma coeff_bound_of_hconv {a : ℕ → ℂ}
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ+, ‖a n‖ * r ^ (n : ℕ) ≤ C := by
  have hq : ‖(r : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hr0.le] using hr1
  obtain ⟨C, hC0, hC⟩ := bound_of_summable_pnat (hconv (r : ℂ) hq)
  refine ⟨C, hC0, fun n ↦ ?_⟩
  simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] using hC n

private lemma summable_norm_of_hconv {c : ℕ → ℂ}
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ c n * q ^ (n : ℕ)))
    {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ+ ↦ ‖c n * q ^ (n : ℕ)‖) := by
  let r : ℝ := (‖q‖ + 1) / 2
  have hr_def : r = (‖q‖ + 1) / 2 := rfl
  have hr0 : 0 < r := by linarith [hr_def, norm_nonneg q]
  have hr1 : r < 1 := by linarith [hr_def]
  have hqr : ‖q‖ < r := by linarith [hr_def]
  obtain ⟨C, hC0, hC⟩ := coeff_bound_of_hconv hconv hr0 hr1
  have hgeom : Summable (fun n : ℕ+ ↦ C * (‖q‖ / r) ^ (n : ℕ)) :=
    ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hr0.le)
      ((div_lt_one hr0).mpr hqr)).mul_left C).comp_injective PNat.coe_injective
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  calc
    ‖c n * q ^ (n : ℕ)‖ = ‖c n‖ * ‖q‖ ^ (n : ℕ) := by rw [norm_mul, norm_pow]
    _ = (‖c n‖ * r ^ (n : ℕ)) * (‖q‖ / r) ^ (n : ℕ) := by
      rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr0.ne']
    _ ≤ C * (‖q‖ / r) ^ (n : ℕ) := by
      gcongr
      exact hC n

private lemma summable_eichler_of_hconv {a : ℕ → ℂ} (k : ℕ)
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ+ ↦ (a n / (n : ℂ) ^ (k - 1)) * q ^ (n : ℕ)) := by
  refine (summable_norm_of_hconv hconv hq).of_norm_bounded (fun n ↦ ?_)
  rw [norm_mul, norm_div, norm_pow, norm_natCast, norm_mul, norm_pow]
  have hn1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) ^ (k - 1) :=
    one_le_pow₀ (by exact_mod_cast n.pos)
  exact mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg _) hn1) (by positivity)

private lemma differentiableOn_tsum_pnat {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ c n * q ^ (n : ℕ))) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ+, c n * Function.Periodic.qParam 1 z ^ (n : ℕ))
      {z : ℂ | 0 < z.im} := by
  let c0 : ℕ → ℂ := fun n ↦ if n = 0 then 0 else c n
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c0
  have hrad : 1 ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · have hr0' : (0 : ℝ) < r := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
      obtain ⟨C, hC0, hC⟩ := coeff_bound_of_hconv hc hr0' (by simpa using hr)
      refine FormalMultilinearSeries.le_radius_of_bound p C fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm]
      rcases n with - | m
      · simp [c0, hC0]
      · simpa [c0, natEquivPNat_coe] using hC (natEquivPNat m)
  have hball : DifferentiableOn ℂ p.sum (Metric.ball (0 : ℂ) 1) := by
    have hp := (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).differentiableOn
    refine hp.mono fun q hq ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hq
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact lt_of_lt_of_le (ENNReal.ofReal_lt_one.mpr hq) hrad
  have hqmap : MapsTo (Function.Periodic.qParam 1) {z : ℂ | 0 < z.im} (Metric.ball 0 1) :=
    fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact Function.Periodic.norm_qParam_lt_one one_pos hz
  have hcomp : DifferentiableOn ℂ (fun z ↦ p.sum (Function.Periodic.qParam 1 z))
      {z : ℂ | 0 < z.im} :=
    hball.comp (Function.Periodic.differentiable_qParam (h := 1)).differentiableOn hqmap
  refine hcomp.congr fun z hz ↦ ?_
  have hq : ‖Function.Periodic.qParam 1 z‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos hz
  have hs0 : Summable (fun n : ℕ+ ↦ c n * Function.Periodic.qParam 1 z ^ (n : ℕ)) := hc _ hq
  have hs1 : Summable (fun n : ℕ ↦ c0 n * Function.Periodic.qParam 1 z ^ n) := by
    rw [← summable_nat_add_iff 1]
    refine (hs0.comp_injective natEquivPNat.injective).congr fun n ↦ ?_
    simp [c0, natEquivPNat_coe]
  have hpsum : p.sum (Function.Periodic.qParam 1 z) =
      ∑' n : ℕ, c0 n * Function.Periodic.qParam 1 z ^ n :=
    tsum_congr fun n ↦ FormalMultilinearSeries.ofScalars_apply_eq c0 _ n
  rw [hpsum, hs1.tsum_eq_zero_add]
  simp only [c0, ↓reduceIte, zero_mul, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  rw [← natEquivPNat.tsum_eq]
  rfl

private lemma continuousOn_fourierSeriesF_imagUpper {a : ℕ → ℂ}
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ))) :
    ContinuousOn (fun y : ℝ ↦ fourierSeriesF a (imagUpper y)) (Set.Ioi 0) := by
  have hdiff := (differentiableOn_tsum_pnat hconv).continuousOn
  have hmap : MapsTo (fun y : ℝ ↦ Complex.I * y) (Set.Ioi 0) {z : ℂ | 0 < z.im} :=
    fun y hy ↦ by simpa using hy
  have hcont : ContinuousOn (fun y : ℝ ↦ ∑' n : ℕ+, a n *
      Function.Periodic.qParam 1 (Complex.I * y) ^ (n : ℕ)) (Set.Ioi 0) :=
    hdiff.comp (continuous_const.mul Complex.continuous_ofReal).continuousOn hmap
  refine hcont.congr fun y hy ↦ ?_
  rw [fourierSeriesF_apply]
  congr 1
  ext n
  rw [coe_imagUpper hy]

private lemma norm_fourierSeriesF_imagUpper_le {a : ℕ → ℂ}
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, y₀ ≤ y →
      ‖fourierSeriesF a (imagUpper y)‖ ≤ M * Real.exp (-Real.pi * y) := by
  let r₀ : ℝ := Real.exp (-Real.pi * y₀)
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hr₀_lt : r₀ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  obtain ⟨C, hC0, hC⟩ := coeff_bound_of_hconv hconv hr₀_pos hr₀_lt
  refine ⟨C / (1 - r₀), div_nonneg hC0 (sub_pos.mpr hr₀_lt).le, fun y hy ↦ ?_⟩
  have hy_pos : 0 < y := hy₀.trans_le hy
  rw [fourierSeriesF_apply]
  have hterm : ∀ n : ℕ+, ‖a n * Function.Periodic.qParam 1 (imagUpper y) ^ (n : ℕ)‖ ≤
      C * Real.exp (-Real.pi * y) ^ (n : ℕ) := fun n ↦ by
    rw [qParam_one_imagUpper_pow hy_pos n, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : Real.exp (-2 * Real.pi * (n : ℝ) * y) =
        Real.exp (-Real.pi * y₀) ^ (n : ℕ) *
          Real.exp ((Real.pi * y₀ - 2 * Real.pi * y) * (n : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp ((Real.pi * y₀ - 2 * Real.pi * y) * (n : ℝ)) ≤
        Real.exp (-Real.pi * y * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by
        have hpi : Real.pi * y₀ ≤ Real.pi * y := by gcongr
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg _])
    calc
      ‖a n‖ * Real.exp (-2 * Real.pi * (n : ℝ) * y)
          = (‖a n‖ * r₀ ^ (n : ℕ)) *
              Real.exp ((Real.pi * y₀ - 2 * Real.pi * y) * (n : ℝ)) := by rw [h1]; ring
      _ ≤ C * Real.exp (-Real.pi * y * (n : ℝ)) := by gcongr; exact hC n
      _ = C * Real.exp (-Real.pi * y) ^ (n : ℕ) := by
        rw [← Real.exp_nat_mul, mul_comm (-Real.pi * y) (n : ℝ)]
  have hexp_lt : Real.exp (-Real.pi * y) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hsum_u : Summable (fun n : ℕ+ ↦ C * Real.exp (-Real.pi * y) ^ (n : ℕ)) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt).mul_left C).comp_injective
      PNat.coe_injective
  have hgeom_val : (∑' n : ℕ+, C * Real.exp (-Real.pi * y) ^ (n : ℕ)) =
      C * (Real.exp (-Real.pi * y) / (1 - Real.exp (-Real.pi * y))) := by
    rw [← natEquivPNat.tsum_eq]
    simp_rw [natEquivPNat_coe, pow_succ', ← mul_assoc]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hexp_lt]
    ring
  have hden : 1 - r₀ ≤ 1 - Real.exp (-Real.pi * y) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) 1
  have hden_pos : 0 < 1 - r₀ := sub_pos.mpr hr₀_lt
  calc
    ‖∑' n : ℕ+, a n * Function.Periodic.qParam 1 (imagUpper y) ^ (n : ℕ)‖
        ≤ ∑' n : ℕ+, ‖a n * Function.Periodic.qParam 1 (imagUpper y) ^ (n : ℕ)‖ :=
      norm_tsum_le_tsum_norm (hsum_u.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
    _ ≤ ∑' n : ℕ+, C * Real.exp (-Real.pi * y) ^ (n : ℕ) :=
      (hsum_u.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm hsum_u
    _ = C * (Real.exp (-Real.pi * y) / (1 - Real.exp (-Real.pi * y))) := hgeom_val
    _ ≤ C * (Real.exp (-Real.pi * y) / (1 - r₀)) := by gcongr
    _ = (C / (1 - r₀)) * Real.exp (-Real.pi * y) := by ring

private lemma isBigO_fourierSeriesF_imagUpper_atTop {a : ℕ → ℂ}
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    {c : ℝ} (hc : 0 < c) (r : ℝ) :
    (fun u : ℝ ↦ fourierSeriesF a (imagUpper (u / c))) =O[atTop] (· ^ r) := by
  obtain ⟨M, _, hM⟩ := norm_fourierSeriesF_imagUpper_le hconv (y₀ := 1) zero_lt_one
  have h1 : (fun u : ℝ ↦ fourierSeriesF a (imagUpper (u / c))) =O[atTop]
      (fun u : ℝ ↦ Real.exp (-(Real.pi / c) * u)) := by
    refine Asymptotics.IsBigO.of_bound M ?_
    filter_upwards [eventually_ge_atTop c] with u hu
    have hbound := hM (u / c) ((one_le_div hc).mpr hu)
    rw [show -Real.pi * (u / c) = -(Real.pi / c) * u by ring] at hbound
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hbound
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop (div_pos Real.pi_pos hc) r).isBigO

/-! ### 3. Strong FE-Pair, Functional Equation, Analyticity, and L-Series -/

private lemma fricke_imagUpper_eq {a : ℕ → ℂ} {k N : ℕ} {ε : ℂ}
    (hN : 1 ≤ N)
    (hfricke : ∀ τ : ℍ, fourierSeriesF a (frickeInv N τ) =
      ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ k * fourierSeriesF a τ)
    {y : ℝ} (hy : 0 < y) :
    fourierSeriesF a (imagUpper (1 / (N * y))) =
      ε * (y * Real.sqrt N : ℂ) ^ k * fourierSeriesF a (imagUpper y) := by
  rw [← frickeInv_imagUpper hN hy, hfricke (imagUpper y), coe_imagUpper hy]
  congr 3
  calc
    -Complex.I * (Complex.I * y) * Real.sqrt N
        = -(Complex.I * Complex.I) * y * Real.sqrt N := by ring
    _ = (y * Real.sqrt N : ℂ) := by rw [Complex.I_mul_I]; ring

private def eichlerWeakFEPair {a : ℕ → ℂ} {k N : ℕ} {ε : ℂ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hε : ε = 1 ∨ ε = -1)
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    (hfricke : ∀ τ : ℍ, fourierSeriesF a (frickeInv N τ) =
      ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ k * fourierSeriesF a τ) :
    WeakFEPair ℂ :=
  let hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  let hloc : LocallyIntegrableOn
      (fun u : ℝ ↦ fourierSeriesF a (imagUpper (u / Real.sqrt N))) (Set.Ioi 0) :=
    ((continuousOn_fourierSeriesF_imagUpper hconv).comp
      (continuous_id.div_const (Real.sqrt N)).continuousOn
      (fun _ hu ↦ div_pos hu hs)).locallyIntegrableOn measurableSet_Ioi
  let htop : ∀ r : ℝ,
      (fun u : ℝ ↦ fourierSeriesF a (imagUpper (u / Real.sqrt N)) - 0) =O[atTop] (· ^ r) :=
    fun r ↦ by simpa only [sub_zero] using isBigO_fourierSeriesF_imagUpper_atTop hconv hs r
  { f := fun u ↦ fourierSeriesF a (imagUpper (u / Real.sqrt N))
    g := fun u ↦ fourierSeriesF a (imagUpper (u / Real.sqrt N))
    k := k
    ε := ε
    f₀ := 0
    g₀ := 0
    hf_int := hloc
    hg_int := hloc
    hk := Nat.cast_pos.mpr hk
    hε := by rcases hε with rfl | rfl <;> norm_num
    h_feq := fun u (hu : 0 < u) ↦ by
      have hsq : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
      have h1 : (1 / u) / Real.sqrt N = 1 / ((N : ℝ) * (u / Real.sqrt N)) := by
        field_simp [hs.ne', hu.ne']
        exact hsq.symm
      rw [h1, fricke_imagUpper_eq hN hfricke (div_pos hu hs)]
      have h2 : ((u / Real.sqrt N : ℝ) * Real.sqrt N : ℂ) = (u : ℂ) := by
        push_cast; rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
      rw [h2, ← Complex.ofReal_pow, ← Real.rpow_natCast u k, smul_eq_mul, mul_assoc]
    hf_top := htop
    hg_top := htop }

private lemma isStrongFEPair_eichlerWeakFEPair {a : ℕ → ℂ} {k N : ℕ} {ε : ℂ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hε : ε = 1 ∨ ε = -1)
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    (hfricke : ∀ τ : ℍ, fourierSeriesF a (frickeInv N τ) =
      ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ k * fourierSeriesF a τ) :
    IsStrongFEPair (eichlerWeakFEPair hk hN hε hconv hfricke) where
  hf₀ := rfl
  hg₀ := rfl

private lemma mellinLambda_eq_fePair_Λ {a : ℕ → ℂ} {k N : ℕ} {ε : ℂ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hε : ε = 1 ∨ ε = -1)
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    (hfricke : ∀ τ : ℍ, fourierSeriesF a (frickeInv N τ) =
      ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ k * fourierSeriesF a τ)
    (s : ℂ) :
    mellinLambda a N s = (eichlerWeakFEPair hk hN hε hconv hfricke).Λ s := by
  have hP := isStrongFEPair_eichlerWeakFEPair hk hN hε hconv hfricke
  have hs_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hm : mellin (fun y ↦ fourierSeriesF a (imagUpper y)) s =
      (Real.sqrt N : ℂ) ^ (-s) * (eichlerWeakFEPair hk hN hε hconv hfricke).Λ s := by
    rw [hP.Λ_eq]
    have hcomp := mellin_comp_mul_left (eichlerWeakFEPair hk hN hε hconv hfricke).f s hs_pos
    simp only [smul_eq_mul] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    dsimp only [eichlerWeakFEPair]
    rw [mul_div_cancel_left₀ _ hs_pos.ne', smul_eq_mul]
  rw [mellinLambda_apply]
  have hint : (∫ y in Set.Ioi (0 : ℝ), fourierSeriesF a (imagUpper y) * (y : ℂ) ^ (s - 1)) =
      mellin (fun y ↦ fourierSeriesF a (imagUpper y)) s := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  rw [hint, hm, ← mul_assoc, sqrt_nat_cpow hN (-s),
    ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega))]
  have hzero : s / 2 + -s / 2 = 0 := by ring
  rw [hzero, Complex.cpow_zero, one_mul]

private lemma integrableOn_imagUpper_cpow {a : ℕ → ℂ} {k N : ℕ} {ε : ℂ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hε : ε = 1 ∨ ε = -1)
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    (hfricke : ∀ τ : ℍ, fourierSeriesF a (frickeInv N τ) =
      ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ k * fourierSeriesF a τ)
    (s : ℂ) :
    IntegrableOn (fun y : ℝ ↦ fourierSeriesF a (imagUpper y) * (y : ℂ) ^ (s - 1))
      (Set.Ioi 0) := by
  have hP := isStrongFEPair_eichlerWeakFEPair hk hN hε hconv hfricke
  have hmc : MellinConvergent (eichlerWeakFEPair hk hN hε hconv hfricke).f s :=
    (hP.hasMellin s).1
  have hs_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hcomp := (MellinConvergent.comp_mul_left (a := Real.sqrt N) hs_pos).mpr hmc
  refine hcomp.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  dsimp only [eichlerWeakFEPair]
  rw [smul_eq_mul, mul_comm ((y : ℂ) ^ (s - 1)), mul_div_cancel_left₀ _ hs_pos.ne']

/-- The completed Mellin L-function `mellinLambda a N` is entire on `ℂ`. -/
theorem differentiable_mellinLambda {a : ℕ → ℂ} {k N : ℕ} {ε : ℂ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hε : ε = 1 ∨ ε = -1)
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    (hfricke : ∀ τ : ℍ, fourierSeriesF a (frickeInv N τ) =
      ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ k * fourierSeriesF a τ) :
    Differentiable ℂ (mellinLambda a N) := by
  have hP := isStrongFEPair_eichlerWeakFEPair hk hN hε hconv hfricke
  have hfun : mellinLambda a N = (eichlerWeakFEPair hk hN hε hconv hfricke).Λ :=
    funext (mellinLambda_eq_fePair_Λ hk hN hε hconv hfricke)
  rw [hfun]
  exact hP.differentiable_Λ

/-- The analytic L-function `eichlerL a N` is entire on `ℂ`. -/
theorem differentiable_eichlerL {a : ℕ → ℂ} {k N : ℕ} {ε : ℂ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hε : ε = 1 ∨ ε = -1)
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    (hfricke : ∀ τ : ℍ, fourierSeriesF a (frickeInv N τ) =
      ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ k * fourierSeriesF a τ) :
    Differentiable ℂ (eichlerL a N) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h1 : Differentiable ℂ (fun s : ℂ ↦ (N : ℂ) ^ (-s / 2)) :=
    (differentiable_neg.div_const 2).const_cpow (Or.inl hN0)
  have h2 : Differentiable ℂ (fun s : ℂ ↦ (2 * Real.pi : ℂ) ^ s) :=
    differentiable_id.const_cpow (Or.inl hpi)
  have h3 : Differentiable ℂ (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) := by
    simpa only [one_div] using Complex.differentiable_one_div_Gamma
  have h4 := differentiable_mellinLambda hk hN hε hconv hfricke
  have hfun : eichlerL a N =
      fun s ↦ (N : ℂ) ^ (-s / 2) * (2 * Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ *
        mellinLambda a N s :=
    funext (eichlerL_apply a N)
  rw [hfun]
  exact ((h1.mul h2).mul h3).mul h4

/-- Functional equation `Λ(F, s) = ε Λ(F, k - s)` for the completed Mellin L-function. -/
theorem mellinLambda_functional_equation {a : ℕ → ℂ} {k N : ℕ} {ε : ℂ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hε : ε = 1 ∨ ε = -1)
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    (hfricke : ∀ τ : ℍ, fourierSeriesF a (frickeInv N τ) =
      ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ k * fourierSeriesF a τ)
    (s : ℂ) :
    mellinLambda a N s = ε * mellinLambda a N (k - s) := by
  let P := eichlerWeakFEPair hk hN hε hconv hfricke
  have hP := isStrongFEPair_eichlerWeakFEPair hk hN hε hconv hfricke
  have hsymm : P.symm.Λ (k - s) = P.Λ (k - s) := by
    rw [hP.symm_Λ_eq, hP.Λ_eq]
    rfl
  have hfeq := P.functional_equation (k - s)
  dsimp only [P] at hfeq
  rw [show (eichlerWeakFEPair hk hN hε hconv hfricke).k = (k : ℝ) from rfl,
    show (eichlerWeakFEPair hk hN hε hconv hfricke).ε = ε from rfl,
    Complex.ofReal_natCast, sub_sub_cancel, smul_eq_mul, hsymm] at hfeq
  rwa [mellinLambda_eq_fePair_Λ hk hN hε hconv hfricke s,
    mellinLambda_eq_fePair_Λ hk hN hε hconv hfricke (k - s)]

/-- Central vanishing: if `k` is even and `ε = -1`, then `eichlerL a N ((k : ℂ) / 2) = 0`. -/
theorem eichlerL_half_eq_zero_of_even_neg_one {a : ℕ → ℂ} {k N : ℕ} {ε : ℂ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (_heven : Even k) (hε : ε = -1)
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    (hfricke : ∀ τ : ℍ, fourierSeriesF a (frickeInv N τ) =
      ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ k * fourierSeriesF a τ) :
    eichlerL a N ((k : ℂ) / 2) = 0 := by
  have hfeq := mellinLambda_functional_equation hk hN (Or.inr hε) hconv hfricke ((k : ℂ) / 2)
  rw [hε, show (k : ℂ) - (k : ℂ) / 2 = (k : ℂ) / 2 by ring, neg_one_mul] at hfeq
  have hzero : mellinLambda a N ((k : ℂ) / 2) = 0 := by
    have : 2 * mellinLambda a N ((k : ℂ) / 2) = 0 := by
      calc
        2 * mellinLambda a N ((k : ℂ) / 2)
            = mellinLambda a N ((k : ℂ) / 2) + mellinLambda a N ((k : ℂ) / 2) := two_mul _
        _ = mellinLambda a N ((k : ℂ) / 2) + (-mellinLambda a N ((k : ℂ) / 2)) := by
          nth_rw 2 [hfeq]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  rw [eichlerL_apply, hzero, mul_zero]

/-- In the half-plane of absolute convergence with `0 < s.re`, `eichlerL a N s` equals the
Dirichlet series `LSeries a s`. -/
theorem eichlerL_eq_LSeries {a : ℕ → ℂ} {N : ℕ} {s : ℂ} (hN : 1 ≤ N)
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    (hsum : Summable (fun n : ℕ+ ↦ ‖a n‖ / (n : ℝ) ^ s.re))
    (hs : 0 < s.re) :
    eichlerL a N s = LSeries a s := by
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ+ ↦ a n * Real.exp (-Real.pi * (2 * (n : ℝ)) * t))
        (fourierSeriesF a (imagUpper t)) := by
    intro t ht
    rw [fourierSeriesF_apply]
    have hq_lt : ‖Function.Periodic.qParam 1 (imagUpper t : ℂ)‖ < 1 :=
      Function.Periodic.norm_qParam_lt_one one_pos (imagUpper t).im_pos
    refine (hconv _ hq_lt).hasSum.congr_fun ?_
    intro n
    rw [qParam_one_imagUpper_pow ht n]
    congr 3
    ring
  have hsum2 : Summable (fun n : ℕ+ ↦ ‖a n‖ / (2 * (n : ℝ)) ^ s.re) := by
    refine (hsum.div_const ((2 : ℝ) ^ s.re)).congr fun n ↦ ?_
    rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg _), div_div, mul_comm ((2 : ℝ) ^ s.re)]
  have hm := hasSum_mellin_pi_mul (fun n ↦ Or.inr (by positivity)) hs hF hsum2
  have hm_eq : mellin (fun y ↦ fourierSeriesF a (imagUpper y)) s =
      (N : ℂ) ^ (-s / 2) * mellinLambda a N s := by
    rw [mellinLambda_apply, ← mul_assoc, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega)),
      show -s / 2 + s / 2 = 0 by ring, Complex.cpow_zero, one_mul, mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by rw [smul_eq_mul, mul_comm]
  rw [hm_eq] at hm
  have hgamma : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hpi : (Real.pi : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h2s : (2 : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hfactor : HasSum (fun n : ℕ+ ↦ a n / (n : ℂ) ^ s) (eichlerL a N s) := by
    have hmul := hm.mul_left ((2 * Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹)
    have hrhs : (2 * Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ *
        ((N : ℂ) ^ (-s / 2) * mellinLambda a N s) = eichlerL a N s := by
      rw [eichlerL_apply]
      ring
    rw [hrhs] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    have h2n : ((2 * (n : ℝ) : ℝ) : ℂ) ^ s = (2 : ℂ) ^ s * (n : ℂ) ^ s := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg zero_le_two (Nat.cast_nonneg _)]
      push_cast
      rfl
    have h2pi : (2 * Real.pi : ℂ) ^ s = (2 : ℂ) ^ s * (Real.pi : ℂ) ^ s := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg zero_le_two Real.pi_pos.le]
      push_cast
      rfl
    rw [h2n, h2pi, Complex.cpow_neg]
    field_simp [hgamma, hpi, h2s]
  have hnat : HasSum (LSeries.term a s) (eichlerL a N s) := by
    have hshift : HasSum (fun m : ℕ ↦ LSeries.term a s (m + 1))
        (eichlerL a N s - ∑ i ∈ Finset.range 1, LSeries.term a s i) := by
      rw [Finset.sum_range_one, LSeries.term_zero, sub_zero]
      refine ((natEquivPNat.hasSum_iff).mpr hfactor).congr_fun fun m ↦ ?_
      simp [natEquivPNat_coe, LSeries.term_of_ne_zero]
    exact (hasSum_nat_add_iff' 1 (f := LSeries.term a s)).mp hshift
  rw [LSeries, hnat.tsum_eq]

/-- For a positive-weight modular form `f` with `Γ.strictWidthInfty = 1` vanishing at `∞` and `0`,
`eichlerL` of its `q`-expansion coefficients agrees everywhere on `ℂ` with `ModularForm.L`. -/
theorem eichlerL_eq_modularForm_L {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {k : ℤ} (hk : 0 < k) {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k]
    (f : F) (hwidth : Γ.strictWidthInfty = 1)
    (hf_infty : UpperHalfPlane.valueAtInfty f = 0)
    (hf_zero : UpperHalfPlane.valueAtInfty (ModularForm.translate f ModularGroup.S) = 0)
    {N : ℕ} (hN : 1 ≤ N) (s : ℂ) :
    eichlerL (fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) N s = ModularForm.L hk f s := by
  let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
  have hper_mem : (1 : ℝ) ∈ Γ.strictPeriods := hwidth ▸ Γ.strictWidthInfty_mem_strictPeriods
  have hf_per : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex f hper_mem
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods one_pos hper_mem⟩
  have ha0 : a 0 = 0 := by
    rw [show a 0 = (UpperHalfPlane.qExpansion 1 f).coeff 0 from rfl,
      UpperHalfPlane.qExpansion_coeff_zero one_pos
        (ModularFormClass.analyticAt_cuspFunction_zero f one_pos hper_mem) hf_per,
      hf_infty]
  have hf_eq : ∀ τ : ℍ, fourierSeriesF a τ = f τ := fun τ ↦ by
    have hsum := UpperHalfPlane.hasSum_qExpansion one_pos hf_per
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) τ
    have hsum1 : HasSum (fun m : ℕ ↦ a (m + 1) * Function.Periodic.qParam 1 τ ^ (m + 1))
        (f τ) := by
      have h' := (hasSum_nat_add_iff' 1).mpr hsum
      dsimp only [a] at ha0 ⊢
      simpa [← PowerSeries.coeff_zero_eq_constantCoeff, ha0] using h'
    have hpnat : HasSum (fun n : ℕ+ ↦ a n * Function.Periodic.qParam 1 τ ^ (n : ℕ)) (f τ) :=
      natEquivPNat.hasSum_iff.mp hsum1
    rw [fourierSeriesF_apply, hpnat.tsum_eq]
  have hmellin : mellinLambda a N s = (N : ℂ) ^ (s / 2) * ModularForm.Λ hk f s := by
    rw [mellinLambda_apply,
      ModularForm.Λ_eq_mellin_of_valueAtInfty_eq_zero hk f hf_infty hf_zero, mellin]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [hf_eq (imagUpper y), imagUpper_apply, smul_eq_mul, mul_comm]
  rw [eichlerL_apply, hmellin]
  by_cases hs0 : s = 0
  · subst hs0
    rw [ModularForm.L_apply_zero, hf_infty, neg_zero, Complex.Gamma_zero, inv_zero,
      mul_zero, zero_mul]
  · rw [ModularForm.L_apply_of_ne_zero hk f hs0, Complex.Gammaℂ_def]
    have hNpow : (N : ℂ) ^ (-s / 2) * (N : ℂ) ^ (s / 2) = 1 := by
      rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega)),
        show -s / 2 + s / 2 = 0 by ring, Complex.cpow_zero]
    have h2pi_ne : (2 * Real.pi : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    have h2pi_neg : (2 * (Real.pi : ℂ)) ^ (-s) = ((2 * Real.pi : ℂ) ^ s)⁻¹ :=
      Complex.cpow_neg _ _
    by_cases hG : Complex.Gamma s = 0
    · simp [hG]
    · calc
        (N : ℂ) ^ (-s / 2) * (2 * Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ *
            ((N : ℂ) ^ (s / 2) * ModularForm.Λ hk f s)
            = ((N : ℂ) ^ (-s / 2) * (N : ℂ) ^ (s / 2)) *
                ((2 * Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ * ModularForm.Λ hk f s) := by ring
        _ = (2 * Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ * ModularForm.Λ hk f s := by
          rw [hNpow, one_mul]
        _ = ModularForm.Λ hk f s * (2 / (2 * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s)) := by
          rw [h2pi_neg]
          field_simp [h2pi_ne, hG]

/-! ### 4. Integral Representation & Fricke Transformation on the Imaginary Axis -/

private lemma integrableOn_pow_sub_mul_exp_Ioi (y : ℝ) (hy : 0 < y) (m : ℕ) (n : ℕ+)
    (c : ℂ) :
    IntegrableOn (fun t : ℝ ↦ c * ((t - y : ℂ) ^ m * Complex.exp (-2 * Real.pi * (n : ℕ) * t)))
      (Set.Ioi y) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ ‖c * ((t - y : ℂ) ^ m * Complex.exp (-2 * Real.pi * (n : ℕ) * t))‖)
      (Set.Ici y) := Continuous.continuousOn (by fun_prop)
  have hlim : Tendsto (fun t : ℝ ↦ t ^ m * Real.exp (-Real.pi * t)) atTop (𝓝 0) := by
    have h := (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos (-(m : ℝ))).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_neg ht.le, Real.rpow_natCast, div_inv_eq_mul, mul_comm]
  have hasymp :
      (fun t : ℝ ↦ ‖c * ((t - y : ℂ) ^ m * Complex.exp (-2 * Real.pi * (n : ℕ) * t))‖)
        =O[atTop] (fun t : ℝ ↦ Real.exp (-Real.pi * t)) := by
    refine Asymptotics.IsBigO.of_bound ‖c‖ ?_
    filter_upwards [eventually_ge_atTop y, hlim.eventually (Iio_mem_nhds zero_lt_one)]
      with t hty htle
    have ht_nonneg : 0 ≤ t - y := sub_nonneg.mpr hty
    have ht_pos : 0 ≤ t := hy.le.trans hty
    have hnt : 1 * t ≤ (n : ℝ) * t := mul_le_mul_of_nonneg_right (by exact_mod_cast n.pos) ht_pos
    have hexp_le : Real.exp (-2 * Real.pi * (n : ℝ) * t) ≤
        Real.exp (-Real.pi * t) * Real.exp (-Real.pi * t) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hnt])
    have hexp_c : ‖Complex.exp (-2 * Real.pi * (n : ℕ) * t)‖ =
        Real.exp (-2 * Real.pi * (n : ℝ) * t) := by
      rw [show (-2 * Real.pi * (n : ℕ) * t : ℂ) = ((-2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_exp_ofReal]
    have hsub_c : ‖(t - y : ℂ) ^ m‖ = (t - y) ^ m := by
      rw [norm_pow, show (t - y : ℂ) = ((t - y : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg ht_nonneg]
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_mul, norm_mul, hsub_c, hexp_c]
    have hty_le : t - y ≤ t := by linarith
    calc
      ‖c‖ * ((t - y) ^ m * Real.exp (-2 * Real.pi * (n : ℝ) * t))
          ≤ ‖c‖ * (t ^ m * (Real.exp (-Real.pi * t) * Real.exp (-Real.pi * t))) := by gcongr
      _ = ‖c‖ * ((t ^ m * Real.exp (-Real.pi * t)) * Real.exp (-Real.pi * t)) := by ring
      _ ≤ ‖c‖ * (1 * Real.exp (-Real.pi * t)) := by gcongr
      _ = ‖c‖ * Real.exp (-Real.pi * t) := by ring
  exact (integrable_norm_iff (Continuous.aestronglyMeasurable (by fun_prop)).restrict).mp
    (integrable_of_isBigO_exp_neg Real.pi_pos hcont hasymp)

private lemma eichlerSeries_imagUpper_eq_integral {a : ℕ → ℂ} {k : ℕ} (hk : 2 ≤ k)
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    {y : ℝ} (hy : 0 < y) :
    eichlerSeries a k (imagUpper y) =
      ((2 * Real.pi : ℂ) ^ (k - 1) / ((k - 2).factorial : ℂ)) *
        ∫ t in Set.Ioi y, (t - y : ℂ) ^ (k - 2) * fourierSeriesF a (imagUpper t) := by
  let m : ℕ := k - 2
  have hkm : k - 1 = m + 1 := by omega
  let F : ℕ+ → ℝ → ℂ := fun n t ↦
    a n * ((t - y : ℂ) ^ m * Complex.exp (-2 * Real.pi * (n : ℕ) * t))
  have himage : Set.Ioi y = (fun u : ℝ ↦ y + u) '' Set.Ioi 0 := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ht ↦ ⟨t - y, sub_pos.mpr ht, add_sub_cancel y t⟩,
      fun ⟨u, hu, htu⟩ ↦ htu ▸ lt_add_of_pos_right y hu⟩
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ y + x) 1 (Set.Ioi 0) u :=
    fun u _ ↦ ((hasDerivAt_id u).const_add y).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ y + u) (Set.Ioi 0) := fun _ _ _ _ h ↦ add_left_cancel h
  have hF_int : ∀ n : ℕ+, IntegrableOn (F n) (Set.Ioi y) :=
    fun n ↦ integrableOn_pow_sub_mul_exp_Ioi y hy m n (a n)
  have hF_val : ∀ n : ℕ+,
      (∫ t in Set.Ioi y, F n t) =
        a n * Complex.exp (-2 * Real.pi * (n : ℕ) * y) *
          ((m.factorial : ℂ) / (2 * Real.pi * (n : ℂ)) ^ (m + 1)) := fun n ↦ by
    rw [himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    simp only [abs_one, one_smul]
    have hsub : (fun u : ℝ ↦ F n (y + u)) = fun u : ℝ ↦
        (a n * Complex.exp (-2 * Real.pi * (n : ℝ) * y)) *
          ((u : ℂ) ^ (((m + 1 : ℕ) : ℂ) - 1) *
            Complex.exp (-((2 * Real.pi * (n : ℝ) : ℝ) * u))) := by
      ext u
      dsimp only [F]
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Complex.cpow_natCast,
        Complex.ofReal_add, add_sub_cancel_left]
      have hexp : Complex.exp (-2 * Real.pi * (n : ℕ) * (y + u)) =
          Complex.exp (-2 * Real.pi * (n : ℝ) * y) *
            Complex.exp (-((2 * Real.pi * (n : ℝ) : ℝ) * u)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    have hmre : 0 < (((m + 1 : ℕ) : ℂ)).re := by
      rw [Complex.natCast_re]
      exact Nat.cast_pos.mpr (Nat.succ_pos m)
    rw [hsub, integral_const_mul, Complex.integral_cpow_mul_exp_neg_mul_Ioi hmre
      (by positivity : 0 < 2 * Real.pi * (n : ℝ))]
    rw [Nat.cast_add, Nat.cast_one, Complex.Gamma_nat_eq_factorial,
      show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.cpow_natCast,
      one_div, inv_pow, div_eq_mul_inv, mul_comm (m.factorial : ℂ)]
    push_cast
    ring
  have hF_norm : ∀ n : ℕ+,
      (∫ t in Set.Ioi y, ‖F n t‖) =
        ‖a n‖ * Real.exp (-2 * Real.pi * (n : ℝ) * y) *
          ((m.factorial : ℝ) / (2 * Real.pi * (n : ℝ)) ^ (m + 1)) := fun n ↦ by
    rw [himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    simp only [abs_one, one_smul]
    have hcongr : Set.EqOn (fun u : ℝ ↦ ‖F n (y + u)‖)
        (fun u : ℝ ↦ (‖a n‖ * Real.exp (-2 * Real.pi * (n : ℝ) * y)) *
          (u ^ (((m + 1 : ℝ)) - 1) * Real.exp (-((2 * Real.pi * (n : ℝ)) * u))))
        (Set.Ioi 0) := by
      intro u hu
      dsimp only [F]
      have hexp_c : ‖Complex.exp (-2 * Real.pi * (n : ℕ) * (y + u))‖ =
          Real.exp (-2 * Real.pi * (n : ℝ) * y) * Real.exp (-((2 * Real.pi * (n : ℝ)) * u)) := by
        rw [show (-2 * Real.pi * (n : ℕ) * (y + u) : ℂ) =
          ((-2 * Real.pi * (n : ℝ) * (y + u) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_ofReal, ← Real.exp_add]
        congr 1; ring
      have hu_c : ‖((y + u : ℝ) - y : ℂ) ^ m‖ = u ^ (((m + 1 : ℝ)) - 1) := by
        rw [norm_pow, Complex.ofReal_add, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg hu.le, add_sub_cancel_right, Real.rpow_natCast]
      rw [norm_mul, norm_mul, hu_c, Complex.ofReal_add, hexp_c]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity)
        (by positivity : 0 < 2 * Real.pi * (n : ℝ)),
      Real.Gamma_nat_eq_factorial, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast, one_div, inv_pow]
    ring
  have hF_sum : Summable (fun n : ℕ+ ↦ ∫ t in Set.Ioi y, ‖F n t‖) := by
    have hq_lt : ‖Function.Periodic.qParam 1 (imagUpper y : ℂ)‖ < 1 :=
      Function.Periodic.norm_qParam_lt_one one_pos (imagUpper y).im_pos
    refine ((summable_norm_of_hconv hconv hq_lt).mul_left
      ((m.factorial : ℝ) / (2 * Real.pi) ^ (m + 1))).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [hF_norm n, qParam_one_imagUpper_pow hy n, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    have hn1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) ^ (m + 1) := one_le_pow₀ (by exact_mod_cast n.pos)
    calc
      ‖a n‖ * Real.exp (-2 * Real.pi * (n : ℝ) * y) *
          ((m.factorial : ℝ) / ((2 * Real.pi) ^ (m + 1) * (n : ℝ) ^ (m + 1)))
          ≤ ‖a n‖ * Real.exp (-2 * Real.pi * (n : ℝ) * y) *
              ((m.factorial : ℝ) / ((2 * Real.pi) ^ (m + 1) * 1)) := by gcongr
      _ = ((m.factorial : ℝ) / (2 * Real.pi) ^ (m + 1)) *
          (‖a n‖ * Real.exp (-2 * Real.pi * (n : ℝ) * y)) := by ring
  have hswap := (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq
  have htsum_eq : (∫ t in Set.Ioi y, ∑' n : ℕ+, F n t) =
      ∫ t in Set.Ioi y, (t - y : ℂ) ^ m * fourierSeriesF a (imagUpper t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [fourierSeriesF_apply, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [F]
    rw [qParam_one_imagUpper_pow (hy.trans ht) n, Complex.ofReal_exp]
    push_cast; ring
  rw [← htsum_eq, ← hswap, eichlerSeries_apply, hkm, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [hF_val n, qParam_one_imagUpper_pow hy n, Complex.ofReal_exp]
  have hm_fact : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  dsimp only [m] at hm_fact ⊢
  rw [mul_pow]
  field_simp [hm_fact, hn0, h2pi]
  push_cast; ring

private lemma fricke_eichlerSeries_imagUpper_eq_integral {a : ℕ → ℂ} {k N : ℕ} {ε : ℂ}
    (hk : 2 ≤ k) (hN : 1 ≤ N) (hε : ε = 1 ∨ ε = -1)
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    (hfricke : ∀ τ : ℍ, fourierSeriesF a (frickeInv N τ) =
      ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ k * fourierSeriesF a τ)
    {y : ℝ} (hy : 0 < y) :
    ((-1 : ℂ) ^ (k - 1) * ε * (-Complex.I * (imagUpper y : ℂ) * Real.sqrt N) ^ ((k : ℤ) - 2)) *
        eichlerSeries a k (frickeInv N (imagUpper y)) =
      -(((2 * Real.pi : ℂ) ^ (k - 1) / ((k - 2).factorial : ℂ)) *
        ∫ t in Set.Ioo 0 y, (t - y : ℂ) ^ (k - 2) * fourierSeriesF a (imagUpper t)) := by
  let m : ℕ := k - 2
  have hk_m : k = m + 2 := by omega
  have hy' : 0 < 1 / ((N : ℝ) * y) := by positivity
  rw [frickeInv_imagUpper hN hy, eichlerSeries_imagUpper_eq_integral hk hconv hy']
  let f : ℝ → ℝ := fun t ↦ 1 / ((N : ℝ) * t)
  have himage : Set.Ioi (1 / ((N : ℝ) * y)) = f '' Set.Ioo 0 y := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, f]
    constructor
    · intro hu
      have hu_pos : 0 < u := lt_trans hy' hu
      have hprod : 1 < u * ((N : ℝ) * y) := (div_lt_iff₀ (by positivity)).mp hu
      refine ⟨1 / ((N : ℝ) * u), ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩,
        ?_⟩
      field_simp [hu_pos.ne', show (N : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
    · rintro ⟨t, ⟨ht0, hty⟩, rfl⟩
      exact one_div_lt_one_div_of_lt (by positivity)
        (mul_lt_mul_of_pos_left hty (Nat.cast_pos.mpr hN))
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) y,
      HasDerivWithinAt f (-1 / ((N : ℝ) * t ^ 2)) (Set.Ioo 0 y) t := by
    intro t ht
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ht0 : t ≠ 0 := ht.1.ne'
    have hmul : HasDerivAt (fun x : ℝ ↦ (N : ℝ) * x) (N : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (N : ℝ)
    refine ((hmul.inv (mul_ne_zero hN0 ht0)).hasDerivWithinAt (s := Set.Ioo 0 y)).congr_deriv ?_
      |>.congr (fun x _ ↦ by simp [f]) (by simp [f])
    field_simp [hN0, ht0]
  have hinj : InjOn f (Set.Ioo 0 y) := fun t₁ _ t₂ _ h ↦ by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [f] at h
    exact mul_left_cancel₀ hN0 (by simpa using congrArg Inv.inv h)
  have hsub : (∫ u in Set.Ioi (1 / ((N : ℝ) * y)),
      (u - (1 / ((N : ℝ) * y) : ℝ) : ℂ) ^ m * fourierSeriesF a (imagUpper u)) =
      ∫ t in Set.Ioo 0 y,
        ((1 / ((N : ℝ) * t ^ 2) : ℝ) : ℂ) *
          ((f t - (1 / ((N : ℝ) * y) : ℝ) : ℂ) ^ m * fourierSeriesF a (imagUpper (f t))) := by
    rw [himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hpos : 0 ≤ (N : ℝ) * t ^ 2 := by positivity
    rw [abs_div, abs_neg, abs_one, abs_of_nonneg hpos, Complex.real_smul]
  rw [hsub]
  have hzpow : (-Complex.I * (imagUpper y : ℂ) * Real.sqrt N) ^ ((k : ℤ) - 2) =
      (y * Real.sqrt N : ℂ) ^ m := by
    rw [show (k : ℤ) - 2 = (m : ℤ) by omega, zpow_natCast, coe_imagUpper hy]
    congr 1
    calc
      -Complex.I * (Complex.I * y) * Real.sqrt N
          = -(Complex.I * Complex.I) * y * Real.sqrt N := by ring
      _ = (y * Real.sqrt N : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [hzpow, ← mul_assoc, mul_comm (_ * ε * _), mul_assoc _ _ (∫ t in Set.Ioo 0 y, _),
    ← integral_const_mul, ← mul_neg]
  congr 1
  rw [← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqrt : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; push_cast; rfl
  dsimp only [f]
  rw [fricke_imagUpper_eq hN hfricke ht.1]
  have hdiff : ((1 / ((N : ℝ) * t) : ℝ) : ℂ) - ((1 / ((N : ℝ) * y) : ℝ) : ℂ) =
      -((t - y : ℂ) / ((N : ℂ) * t * y)) := by
    push_cast; field_simp [hN0, ht0, hy0]; ring
  rw [hdiff]
  dsimp only [m]
  rw [neg_eq_neg_one_mul ((t - y : ℂ) / ((N : ℂ) * t * y))]
  simp only [mul_pow, div_pow]
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hneg1 : (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ (k - 2) = -1 := by
    rw [← pow_add, show (k - 1) + (k - 2) = 2 * (k - 2) + 1 by omega, pow_add, pow_mul]; norm_num
  have hsqrt_pow : (Real.sqrt N : ℂ) ^ (k - 2) * (Real.sqrt N : ℂ) ^ k = (N : ℂ) ^ (k - 1) := by
    rw [← pow_add, show (k - 2) + k = 2 * (k - 1) by omega, pow_mul, hsqrt]
  have hk_pow_t : (t : ℂ) ^ k = (t : ℂ) ^ 2 * (t : ℂ) ^ (k - 2) := by
    rw [← pow_add, show 2 + (k - 2) = k by omega]
  have hN_pow : (N : ℂ) ^ (k - 1) = (N : ℂ) * (N : ℂ) ^ (k - 2) := by
    rw [mul_comm, ← pow_succ, show k - 2 + 1 = k - 1 by omega]
  push_cast
  calc
    (-1 : ℂ) ^ (k - 1) * ε * ((y : ℂ) ^ (k - 2) * (Real.sqrt N : ℂ) ^ (k - 2)) *
        ((1 / ((N : ℂ) * t ^ 2)) *
          ((-1 : ℂ) ^ (k - 2) * ((t - y : ℂ) ^ (k - 2) /
            ((N : ℂ) ^ (k - 2) * t ^ (k - 2) * y ^ (k - 2))) *
            (ε * ((t : ℂ) ^ k * (Real.sqrt N : ℂ) ^ k) * fourierSeriesF a (imagUpper t))))
        = ((-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ (k - 2)) * (ε * ε) *
            (((Real.sqrt N : ℂ) ^ (k - 2) * (Real.sqrt N : ℂ) ^ k) / (N : ℂ) ^ (k - 1)) *
            ((t : ℂ) ^ k / ((t : ℂ) ^ 2 * (t : ℂ) ^ (k - 2))) *
            ((y : ℂ) ^ (k - 2) / (y : ℂ) ^ (k - 2)) *
            ((t - y : ℂ) ^ (k - 2) * fourierSeriesF a (imagUpper t)) := by
          rw [hN_pow]; ring
    _ = -((t - y : ℂ) ^ (k - 2) * fourierSeriesF a (imagUpper t)) := by
      rw [hneg1, hε2, hsqrt_pow, div_self (pow_ne_zero _ hN0), hk_pow_t,
        div_self (mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ ht0)),
        div_self (pow_ne_zero _ hy0)]
      ring

private lemma mellinLambda_nat_add_one {a : ℕ → ℂ} {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ m * fourierSeriesF a (imagUpper t) =
      ((m.factorial : ℂ) / (2 * Real.pi : ℂ) ^ (m + 1)) * eichlerL a N (m + 1) := by
  have hm_fact : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hNpow : (N : ℂ) ^ (-((m : ℂ) + 1) / 2) * (N : ℂ) ^ (((m : ℂ) + 1) / 2) = 1 := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega)),
      show -((m : ℂ) + 1) / 2 + ((m : ℂ) + 1) / 2 = 0 by ring, Complex.cpow_zero]
  have hint :
      (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ m * fourierSeriesF a (imagUpper t)) =
        ∫ y in Set.Ioi (0 : ℝ), fourierSeriesF a (imagUpper y) * (y : ℂ) ^ (((m : ℂ) + 1) - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
      rw [add_sub_cancel_right, Complex.cpow_natCast, mul_comm]
  rw [eichlerL_apply, mellinLambda_apply, ← hint, Complex.Gamma_nat_eq_factorial,
    show (2 * Real.pi : ℂ) ^ ((m : ℂ) + 1) = (2 * Real.pi : ℂ) ^ (m + 1) by
      rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.cpow_natCast]]
  calc
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ m * fourierSeriesF a (imagUpper t)
        = ((N : ℂ) ^ (-((m : ℂ) + 1) / 2) * (N : ℂ) ^ (((m : ℂ) + 1) / 2)) *
            ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ m * fourierSeriesF a (imagUpper t) := by
          rw [hNpow, one_mul]
    _ = ((m.factorial : ℂ) / (2 * Real.pi : ℂ) ^ (m + 1)) *
          ((N : ℂ) ^ (-((m : ℂ) + 1) / 2) * (2 * Real.pi : ℂ) ^ (m + 1) * (m.factorial : ℂ)⁻¹ *
            ((N : ℂ) ^ (((m : ℂ) + 1) / 2) *
              ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ m * fourierSeriesF a (imagUpper t))) := by
      field_simp [hm_fact, pow_ne_zero (m + 1) h2pi]

private lemma integrable_finsetSum_of {α E ι : Type*} [NormedAddCommGroup E]
    {m : MeasurableSpace α} {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma eichlerSeries_sub_fricke_imagUpper {a : ℕ → ℂ} {k N : ℕ} {ε : ℂ}
    (hk : 2 ≤ k) (hN : 1 ≤ N) (hε : ε = 1 ∨ ε = -1)
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    (hfricke : ∀ τ : ℍ, fourierSeriesF a (frickeInv N τ) =
      ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ k * fourierSeriesF a τ)
    {y : ℝ} (hy : 0 < y) :
    eichlerSeries a k (imagUpper y) -
        ((-1 : ℂ) ^ (k - 1) * ε *
          (-Complex.I * (imagUpper y : ℂ) * Real.sqrt N) ^ ((k : ℤ) - 2)) *
          eichlerSeries a k (frickeInv N (imagUpper y)) =
      ∑ r ∈ Finset.range (k - 1),
        (eichlerL a N ((k : ℂ) - r - 1) / (r.factorial : ℂ)) *
          (2 * Real.pi * Complex.I * (imagUpper y : ℂ)) ^ r := by
  let m : ℕ := k - 2
  have hkm : k - 1 = m + 1 := by omega
  let g : ℝ → ℂ := fun t ↦ (t - y : ℂ) ^ m * fourierSeriesF a (imagUpper t)
  have hk1 : 1 ≤ k := by omega
  have hg_terms : ∀ r : ℕ, r ≤ m →
      IntegrableOn
        (fun t : ℝ ↦ ((m.choose r : ℂ) * (-(y : ℂ)) ^ r) *
          ((t : ℂ) ^ (m - r) * fourierSeriesF a (imagUpper t)))
        (Set.Ioi 0) := fun r _ ↦ by
    have hbase := integrableOn_imagUpper_cpow hk1 hN hε hconv hfricke (((m - r : ℕ) : ℂ) + 1)
    have hmul : IntegrableOn
        (fun t : ℝ ↦ ((m.choose r : ℂ) * (-(y : ℂ)) ^ r) *
          (fourierSeriesF a (imagUpper t) * (t : ℂ) ^ (((m - r : ℕ) : ℂ) + 1 - 1)))
        (Set.Ioi 0) := hbase.const_mul _
    refine hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [add_sub_cancel_right, Complex.cpow_natCast]; ring
  have hg_sum_eq : ∀ t : ℝ, g t = ∑ r ∈ Finset.range (m + 1),
      ((m.choose r : ℂ) * (-(y : ℂ)) ^ r) *
        ((t : ℂ) ^ (m - r) * fourierSeriesF a (imagUpper t)) := fun t ↦ by
    dsimp only [g]
    rw [show (t : ℂ) - y = -(y : ℂ) + t by ring, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    have hsum_int : IntegrableOn (fun t : ℝ ↦ ∑ r ∈ Finset.range (m + 1),
        ((m.choose r : ℂ) * (-(y : ℂ)) ^ r) *
          ((t : ℂ) ^ (m - r) * fourierSeriesF a (imagUpper t))) (Set.Ioi 0) :=
      integrable_finsetSum_of _ fun r hr ↦
        hg_terms r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    exact hsum_int.congr_fun (fun t _ ↦ (hg_sum_eq t).symm) measurableSet_Ioi
  have hsplit : (∫ t in Set.Ioo 0 y, g t) + ∫ t in Set.Ioi y, g t = ∫ t in Set.Ioi 0, g t := by
    rw [← integral_Ioc_eq_integral_Ioo, ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hg_int.mono_set Set.Ioc_subset_Ioi_self)
      (hg_int.mono_set (Set.Ioi_subset_Ioi hy.le)), Set.Ioc_union_Ioi_eq_Ioi hy.le]
  rw [eichlerSeries_imagUpper_eq_integral hk hconv hy,
    fricke_eichlerSeries_imagUpper_eq_integral hk hN hε hconv hfricke hy, sub_neg_eq_add,
    ← mul_add, add_comm (∫ t in Set.Ioi y, _), hsplit]
  have hint_sum : (∫ t in Set.Ioi 0, g t) = ∑ r ∈ Finset.range (m + 1),
      ((m.choose r : ℂ) * (-(y : ℂ)) ^ r) *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (m - r) * fourierSeriesF a (imagUpper t) := by
    simp_rw [hg_sum_eq]
    rw [integral_finsetSum _ fun r hr ↦ hg_terms r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
    exact Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
  rw [hint_sum, Finset.mul_sum, hkm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [mellinLambda_nat_add_one hN (m - r)]
  have hm_fact : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hchoose : (m.choose r : ℂ) * (r.factorial : ℂ) * ((m - r).factorial : ℂ) =
      (m.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr_le
  have hpow2pi : (2 * Real.pi : ℂ) ^ (m + 1) =
      (2 * Real.pi : ℂ) ^ (m - r + 1) * (2 * Real.pi : ℂ) ^ r := by
    rw [← pow_add]; congr 1; omega
  have hkr : (k : ℂ) - (r : ℂ) - 1 = ((m - r : ℕ) : ℂ) + 1 := by
    rw [Nat.cast_sub hr_le]
    dsimp only [m]
    rw [Nat.cast_sub hk]
    push_cast
    ring
  have hiy : (2 * Real.pi * Complex.I * (imagUpper y : ℂ)) ^ r =
      (2 * Real.pi : ℂ) ^ r * (-(y : ℂ)) ^ r := by
    rw [coe_imagUpper hy, ← mul_pow]
    congr 1
    calc
      2 * (Real.pi : ℂ) * Complex.I * (Complex.I * y)
          = 2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * y := by ring
      _ = (2 * Real.pi : ℂ) * (-(y : ℂ)) := by rw [Complex.I_mul_I]; ring
  have hr_fact : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h2pi_mr : (2 * Real.pi : ℂ) ^ (m - r + 1) ≠ 0 := pow_ne_zero _ h2pi
  rw [hkr, hiy]
  dsimp only [m] at hchoose hpow2pi hm_fact ⊢
  rw [hpow2pi]
  calc
    (2 * Real.pi : ℂ) ^ (k - 2 - r + 1) * (2 * Real.pi : ℂ) ^ r / ((k - 2).factorial : ℂ) *
        (((k - 2).choose r : ℂ) * (-(y : ℂ)) ^ r *
          (((k - 2 - r).factorial : ℂ) / (2 * Real.pi : ℂ) ^ (k - 2 - r + 1) *
            eichlerL a N ((k - 2 - r : ℕ) + 1)))
        = ((((k - 2).choose r : ℂ) * (r.factorial : ℂ) * ((k - 2 - r).factorial : ℂ)) /
              ((k - 2).factorial : ℂ)) *
            ((2 * Real.pi : ℂ) ^ (k - 2 - r + 1) / (2 * Real.pi : ℂ) ^ (k - 2 - r + 1)) *
            (eichlerL a N ((k - 2 - r : ℕ) + 1) / (r.factorial : ℂ)) *
            ((2 * Real.pi : ℂ) ^ r * (-(y : ℂ)) ^ r) := by
          field_simp [hm_fact, hr_fact, h2pi_mr]
    _ = (eichlerL a N ((k - 2 - r : ℕ) + 1) / (r.factorial : ℂ)) *
          ((2 * Real.pi : ℂ) ^ r * (-(y : ℂ)) ^ r) := by
      rw [hchoose, div_self hm_fact, div_self h2pi_mr, one_mul, one_mul]

/-! ### 5. Analytic Continuation, Sum Folding, and `eichlerFricke_relation` -/

private lemma differentiableOn_eichlerSeries_aux {a : ℕ → ℂ} (k : ℕ)
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ))) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑' n : ℕ+, (a n / (n : ℂ) ^ (k - 1)) * Function.Periodic.qParam 1 z ^ (n : ℕ))
      {z : ℂ | 0 < z.im} :=
  @differentiableOn_tsum_pnat (fun n ↦ a n / (n : ℂ) ^ (k - 1))
    (fun _ hq ↦ summable_eichler_of_hconv k hconv hq)

private lemma eichlerSeries_sub_fricke_eq {a : ℕ → ℂ} {k N : ℕ} {ε : ℂ}
    (hk : 2 ≤ k) (hN : 1 ≤ N) (hε : ε = 1 ∨ ε = -1)
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    (hfricke : ∀ τ : ℍ, fourierSeriesF a (frickeInv N τ) =
      ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ k * fourierSeriesF a τ)
    (τ : ℍ) :
    eichlerSeries a k τ -
        ((-1 : ℂ) ^ (k - 1) * ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ ((k : ℤ) - 2)) *
          eichlerSeries a k (frickeInv N τ) =
      ∑ r ∈ Finset.range (k - 1),
        (eichlerL a N ((k : ℂ) - r - 1) / (r.factorial : ℂ)) *
          (2 * Real.pi * Complex.I * (τ : ℂ)) ^ r := by
  let D : Set ℂ := {z : ℂ | 0 < z.im}
  let g_eichler : ℂ → ℂ := fun z ↦
    ∑' n : ℕ+, (a n / (n : ℂ) ^ (k - 1)) * Function.Periodic.qParam 1 z ^ (n : ℕ)
  let w : ℂ → ℂ := fun z ↦ -1 / ((N : ℂ) * z)
  have hg_diff : DifferentiableOn ℂ g_eichler D := differentiableOn_eichlerSeries_aux k hconv
  have hw_map : MapsTo w D D := fun z hz ↦ by
    have hz_im : 0 < z.im := hz
    have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_im
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hns_z : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz_ne).ne'
    have him : (-1 / ((N : ℂ) * z)).im =
        ((N : ℝ) * z.im) / Complex.normSq ((N : ℂ) * z) := by
      simp only [neg_div, Complex.neg_im, Complex.div_im, Complex.one_im, Complex.one_re,
        Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
        sub_zero, zero_div, Complex.normSq_mul, Complex.normSq_natCast]
      field_simp [hN0, hns_z]
      ring
    change 0 < (w z).im
    dsimp only [w]
    rw [him]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hns : 0 < Complex.normSq ((N : ℂ) * z) :=
      Complex.normSq_pos.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hz_ne)
    positivity
  have hw_diff : DifferentiableOn ℂ w D := fun z hz ↦ by
    have hz_im : 0 < z.im := hz
    have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_im
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact ((differentiableAt_const (-1 : ℂ)).div
      ((differentiableAt_const (N : ℂ)).mul differentiableAt_id)
      (mul_ne_zero hN0 hz_ne)).differentiableWithinAt
  have hA_diff : DifferentiableOn ℂ
      (fun z : ℂ ↦ (-1 : ℂ) ^ (k - 1) * ε * (-Complex.I * z * Real.sqrt N) ^ (k - 2)) D :=
    (Differentiable.const_mul
      ((((differentiable_const (-Complex.I)).mul differentiable_id).mul_const
        (Real.sqrt N : ℂ)).pow (k - 2)) _).differentiableOn
  have hlhs_diff : DifferentiableOn ℂ
      (fun z ↦ g_eichler z -
        ((-1 : ℂ) ^ (k - 1) * ε * (-Complex.I * z * Real.sqrt N) ^ (k - 2)) *
          g_eichler (w z)) D :=
    hg_diff.sub (hA_diff.mul (hg_diff.comp hw_diff hw_map))
  have hrhs_diff : DifferentiableOn ℂ
      (fun z ↦ ∑ r ∈ Finset.range (k - 1),
        (eichlerL a N ((k : ℂ) - r - 1) / (r.factorial : ℂ)) *
          (2 * Real.pi * Complex.I * z) ^ r) D :=
    DifferentiableOn.fun_sum fun r _ ↦ (Differentiable.const_mul
      (((differentiable_const (2 * Real.pi * Complex.I)).mul differentiable_id).pow r)
      _).differentiableOn
  let u : ℕ → ℂ := fun n ↦ Complex.I * (1 + 1 / ((n : ℝ) + 1) : ℝ)
  have hu_ne : ∀ n : ℕ, u n ≠ Complex.I := fun n h ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have him := congrArg Complex.im h
    simp only [u, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add] at him
    linarith
  have hu_lim : Tendsto u atTop (𝓝 Complex.I) := by
    have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at ht
    simpa [u] using
      tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)
  have hI_mem : Complex.I ∈ D := by simp [D]
  have heq_on := Complex.eqOn_of_tendsto_eq
    (isOpen_lt continuous_const Complex.continuous_im)
    (convex_halfSpace_im_gt 0).isPreconnected
    hlhs_diff hrhs_diff hI_mem hu_ne hu_lim fun n ↦ by
      let y : ℝ := 1 + 1 / ((n : ℝ) + 1)
      have hy : 0 < y := by positivity
      have hun : u n = (imagUpper y : ℂ) := (coe_imagUpper hy).symm
      have hwn : w (u n) = (frickeInv N (imagUpper y) : ℂ) := by rw [hun, coe_frickeInv hN]
      change g_eichler (u n) -
          ((-1 : ℂ) ^ (k - 1) * ε * (-Complex.I * u n * Real.sqrt N) ^ (k - 2)) *
            g_eichler (w (u n)) =
        ∑ r ∈ Finset.range (k - 1),
          (eichlerL a N ((k : ℂ) - r - 1) / (r.factorial : ℂ)) *
            (2 * Real.pi * Complex.I * u n) ^ r
      rw [hwn, hun]
      have hg1 : g_eichler (imagUpper y : ℂ) = eichlerSeries a k (imagUpper y) := rfl
      have hg2 : g_eichler (frickeInv N (imagUpper y) : ℂ) =
          eichlerSeries a k (frickeInv N (imagUpper y)) := rfl
      rw [hg1, hg2, ← zpow_natCast (-Complex.I * (imagUpper y : ℂ) * Real.sqrt N) (k - 2),
        show ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 by omega]
      exact eichlerSeries_sub_fricke_imagUpper hk hN hε hconv hfricke hy
  have hτ := heq_on (τ.im_pos : (τ : ℂ) ∈ D)
  have hwτ : w (τ : ℂ) = (frickeInv N τ : ℂ) := (coe_frickeInv hN τ).symm
  dsimp only at hτ
  rw [hwτ] at hτ
  have hg1 : g_eichler (τ : ℂ) = eichlerSeries a k τ := rfl
  have hg2 : g_eichler (frickeInv N τ : ℂ) = eichlerSeries a k (frickeInv N τ) := rfl
  rw [hg1, hg2, ← zpow_natCast (-Complex.I * (τ : ℂ) * Real.sqrt N) (k - 2),
    show ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 by omega] at hτ
  exact hτ

private lemma eichlerL_functional_term_eq {a : ℕ → ℂ} {k N : ℕ} {ε : ℂ}
    (hk : 2 ≤ k) (hN : 1 ≤ N) (hε : ε = 1 ∨ ε = -1)
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    (hfricke : ∀ τ : ℍ, fourierSeriesF a (frickeInv N τ) =
      ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ k * fourierSeriesF a τ)
    {m : ℕ} (hm : m < k - 1) (τ : ℍ) :
    (eichlerL a N ((k : ℂ) - ((k - 2 - m : ℕ) : ℂ) - 1) / ((k - 2 - m).factorial : ℂ)) *
        (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (k - 2 - m) =
      -((-1 : ℂ) ^ (k - 1) * ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ ((k : ℤ) - 2)) *
        ((eichlerL a N ((k : ℂ) - m - 1) / (m.factorial : ℂ)) *
          (2 * Real.pi * Complex.I * (frickeInv N τ : ℂ)) ^ m) := by
  let r : ℕ := k - 2 - m
  have hrm : r + m = k - 2 := by omega
  have hk_cast : (r : ℂ) + m = (k : ℂ) - 2 := by
    rw [← Nat.cast_add, hrm, Nat.cast_sub hk]
    norm_num
  have hkr1 : (k : ℂ) - (r : ℂ) - 1 = (m : ℂ) + 1 := by linear_combination -hk_cast
  have hkm1 : (k : ℂ) - (m : ℂ) - 1 = (r : ℂ) + 1 := by linear_combination -hk_cast
  have hfeq := mellinLambda_functional_equation (by omega : 1 ≤ k) hN hε hconv hfricke
    ((m : ℂ) + 1)
  rw [show (k : ℂ) - ((m : ℂ) + 1) = (r : ℂ) + 1 by linear_combination hkm1] at hfeq
  have hm_fact : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hr_fact : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hm_L : eichlerL a N ((m : ℂ) + 1) =
      (N : ℂ) ^ (-((m : ℂ) + 1) / 2) * (2 * Real.pi : ℂ) ^ (m + 1) * (m.factorial : ℂ)⁻¹ *
        mellinLambda a N ((m : ℂ) + 1) := by
    rw [eichlerL_apply, Complex.Gamma_nat_eq_factorial,
      show (2 * Real.pi : ℂ) ^ ((m : ℂ) + 1) = (2 * Real.pi : ℂ) ^ (m + 1) by
        rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.cpow_natCast]]
  have hr_L : eichlerL a N ((r : ℂ) + 1) =
      (N : ℂ) ^ (-((r : ℂ) + 1) / 2) * (2 * Real.pi : ℂ) ^ (r + 1) * (r.factorial : ℂ)⁻¹ *
        mellinLambda a N ((r : ℂ) + 1) := by
    rw [eichlerL_apply, Complex.Gamma_nat_eq_factorial,
      show (2 * Real.pi : ℂ) ^ ((r : ℂ) + 1) = (2 * Real.pi : ℂ) ^ (r + 1) by
        rw [show (r : ℂ) + 1 = ((r + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.cpow_natCast]]
  change (eichlerL a N ((k : ℂ) - (r : ℂ) - 1) / (r.factorial : ℂ)) *
      (2 * Real.pi * Complex.I * (τ : ℂ)) ^ r =
    -((-1 : ℂ) ^ (k - 1) * ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ ((k : ℤ) - 2)) *
      ((eichlerL a N ((k : ℂ) - m - 1) / (m.factorial : ℂ)) *
        (2 * Real.pi * Complex.I * (frickeInv N τ : ℂ)) ^ m)
  rw [hkr1, hkm1, hm_L, hfeq, hr_L, coe_frickeInv hN τ]
  have hfr_simp : 2 * Real.pi * Complex.I * (-1 / ((N : ℂ) * (τ : ℂ))) =
      (2 * Real.pi : ℂ) / ((N : ℂ) * (Complex.I * (τ : ℂ))) := by
    field_simp [hN0, hτ0, Complex.I_ne_zero]
    rw [sq, Complex.I_mul_I]
    ring
  have hpow_tau : (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ ((k : ℤ) - 2) =
      (-1 : ℂ) ^ (k - 2) * (Complex.I * (τ : ℂ)) ^ (k - 2) * (Real.sqrt N : ℂ) ^ (k - 2) := by
    rw [show (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) by omega, zpow_natCast,
      show -Complex.I * (τ : ℂ) * Real.sqrt N = (-1 : ℂ) * (Complex.I * (τ : ℂ)) * Real.sqrt N
        by ring, mul_pow, mul_pow]
  have hN_eq : (N : ℂ) ^ (-((m : ℂ) + 1) / 2) =
      (Real.sqrt N : ℂ) ^ (k - 2) * (N : ℂ) ^ (-((r : ℂ) + 1) / 2) / (N : ℂ) ^ m := by
    rw [← Complex.cpow_natCast (Real.sqrt N : ℂ) (k - 2), sqrt_nat_cpow hN _,
      ← Complex.cpow_add _ _ hN0, ← Complex.cpow_natCast (N : ℂ) m, ← Complex.cpow_sub _ _ hN0]
    congr 1
    have hk_eq : ((k - 2 : ℕ) : ℂ) = (r : ℂ) + m := by rw [← hrm]; push_cast; rfl
    rw [hk_eq]
    ring
  have hI_tau : (Complex.I * (τ : ℂ)) ^ (k - 2) =
      (Complex.I * (τ : ℂ)) ^ r * (Complex.I * (τ : ℂ)) ^ m := by rw [← hrm, pow_add]
  have hneg_sign : (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ (k - 2) = -1 := by
    rw [← pow_add, show (k - 1) + (k - 2) = 2 * (k - 2) + 1 by omega, pow_add, pow_mul]
    norm_num
  have hpi_m : (2 * Real.pi : ℂ) ^ (m + 1) = (2 * Real.pi : ℂ) ^ m * (2 * Real.pi : ℂ) :=
    pow_succ _ _
  have hpi_r : (2 * Real.pi : ℂ) ^ (r + 1) = (2 * Real.pi : ℂ) ^ r * (2 * Real.pi : ℂ) :=
    pow_succ _ _
  have htau_r : (2 * Real.pi * Complex.I * (τ : ℂ)) ^ r =
      (2 * Real.pi : ℂ) ^ r * (Complex.I * (τ : ℂ)) ^ r := by
    rw [show (2 * Real.pi * Complex.I * (τ : ℂ) : ℂ) =
      (2 * Real.pi : ℂ) * (Complex.I * (τ : ℂ)) by ring, mul_pow]
  rw [hfr_simp, div_pow, hpow_tau, hN_eq, hI_tau, hpi_m, hpi_r, htau_r,
    show ((N : ℂ) * (Complex.I * (τ : ℂ))) ^ m =
      (N : ℂ) ^ m * (Complex.I * (τ : ℂ)) ^ m from mul_pow _ _ _]
  have hNm : (N : ℂ) ^ m ≠ 0 := pow_ne_zero m hN0
  have hItaum : (Complex.I * (τ : ℂ)) ^ m ≠ 0 :=
    pow_ne_zero m (mul_ne_zero Complex.I_ne_zero hτ0)
  rw [show -((-1 : ℂ) ^ (k - 1) * ε * ((-1 : ℂ) ^ (k - 2) *
      ((Complex.I * (τ : ℂ)) ^ r * (Complex.I * (τ : ℂ)) ^ m) *
      (Real.sqrt N : ℂ) ^ (k - 2))) =
    -((-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ (k - 2)) * ε *
      ((Complex.I * (τ : ℂ)) ^ r * (Complex.I * (τ : ℂ)) ^ m) *
      (Real.sqrt N : ℂ) ^ (k - 2) by ring, hneg_sign]
  field_simp [hm_fact, hr_fact, hNm, hItaum]

/-- **Eichler–Fricke relation** (Proposition 2 of the source paper): for any convergent Fourier
series `F(τ) = ∑_{n ≥ 1} a_n q^n` satisfying the weight-`k` Fricke transformation law at level `N`
with sign `ε ∈ {-1, 1}`, its polynomial-corrected Eichler integral `eichlerH` satisfies
`h(τ) - D = (-1)^(k-1) ε (-iτ√N)^(k-2) h(-1/(Nτ))` for all `τ : ℍ`. -/
theorem eichlerFricke_relation {a : ℕ → ℂ} {k N : ℕ} {ε : ℂ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hε : ε = 1 ∨ ε = -1)
    (hconv : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ a n * q ^ (n : ℕ)))
    (hfricke : ∀ τ : ℍ, fourierSeriesF a (frickeInv N τ) =
      ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ k * fourierSeriesF a τ)
    (τ : ℍ) :
    eichlerH a k N τ - eichlerD a k N τ =
      (-1 : ℂ) ^ (k - 1) * ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ ((k : ℤ) - 2) *
        eichlerH a k N (frickeInv N τ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hodd : ¬ Even 1 := by decide
    rw [eichlerH_apply, eichlerH_apply, eichlerD_of_odd hodd]
    simp only [Nat.sub_self, Nat.zero_div, Finset.range_zero, Finset.sum_empty, sub_zero,
      eichlerSeries_one, hfricke τ, pow_zero, one_mul, pow_one]
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hsqrt_ne : (Real.sqrt N : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
    have hne : -Complex.I * (τ : ℂ) * Real.sqrt N ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) τ.ne_zero) hsqrt_ne
    rw [show ((1 : ℕ) : ℤ) - 2 = -1 by decide, zpow_neg_one]
    calc
      fourierSeriesF a τ
          = (ε * ε) * ((-Complex.I * (τ : ℂ) * Real.sqrt N)⁻¹ *
              (-Complex.I * (τ : ℂ) * Real.sqrt N)) * fourierSeriesF a τ := by
            rw [hε2, inv_mul_cancel₀ hne, mul_one, one_mul]
      _ = ε * (-Complex.I * (τ : ℂ) * Real.sqrt N)⁻¹ *
            (ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) * fourierSeriesF a τ) := by ring
  · have hk_ge2 : 2 ≤ k := hk2
    let term : ℕ → ℍ → ℂ := fun r z ↦
      (eichlerL a N ((k : ℂ) - r - 1) / (r.factorial : ℂ)) *
        (2 * Real.pi * Complex.I * (z : ℂ)) ^ r
    let A : ℂ := (-1 : ℂ) ^ (k - 1) * ε * (-Complex.I * (τ : ℂ) * Real.sqrt N) ^ ((k : ℤ) - 2)
    have hsub := eichlerSeries_sub_fricke_eq hk_ge2 hN hε hconv hfricke τ
    have hk_half_le : k / 2 ≤ k - 1 := by omega
    have hsplit : ∑ r ∈ Finset.range (k - 1), term r τ =
        (∑ r ∈ Finset.range ((k - 1) / 2), term r τ) + eichlerD a k N τ +
          ∑ r ∈ Finset.Ico (k / 2) (k - 1), term r τ := by
      by_cases heven : Even k
      · obtain ⟨q, hq⟩ := heven
        have hq1 : 1 ≤ q := by omega
        have hle1 : (k - 1) / 2 + 1 = k / 2 := by omega
        rw [← Finset.sum_range_add_sum_Ico (f := fun r ↦ term r τ) hk_half_le, ← hle1,
          Finset.sum_range_succ, eichlerD_of_even ⟨q, hq⟩ τ]
        have htermD : term ((k - 1) / 2) τ =
            (eichlerL a N ((k : ℂ) / 2) / ((k / 2 - 1).factorial : ℂ)) *
              (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (k / 2 - 1) := by
          have hidx : (k - 1) / 2 = k / 2 - 1 := by omega
          have hidx2 : (k : ℂ) - ((k / 2 - 1 : ℕ) : ℂ) - 1 = (k : ℂ) / 2 := by
            have hqC : (k : ℂ) = 2 * (q : ℂ) := by rw [hq]; push_cast; ring
            have hdivC : ((k / 2 - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by
              rw [show k / 2 - 1 = q - 1 by omega, Nat.cast_sub hq1]; norm_num
            rw [hqC, hdivC]; ring
          dsimp only [term]
          rw [hidx, hidx2]
        rw [htermD]
      · have hle1 : (k - 1) / 2 = k / 2 := by
          obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp heven
          omega
        rw [← Finset.sum_range_add_sum_Ico (f := fun r ↦ term r τ) hk_half_le, ← hle1,
          eichlerD_of_odd heven τ, add_zero]
    have hfold : ∑ r ∈ Finset.Ico (k / 2) (k - 1), term r τ =
        -(A * ∑ m ∈ Finset.range ((k - 1) / 2), term m (frickeInv N τ)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine (Finset.sum_bij (fun m _ ↦ k - 2 - m) ?_ ?_ ?_ ?_).symm
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_range] at hm₁ hm₂; omega
      · intro r hr; rw [Finset.mem_Ico] at hr; exact ⟨k - 2 - r, Finset.mem_range.mpr (by omega),
          by omega⟩
      · intro m hm
        have hm_lt : m < k - 1 :=
          lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.div_le_self (k - 1) 2)
        dsimp only [A, term]
        convert (eichlerL_functional_term_eq hk_ge2 hN hε hconv hfricke hm_lt τ).symm using 1
        ring
    change eichlerSeries a k τ - A * eichlerSeries a k (frickeInv N τ) =
      ∑ r ∈ Finset.range (k - 1), term r τ at hsub
    rw [hsplit, hfold] at hsub
    rw [eichlerH_apply, eichlerH_apply]
    change (eichlerSeries a k τ - ∑ r ∈ Finset.range ((k - 1) / 2), term r τ) -
        eichlerD a k N τ =
      A * (eichlerSeries a k (frickeInv N τ) -
        ∑ r ∈ Finset.range ((k - 1) / 2), term r (frickeInv N τ))
    linear_combination hsub

end Papers.arxiv_2607_17123
