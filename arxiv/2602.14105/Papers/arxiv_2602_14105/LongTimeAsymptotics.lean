module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, Gonzalo Ordonez,
   "Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem",
   arXiv:2602.14105 (v1), https://arxiv.org/abs/2602.14105v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14105.NonMarkovianAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Long-Time `t⁻³` Saddle-Point Asymptotics (`arXiv:2602.14105`)

Formalization of Sec. 4.2 (`eq1360`--`eq1425`, `fig19`--`fig20`) and App. G (`eqG10`,
`figG1`, `L3291`--`L3347`) from Hatano and Ordonez (`arXiv:2602.14105v1`), including
disproof witnesses and repairs for source discrepancies `eq1420`, `eqG10`, `L3341`, and `L3343`.
-/

public section

namespace Papers.arxiv_2602_14105

open scoped InnerProductSpace Real Topology

noncomputable section

/-! ### Long-Time `t⁻³` Saddle-Point Asymptotics & Errata (`eq1420`--`eq1425`, `appG`) -/

/-- First odd Gaussian moment `∫ s, s exp(-s²) ds = 0`. -/
theorem integral_mul_exp_neg_sq : ∫ s : ℝ, s * Real.exp (-s ^ 2) = 0 := by
  have hi : MeasureTheory.Integrable (fun s : ℝ ↦ s * Real.exp (-s ^ 2)) := by
    simpa using integrable_mul_exp_neg_mul_sq zero_lt_one
  rw [← MeasureTheory.integral_add_compl measurableSet_Ioi hi, Set.compl_Ioi,
    ← integral_comp_neg_Ioi 0, neg_zero]
  have hneg : (∫ s in Set.Ioi (0 : ℝ), (-s) * Real.exp (-(-s) ^ 2)) =
      -∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-s ^ 2) := by
    rw [← MeasureTheory.integral_neg]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring_nf
  linarith

/-- Second Gaussian moment `∫ s, s² exp(-s²) ds = √π / 2`. -/
theorem integral_sq_mul_exp_neg_sq :
    ∫ s : ℝ, s ^ 2 * Real.exp (-s ^ 2) = Real.sqrt Real.pi / 2 := by
  have hi2 : MeasureTheory.Integrable (fun s : ℝ ↦ s ^ 2 * Real.exp (-s ^ 2)) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq zero_lt_one (by norm_num : (-1 : ℝ) < 2)
  have hi0 : MeasureTheory.Integrable (fun s : ℝ ↦ Real.exp (-s ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  have ht0 : Filter.Tendsto (fun s : ℝ ↦ s * Real.exp (-s ^ 2)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
      (Filter.eventually_ge_atTop 0 |>.mono fun s hs ↦ mul_nonneg hs (Real.exp_pos _).le)
      (Filter.eventually_ge_atTop 1 |>.mono fun s hs ↦ by
        simp only [pow_one]
        have hs2 : s ≤ s ^ 2 := by nlinarith
        gcongr)
  have htend : Filter.Tendsto (fun s : ℝ ↦ -(1 / 2 : ℝ) * s * Real.exp (-s ^ 2))
      Filter.atTop (nhds 0) := by
    have h := ht0.const_mul (-(1 / 2 : ℝ))
    rw [mul_zero] at h
    exact h.congr fun s ↦ by ring
  have hderiv : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x * Real.exp (-x ^ 2))
      (-(1 / 2 : ℝ) * Real.exp (-s ^ 2) + s ^ 2 * Real.exp (-s ^ 2)) s := fun s ↦ by
    have h1 := ((hasDerivAt_id s).const_mul (-(1 / 2 : ℝ))).mul ((hasDerivAt_pow 2 s).neg.exp)
    exact h1.congr_deriv (by simp only [id_eq, Pi.neg_apply]; ring)
  have hadd := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun s _ ↦ hderiv s)
    ((hi0.const_mul (-(1 / 2 : ℝ))).add hi2).integrableOn htend
  simp only [mul_zero, zero_mul, sub_zero] at hadd
  rw [MeasureTheory.integral_add (hi0.const_mul _).integrableOn hi2.integrableOn,
    MeasureTheory.integral_const_mul, show (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2)) =
      Real.sqrt Real.pi / 2 by simpa using integral_gaussian_Ioi 1] at hadd
  have hIoi : ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * Real.exp (-s ^ 2) = Real.sqrt Real.pi / 4 := by
    linarith
  rw [← MeasureTheory.integral_add_compl measurableSet_Ioi hi2, Set.compl_Ioi,
    ← integral_comp_neg_Ioi 0, neg_zero]
  have hsym : (∫ s in Set.Ioi (0 : ℝ), (-s) ^ 2 * Real.exp (-(-s) ^ 2)) =
      ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * Real.exp (-s ^ 2) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring_nf
  rw [hsym, hIoi]; ring

/-- Exact Joukowsky saddle-point expansion around `λ = σ` (`σ ∈ {1, -1}`, `L3311`):
`λ + λ⁻¹ = 2σ + σ(λ - σ)² - σ(λ - σ)³ / λ` and `-λ + λ⁻¹ = -2(λ - σ) + (λ - σ)² / λ`. -/
theorem joukowsky_saddle_expansion {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) {lam : ℂ} (hlam : lam ≠ 0) :
    lam + lam⁻¹ = 2 * σ + σ * (lam - σ) ^ 2 - σ * (lam - σ) ^ 3 / lam ∧
      -lam + lam⁻¹ = -2 * (lam - σ) + (lam - σ) ^ 2 / lam := by
  rcases hσ with rfl | rfl <;> constructor <;> field_simp [hlam] <;> ring

/-- Steepest-descent rotated variable `s = e^{-σ i π / 4} √(W t / ℏ) (λ - σ)` (`L3315`). -/
def steepestDescentVar (σ W t ℏ : ℝ) (lam : ℂ) : ℂ :=
  Complex.exp (-(σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) *
    ((Real.sqrt (W * t / ℏ) : ℝ) : ℂ) * (lam - (σ : ℂ))

theorem steepestDescentVar_def (σ W t ℏ : ℝ) (lam : ℂ) :
    steepestDescentVar σ W t ℏ lam =
      Complex.exp (-(σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) *
        ((Real.sqrt (W * t / ℏ) : ℝ) : ℂ) * (lam - (σ : ℂ)) := by rfl

@[simp, grind =]
theorem steepestDescentVar_apply (σ W t ℏ : ℝ) (lam : ℂ) :
    steepestDescentVar σ W t ℏ lam =
      Complex.exp (-(σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) *
        ((Real.sqrt (W * t / ℏ) : ℝ) : ℂ) * (lam - (σ : ℂ)) := by rfl

private lemma exp_sigma_pi_div_four_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) ^ 2 = (σ : ℂ) * Complex.I := by
  rw [← Complex.exp_nat_mul]
  rcases hσ with rfl | rfl
  · rw [show (2 : ℕ) * (((1 : ℝ) : ℂ) * Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp
  · rw [show (2 : ℕ) * (((-1 : ℝ) : ℂ) * Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp

/-- Quadratic Gaussian identity `-(s²) = (i W t / ℏ) σ (λ - σ)²` (`L3315`). -/
theorem steepestDescentVar_sq {σ W t ℏ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hW : 0 ≤ W) (ht : 0 ≤ t)
    (hℏ : 0 < ℏ) (lam : ℂ) :
    -(steepestDescentVar σ W t ℏ lam) ^ 2 =
      Complex.I * (W : ℂ) * (t : ℂ) / (ℏ : ℂ) * ((σ : ℂ) * (lam - (σ : ℂ)) ^ 2) := by
  rw [steepestDescentVar_def, mul_pow, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  have hexp : Complex.exp (-(σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) ^ 2 =
      -((σ : ℂ) * Complex.I) := by
    have hinv : Complex.exp (-(σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) =
        (Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [hinv, inv_pow, exp_sigma_pi_div_four_sq hσ]
    rcases hσ with rfl | rfl <;> simp
  rw [hexp]; push_cast
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
  field_simp [hℏc]

/-- Second-order Gaussian steepest-descent integrand in `s` around `λ = σ` (`L3335`). -/
def saddlePointIntegrand (σ W t ℏ : ℝ) (lam_n : ℂ) (s : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    Complex.exp (2 * (σ : ℂ) * Complex.I * (W : ℂ) * (t : ℂ) / (ℏ : ℂ)) *
    (-2 * Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) * lam_n / (lam_n - (σ : ℂ)) *
      (1 + Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) / (lam_n - (σ : ℂ)) *
        ((Real.sqrt (ℏ / (W * t)) : ℝ) : ℂ) * (s : ℂ)) *
      ((Real.sqrt (ℏ / (W * t)) : ℝ) : ℂ) * (s : ℂ) * Complex.exp (-(s : ℂ) ^ 2)) *
    (Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) *
      ((Real.sqrt (ℏ / (W * t)) : ℝ) : ℂ))

theorem saddlePointIntegrand_def (σ W t ℏ : ℝ) (lam_n : ℂ) (s : ℝ) :
    saddlePointIntegrand σ W t ℏ lam_n s =
      (2 * Real.pi * Complex.I)⁻¹ *
        Complex.exp (2 * (σ : ℂ) * Complex.I * (W : ℂ) * (t : ℂ) / (ℏ : ℂ)) *
        (-2 * Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) * lam_n / (lam_n - (σ : ℂ)) *
          (1 + Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) / (lam_n - (σ : ℂ)) *
            ((Real.sqrt (ℏ / (W * t)) : ℝ) : ℂ) * (s : ℂ)) *
          ((Real.sqrt (ℏ / (W * t)) : ℝ) : ℂ) * (s : ℂ) * Complex.exp (-(s : ℂ) ^ 2)) *
        (Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) *
          ((Real.sqrt (ℏ / (W * t)) : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem saddlePointIntegrand_apply (σ W t ℏ : ℝ) (lam_n : ℂ) (s : ℝ) :
    saddlePointIntegrand σ W t ℏ lam_n s =
      (2 * Real.pi * Complex.I)⁻¹ *
        Complex.exp (2 * (σ : ℂ) * Complex.I * (W : ℂ) * (t : ℂ) / (ℏ : ℂ)) *
        (-2 * Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) * lam_n / (lam_n - (σ : ℂ)) *
          (1 + Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) / (lam_n - (σ : ℂ)) *
            ((Real.sqrt (ℏ / (W * t)) : ℝ) : ℂ) * (s : ℂ)) *
          ((Real.sqrt (ℏ / (W * t)) : ℝ) : ℂ) * (s : ℂ) * Complex.exp (-(s : ℂ) ^ 2)) *
        (Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) *
          ((Real.sqrt (ℏ / (W * t)) : ℝ) : ℂ)) := by rfl

/-- Leading `t^{-3/2}` saddle-point integral contribution around `λ = σ` (`L3341`--`L3343`). -/
def saddlePointContribution (σ W t ℏ : ℝ) (lam_n : ℂ) : ℂ :=
  ∫ s : ℝ, saddlePointIntegrand σ W t ℏ lam_n s

theorem saddlePointContribution_def (σ W t ℏ : ℝ) (lam_n : ℂ) :
    saddlePointContribution σ W t ℏ lam_n =
      ∫ s : ℝ, saddlePointIntegrand σ W t ℏ lam_n s := by rfl

@[simp, grind =]
theorem saddlePointContribution_apply (σ W t ℏ : ℝ) (lam_n : ℂ) :
    saddlePointContribution σ W t ℏ lam_n =
      ∫ s : ℝ, saddlePointIntegrand σ W t ℏ lam_n s := by rfl

private lemma integral_ofReal_complex (f : ℝ → ℝ) :
    (∫ x : ℝ, (f x : ℂ)) = ((∫ x : ℝ, f x : ℝ) : ℂ) :=
  integral_ofReal

/-- Exact steepest-descent integral (`L3341` repaired with `-`, `L3343` repaired with `W`,
and `t⁻³` power-law decay `eq1425` / `L3345`). -/
theorem appG_saddle_point_exact {σ W t ℏ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hW : 0 < W) (ht : 0 < t)
    (hℏ : 0 < ℏ) {lam_n : ℂ} (hlam : lam_n ≠ 0) (hne : lam_n ≠ (σ : ℂ)) :
    let E_n : ℂ := -(W : ℂ) * (lam_n + lam_n⁻¹)
    saddlePointContribution σ W t ℏ lam_n =
        -Complex.exp (2 * (σ : ℂ) * Complex.I * (W : ℂ) * (t : ℂ) / (ℏ : ℂ)) *
          ((Real.sqrt Real.pi : ℝ) : ℂ) *
          Complex.exp (3 * (σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) * lam_n /
          (2 * Real.pi * Complex.I * (lam_n - (σ : ℂ)) ^ 2) *
          (((ℏ / (W * t)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) ∧
      saddlePointContribution σ W t ℏ lam_n =
        Complex.exp (2 * (σ : ℂ) * Complex.I * (W : ℂ) * (t : ℂ) / (ℏ : ℂ)) *
          ((Real.sqrt Real.pi : ℝ) : ℂ) *
          Complex.exp (3 * (σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) * (W : ℂ) /
          (2 * Real.pi * Complex.I * (E_n + 2 * (σ : ℂ) * (W : ℂ))) *
          (((ℏ / (W * t)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) ∧
      ‖saddlePointContribution σ W t ℏ lam_n‖ ^ 2 =
        (ℏ ^ 3 / (4 * Real.pi * W * ‖E_n + 2 * (σ : ℂ) * (W : ℂ)‖ ^ 2)) *
          t ^ (-3 : ℝ) := by
  intro E_n
  have hden : lam_n - (σ : ℂ) ≠ 0 := sub_ne_zero.mpr hne
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let e4 : ℂ := Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ))
  let r : ℂ := ((Real.sqrt (ℏ / (W * t)) : ℝ) : ℂ)
  let c₁ : ℂ := (2 * Real.pi * Complex.I)⁻¹ *
    Complex.exp (2 * (σ : ℂ) * Complex.I * (W : ℂ) * (t : ℂ) / (ℏ : ℂ)) *
    (-2 * e4 ^ 2 * lam_n / (lam_n - (σ : ℂ)) * r ^ 2)
  let c₂ : ℂ := (2 * Real.pi * Complex.I)⁻¹ *
    Complex.exp (2 * (σ : ℂ) * Complex.I * (W : ℂ) * (t : ℂ) / (ℏ : ℂ)) *
    (-2 * e4 ^ 3 * lam_n / (lam_n - (σ : ℂ)) ^ 2 * r ^ 3)
  have h1 : MeasureTheory.Integrable (fun s : ℝ ↦ ((s * Real.exp (-s ^ 2) : ℝ) : ℂ)) :=
    (by simpa using integrable_mul_exp_neg_mul_sq zero_lt_one :
      MeasureTheory.Integrable (fun s : ℝ ↦ s * Real.exp (-s ^ 2))).ofReal
  have h2 : MeasureTheory.Integrable (fun s : ℝ ↦ ((s ^ 2 * Real.exp (-s ^ 2) : ℝ) : ℂ)) :=
    (by simpa using integrable_rpow_mul_exp_neg_mul_sq zero_lt_one (by norm_num : (-1 : ℝ) < 2) :
      MeasureTheory.Integrable (fun s : ℝ ↦ s ^ 2 * Real.exp (-s ^ 2))).ofReal
  have hcongr : (fun s : ℝ ↦ saddlePointIntegrand σ W t ℏ lam_n s) =
      fun s : ℝ ↦ c₁ * ((s * Real.exp (-s ^ 2) : ℝ) : ℂ) +
        c₂ * ((s ^ 2 * Real.exp (-s ^ 2) : ℝ) : ℂ) := by
    funext s; rw [saddlePointIntegrand_apply]
    dsimp only [c₁, c₂, e4, r]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_pow]
    field_simp [hden]; ring
  have heval : saddlePointContribution σ W t ℏ lam_n =
      c₂ * ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) := by
    rw [saddlePointContribution_apply, hcongr,
      MeasureTheory.integral_add (h1.const_mul c₁) (h2.const_mul c₂),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_ofReal_complex, integral_ofReal_complex, integral_mul_exp_neg_sq,
      integral_sq_mul_exp_neg_sq, Complex.ofReal_zero, mul_zero, zero_add]
  have he3 : e4 ^ 3 = Complex.exp (3 * (σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) := by
    dsimp only [e4]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hr3 : r ^ 3 = (((ℏ / (W * t)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    dsimp only [r]; rw [← Complex.ofReal_pow]; congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hpart1 : saddlePointContribution σ W t ℏ lam_n =
      -Complex.exp (2 * (σ : ℂ) * Complex.I * (W : ℂ) * (t : ℂ) / (ℏ : ℂ)) *
        ((Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.exp (3 * (σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) * lam_n /
        (2 * Real.pi * Complex.I * (lam_n - (σ : ℂ)) ^ 2) *
        (((ℏ / (W * t)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [heval]; dsimp only [c₂]; rw [he3, hr3]
    push_cast; field_simp [hden, hpi]
  have hE_eq : E_n + 2 * (σ : ℂ) * (W : ℂ) =
      -(W : ℂ) * (lam_n - (σ : ℂ)) ^ 2 / lam_n := by
    dsimp only [E_n]
    have hσ2 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    field_simp [hlam]; linear_combination (W : ℂ) * hσ2
  have hE_ne : E_n + 2 * (σ : ℂ) * (W : ℂ) ≠ 0 := by
    rw [hE_eq]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hW.ne'))
      (pow_ne_zero 2 hden)) hlam
  have hpart2 : saddlePointContribution σ W t ℏ lam_n =
      Complex.exp (2 * (σ : ℂ) * Complex.I * (W : ℂ) * (t : ℂ) / (ℏ : ℂ)) *
        ((Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.exp (3 * (σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) * (W : ℂ) /
        (2 * Real.pi * Complex.I * (E_n + 2 * (σ : ℂ) * (W : ℂ))) *
        (((ℏ / (W * t)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [hpart1, hE_eq]
    have hWc : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW.ne'
    field_simp [hWc, hlam, hden, hpi]
  refine ⟨hpart1, hpart2, ?_⟩
  rw [hpart2,
    show 2 * (σ : ℂ) * Complex.I * (W : ℂ) * (t : ℂ) / (ℏ : ℂ) =
      ((2 * σ * W * t / ℏ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show 3 * (σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ) =
      ((3 * σ * Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp only [norm_mul, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hW.le,
    Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ ℏ / (W * t)) _),
    Complex.norm_I, Complex.norm_ofNat, mul_one, one_mul]
  rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
    show ((ℏ / (W * t)) ^ (3 / 2 : ℝ)) ^ 2 = (ℏ / (W * t)) ^ 3 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num,
    Real.rpow_neg ht.le]
  field_simp [Real.pi_ne_zero, hW.ne', ht.ne', hE_ne]; norm_num

private lemma bessel_interval_lower {n : ℝ} (hn : 1 ≤ n) :
    (1 / 200 : ℝ) ≤ ∫ u in n..(n + 1), |u * Real.besselJ 1 u| := by
  let g : ℝ → ℝ := fun u ↦ (u * Real.besselJ 0 u) ^ 2 + (u * Real.besselJ 1 u) ^ 2
  have hJ0c : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  have hJ1c : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_natCast 1
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (2 * u * Real.besselJ 0 u ^ 2) u := fun u ↦ by
    have h0 : HasDerivAt (fun x : ℝ ↦ x * Real.besselJ 0 x)
        (1 * Real.besselJ 0 u + u * (-Real.besselJ 1 u)) u :=
      (hasDerivAt_id' u).mul (Real.hasDerivAt_besselJ_zero u)
    have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.besselJ 1 x) (u * Real.besselJ 0 u) u :=
      Real.hasDerivAt_mul_besselJ_one u
    exact ((h0.pow 2).add (h1.pow 2)).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop) (fun u _ ↦ (hg_deriv u).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        rw [interior_Ici] at hu
        rw [(hg_deriv u).deriv]; exact mul_nonneg (mul_nonneg two_pos.le hu.le) (sq_nonneg _)
  have hg1 : (49 / 256 : ℝ) ≤ g 1 := by
    have hb := abs_besselJ_one_sub_half_le 1
    norm_num at hb
    have hJ1 : (7 / 16 : ℝ) ≤ Real.besselJ 1 1 := by linarith [(abs_le.mp hb).1]
    dsimp only [g]
    have hsq1 : (49 / 256 : ℝ) ≤ (1 * Real.besselJ 1 1) ^ 2 := by nlinarith
    linarith [sq_nonneg (1 * Real.besselJ 0 1)]
  by_contra hlt
  push Not at hlt
  have hpt : ∀ a b : ℝ, n ≤ a → a < b → b ≤ n + 1 → (1 / 4 : ℝ) ≤ b - a →
      ∃ x ∈ Set.Icc a b, |x * Real.besselJ 1 x| < 1 / 50 := by
    intro a b hna hab hbn hlen
    by_contra hno
    push Not at hno
    have hc_int : Continuous (fun u : ℝ ↦ |u * Real.besselJ 1 u|) :=
      continuous_abs.comp (continuous_id.mul hJ1c)
    have hmono : ∫ _ in a..b, (1 / 50 : ℝ) ≤ ∫ u in a..b, |u * Real.besselJ 1 u| :=
      intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
        (hc_int.intervalIntegrable a b) fun u hu ↦ hno u hu
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hsub : ∫ u in a..b, |u * Real.besselJ 1 u| ≤
      ∫ u in n..(n + 1), |u * Real.besselJ 1 u| := by
      rw [intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_of_le (by linarith : n ≤ n + 1)]
      exact MeasureTheory.setIntegral_mono_set
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : n ≤ n + 1)).mp
          (hc_int.intervalIntegrable n (n + 1)))
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (MeasureTheory.ae_of_all _ fun u (hu : u ∈ Set.Ioc a b) ↦
          (⟨hna.trans_lt hu.1, hu.2.trans hbn⟩ : u ∈ Set.Ioc n (n + 1)))
    linarith
  obtain ⟨x₁, hx1_mem, hx1⟩ := hpt n (n + 1 / 4) le_rfl (by linarith) (by linarith) (by linarith)
  obtain ⟨x₂, hx2_mem, hx2⟩ :=
    hpt (n + 3 / 4) (n + 1) (by linarith) (by linarith) le_rfl (by linarith)
  rw [Set.mem_Icc] at hx1_mem hx2_mem
  obtain ⟨hx1a, hx1b⟩ := hx1_mem
  obtain ⟨hx2a, hx2b⟩ := hx2_mem
  have hx1_ge : 1 ≤ x₁ := hn.trans hx1a
  have hx1_x2 : x₁ ≤ x₂ := by linarith
  have hlen12 : (1 / 2 : ℝ) ≤ x₂ - x₁ := by linarith
  have hg_x1 : (49 / 256 : ℝ) ≤ g x₁ :=
    hg1.trans (hg_mono (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (by linarith)) hx1_ge)
  have hJ0_sq : (4 / 25 : ℝ) < (x₁ * Real.besselJ 0 x₁) ^ 2 := by
    have h1 : (x₁ * Real.besselJ 1 x₁) ^ 2 < 1 / 2500 := by
      nlinarith [sq_abs (x₁ * Real.besselJ 1 x₁), abs_nonneg (x₁ * Real.besselJ 1 x₁)]
    dsimp only [g] at hg_x1; linarith
  have hJ0_x1_abs : (2 / 5 : ℝ) < |x₁ * Real.besselJ 0 x₁| := by
    nlinarith [sq_abs (x₁ * Real.besselJ 0 x₁), abs_nonneg (x₁ * Real.besselJ 0 x₁)]
  have hx1_le : x₁ ≤ 2 * n := by linarith
  have hJ0_x1 : (1 / (5 * n) : ℝ) < |Real.besselJ 0 x₁| := by
    rw [abs_mul, abs_of_pos (show 0 < x₁ by linarith)] at hJ0_x1_abs
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg (Real.besselJ 0 x₁)]
  have hJ0_osc : ∀ u ∈ Set.Icc x₁ x₂, |Real.besselJ 0 u - Real.besselJ 0 x₁| < 1 / (200 * n) := by
    intro u hu
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ Real.hasDerivAt_besselJ_zero s) (hJ1c.neg.intervalIntegrable x₁ u)
    have hbd : |Real.besselJ 0 u - Real.besselJ 0 x₁| ≤ ∫ s in n..(n + 1), |Real.besselJ 1 s| := by
      rw [← hint]
      refine (intervalIntegral.abs_integral_le_integral_abs hu.1).trans ?_
      simp only [abs_neg]
      rw [intervalIntegral.integral_of_le hu.1,
        intervalIntegral.integral_of_le (by linarith : n ≤ n + 1)]
      exact MeasureTheory.setIntegral_mono_set
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : n ≤ n + 1)).mp
          ((continuous_abs.comp hJ1c).intervalIntegrable n (n + 1)))
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (MeasureTheory.ae_of_all _ fun s (hs : s ∈ Set.Ioc x₁ u) ↦
          (⟨hx1a.trans_lt hs.1, hs.2.trans (hu.2.trans hx2b)⟩ : s ∈ Set.Ioc n (n + 1)))
    have hdiv : ∫ s in n..(n + 1), |Real.besselJ 1 s| ≤
        (1 / n) * ∫ s in n..(n + 1), |s * Real.besselJ 1 s| := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by linarith)
        ((continuous_abs.comp hJ1c).intervalIntegrable n (n + 1))
        ((continuous_const.mul (continuous_abs.comp (continuous_id.mul hJ1c))).intervalIntegrable
          n (n + 1))
        fun s hs ↦ by
          rw [Set.mem_Icc] at hs
          have hsn : n ≤ s := hs.1
          rw [abs_mul, abs_of_pos (show 0 < s by linarith), mul_comm s, ← mul_assoc,
            one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
          nlinarith [abs_nonneg (Real.besselJ 1 s)]
    have hmul_lt : (1 / n) * ∫ s in n..(n + 1), |s * Real.besselJ 1 s| < (1 / n) * (1 / 200) :=
      mul_lt_mul_of_pos_left hlt (one_div_pos.mpr (by linarith))
    linarith [show (1 / n) * (1 / 200) = 1 / (200 * n) by ring]
  have hint_J1 : |∫ u in x₁..x₂, u * Real.besselJ 0 u| < 1 / 25 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ Real.hasDerivAt_mul_besselJ_one u)
        ((continuous_id.mul hJ0c).intervalIntegrable x₁ x₂)
    rw [hftc]
    have htri := abs_sub (x₂ * Real.besselJ 1 x₂) (x₁ * Real.besselJ 1 x₁)
    linarith
  have hlower : (1 / 20 : ℝ) ≤ |∫ u in x₁..x₂, u * Real.besselJ 0 u| := by
    have hne0 : Real.besselJ 0 x₁ ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at hJ0_x1
      linarith [show (0 : ℝ) < 1 / (5 * n) by positivity]
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · rw [abs_of_neg hneg] at hJ0_x1
      have hle : ∀ u ∈ Set.Icc x₁ x₂, u * Real.besselJ 0 u ≤ -(1 / 10) := fun u hu ↦ by
        have ho := (abs_lt.mp (hJ0_osc u hu)).2
        have hJu : Real.besselJ 0 u ≤ -(1 / (10 * n)) := by
          have : -(1 / (5 * n)) + 1 / (200 * n) ≤ -(1 / (10 * n)) := by
            rw [show -(1 / (5 * n)) + 1 / (200 * n) = -(39 / (200 * n)) by ring,
              show -(1 / (10 * n)) = -(20 / (200 * n)) by ring]
            gcongr; norm_num
          linarith
        calc u * Real.besselJ 0 u ≤ u * (-(1 / (10 * n))) :=
              mul_le_mul_of_nonneg_left hJu (by linarith [hx1_ge, hu.1])
          _ ≤ n * (-(1 / (10 * n))) := by
              nlinarith [hu.1, hx1a, show 0 < (1 / (10 * n) : ℝ) by positivity]
          _ = -(1 / 10) := by field_simp [show n ≠ 0 by linarith]
      have hm := intervalIntegral.integral_mono_on hx1_x2
        ((continuous_id.mul hJ0c).intervalIntegrable x₁ x₂)
        (intervalIntegrable_const (μ := MeasureTheory.volume)) hle
      simp only [intervalIntegral.integral_const, smul_eq_mul, Pi.mul_apply, id_eq] at hm
      have hle_neg : ∫ u in x₁..x₂, u * Real.besselJ 0 u ≤ -(1 / 20) := by nlinarith
      exact (le_neg.mpr hle_neg).trans (neg_le_abs _)
    · rw [abs_of_pos hpos] at hJ0_x1
      have hge : ∀ u ∈ Set.Icc x₁ x₂, (1 / 10 : ℝ) ≤ u * Real.besselJ 0 u := fun u hu ↦ by
        have ho := (abs_lt.mp (hJ0_osc u hu)).1
        have hJu : 1 / (10 * n) ≤ Real.besselJ 0 u := by
          have : 1 / (10 * n) ≤ 1 / (5 * n) - 1 / (200 * n) := by
            rw [show 1 / (5 * n) - 1 / (200 * n) = 39 / (200 * n) by ring,
              show 1 / (10 * n) = 20 / (200 * n) by ring]
            gcongr; norm_num
          linarith
        calc (1 / 10 : ℝ) = n * (1 / (10 * n)) := by field_simp [show n ≠ 0 by linarith]
          _ ≤ u * (1 / (10 * n)) := by
              nlinarith [hu.1, hx1a, show 0 < (1 / (10 * n) : ℝ) by positivity]
          _ ≤ u * Real.besselJ 0 u := mul_le_mul_of_nonneg_left hJu (by linarith [hx1_ge, hu.1])
      have hm := intervalIntegral.integral_mono_on hx1_x2
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        ((continuous_id.mul hJ0c).intervalIntegrable x₁ x₂) hge
      simp only [intervalIntegral.integral_const, smul_eq_mul, Pi.mul_apply, id_eq] at hm
      have hge_pos : (1 / 20 : ℝ) ≤ ∫ u in x₁..x₂, u * Real.besselJ 0 u := by nlinarith
      exact hge_pos.trans (le_abs_self _)
  linarith

private lemma tableOne_vals :
    tableOneLam₁ = ⟨1 / 3, Real.sqrt 11 / 3⟩ ∧
      tableOneEnergy₁ = ⟨-(7 / 12), -Real.sqrt 11 / 12⟩ ∧
      tableOneConfig.W = 1 := by
  obtain ⟨hlam, _, hE, _, hnorm, _, _, _, _, _⟩ := tableOneBenchmark_row1
  have h11 : Real.sqrt 11 * Real.sqrt 11 = 11 := Real.mul_self_sqrt (by norm_num)
  have hlam' : tableOneLam₁ = ⟨1 / 3, Real.sqrt 11 / 3⟩ := by
    apply Complex.ext
    · rw [hlam]; simp [resonanceRoot_re, tableOneConfig_v₀, tableOneConfig_w₁, tableOneConfig_theta]
      norm_num
    · rw [hlam]
      simp only [resonanceRoot_im, tableOneConfig_v₀, tableOneConfig_w₁, tableOneConfig_theta,
        one_mul, neg_mul]
      have h4 : (4 * (3 / 4) - (0 + -(1 / 2)) ^ 2 : ℝ) = 11 * (1 / 2) ^ 2 := by norm_num
      rw [h4, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have hns : Complex.normSq tableOneLam₁ = 4 / 3 := by
    rw [← Complex.sq_norm]; exact hnorm
  have hE' : tableOneEnergy₁ = ⟨-(7 / 12), -Real.sqrt 11 / 12⟩ := by
    rw [← hE, TightBindingImpurity.energyOfLambda_apply, Complex.inv_def, hns]
    apply Complex.ext
    · simp [hlam', tableOneConfig_W]; ring
    · simp [hlam', tableOneConfig_W]; ring
  exact ⟨hlam', hE', tableOneConfig_W⟩

/-- Disproof of the `eq1420` tail rewrite: (1) on `tableOneConfig` (`ℏ = W = a = 1`), the
oscillatory-growing tail `exp(i E₁ t') J₁(2 t') / t'` is not integrable on `[t, ∞)` for any
`t : ℝ`, and (2) the omitted `(1 - λ₁²)⁻¹` prefactor at `t = 0` satisfies `(1 - λ₁²)⁻¹ ≠ 1`. -/
theorem erratum_eq1420_tail_disproof (t : ℝ) :
    ¬MeasureTheory.IntegrableOn
        (fun t' : ℝ ↦ Complex.exp (Complex.I * tableOneEnergy₁ * (t' : ℂ) / (1 : ℂ)) *
          ((Real.besselJ 1 (2 * tableOneConfig.W * t' / 1) / t' : ℝ) : ℂ))
        (Set.Ici t) ∧
      (1 - tableOneLam₁ ^ 2)⁻¹ ≠ (1 : ℂ) := by
  obtain ⟨hlam1, hE1_val, _⟩ := tableOne_vals
  refine ⟨fun hint ↦ ?_, fun h1 ↦ ?_⟩
  · have hnorm_int := hint.norm
    let M : ℝ := ∫ t' in Set.Ici t,
      ‖Complex.exp (Complex.I * tableOneEnergy₁ * (t' : ℂ) / (1 : ℂ)) *
        ((Real.besselJ 1 (2 * tableOneConfig.W * t' / 1) / t' : ℝ) : ℂ)‖
    let N : ℕ := Nat.ceil (max (max 2 (2 * |t|)) (1000000 * (|M| + 1)))
    have hN1 : (2 : ℝ) ≤ (N : ℝ) :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_ceil _))
    have hNt : 2 * |t| ≤ (N : ℝ) :=
      (le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_ceil _))
    have hNM : 1000000 * (|M| + 1) ≤ (N : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    let a : ℝ := (N : ℝ) / 2
    let b : ℝ := ((N : ℝ) + 1) / 2
    have ha_ge : t ≤ a := by dsimp only [a]; linarith [le_abs_self t]
    have hab : a ≤ b := by dsimp only [a, b]; linarith
    have hset_le : ∫ t' in a..b,
        ‖Complex.exp (Complex.I * tableOneEnergy₁ * (t' : ℂ) / (1 : ℂ)) *
          ((Real.besselJ 1 (2 * tableOneConfig.W * t' / 1) / t' : ℝ) : ℂ)‖ ≤ M := by
      rw [intervalIntegral.integral_of_le hab]
      exact MeasureTheory.setIntegral_mono_set hnorm_int
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (MeasureTheory.ae_of_all _ fun x (hx : x ∈ Set.Ioc a b) ↦ (ha_ge.trans_lt hx.1).le)
    have hpt_bd : ∀ t' ∈ Set.Icc a b,
        Real.exp (Real.sqrt 11 / 12 * a) / (2 * b ^ 2) * |(2 * t') * Real.besselJ 1 (2 * t')| ≤
          ‖Complex.exp (Complex.I * tableOneEnergy₁ * (t' : ℂ) / (1 : ℂ)) *
            ((Real.besselJ 1 (2 * tableOneConfig.W * t' / 1) / t' : ℝ) : ℂ)‖ := by
      intro t' ht'
      have ht'_pos : 0 < t' := by
        have h1 := ht'.1; dsimp only [a] at h1; linarith
      have hre : (Complex.I * tableOneEnergy₁ * (t' : ℂ) / (1 : ℂ)).re =
          Real.sqrt 11 / 12 * t' := by
        rw [div_one, hE1_val]; simp; ring
      rw [norm_mul, Complex.norm_exp, hre, Complex.norm_real, Real.norm_eq_abs, tableOneConfig_W,
        mul_one, div_one, abs_div, abs_of_pos ht'_pos]
      have hexp_ge : Real.exp (Real.sqrt 11 / 12 * a) ≤ Real.exp (Real.sqrt 11 / 12 * t') :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht'.1 (by positivity))
      have hden_ge : |(2 * t') * Real.besselJ 1 (2 * t')| / (2 * b ^ 2) ≤
          |Real.besselJ 1 (2 * t')| / t' := by
        rw [abs_mul, abs_of_pos (by positivity)]
        rw [show 2 * t' * |Real.besselJ 1 (2 * t')| / (2 * b ^ 2) =
            t' * |Real.besselJ 1 (2 * t')| / b ^ 2 by ring]
        rw [div_le_div_iff₀ (by positivity) ht'_pos]
        have hsq : t' * t' ≤ b * b := mul_self_le_mul_self ht'_pos.le ht'.2
        nlinarith [abs_nonneg (Real.besselJ 1 (2 * t'))]
      calc Real.exp (Real.sqrt 11 / 12 * a) / (2 * b ^ 2) * |(2 * t') * Real.besselJ 1 (2 * t')|
          = Real.exp (Real.sqrt 11 / 12 * a) * (|(2 * t') * Real.besselJ 1 (2 * t')| / (2 * b ^ 2))
            := by
            ring
        _ ≤ Real.exp (Real.sqrt 11 / 12 * t') * (|Real.besselJ 1 (2 * t')| / t') :=
            mul_le_mul hexp_ge hden_ge (by positivity) (Real.exp_pos _).le
    have hJ1c : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_natCast 1
    have hc_int : Continuous (fun t' : ℝ ↦ |(2 * t') * Real.besselJ 1 (2 * t')|) :=
      continuous_abs.comp ((continuous_const.mul continuous_id).mul
        (hJ1c.comp (continuous_const.mul continuous_id)))
    have hnorm_int_ab : IntervalIntegrable (fun t' : ℝ ↦
        ‖Complex.exp (Complex.I * tableOneEnergy₁ * (t' : ℂ) / (1 : ℂ)) *
          ((Real.besselJ 1 (2 * tableOneConfig.W * t' / 1) / t' : ℝ) : ℂ)‖)
        MeasureTheory.volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (MeasureTheory.IntegrableOn.mono_set hnorm_int fun x hx ↦ (ha_ge.trans_lt hx.1).le)
    have hint_mono := intervalIntegral.integral_mono_on hab
      ((hc_int.const_mul _).intervalIntegrable a b) hnorm_int_ab hpt_bd
    rw [intervalIntegral.integral_const_mul] at hint_mono
    have hmul_comp := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ |u * Real.besselJ 1 u|) (by norm_num : (2 : ℝ) ≠ 0) (a := a) (b := b)
    have h2a : 2 * a = (N : ℝ) := by dsimp only [a]; ring
    have h2b : 2 * b = (N : ℝ) + 1 := by dsimp only [b]; ring
    rw [h2a, h2b] at hmul_comp
    have hlow_bes := bessel_interval_lower (by linarith : (1 : ℝ) ≤ (N : ℝ))
    have hab_low : (1 / 400 : ℝ) ≤ ∫ t' in a..b, |(2 * t') * Real.besselJ 1 (2 * t')| := by
      rw [hmul_comp, smul_eq_mul]; linarith
    have h3 : (3 : ℝ) < Real.sqrt 11 := by
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 11), Real.sqrt_nonneg 11]
    have hexp_sum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (N : ℝ) / 8) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hexp_sum
    have hexp_lb : ((N : ℝ) / 8) ^ 3 / 6 ≤ Real.exp (Real.sqrt 11 / 12 * a) := by
      have harg : (N : ℝ) / 8 ≤ Real.sqrt 11 / 12 * a := by dsimp only [a]; nlinarith
      have h1 : ((N : ℝ) / 8) ^ 3 / 6 ≤ Real.exp ((N : ℝ) / 8) := by
        nlinarith [sq_nonneg ((N : ℝ) / 8)]
      exact h1.trans (Real.exp_le_exp.mpr harg)
    have hC_lb : ((N : ℝ) / 8) ^ 3 / 6 / (2 * b ^ 2) * (1 / 400) ≤ M := by
      have h1 : ((N : ℝ) / 8) ^ 3 / 6 / (2 * b ^ 2) * (1 / 400) ≤
          Real.exp (Real.sqrt 11 / 12 * a) / (2 * b ^ 2) *
            ∫ t' in a..b, |(2 * t') * Real.besselJ 1 (2 * t')| :=
        mul_le_mul (div_le_div_of_nonneg_right hexp_lb (by positivity)) hab_low
          (by norm_num) (by positivity)
      exact h1.trans (hint_mono.trans hset_le)
    have hC_lb' : ((N : ℝ) / 8) ^ 3 / 6 * (1 / 400) / (2 * b ^ 2) ≤ M := by
      linarith [show ((N : ℝ) / 8) ^ 3 / 6 * (1 / 400) / (2 * b ^ 2) =
        ((N : ℝ) / 8) ^ 3 / 6 / (2 * b ^ 2) * (1 / 400) by ring]
    have hN_ge10 : (10 : ℝ) ≤ (N : ℝ) := by linarith [abs_nonneg M]
    have hb_sq : b ^ 2 ≤ 121 / 400 * (N : ℝ) ^ 2 := by dsimp only [b]; nlinarith
    have hM_nonneg : 0 ≤ M := by
      have : 0 < ((N : ℝ) / 8) ^ 3 / 6 / (2 * b ^ 2) * (1 / 400) := by positivity
      linarith
    have hM_le : M ≤ |M| := le_abs_self M
    have hmul_clear : ((N : ℝ) / 8) ^ 3 / 6 * (1 / 400) ≤ M * (2 * b ^ 2) :=
      (div_le_iff₀ (by positivity : 0 < 2 * b ^ 2)).mp hC_lb'
    have h_bd : M * (2 * b ^ 2) ≤ (|M| + 1) * (121 / 200 * (N : ℝ) ^ 2) := by
      nlinarith [abs_nonneg M]
    nlinarith [sq_nonneg (N : ℝ)]
  · have hinv := inv_eq_one.mp h1
    have hre := congrArg Complex.re (show tableOneLam₁ ^ 2 = 0 by linear_combination -hinv)
    rw [hlam1, pow_two] at hre
    simp only [Complex.mul_re, Complex.zero_re] at hre
    have h11 : Real.sqrt 11 * Real.sqrt 11 = 11 := Real.mul_self_sqrt (by norm_num)
    linarith [h11]

/-- Disproof of the omitted `t` factor in `eqG10` (`L3299`, `L3329`): at `W = ℏ = λ = 1` and
`t = 2`, `exp(i W (λ + λ⁻¹) / ℏ) ≠ exp(i W t (λ + λ⁻¹) / ℏ)`. -/
theorem erratum_eqG10_missing_t_disproof :
    let W : ℂ := 1
    let ℏ : ℂ := 1
    let lam : ℂ := 1
    let t : ℂ := 2
    Complex.exp (Complex.I * W / ℏ * (lam + lam⁻¹)) ≠
      Complex.exp (Complex.I * W * t / ℏ * (lam + lam⁻¹)) := by
  intro W ℏ lam t h
  have h1 : Complex.exp (-2 * Complex.I) = 1 := by
    have hsub : Complex.exp (-2 * Complex.I) =
        Complex.exp (Complex.I * W / ℏ * (lam + lam⁻¹)) /
          Complex.exp (Complex.I * W * t / ℏ * (lam + lam⁻¹)) := by
      rw [← Complex.exp_sub]; congr 1; dsimp only [W, ℏ, lam, t]; ring
    rw [hsub, h]; exact div_self (Complex.exp_ne_zero _)
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have him := congrArg Complex.im hn
  simp only [Complex.neg_im, Complex.mul_im, Complex.neg_re, Complex.re_ofNat, Complex.I_im,
    mul_one, Complex.im_ofNat, Complex.I_re, mul_zero, add_zero, Complex.intCast_re,
    Complex.ofReal_re, Complex.intCast_im, zero_mul, Complex.mul_re, Complex.ofReal_im] at him
  have hpi := Real.pi_gt_three
  rcases le_or_gt n 0 with hn0 | hn0
  · rcases eq_or_lt_of_le hn0 with rfl | hn_lt
    · norm_num at him
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn_lt
      nlinarith
  · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
    nlinarith

/-- Disproof of the sign error at `L3341`: on `tableOneConfig` with `σ = 1, t = 1, ℏ = 1`,
the literal `L3341` expression has opposite sign to `saddlePointContribution` and differs from
it (`L3341 = -saddlePointContribution ≠ saddlePointContribution`). -/
theorem erratum_L3341_sign_disproof :
    let σ : ℝ := 1
    let t : ℝ := 1
    let ℏ : ℝ := 1
    let W := tableOneConfig.W
    let lam_n := tableOneLam₁
    let l3341 :=
      Complex.exp (2 * (σ : ℂ) * Complex.I * (W : ℂ) * (t : ℂ) / (ℏ : ℂ)) *
        (Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 2 : ℝ)) * lam_n /
          (Real.pi * Complex.I * (lam_n - (σ : ℂ)) ^ 2)) *
        ((ℏ / (W * t) : ℝ) : ℂ) *
        ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) /
        (Complex.exp (-(σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) *
          ((Real.sqrt (W * t / ℏ) : ℝ) : ℂ))
    l3341 = -saddlePointContribution σ W t ℏ lam_n ∧
      l3341 ≠ saddlePointContribution σ W t ℏ lam_n := by
  intro σ t ℏ W lam_n l3341
  obtain ⟨hlam1, _, _⟩ := tableOne_vals
  have hlam0 : lam_n ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    dsimp only [lam_n] at hre; rw [hlam1] at hre; norm_num at hre
  have hne : lam_n ≠ (σ : ℂ) := fun h ↦ by
    have hre := congrArg Complex.re h
    dsimp only [lam_n, σ] at hre; rw [hlam1] at hre; norm_num at hre
  obtain ⟨hp1, _, hnorm⟩ :=
    appG_saddle_point_exact (Or.inl rfl) tableOneConfig.hW zero_lt_one zero_lt_one hlam0 hne
  have heq : l3341 = -saddlePointContribution σ W t ℏ lam_n := by
    dsimp only [l3341, W, σ, t, ℏ] at hp1 ⊢
    rw [hp1, tableOneConfig_W]
    have hden : lam_n - 1 ≠ 0 := by simpa [σ] using sub_ne_zero.mpr hne
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hsq1 : Real.sqrt (1 * 1 / 1) = 1 := by norm_num
    have hrp1 : ((1 / (1 * 1) : ℝ) ^ (3 / 2 : ℝ)) = 1 := by norm_num
    rw [hsq1, hrp1]
    push_cast
    field_simp [hden, hpi]
    have hexp_mul : Complex.exp (Complex.I * (Real.pi : ℂ) / 2) =
        Complex.exp (-(Complex.I * (Real.pi : ℂ) / 4)) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * 3 / 4) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp_mul]
  refine ⟨heq, fun hdiff ↦ ?_⟩
  have hzero : saddlePointContribution σ W t ℏ lam_n = 0 := by
    have h2 := heq.symm.trans hdiff
    linear_combination -h2 / 2
  rw [hzero, norm_zero, zero_pow two_ne_zero] at hnorm
  have hpos : 0 < (ℏ ^ 3 / (4 * Real.pi * W *
      ‖-(W : ℂ) * (lam_n + lam_n⁻¹) + 2 * (σ : ℂ) * (W : ℂ)‖ ^ 2)) * t ^ (-3 : ℝ) := by
    have hEne : -(W : ℂ) * (lam_n + lam_n⁻¹) + 2 * (σ : ℂ) * (W : ℂ) ≠ 0 := by
      have hσ2 : (σ : ℂ) ^ 2 = 1 := by simp [σ]
      have hfac : -(W : ℂ) * (lam_n + lam_n⁻¹) + 2 * (σ : ℂ) * (W : ℂ) =
          -(W : ℂ) * (lam_n - (σ : ℂ)) ^ 2 / lam_n := by
        field_simp [hlam0]; linear_combination (W : ℂ) * hσ2
      rw [hfac]
      exact div_ne_zero
        (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr tableOneConfig.hW.ne'))
          (pow_ne_zero 2 (sub_ne_zero.mpr hne))) hlam0
    have := Real.pi_pos
    have := tableOneConfig.hW
    have := norm_pos_iff.mpr hEne
    dsimp only [t, ℏ]; positivity
  linarith

/-- Disproof of the omitted `W` factor at `L3343`: for `W = 2, W₁ = 1, V₀ = 0, a = 1`,
`lam_n = 2`, `σ = 1, t = 1, ℏ = 1`, replacing `W / (E_n + 2 σ W)` by `1 / (E_n + 2 σ)`
fails to match `saddlePointContribution`. -/
theorem erratum_L3343_missing_W_disproof :
    let tb : TightBindingImpurity := ⟨2, 1, 0, 1, by norm_num, by norm_num, zero_lt_one⟩
    let lam_n : ℂ := 2
    let E_n := tb.energyOfLambda lam_n
    let σ : ℝ := 1
    let t : ℝ := 1
    let ℏ : ℝ := 1
    let l3343 :=
      Complex.exp (2 * (σ : ℂ) * Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ)) *
        ((Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.exp (3 * (σ : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) /
        (2 * Real.pi * Complex.I * (E_n + 2 * (σ : ℂ))) *
        (((ℏ / (tb.W * t)) ^ (3 / 2 : ℝ) : ℝ) : ℂ)
    l3343 ≠ saddlePointContribution σ tb.W t ℏ lam_n := by
  intro tb lam_n E_n σ t ℏ l3343 h
  have hlam0 : lam_n ≠ 0 := by dsimp only [lam_n]; norm_num
  have hne1 : lam_n ≠ ((1 : ℝ) : ℂ) := by dsimp only [lam_n]; norm_num
  obtain ⟨_, hp2, _⟩ :=
    appG_saddle_point_exact (Or.inl rfl) tb.hW zero_lt_one zero_lt_one hlam0 hne1
  have hE_eq : E_n = -5 := by
    dsimp only [E_n, lam_n]; rw [TightBindingImpurity.energyOfLambda_apply]; simp [tb]; norm_num
  dsimp only [l3343, σ, t, ℏ] at h ⊢
  rw [hp2] at h
  have hcancel : (E_n + 2 * ((1 : ℝ) : ℂ))⁻¹ =
      (tb.W : ℂ) * (-(tb.W : ℂ) * (lam_n + lam_n⁻¹) + 2 * ((1 : ℝ) : ℂ) * (tb.W : ℂ))⁻¹ := by
    have hW_pos : (0 : ℝ) < (1 : ℝ) / (tb.W * (1 : ℝ)) := by dsimp only [tb]; norm_num
    have hfac1 :
        Complex.exp (2 * ((1 : ℝ) : ℂ) * Complex.I * (tb.W : ℂ) * ((1 : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) *
          ((Real.sqrt Real.pi : ℝ) : ℂ) *
          Complex.exp (3 * ((1 : ℝ) : ℂ) * Complex.I * (Real.pi / 4 : ℝ)) /
          (2 * Real.pi * Complex.I) *
          ((((1 : ℝ) / (tb.W * (1 : ℝ))) ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')) (Complex.exp_ne_zero _))
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero))
        (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hW_pos (3 / 2 : ℝ)).ne')
    apply mul_left_cancel₀ hfac1
    set A :=
      Complex.exp (2 * ((1 : ℝ) : ℂ) * Complex.I * (tb.W : ℂ) * ((1 : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) *
        ((Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.exp (3 * ((1 : ℝ) : ℂ) * Complex.I * (Real.pi / 4 : ℝ))
    set B := ((((1 : ℝ) / (tb.W * (1 : ℝ))) ^ (3 / 2 : ℝ) : ℝ) : ℂ)
    have h1 : A / (2 * Real.pi * Complex.I) * B * (E_n + 2 * ((1 : ℝ) : ℂ))⁻¹ =
        A / (2 * Real.pi * Complex.I * (E_n + 2 * ((1 : ℝ) : ℂ))) * B := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    have h2 : A / (2 * Real.pi * Complex.I) * B *
          ((tb.W : ℂ) * (-(tb.W : ℂ) * (lam_n + lam_n⁻¹) + 2 * ((1 : ℝ) : ℂ) * (tb.W : ℂ))⁻¹) =
        A * (tb.W : ℂ) /
          (2 * Real.pi * Complex.I *
            (-(tb.W : ℂ) * (lam_n + lam_n⁻¹) + 2 * ((1 : ℝ) : ℂ) * (tb.W : ℂ))) * B := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    exact h1.trans (h.trans h2.symm)
  rw [hE_eq] at hcancel
  dsimp only [lam_n, tb] at hcancel
  norm_num at hcancel

end

end Papers.arxiv_2602_14105
