module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Ahmed, Maria Cameron, Antonio
   Palacios, Hengyuan Qi, Samir Sahoo, "Effects of Heterogeneity in Two-Cell Feedforward
   Networks", arXiv:2602.12434 (v1), https://arxiv.org/abs/2602.12434. Original paper copyright
   (c) 2026 Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, Samir Sahoo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12434.StuartLandauCubic

/-!
# Singularity Theory Analysis of the Cubic Stuart-Landau Feedforward Network

Formalization of Section 4.4 lines 983--1075 (`G`, `ℤ₂` germ, hysteresis locus `𝓗`, and
bifurcation locus `𝓑`) and Appendix C of Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan
Qi, and Samir Sahoo, *Effects of Heterogeneity in Two-Cell Feedforward Networks*
(`arXiv:2602.12434v1`, 2026-02-12) under standard Lean axioms. Slice geometry and Section 4.4.1
reduced-diagram reconciliation continue in
`Papers.arxiv_2602_12434.StuartLandauCubicSingularitySlices`.

## Main declarations

* **Squared-amplitude equation, parametric cubic `G`, `ℤ₂` germ, and partial derivatives**:
  `stuartLandauCubicCoRotField_eq_zero_iff`,
  `exists_stuartLandauCubicCoRotField_eq_zero_iff`,
  `stuartLandauCubicSingularityG`, `stuartLandauCubicSingularityG_factored`,
  `stuartLandauCubicZ2Germ`, `stuartLandauCubicSingularityG_at_zero`,
  `stuartLandauCubicZ2Germ_neg_sigma`, `stuartLandauCubicZ2Germ_neg_x`,
  `stuartLandauCubicSingularityGx`, `stuartLandauCubicSingularityGxx`,
  `stuartLandauCubicSingularityGsigma`,
  `hasDerivAt_stuartLandauCubicSingularityG_x`,
  `hasDerivAt_stuartLandauCubicSingularityGx_x`,
  `hasDerivAt_stuartLandauCubicSingularityG_sigma`,
  `stuartLandauCubicSingularityGx_eq_coRotJacobian_det`.
* **Hysteresis set `𝓗` and intermediate quadratic derivation**:
  `stuartLandauCubic_hysteresis_aux_iff`,
  `stuartLandauCubic_hysteresis_quadratic`,
  `stuartLandauCubic_hysteresis_quadratic_iff`,
  `sq_rpow_one_third_eq_rpow_two_thirds`,
  `stuartLandauHysteresisPlus`, `stuartLandauHysteresisMinus`,
  `stuartLandauCubic_hysteresis_iff`.
* **Bifurcation set `𝓑`**:
  `stuartLandauCubicSingularityGx_at_gamma_mul`,
  `stuartLandauCubic_bifurcation_aux_iff`,
  `stuartLandauCubic_bifurcation_iff`,
  `stuartLandauCubic_bifurcation_nonneg_iff`.

## Source correspondence & errata

- `main.tex`: Section 4.4 (`\label{sec:system4_singularity}`,
  lines 983--1075, `\eqref{eq:gamma_u2}`--`\eqref{eq:Bif3}`) and Appendix C
  (`\label{appC}`, lines 1464--1505, `\eqref{eq:sys4_x_hyst}`--`\eqref{eq:sys4_H}`).
- `Source discrepancies`: None in this module (the `γ > √3` slice erratum is formalized in
  `Papers.arxiv_2602_12434.StuartLandauCubicSingularitySlices`).
-/

@[expose] public section

open Filter Matrix Metric Real Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2602_12434

open ODE

/-! ### 1. Squared-Amplitude Equation, Parametric Cubic `G`, and `ℤ₂` Germ -/

section CubicSingularitySetup

private lemma complex_norm_sq_re_im (u : ℂ) : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma coRotField_eq_zero_planar_iff (μ σ ε lam γ : ℝ) (u : ℂ) :
    stuartLandauCubicCoRotField μ σ ε lam γ u = 0 ↔
      stuartLandauCubicCoRotPlanarField μ σ ε lam γ (u.re, u.im) = 0 := by
  rw [← Complex.equivRealProdCLM.map_eq_zero_iff,
    stuartLandauCubicCoRotPlanarField_conj_equivRealProd, Complex.equivRealProdCLM_apply]

/-- Complete characterization of equilibria of `stuartLandauCubicCoRotField` for `0 < μ` and
`lam ≠ 0` via the squared-amplitude equation and explicit real and imaginary parts. -/
theorem stuartLandauCubicCoRotField_eq_zero_iff {μ lam : ℝ} (hμ : 0 < μ) (hlam : lam ≠ 0)
    (σ ε γ : ℝ) (u : ℂ) :
    stuartLandauCubicCoRotField μ σ ε lam γ u = 0 ↔
      ((μ + ε - ‖u‖ ^ 2) ^ 2 + (σ - γ * ‖u‖ ^ 2) ^ 2) * ‖u‖ ^ 2 = lam ^ 2 * μ ∧
        u.re = (μ + ε - ‖u‖ ^ 2) * (lam * Real.sqrt μ) /
          ((μ + ε - ‖u‖ ^ 2) ^ 2 + (σ - γ * ‖u‖ ^ 2) ^ 2) ∧
        u.im = -(σ - γ * ‖u‖ ^ 2) * (lam * Real.sqrt μ) /
          ((μ + ε - ‖u‖ ^ 2) ^ 2 + (σ - γ * ‖u‖ ^ 2) ^ 2) := by
  rw [coRotField_eq_zero_planar_iff, stuartLandauCubicCoRotPlanarField_apply, Prod.mk_eq_zero,
    complex_norm_sq_re_im]
  set x := u.re ^ 2 + u.im ^ 2
  set A := μ + ε - x
  set B := σ - γ * x
  set D := A ^ 2 + B ^ 2
  have hsq_mu : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  constructor
  · rintro ⟨h1, h2⟩
    have hDx : D * x = lam ^ 2 * μ := by
      have h1s := congrArg (· ^ 2) (by linarith : A * u.re - B * u.im = lam * Real.sqrt μ)
      have h2s := congrArg (· ^ 2) h2
      have hsum : (A * u.re - B * u.im) ^ 2 + (A * u.im + B * u.re) ^ 2 = D * x := by
        dsimp [D, x]; ring
      have hrhs : (lam * Real.sqrt μ) ^ 2 + 0 ^ 2 = lam ^ 2 * μ := by
        rw [mul_pow, hsq_mu]; ring
      linarith
    have hD_ne : D ≠ 0 := by
      intro hD0
      rw [hD0, zero_mul] at hDx
      exact mul_ne_zero (pow_ne_zero 2 hlam) hμ.ne' hDx.symm
    have hre : D * u.re = A * (lam * Real.sqrt μ) := by
      dsimp [D]; linear_combination A * h1 + B * h2
    have him : D * u.im = -B * (lam * Real.sqrt μ) := by
      dsimp [D]; linear_combination A * h2 - B * h1
    exact ⟨hDx, by rw [← hre, mul_div_cancel_left₀ _ hD_ne],
      by rw [← him, mul_div_cancel_left₀ _ hD_ne]⟩
  · rintro ⟨hDx, hre, him⟩
    have hD_ne : D ≠ 0 := by
      intro hD0
      rw [hD0, zero_mul] at hDx
      exact mul_ne_zero (pow_ne_zero 2 hlam) hμ.ne' hDx.symm
    constructor
    · rw [hre, him]; field_simp [hD_ne]; dsimp [D]; ring
    · rw [hre, him]; field_simp [hD_ne]; ring

/-- For `0 ≤ μ` and `0 ≤ x`, a co-rotating equilibrium `u` with `‖u‖ ^ 2 = x` exists if and only
if `((μ + ε - x) ^ 2 + (σ - γ * x) ^ 2) * x = lam ^ 2 * μ`. -/
theorem exists_stuartLandauCubicCoRotField_eq_zero_iff {μ x : ℝ} (hμ : 0 ≤ μ) (hx : 0 ≤ x)
    (σ ε lam γ : ℝ) :
    (∃ u : ℂ, stuartLandauCubicCoRotField μ σ ε lam γ u = 0 ∧ ‖u‖ ^ 2 = x) ↔
      ((μ + ε - x) ^ 2 + (σ - γ * x) ^ 2) * x = lam ^ 2 * μ := by
  have hsq_mu : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [coRotField_eq_zero_planar_iff, stuartLandauCubicCoRotPlanarField_apply, Prod.mk_eq_zero]
      at hu
    rw [complex_norm_sq_re_im]
    rcases hu with ⟨h1, h2⟩
    have h1s := congrArg (· ^ 2)
      (by linarith : (μ + ε - (u.re ^ 2 + u.im ^ 2)) * u.re -
        (σ - γ * (u.re ^ 2 + u.im ^ 2)) * u.im = lam * Real.sqrt μ)
    have h2s := congrArg (· ^ 2) h2
    have hrhs : (lam * Real.sqrt μ) ^ 2 = lam ^ 2 * μ := by rw [mul_pow, hsq_mu]
    linear_combination h1s + h2s + hrhs
  · intro heq
    set A := μ + ε - x
    set B := σ - γ * x
    set D := A ^ 2 + B ^ 2
    by_cases hD : D = 0
    · have hA0 : A = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg A, sq_nonneg B])
      have hB0 : B = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg A, sq_nonneg B])
      have hlam_mu : lam * Real.sqrt μ = 0 := by
        rw [hD, zero_mul] at heq
        exact sq_eq_zero_iff.mp (by rw [mul_pow, hsq_mu]; linarith)
      refine ⟨(Real.sqrt x : ℂ), ?_, ?_⟩
      · rw [coRotField_eq_zero_planar_iff, stuartLandauCubicCoRotPlanarField_apply]
        simp only [Complex.ofReal_re, Complex.ofReal_im, Real.sq_sqrt hx, zero_pow two_ne_zero,
          add_zero]
        ext <;> dsimp [A, B] at hA0 hB0 <;> simp [hA0, hB0, hlam_mu]
      · rw [complex_norm_sq_re_im]
        simp [Real.sq_sqrt hx]
    · let u : ℂ := ⟨A * (lam * Real.sqrt μ) / D, -B * (lam * Real.sqrt μ) / D⟩
      have hnorm : u.re ^ 2 + u.im ^ 2 = x := by
        dsimp [u]
        have hnum : (A * (lam * Real.sqrt μ)) ^ 2 + (-B * (lam * Real.sqrt μ)) ^ 2 =
            D * (lam ^ 2 * μ) := by
          calc (A * (lam * Real.sqrt μ)) ^ 2 + (-B * (lam * Real.sqrt μ)) ^ 2
              = (A ^ 2 + B ^ 2) * (lam * Real.sqrt μ) ^ 2 := by ring
            _ = D * (lam ^ 2 * μ) := by rw [mul_pow, hsq_mu]
        rw [div_pow, div_pow, ← add_div, hnum, ← heq]
        field_simp [hD]
      refine ⟨u, ?_, by rwa [complex_norm_sq_re_im]⟩
      rw [coRotField_eq_zero_planar_iff, stuartLandauCubicCoRotPlanarField_apply, hnorm]
      dsimp [u]
      ext
      · change A * (A * (lam * Real.sqrt μ) / D) - B * (-B * (lam * Real.sqrt μ) / D) -
            lam * Real.sqrt μ = 0
        field_simp [hD]; dsimp [D]; ring
      · change A * (-B * (lam * Real.sqrt μ) / D) + B * (A * (lam * Real.sqrt μ) / D) = 0
        field_simp [hD]; ring

/-- Parametric cubic function governing the squared amplitude `x = |u|^2` of co-rotating
equilibria in the cubic Stuart-Landau feedforward network. -/
def stuartLandauCubicSingularityG (x μ σ ε lam γ : ℝ) : ℝ :=
  x ^ 3 * (1 + γ ^ 2) - 2 * x ^ 2 * (μ + ε + σ * γ) + x * ((μ + ε) ^ 2 + σ ^ 2) - lam ^ 2 * μ

theorem stuartLandauCubicSingularityG_def :
    stuartLandauCubicSingularityG = fun x μ σ ε lam γ ↦
      x ^ 3 * (1 + γ ^ 2) - 2 * x ^ 2 * (μ + ε + σ * γ) +
        x * ((μ + ε) ^ 2 + σ ^ 2) - lam ^ 2 * μ := rfl

@[simp, grind =]
theorem stuartLandauCubicSingularityG_apply (x μ σ ε lam γ : ℝ) :
    stuartLandauCubicSingularityG x μ σ ε lam γ =
      x ^ 3 * (1 + γ ^ 2) - 2 * x ^ 2 * (μ + ε + σ * γ) +
        x * ((μ + ε) ^ 2 + σ ^ 2) - lam ^ 2 * μ := rfl

/-- Exact factored representation of `stuartLandauCubicSingularityG` in terms of the squared
amplitude residual. -/
theorem stuartLandauCubicSingularityG_factored (x μ σ ε lam γ : ℝ) :
    stuartLandauCubicSingularityG x μ σ ε lam γ =
      ((μ + ε - x) ^ 2 + (σ - γ * x) ^ 2) * x - lam ^ 2 * μ := by
  rw [stuartLandauCubicSingularityG_apply]; ring

/-- Underlying `ℤ₂`-symmetric cubic normal-form germ `g(x, σ) = x^3 + σ^2 x`. -/
def stuartLandauCubicZ2Germ (x σ : ℝ) : ℝ :=
  x ^ 3 + σ ^ 2 * x

theorem stuartLandauCubicZ2Germ_def :
    stuartLandauCubicZ2Germ = fun x σ ↦ x ^ 3 + σ ^ 2 * x := rfl

@[simp, grind =]
theorem stuartLandauCubicZ2Germ_apply (x σ : ℝ) :
    stuartLandauCubicZ2Germ x σ = x ^ 3 + σ ^ 2 * x := rfl

/-- Specialization of `stuartLandauCubicSingularityG` at vanishing unfolding parameters
`(μ, ε, lam, γ) = (0, 0, 0, 0)` recovers `stuartLandauCubicZ2Germ`. -/
theorem stuartLandauCubicSingularityG_at_zero (x σ : ℝ) :
    stuartLandauCubicSingularityG x 0 σ 0 0 0 = stuartLandauCubicZ2Germ x σ := by
  rw [stuartLandauCubicSingularityG_apply, stuartLandauCubicZ2Germ_apply]; ring

/-- Evenness of `stuartLandauCubicZ2Germ` in the bifurcation parameter `σ`. -/
theorem stuartLandauCubicZ2Germ_neg_sigma (x σ : ℝ) :
    stuartLandauCubicZ2Germ x (-σ) = stuartLandauCubicZ2Germ x σ := by
  rw [stuartLandauCubicZ2Germ_apply, stuartLandauCubicZ2Germ_apply]; ring

/-- Oddness (`ℤ₂`-equivariance) of `stuartLandauCubicZ2Germ` in the state variable `x`. -/
theorem stuartLandauCubicZ2Germ_neg_x (x σ : ℝ) :
    stuartLandauCubicZ2Germ (-x) σ = -stuartLandauCubicZ2Germ x σ := by
  rw [stuartLandauCubicZ2Germ_apply, stuartLandauCubicZ2Germ_apply]; ring

/-- First partial derivative `G_x` of `stuartLandauCubicSingularityG` with respect to `x`. -/
def stuartLandauCubicSingularityGx (x μ σ ε γ : ℝ) : ℝ :=
  3 * x ^ 2 * (1 + γ ^ 2) - 4 * (μ + ε + σ * γ) * x + (μ + ε) ^ 2 + σ ^ 2

theorem stuartLandauCubicSingularityGx_def :
    stuartLandauCubicSingularityGx = fun x μ σ ε γ ↦
      3 * x ^ 2 * (1 + γ ^ 2) - 4 * (μ + ε + σ * γ) * x + (μ + ε) ^ 2 + σ ^ 2 := rfl

@[simp, grind =]
theorem stuartLandauCubicSingularityGx_apply (x μ σ ε γ : ℝ) :
    stuartLandauCubicSingularityGx x μ σ ε γ =
      3 * x ^ 2 * (1 + γ ^ 2) - 4 * (μ + ε + σ * γ) * x + (μ + ε) ^ 2 + σ ^ 2 := rfl

/-- Second partial derivative `G_{xx}` of `stuartLandauCubicSingularityG` with respect to `x`. -/
def stuartLandauCubicSingularityGxx (x μ σ ε γ : ℝ) : ℝ :=
  6 * x * (1 + γ ^ 2) - 4 * (μ + ε + σ * γ)

theorem stuartLandauCubicSingularityGxx_def :
    stuartLandauCubicSingularityGxx = fun x μ σ ε γ ↦
      6 * x * (1 + γ ^ 2) - 4 * (μ + ε + σ * γ) := rfl

@[simp, grind =]
theorem stuartLandauCubicSingularityGxx_apply (x μ σ ε γ : ℝ) :
    stuartLandauCubicSingularityGxx x μ σ ε γ =
      6 * x * (1 + γ ^ 2) - 4 * (μ + ε + σ * γ) := rfl

/-- First partial derivative `G_σ` of `stuartLandauCubicSingularityG` with respect to `σ`. -/
def stuartLandauCubicSingularityGsigma (x σ γ : ℝ) : ℝ :=
  -2 * γ * x ^ 2 + 2 * σ * x

theorem stuartLandauCubicSingularityGsigma_def :
    stuartLandauCubicSingularityGsigma = fun x σ γ ↦ -2 * γ * x ^ 2 + 2 * σ * x := rfl

@[simp, grind =]
theorem stuartLandauCubicSingularityGsigma_apply (x σ γ : ℝ) :
    stuartLandauCubicSingularityGsigma x σ γ = -2 * γ * x ^ 2 + 2 * σ * x := rfl

/-- Exact derivative of `x ↦ stuartLandauCubicSingularityG x μ σ ε lam γ` equals
`stuartLandauCubicSingularityGx x μ σ ε γ`. -/
theorem hasDerivAt_stuartLandauCubicSingularityG_x (x μ σ ε lam γ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ stuartLandauCubicSingularityG t μ σ ε lam γ)
      (stuartLandauCubicSingularityGx x μ σ ε γ) x := by
  have hid := hasDerivAt_id x
  have hp3 := (hasDerivAt_pow 3 x).mul_const (1 + γ ^ 2)
  have hp2 := ((hasDerivAt_pow 2 x).const_mul 2).mul_const (μ + ε + σ * γ)
  have hp1 := hid.mul_const ((μ + ε) ^ 2 + σ ^ 2)
  rw [stuartLandauCubicSingularityGx_apply]
  have hfun : (fun t : ℝ ↦ stuartLandauCubicSingularityG t μ σ ε lam γ) =
      fun t : ℝ ↦ t ^ 3 * (1 + γ ^ 2) - 2 * t ^ 2 * (μ + ε + σ * γ) +
        t * ((μ + ε) ^ 2 + σ ^ 2) - lam ^ 2 * μ := rfl
  rw [hfun]
  exact (((hp3.sub hp2).add hp1).sub_const (lam ^ 2 * μ)).congr_deriv (by ring)

/-- Exact derivative of `x ↦ stuartLandauCubicSingularityGx x μ σ ε γ` equals
`stuartLandauCubicSingularityGxx x μ σ ε γ`. -/
theorem hasDerivAt_stuartLandauCubicSingularityGx_x (x μ σ ε γ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ stuartLandauCubicSingularityGx t μ σ ε γ)
      (stuartLandauCubicSingularityGxx x μ σ ε γ) x := by
  have hp2 := ((hasDerivAt_pow 2 x).const_mul 3).mul_const (1 + γ ^ 2)
  have hp1 := (hasDerivAt_id x).const_mul (4 * (μ + ε + σ * γ))
  have hfun : (fun t : ℝ ↦ stuartLandauCubicSingularityGx t μ σ ε γ) =
      fun t : ℝ ↦ 3 * t ^ 2 * (1 + γ ^ 2) - 4 * (μ + ε + σ * γ) * t + ((μ + ε) ^ 2 + σ ^ 2) := by
    funext t; rw [stuartLandauCubicSingularityGx_apply]; ring
  rw [hfun, stuartLandauCubicSingularityGxx_apply]
  exact ((hp2.sub hp1).add_const ((μ + ε) ^ 2 + σ ^ 2)).congr_deriv (by ring)

/-- Exact derivative of `σ ↦ stuartLandauCubicSingularityG x μ σ ε lam γ` equals
`stuartLandauCubicSingularityGsigma x σ γ`. -/
theorem hasDerivAt_stuartLandauCubicSingularityG_sigma (x μ σ ε lam γ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ stuartLandauCubicSingularityG x μ s ε lam γ)
      (stuartLandauCubicSingularityGsigma x σ γ) σ := by
  have hs1 := (hasDerivAt_id σ).const_mul (2 * x ^ 2 * γ)
  have hs2 := (hasDerivAt_pow 2 σ).const_mul x
  have hfun : (fun s : ℝ ↦ stuartLandauCubicSingularityG x μ s ε lam γ) =
      fun s : ℝ ↦ (x ^ 3 * (1 + γ ^ 2) - 2 * x ^ 2 * (μ + ε) + x * (μ + ε) ^ 2 - lam ^ 2 * μ) -
        2 * x ^ 2 * γ * s + x * s ^ 2 := by
    funext s; rw [stuartLandauCubicSingularityG_apply]; ring
  rw [hfun, stuartLandauCubicSingularityGsigma_apply]
  exact (((hasDerivAt_const σ _).sub hs1).add hs2).congr_deriv (by ring)

/-- Exact equality between `stuartLandauCubicSingularityGx` at `x = uR^2 + uI^2` and the
determinant of the co-rotating planar Jacobian `stuartLandauCubicCoRotJacobian`. -/
theorem stuartLandauCubicSingularityGx_eq_coRotJacobian_det (μ σ ε γ uR uI : ℝ) :
    stuartLandauCubicSingularityGx (uR ^ 2 + uI ^ 2) μ σ ε γ =
      (stuartLandauCubicCoRotJacobian μ σ ε γ uR uI).det := by
  rw [stuartLandauCubicSingularityGx_apply, stuartLandauCubicCoRotJacobian_det]; ring

end CubicSingularitySetup

/-! ### 2. Hysteresis Set `𝓗` and Quadratic Elimination -/

section HysteresisSet

/-- Exact intermediate algebraic equivalence for the hysteresis singularity conditions
`G = G_x = G_{xx} = 0`. -/
theorem stuartLandauCubic_hysteresis_aux_iff (x μ σ ε lam γ : ℝ) :
    (stuartLandauCubicSingularityG x μ σ ε lam γ = 0 ∧
      stuartLandauCubicSingularityGx x μ σ ε γ = 0 ∧
      stuartLandauCubicSingularityGxx x μ σ ε γ = 0) ↔
      (x = 2 * (μ + ε + γ * σ) / (3 * (1 + γ ^ 2)) ∧
        (4 / 3) * (μ + ε + γ * σ) ^ 2 / (1 + γ ^ 2) = (μ + ε) ^ 2 + σ ^ 2 ∧
        (8 / 27) * (μ + ε + γ * σ) ^ 3 / (1 + γ ^ 2) ^ 2 = lam ^ 2 * μ) := by
  rw [stuartLandauCubicSingularityG_apply, stuartLandauCubicSingularityGx_apply,
    stuartLandauCubicSingularityGxx_apply]
  have hD : (1 + γ ^ 2 : ℝ) ≠ 0 := by positivity
  have h3D : (3 * (1 + γ ^ 2) : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨hG, hGx, hGxx⟩
    have hx : x = 2 * (μ + ε + γ * σ) / (3 * (1 + γ ^ 2)) := by
      rw [eq_div_iff h3D]; linarith
    have hA : (4 / 3) * (μ + ε + γ * σ) ^ 2 / (1 + γ ^ 2) = (μ + ε) ^ 2 + σ ^ 2 := by
      rw [hx] at hGx; field_simp [hD] at hGx ⊢; linarith
    have hC : (8 / 27) * (μ + ε + γ * σ) ^ 3 / (1 + γ ^ 2) ^ 2 = lam ^ 2 * μ := by
      rw [hx, ← hA] at hG; field_simp [hD] at hG ⊢; linarith
    exact ⟨hx, hA, hC⟩
  · rintro ⟨rfl, hA, hC⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hA, ← hC]; field_simp [hD]; ring
    · rw [add_assoc, ← hA]; field_simp [hD]; ring
    · field_simp [hD]; ring

private lemma rpow_one_third_cubed {y : ℝ} (hy : 0 ≤ y) : (y ^ (1 / 3 : ℝ)) ^ 3 = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
    Real.rpow_one]

private lemma eq_of_cubed_eq {a b : ℝ} (h : a ^ 3 = b ^ 3) : a = b :=
  (Odd.strictMono_pow (by decide : Odd 3)).injective h

/-- On the hysteresis locus for `0 ≤ μ`, `μ + ε + γ σ` equals
`C := (3 / 2) * (lam ^ 2 * μ * (1 + γ ^ 2) ^ 2) ^ (1 / 3 : ℝ)` and `X := μ + ε` satisfies the
quadratic equation `X^2 (1 + γ^2) - 2 X C + C^2 (1 - (4/3) γ^2 / (1 + γ^2)) = 0`. -/
theorem stuartLandauCubic_hysteresis_quadratic {μ : ℝ} (hμ : 0 ≤ μ) (x σ ε lam γ : ℝ)
    (hG : stuartLandauCubicSingularityG x μ σ ε lam γ = 0)
    (hGx : stuartLandauCubicSingularityGx x μ σ ε γ = 0)
    (hGxx : stuartLandauCubicSingularityGxx x μ σ ε γ = 0) :
    let C : ℝ := (3 / 2) * (lam ^ 2 * μ * (1 + γ ^ 2) ^ 2) ^ (1 / 3 : ℝ)
    let X : ℝ := μ + ε
    μ + ε + γ * σ = C ∧
      X ^ 2 * (1 + γ ^ 2) - 2 * X * C + C ^ 2 * (1 - (4 / 3) * γ ^ 2 / (1 + γ ^ 2)) = 0 := by
  intro C X
  obtain ⟨_, hA, hC3⟩ := (stuartLandauCubic_hysteresis_aux_iff x μ σ ε lam γ).mp ⟨hG, hGx, hGxx⟩
  have hD : (1 + γ ^ 2 : ℝ) ≠ 0 := by positivity
  have hB_nn : 0 ≤ lam ^ 2 * μ * (1 + γ ^ 2) ^ 2 := by positivity
  have hC_cubed : C ^ 3 = (27 / 8) * (lam ^ 2 * μ * (1 + γ ^ 2) ^ 2) := by
    dsimp [C]; rw [mul_pow, rpow_one_third_cubed hB_nn]; ring
  have hsum_cubed : (μ + ε + γ * σ) ^ 3 = C ^ 3 := by
    rw [hC_cubed]; field_simp [hD] at hC3; linarith
  have hsum_eq : μ + ε + γ * σ = C := eq_of_cubed_eq hsum_cubed
  refine ⟨hsum_eq, ?_⟩
  have hid : X ^ 2 * (1 + γ ^ 2) - 2 * X * C + C ^ 2 * (1 - (4 / 3) * γ ^ 2 / (1 + γ ^ 2)) =
      γ ^ 2 * ((μ + ε) ^ 2 + σ ^ 2 - (4 / 3) * (μ + ε + γ * σ) ^ 2 / (1 + γ ^ 2)) := by
    rw [← hsum_eq]; dsimp [X]; field_simp [hD]; ring
  rw [hid, hA, sub_self, mul_zero]

/-- Complete quadratic characterization of the hysteresis system when `0 ≤ μ` and `γ ≠ 0`. -/
theorem stuartLandauCubic_hysteresis_quadratic_iff {μ γ : ℝ} (hμ : 0 ≤ μ) (hγ : γ ≠ 0)
    (x σ ε lam : ℝ) :
    let C : ℝ := (3 / 2) * (lam ^ 2 * μ * (1 + γ ^ 2) ^ 2) ^ (1 / 3 : ℝ)
    let X : ℝ := μ + ε
    (stuartLandauCubicSingularityG x μ σ ε lam γ = 0 ∧
      stuartLandauCubicSingularityGx x μ σ ε γ = 0 ∧
      stuartLandauCubicSingularityGxx x μ σ ε γ = 0) ↔
      (x = 2 * C / (3 * (1 + γ ^ 2)) ∧
        γ * σ = C - X ∧
        X ^ 2 * (1 + γ ^ 2) - 2 * X * C + C ^ 2 * (1 - (4 / 3) * γ ^ 2 / (1 + γ ^ 2)) = 0) := by
  intro C X
  have hD : (1 + γ ^ 2 : ℝ) ≠ 0 := by positivity
  have hB_nn : 0 ≤ lam ^ 2 * μ * (1 + γ ^ 2) ^ 2 := by positivity
  have hC_cubed : C ^ 3 = (27 / 8) * (lam ^ 2 * μ * (1 + γ ^ 2) ^ 2) := by
    dsimp [C]; rw [mul_pow, rpow_one_third_cubed hB_nn]; ring
  constructor
  · rintro ⟨hG, hGx, hGxx⟩
    obtain ⟨hx, _, _⟩ := (stuartLandauCubic_hysteresis_aux_iff x μ σ ε lam γ).mp ⟨hG, hGx, hGxx⟩
    obtain ⟨hsum, hquad⟩ := stuartLandauCubic_hysteresis_quadratic hμ x σ ε lam γ hG hGx hGxx
    exact ⟨by rwa [hsum] at hx, by dsimp only [C, X]; rw [← hsum]; ring, hquad⟩
  · rintro ⟨hx, hgs, hquad⟩
    have hsum : μ + ε + γ * σ = C := by dsimp only [X] at hgs; linarith
    refine (stuartLandauCubic_hysteresis_aux_iff x μ σ ε lam γ).mpr ⟨by rwa [hsum], ?_, ?_⟩
    · have hid : X ^ 2 * (1 + γ ^ 2) - 2 * X * C + C ^ 2 * (1 - (4 / 3) * γ ^ 2 / (1 + γ ^ 2)) =
          γ ^ 2 * ((μ + ε) ^ 2 + σ ^ 2 - (4 / 3) * (μ + ε + γ * σ) ^ 2 / (1 + γ ^ 2)) := by
        rw [← hsum]; dsimp only [X]; field_simp [hD]; ring
      rw [hid] at hquad
      linarith [(mul_eq_zero.mp hquad).resolve_left (pow_ne_zero 2 hγ)]
    · rw [hsum, hC_cubed]; field_simp [hD]

/-- Nonnegative-base equivalence `(lam ^ 2) ^ (1 / 3 : ℝ) = lam ^ (2 / 3 : ℝ)` for `0 ≤ lam`,
together with unconditional evenness under `lam ↦ -lam`. -/
theorem sq_rpow_one_third_eq_rpow_two_thirds {lam : ℝ} (hlam : 0 ≤ lam) :
    (lam ^ 2) ^ (1 / 3 : ℝ) = lam ^ (2 / 3 : ℝ) ∧
      ((-lam) ^ 2) ^ (1 / 3 : ℝ) = (lam ^ 2) ^ (1 / 3 : ℝ) := by
  refine ⟨?_, by rw [neg_sq]⟩
  rw [← Real.rpow_natCast lam 2, ← Real.rpow_mul hlam, show (2 : ℕ) * (1 / 3 : ℝ) = 2 / 3 by
    norm_num]

/-- Plus branch `(ε, σ, x)` of the hysteresis singularity locus (`+` in `ε`, `-` in `σ`), written
with `(lam ^ 2) ^ (1 / 3 : ℝ)` so as to remain even and well-defined for all `lam ∈ ℝ`. -/
noncomputable def stuartLandauHysteresisPlus (μ lam γ : ℝ) : ℝ × ℝ × ℝ :=
  ((3 / 2) * ((1 + γ / Real.sqrt 3) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) *
      (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) - μ,
   (3 / 2) * ((γ - 1 / Real.sqrt 3) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) *
      (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ),
   (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) / (1 + γ ^ 2) ^ (1 / 3 : ℝ))

theorem stuartLandauHysteresisPlus_def :
    stuartLandauHysteresisPlus = fun μ lam γ ↦
      ((3 / 2) * ((1 + γ / Real.sqrt 3) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) *
          (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) - μ,
       (3 / 2) * ((γ - 1 / Real.sqrt 3) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) *
          (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ),
       (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) := rfl

@[simp, grind =]
theorem stuartLandauHysteresisPlus_apply (μ lam γ : ℝ) :
    stuartLandauHysteresisPlus μ lam γ =
      ((3 / 2) * ((1 + γ / Real.sqrt 3) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) *
          (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) - μ,
       (3 / 2) * ((γ - 1 / Real.sqrt 3) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) *
          (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ),
       (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) := rfl

/-- Minus branch `(ε, σ, x)` of the hysteresis singularity locus (`-` in `ε`, `+` in `σ`), written
with `(lam ^ 2) ^ (1 / 3 : ℝ)` so as to remain even and well-defined for all `lam ∈ ℝ`. -/
noncomputable def stuartLandauHysteresisMinus (μ lam γ : ℝ) : ℝ × ℝ × ℝ :=
  ((3 / 2) * ((1 - γ / Real.sqrt 3) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) *
      (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) - μ,
   (3 / 2) * ((γ + 1 / Real.sqrt 3) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) *
      (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ),
   (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) / (1 + γ ^ 2) ^ (1 / 3 : ℝ))

theorem stuartLandauHysteresisMinus_def :
    stuartLandauHysteresisMinus = fun μ lam γ ↦
      ((3 / 2) * ((1 - γ / Real.sqrt 3) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) *
          (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) - μ,
       (3 / 2) * ((γ + 1 / Real.sqrt 3) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) *
          (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ),
       (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) := rfl

@[simp, grind =]
theorem stuartLandauHysteresisMinus_apply (μ lam γ : ℝ) :
    stuartLandauHysteresisMinus μ lam γ =
      ((3 / 2) * ((1 - γ / Real.sqrt 3) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) *
          (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) - μ,
       (3 / 2) * ((γ + 1 / Real.sqrt 3) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) *
          (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ),
       (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) := rfl

private lemma lagrange_hysteresis_iff (X σ γ : ℝ) :
    (4 / 3) * (X + γ * σ) ^ 2 / (1 + γ ^ 2) = X ^ 2 + σ ^ 2 ↔
      Real.sqrt 3 * (γ * X - σ) = X + γ * σ ∨ Real.sqrt 3 * (γ * X - σ) = -(X + γ * σ) := by
  have hD : (1 + γ ^ 2 : ℝ) ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_eq_iff hD, ← sq_eq_sq_iff_eq_or_eq_neg, mul_pow, hs3]
  constructor <;> intro h <;> linarith [show (1 + γ ^ 2) * (X ^ 2 + σ ^ 2) =
    (X + γ * σ) ^ 2 + (γ * X - σ) ^ 2 by ring]

/-- Complete characterization of the hysteresis singularity locus for `0 ≤ μ`:
`G = G_x = G_{xx} = 0` holds if and only if `(ε, σ, x)` lies on `stuartLandauHysteresisPlus` or
`stuartLandauHysteresisMinus`. -/
theorem stuartLandauCubic_hysteresis_iff {μ : ℝ} (hμ : 0 ≤ μ) (x σ ε lam γ : ℝ) :
    (stuartLandauCubicSingularityG x μ σ ε lam γ = 0 ∧
      stuartLandauCubicSingularityGx x μ σ ε γ = 0 ∧
      stuartLandauCubicSingularityGxx x μ σ ε γ = 0) ↔
      ((ε, σ, x) = stuartLandauHysteresisPlus μ lam γ ∨
        (ε, σ, x) = stuartLandauHysteresisMinus μ lam γ) := by
  rw [stuartLandauCubic_hysteresis_aux_iff]
  have hD_pos : (0 : ℝ) < 1 + γ ^ 2 := by positivity
  have hD : (1 + γ ^ 2 : ℝ) ≠ 0 := hD_pos.ne'
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set d := (1 + γ ^ 2) ^ (1 / 3 : ℝ)
  have hd_pos : 0 < d := Real.rpow_pos_of_pos hD_pos _
  have hd_ne : d ≠ 0 := hd_pos.ne'
  set q := (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) / d
  have hq3 : q ^ 3 = lam ^ 2 * μ / (1 + γ ^ 2) := by
    dsimp [q, d]
    rw [div_pow, mul_pow, rpow_one_third_cubed (sq_nonneg lam), rpow_one_third_cubed hμ,
      rpow_one_third_cubed hD_pos.le]
  constructor
  · rintro ⟨hx, hA, hC3⟩
    set A := μ + ε + γ * σ
    set u := A / (1 + γ ^ 2)
    have hu_cubed : u ^ 3 = ((3 / 2) * q) ^ 3 := by
      rw [mul_pow, hq3]; dsimp [u]; field_simp [hD] at hC3 ⊢; linarith
    have hu : u = (3 / 2) * q := eq_of_cubed_eq hu_cubed
    have hx_eq : x = q := by
      have : x = (2 / 3) * u := by dsimp [u]; rw [hx]; dsimp [A]; field_simp [hD]
      rw [this, hu]; ring
    have hAu : A = (1 + γ ^ 2) * u := by dsimp [u]; field_simp [hD]
    rcases (lagrange_hysteresis_iff (μ + ε) σ γ).mp hA with hplus | hminus
    · left
      have hB : γ * (μ + ε) - σ = u * (1 + γ ^ 2) / Real.sqrt 3 := by
        rw [eq_div_iff hs3_ne]; linarith
      have hX : μ + ε = u * (1 + γ / Real.sqrt 3) := by
        have hlin : (1 + γ ^ 2) * (μ + ε) = A + γ * (γ * (μ + ε) - σ) := by dsimp [A]; ring
        rw [hAu, hB] at hlin
        apply mul_left_cancel₀ hD
        calc (1 + γ ^ 2) * (μ + ε)
            = (1 + γ ^ 2) * u + γ * (u * (1 + γ ^ 2) / Real.sqrt 3) := hlin
          _ = (1 + γ ^ 2) * (u * (1 + γ / Real.sqrt 3)) := by field_simp [hs3_ne]
      have hS : σ = u * (γ - 1 / Real.sqrt 3) := by
        have hlin : (1 + γ ^ 2) * σ = γ * A - (γ * (μ + ε) - σ) := by dsimp [A]; ring
        rw [hAu, hB] at hlin
        apply mul_left_cancel₀ hD
        calc (1 + γ ^ 2) * σ
            = γ * ((1 + γ ^ 2) * u) - u * (1 + γ ^ 2) / Real.sqrt 3 := hlin
          _ = (1 + γ ^ 2) * (u * (γ - 1 / Real.sqrt 3)) := by field_simp [hs3_ne]
      rw [stuartLandauHysteresisPlus_apply, Prod.mk.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_, hx_eq⟩
      · have hε : ε = u * (1 + γ / Real.sqrt 3) - μ := by linarith
        rw [hε, hu]; dsimp [q, d]; ring
      · rw [hS, hu]; dsimp [q, d]; ring
    · right
      have hB : γ * (μ + ε) - σ = -u * (1 + γ ^ 2) / Real.sqrt 3 := by
        rw [eq_div_iff hs3_ne]; linarith
      have hX : μ + ε = u * (1 - γ / Real.sqrt 3) := by
        have hlin : (1 + γ ^ 2) * (μ + ε) = A + γ * (γ * (μ + ε) - σ) := by dsimp [A]; ring
        rw [hAu, hB] at hlin
        apply mul_left_cancel₀ hD
        calc (1 + γ ^ 2) * (μ + ε)
            = (1 + γ ^ 2) * u + γ * (-u * (1 + γ ^ 2) / Real.sqrt 3) := hlin
          _ = (1 + γ ^ 2) * (u * (1 - γ / Real.sqrt 3)) := by field_simp [hs3_ne]; ring
      have hS : σ = u * (γ + 1 / Real.sqrt 3) := by
        have hlin : (1 + γ ^ 2) * σ = γ * A - (γ * (μ + ε) - σ) := by dsimp [A]; ring
        rw [hAu, hB] at hlin
        apply mul_left_cancel₀ hD
        calc (1 + γ ^ 2) * σ
            = γ * ((1 + γ ^ 2) * u) - (-u * (1 + γ ^ 2) / Real.sqrt 3) := hlin
          _ = (1 + γ ^ 2) * (u * (γ + 1 / Real.sqrt 3)) := by field_simp [hs3_ne]; ring
      rw [stuartLandauHysteresisMinus_apply, Prod.mk.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_, hx_eq⟩
      · have hε : ε = u * (1 - γ / Real.sqrt 3) - μ := by linarith
        rw [hε, hu]; dsimp [q, d]; ring
      · rw [hS, hu]; dsimp [q, d]; ring
  · rintro (hplus | hminus)
    · rw [stuartLandauHysteresisPlus_apply, Prod.mk.injEq, Prod.mk.injEq] at hplus
      rcases hplus with ⟨hε, hσ, hx⟩
      have hX : μ + ε = (3 / 2) * (1 + γ / Real.sqrt 3) * q := by
        rw [hε]; dsimp [q, d]; ring
      have hS : σ = (3 / 2) * (γ - 1 / Real.sqrt 3) * q := by
        rw [hσ]; dsimp [q, d]; ring
      have hsum : μ + ε + γ * σ = (3 / 2) * (1 + γ ^ 2) * q := by
        rw [hX, hS]; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [hx, hsum]; dsimp [q, d]; field_simp [hD]
      · rw [lagrange_hysteresis_iff]; left
        rw [hX, hS]; field_simp [hs3_ne]; ring
      · rw [hsum]
        calc (8 / 27) * ((3 / 2) * (1 + γ ^ 2) * q) ^ 3 / (1 + γ ^ 2) ^ 2
            = (1 + γ ^ 2) * q ^ 3 := by field_simp [hD]; ring
          _ = lam ^ 2 * μ := by rw [hq3, mul_div_cancel₀ _ hD]
    · rw [stuartLandauHysteresisMinus_apply, Prod.mk.injEq, Prod.mk.injEq] at hminus
      rcases hminus with ⟨hε, hσ, hx⟩
      have hX : μ + ε = (3 / 2) * (1 - γ / Real.sqrt 3) * q := by
        rw [hε]; dsimp [q, d]; ring
      have hS : σ = (3 / 2) * (γ + 1 / Real.sqrt 3) * q := by
        rw [hσ]; dsimp [q, d]; ring
      have hsum : μ + ε + γ * σ = (3 / 2) * (1 + γ ^ 2) * q := by
        rw [hX, hS]; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [hx, hsum]; dsimp [q, d]; field_simp [hD]
      · rw [lagrange_hysteresis_iff]; right
        rw [hX, hS]; field_simp [hs3_ne]; ring
      · rw [hsum]
        calc (8 / 27) * ((3 / 2) * (1 + γ ^ 2) * q) ^ 3 / (1 + γ ^ 2) ^ 2
            = (1 + γ ^ 2) * q ^ 3 := by field_simp [hD]; ring
          _ = lam ^ 2 * μ := by rw [hq3, mul_div_cancel₀ _ hD]

end HysteresisSet

/-! ### 3. Bifurcation Set `𝓑` -/

section BifurcationSet

/-- Substituting `σ = γ * x` reduces `stuartLandauCubicSingularityGx` to the factored quadratic
`(x - (μ + ε)) * (3 * x - (μ + ε))`. -/
theorem stuartLandauCubicSingularityGx_at_gamma_mul (x μ ε γ : ℝ) :
    stuartLandauCubicSingularityGx x μ (γ * x) ε γ = (x - (μ + ε)) * (3 * x - (μ + ε)) := by
  rw [stuartLandauCubicSingularityGx_apply]; ring

/-- For `x ≠ 0`, the derivative pair `G_σ = 0 ∧ G_x = 0` holds if and only if `σ = γ * x` and
`x = μ + ε` or `3 * x = μ + ε`. -/
theorem stuartLandauCubic_bifurcation_aux_iff {x : ℝ} (hx : x ≠ 0) (μ σ ε γ : ℝ) :
    (stuartLandauCubicSingularityGsigma x σ γ = 0 ∧
      stuartLandauCubicSingularityGx x μ σ ε γ = 0) ↔
      (σ = γ * x ∧ (x = μ + ε ∨ 3 * x = μ + ε)) := by
  have hGs : stuartLandauCubicSingularityGsigma x σ γ = 2 * x * (σ - γ * x) := by
    rw [stuartLandauCubicSingularityGsigma_apply]; ring
  rw [hGs, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ⟨(h20 | hσ), hGx⟩
    · rcases h20 with h2 | hx0
      · norm_num at h2
      · exact absurd hx0 hx
    · have hσ_eq : σ = γ * x := sub_eq_zero.mp hσ
      rw [hσ_eq, stuartLandauCubicSingularityGx_at_gamma_mul, mul_eq_zero] at hGx
      exact ⟨hσ_eq, hGx.imp sub_eq_zero.mp sub_eq_zero.mp⟩
  · rintro ⟨rfl, hcases⟩
    refine ⟨Or.inr (sub_self _), ?_⟩
    rw [stuartLandauCubicSingularityGx_at_gamma_mul]
    rcases hcases with h1 | h2 <;> [rw [sub_eq_zero.mpr h1, zero_mul];
      rw [sub_eq_zero.mpr h2, mul_zero]]

/-- Complete characterization of the bifurcation singularity locus `G = G_x = G_σ = 0` for
`0 < μ`. -/
theorem stuartLandauCubic_bifurcation_iff {μ : ℝ} (hμ : 0 < μ) (x σ ε lam γ : ℝ) :
    (stuartLandauCubicSingularityG x μ σ ε lam γ = 0 ∧
      stuartLandauCubicSingularityGx x μ σ ε γ = 0 ∧
      stuartLandauCubicSingularityGsigma x σ γ = 0) ↔
      ((lam = 0 ∧ σ = γ * (μ + ε) ∧ x = μ + ε) ∨
        ((4 / 27) * (μ + ε) ^ 3 = lam ^ 2 * μ ∧ σ = γ * (μ + ε) / 3 ∧ x = (μ + ε) / 3)) := by
  constructor
  · rintro ⟨hG, hGx, hGs⟩
    by_cases hx0 : x = 0
    · left
      subst hx0
      rw [stuartLandauCubicSingularityG_apply] at hG
      rw [stuartLandauCubicSingularityGx_apply] at hGx
      have hlam2 : lam ^ 2 = 0 := by nlinarith
      have hlam0 : lam = 0 := sq_eq_zero_iff.mp hlam2
      have hX0 : μ + ε = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (μ + ε), sq_nonneg σ])
      have hS0 : σ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (μ + ε), sq_nonneg σ])
      exact ⟨hlam0, by rw [hS0, hX0, mul_zero], hX0.symm⟩
    · obtain ⟨hσ, hx_or⟩ := (stuartLandauCubic_bifurcation_aux_iff hx0 μ σ ε γ).mp ⟨hGs, hGx⟩
      rcases hx_or with hx1 | hx3
      · left
        rw [hσ, hx1, stuartLandauCubicSingularityG_factored] at hG
        have hlam2 : lam ^ 2 = 0 := by
          have : 0 * (μ + ε) - lam ^ 2 * μ = 0 := by
            convert hG using 2; ring
          nlinarith
        exact ⟨sq_eq_zero_iff.mp hlam2, by rw [hσ, hx1], hx1⟩
      · right
        have hx_div : x = (μ + ε) / 3 := by linarith
        rw [hσ, hx_div, stuartLandauCubicSingularityG_apply] at hG
        exact ⟨by linarith, by rw [hσ, hx_div]; ring, hx_div⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨hlam, rfl, rfl⟩)
    · rw [stuartLandauCubicSingularityG_apply, stuartLandauCubicSingularityGx_apply,
        stuartLandauCubicSingularityGsigma_apply]
      exact ⟨by ring, by ring, by ring⟩
    · rw [stuartLandauCubicSingularityG_apply, stuartLandauCubicSingularityGx_apply,
        stuartLandauCubicSingularityGsigma_apply]
      exact ⟨by linarith, by ring, by ring⟩

/-- Nonnegative squared-amplitude version of the bifurcation singularity characterization (`0 < μ`),
showing that `0 ≤ x` restricts the bifurcation locus to `0 ≤ μ + ε`. -/
theorem stuartLandauCubic_bifurcation_nonneg_iff {μ : ℝ} (hμ : 0 < μ) (x σ ε lam γ : ℝ) :
    (0 ≤ x ∧ stuartLandauCubicSingularityG x μ σ ε lam γ = 0 ∧
      stuartLandauCubicSingularityGx x μ σ ε γ = 0 ∧
      stuartLandauCubicSingularityGsigma x σ γ = 0) ↔
      (0 ≤ μ + ε ∧
        ((lam = 0 ∧ σ = γ * (μ + ε) ∧ x = μ + ε) ∨
          ((4 / 27) * (μ + ε) ^ 3 = lam ^ 2 * μ ∧ σ = γ * (μ + ε) / 3 ∧ x = (μ + ε) / 3))) := by
  rw [stuartLandauCubic_bifurcation_iff hμ]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨?_, h⟩
    rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith
  · rintro ⟨hX, h⟩
    refine ⟨?_, h⟩
    rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith

end BifurcationSet

end Papers.arxiv_2602_12434

end
