module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddy de Leon, Caroline Lasser,
   "Residual-Based Time Discretization on Nonlinear Approximation Manifolds: Analysis and
   Gaussian Applications", arXiv:2607.15086 (v1), https://arxiv.org/abs/2607.15086v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexGaussian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Fokker--Planck Equations and Single-Gaussian Analytical Solutions

Formalization of the linear Fokker--Planck operator action on complex parametric Gaussians, the
exact single-Gaussian PDE-to-ODE reduction in center-variance coordinates `(S, ν, γ̃)`, closed-form
integral solutions for constant drift slope `A` (with the corrected initial-condition normalization
`γ̃(t) = γ̃₀ - 1/2 ln (S(t) / S₀)`), the literal source formula mismatch witness, explicit solutions
for constant diffusion `D` and sinusoidal drift `b(t) = α + β sin(ω t)`, and exact equivalence
between the integral formulas and the explicit constant/sinusoidal formulas.

## Main declarations

* **Linear operator action**:
  `Papers.arxiv_2607_15086.fpActionFactor`,
  `Papers.arxiv_2607_15086.fokkerPlanck_paramGaussian_action`.
* **Single-Gaussian center-variance reduction**:
  `Papers.arxiv_2607_15086.fpCenterGaussian`,
  `Papers.arxiv_2607_15086.fokkerPlanck_singleGaussian_pde`.
* **General constant-`A` closed-form solutions and erratum witness**:
  `Papers.arxiv_2607_15086.fpSolS`,
  `Papers.arxiv_2607_15086.fpSolNu`,
  `Papers.arxiv_2607_15086.fpSolGammaTilde`,
  `Papers.arxiv_2607_15086.fpSolS_zero`,
  `Papers.arxiv_2607_15086.fpSolNu_zero`,
  `Papers.arxiv_2607_15086.fpSolGammaTilde_zero`,
  `Papers.arxiv_2607_15086.fpSolS_pos`,
  `Papers.arxiv_2607_15086.hasDerivAt_fpSolS`,
  `Papers.arxiv_2607_15086.hasDerivAt_fpSolNu`,
  `Papers.arxiv_2607_15086.hasDerivAt_fpSolGammaTilde`,
  `Papers.arxiv_2607_15086.exists_fokkerPlanck_tildeGamma_mismatch`.
* **Constant-diffusion / sinusoidal-drift explicit solutions and equivalence**:
  `Papers.arxiv_2607_15086.fpConstSinS`,
  `Papers.arxiv_2607_15086.fpConstSinNu`,
  `Papers.arxiv_2607_15086.fpConstSinS_zero`,
  `Papers.arxiv_2607_15086.fpConstSinNu_zero`,
  `Papers.arxiv_2607_15086.fpConstSinS_pos`,
  `Papers.arxiv_2607_15086.hasDerivAt_fpConstSinS`,
  `Papers.arxiv_2607_15086.hasDerivAt_fpConstSinNu`,
  `Papers.arxiv_2607_15086.fpSolS_const_eq_fpConstSinS`,
  `Papers.arxiv_2607_15086.fpSolNu_sin_eq_fpConstSinNu`.

## Source correspondence

Corresponds to Appendix D (`\label{sec:FP_eq}`, lines 1794--1878) of
`main.tex` (`arXiv:2607.15086v1`), under standard Lean axioms:
* Linear Fokker--Planck action factor on a Gaussian basis (`\label{sec:FP_eq}`, lines 1800--1807):
  `fpActionFactor`, `fokkerPlanck_paramGaussian_action`.
* Center-variance single-Gaussian ansatz and ODE system (`\label{sec:FP_eq}`, lines 1845--1850):
  `fpCenterGaussian`, `fokkerPlanck_singleGaussian_pde`.
* Constant-`A` closed-form solutions (`\label{sec:FP_eq}`, lines 1851--1865): `fpSolS`, `fpSolNu`,
  `fpSolGammaTilde`, `hasDerivAt_fpSolS`, `hasDerivAt_fpSolNu`, `hasDerivAt_fpSolGammaTilde`,
  `exists_fokkerPlanck_tildeGamma_mismatch`.
* Explicit constant-`D`, sinusoidal-`b` solutions (`\label{sec:FP_eq}`, lines 1866--1872):
  `fpConstSinS`, `fpConstSinNu`, `hasDerivAt_fpConstSinS`, `hasDerivAt_fpConstSinNu`,
  `fpSolS_const_eq_fpConstSinS`, `fpSolNu_sin_eq_fpConstSinNu`.

## Formalization Notes

In Appendix D (`\label{sec:FP_eq}`, lines 1852 and 1864 of `arXiv:2607.15086v1`), `(S₀, ν₀, γ̃₀)`
are prescribed as the initial conditions at `t = 0`, yet line 1864 writes
`γ̃(t) = γ̃₀ - 1/2 ln S(t)`, which evaluates at `t = 0` to `γ̃₀ - 1/2 ln S₀ ≠ γ̃₀` whenever
`S₀ ≠ 1` (witnessed by `exists_fokkerPlanck_tildeGamma_mismatch`). The repaired formula
`fpSolGammaTilde A S₀ γ₀ D t = γ₀ - 1/2 ln (S(t) / S₀)` satisfies both `γ̃(0) = γ̃₀` (`S₀ ≠ 0`)
and the ODE `γ̃'(t) = -A - 2 D(t) / S(t)`.
-/

public section

namespace Papers.arxiv_2607_15086

open Complex Filter MeasureTheory
open scoped intervalIntegral Topology

/-! ### 1. Linear Fokker--Planck Action on Univariate Complex Gaussians -/

section FokkerPlanckAction

/-- Fokker--Planck linear-action factor
`D(t) (-2 a + (-2 a x + κ)²) - A(t) - (A(t) x + b(t)) (-2 a x + κ)`. -/
noncomputable def fpActionFactor (A b D : ℝ → ℝ) (a κ : ℂ) (t x : ℝ) : ℂ :=
  (D t : ℂ) * (-2 * a + (-2 * a * (x : ℂ) + κ) ^ 2) - (A t : ℂ) -
    ((A t * x + b t : ℝ) : ℂ) * (-2 * a * (x : ℂ) + κ)

lemma fpActionFactor_def (A b D : ℝ → ℝ) (a κ : ℂ) (t x : ℝ) :
    fpActionFactor A b D a κ t x = (D t : ℂ) * (-2 * a + (-2 * a * (x : ℂ) + κ) ^ 2) - (A t : ℂ) -
      ((A t * x + b t : ℝ) : ℂ) * (-2 * a * (x : ℂ) + κ) := by rfl

private lemma hasDerivAt_paramGaussian_fpSpace (a κ γ : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.paramGaussian a κ γ y)
      ((-2 * a * (x : ℂ) + κ) * Complex.paramGaussian a κ γ x) x := by
  have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have harg : HasDerivAt (fun y : ℝ ↦ -a * (y : ℂ) ^ 2 + κ * (y : ℂ) + γ)
      (-2 * a * (x : ℂ) + κ) x := by
    have h1 := ((hx.fun_pow 2).const_mul (-a)).add (hx.const_mul κ)
    exact (h1.add_const γ).congr_deriv (by ring)
  refine harg.cexp.congr_deriv ?_; rw [Complex.paramGaussian_def]; ring

private lemma deriv_deriv_paramGaussian_fpSpace (a κ γ : ℂ) (x : ℝ) :
    deriv (deriv (fun y : ℝ ↦ Complex.paramGaussian a κ γ y)) x =
      (-2 * a + (-2 * a * (x : ℂ) + κ) ^ 2) * Complex.paramGaussian a κ γ x := by
  have h1 : deriv (fun y : ℝ ↦ Complex.paramGaussian a κ γ y) =
      fun y : ℝ ↦ (-2 * a * (y : ℂ) + κ) * Complex.paramGaussian a κ γ y :=
    funext fun y ↦ (hasDerivAt_paramGaussian_fpSpace a κ γ y).deriv
  have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hl : HasDerivAt (fun y : ℝ ↦ -2 * a * (y : ℂ) + κ) (-2 * a) x :=
    ((hx.const_mul (-2 * a)).add_const κ).congr_deriv (by ring)
  have hmul : HasDerivAt (fun y : ℝ ↦ (-2 * a * (y : ℂ) + κ) * Complex.paramGaussian a κ γ y)
      ((-2 * a) * Complex.paramGaussian a κ γ x + (-2 * a * (x : ℂ) + κ) *
        ((-2 * a * (x : ℂ) + κ) * Complex.paramGaussian a κ γ x)) x :=
    hl.mul (hasDerivAt_paramGaussian_fpSpace a κ γ x)
  rw [h1, hmul.deriv]; ring

/-- Exact 1D Fokker--Planck operator action on a complex Gaussian `Complex.paramGaussian a κ γ`. -/
theorem fokkerPlanck_paramGaussian_action (A b D : ℝ → ℝ) (a κ γ : ℂ) (t x : ℝ) :
    (D t : ℂ) * deriv (deriv (fun y : ℝ ↦ Complex.paramGaussian a κ γ y)) x -
        deriv (fun y : ℝ ↦ ((A t * y + b t : ℝ) : ℂ) * Complex.paramGaussian a κ γ y) x =
      fpActionFactor A b D a κ t x * Complex.paramGaussian a κ γ x := by
  have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hw : HasDerivAt (fun y : ℝ ↦ ((A t * y + b t : ℝ) : ℂ)) (A t : ℂ) x := by
    have := ((hx.const_mul (A t : ℂ)).add_const (b t : ℂ)).congr_deriv (by ring)
    simpa [Complex.ofReal_add, Complex.ofReal_mul] using this
  have hmul : HasDerivAt (fun y : ℝ ↦ ((A t * y + b t : ℝ) : ℂ) * Complex.paramGaussian a κ γ y)
      ((A t : ℂ) * Complex.paramGaussian a κ γ x + ((A t * x + b t : ℝ) : ℂ) *
        ((-2 * a * (x : ℂ) + κ) * Complex.paramGaussian a κ γ x)) x :=
    hw.mul (hasDerivAt_paramGaussian_fpSpace a κ γ x)
  rw [deriv_deriv_paramGaussian_fpSpace, hmul.deriv, fpActionFactor_def]
  push_cast; ring

end FokkerPlanckAction

/-! ### 2. Single-Gaussian Center-Variance Reduction and Analytical Solutions -/

section FokkerPlanckSolutions

/-- Center-variance single-Gaussian Fokker--Planck ansatz `exp(-(x - ν(t))² / S(t) + γ̃(t))`. -/
noncomputable def fpCenterGaussian (S ν γt : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (-((x - ν t) ^ 2) / S t + γt t)

lemma fpCenterGaussian_def (S ν γt : ℝ → ℝ) (t x : ℝ) :
    fpCenterGaussian S ν γt t x = Real.exp (-((x - ν t) ^ 2) / S t + γt t) := by rfl

private lemma hasDerivAt_fpCenterGaussian_space (S ν γt : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ fpCenterGaussian S ν γt t y)
      ((-2 * (x - ν t) / S t) * fpCenterGaussian S ν γt t x) x := by
  have harg : HasDerivAt (fun y : ℝ ↦ -((y - ν t) ^ 2) / S t + γt t)
      (-2 * (x - ν t) / S t) x := by
    have h1 := (((hasDerivAt_id' x).sub_const (ν t)).fun_pow 2).neg.div_const (S t)
    exact (h1.add_const (γt t)).congr_deriv (by ring)
  refine harg.exp.congr_deriv ?_; rw [fpCenterGaussian_def]; ring

private lemma deriv_deriv_fpCenterGaussian_space {S ν γt : ℝ → ℝ} (t x : ℝ) :
    deriv (deriv (fun y : ℝ ↦ fpCenterGaussian S ν γt t y)) x =
      (-2 / S t + (-2 * (x - ν t) / S t) ^ 2) * fpCenterGaussian S ν γt t x := by
  have h1 : deriv (fun y : ℝ ↦ fpCenterGaussian S ν γt t y) =
      fun y : ℝ ↦ (-2 * (y - ν t) / S t) * fpCenterGaussian S ν γt t y :=
    funext fun y ↦ (hasDerivAt_fpCenterGaussian_space S ν γt t y).deriv
  have hl : HasDerivAt (fun y : ℝ ↦ -2 * (y - ν t) / S t) (-2 / S t) x := by
    have h := (((hasDerivAt_id' x).sub_const (ν t)).const_mul (-2 : ℝ)).div_const (S t)
    exact h.congr_deriv (by ring)
  have hmul : HasDerivAt (fun y : ℝ ↦ (-2 * (y - ν t) / S t) * fpCenterGaussian S ν γt t y)
      ((-2 / S t) * fpCenterGaussian S ν γt t x + (-2 * (x - ν t) / S t) *
        ((-2 * (x - ν t) / S t) * fpCenterGaussian S ν γt t x)) x :=
    hl.mul (hasDerivAt_fpCenterGaussian_space S ν γt t x)
  rw [h1, hmul.deriv]; ring

/-- Single-Gaussian Fokker--Planck PDE theorem: solving the ODE system for `(S, ν, γ̃)` with
`S t ≠ 0` makes `fpCenterGaussian S ν γt` an exact solution of
`∂_t ψ = D(t) ∂_x² ψ - ∂_x ((A(t) x + b(t)) ψ)`. -/
theorem fokkerPlanck_singleGaussian_pde {A b D S ν γt : ℝ → ℝ} {t : ℝ} (hS_ne : S t ≠ 0)
    (hS : HasDerivAt S (4 * D t + 2 * A t * S t) t) (hν : HasDerivAt ν (A t * ν t + b t) t)
    (hγ : HasDerivAt γt (-A t - 2 * D t / S t) t) (x : ℝ) :
    deriv (fun s : ℝ ↦ fpCenterGaussian S ν γt s x) t =
      D t * deriv (deriv (fun y : ℝ ↦ fpCenterGaussian S ν γt t y)) x -
        deriv (fun y : ℝ ↦ (A t * y + b t) * fpCenterGaussian S ν γt t y) x := by
  have hnum : HasDerivAt (fun s : ℝ ↦ -((x - ν s) ^ 2))
      (2 * (x - ν t) * (A t * ν t + b t)) t := by
    have h1 := ((hasDerivAt_const t x).sub hν).fun_pow 2
    exact h1.neg.congr_deriv (by simp; ring)
  have hquot : HasDerivAt (fun s : ℝ ↦ -((x - ν s) ^ 2) / S s + γt s)
      ((2 * (x - ν t) * (A t * ν t + b t) * S t - (-((x - ν t) ^ 2)) *
        (4 * D t + 2 * A t * S t)) / S t ^ 2 + (-A t - 2 * D t / S t)) t :=
    (hnum.div hS hS_ne).add hγ
  have ht : HasDerivAt (fun s : ℝ ↦ fpCenterGaussian S ν γt s x)
      (fpCenterGaussian S ν γt t x *
        ((2 * (x - ν t) * (A t * ν t + b t) * S t - (-((x - ν t) ^ 2)) *
          (4 * D t + 2 * A t * S t)) / S t ^ 2 + (-A t - 2 * D t / S t))) t := by
    simpa [fpCenterGaussian_def] using hquot.exp
  have hx_drift : HasDerivAt (fun y : ℝ ↦ (A t * y + b t) * fpCenterGaussian S ν γt t y)
      (A t * fpCenterGaussian S ν γt t x +
        (A t * x + b t) * ((-2 * (x - ν t) / S t) * fpCenterGaussian S ν γt t x)) x :=
    ((((hasDerivAt_id' x).const_mul (A t)).add_const (b t)).congr_deriv (by ring)).mul
      (hasDerivAt_fpCenterGaussian_space S ν γt t x)
  rw [ht.deriv, deriv_deriv_fpCenterGaussian_space, hx_drift.deriv]
  field_simp [hS_ne]; ring

/-- Closed-form variance `S(t)` for constant drift slope `A`. -/
noncomputable def fpSolS (A S₀ : ℝ) (D : ℝ → ℝ) (t : ℝ) : ℝ :=
  if A = 0 then S₀ + 4 * ∫ s in (0 : ℝ)..t, D s
  else Real.exp (2 * A * t) * (S₀ + 4 * ∫ s in (0 : ℝ)..t, D s * Real.exp (-2 * A * s))

lemma fpSolS_def (A S₀ : ℝ) (D : ℝ → ℝ) (t : ℝ) :
    fpSolS A S₀ D t =
      if A = 0 then S₀ + 4 * ∫ s in (0 : ℝ)..t, D s
      else Real.exp (2 * A * t) *
        (S₀ + 4 * ∫ s in (0 : ℝ)..t, D s * Real.exp (-2 * A * s)) := by rfl

/-- Closed-form mean `ν(t)` for constant drift slope `A`. -/
noncomputable def fpSolNu (A ν₀ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  if A = 0 then ν₀ + ∫ s in (0 : ℝ)..t, b s
  else Real.exp (A * t) * (ν₀ + ∫ s in (0 : ℝ)..t, b s * Real.exp (-A * s))

lemma fpSolNu_def (A ν₀ : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    fpSolNu A ν₀ b t =
      if A = 0 then ν₀ + ∫ s in (0 : ℝ)..t, b s
      else Real.exp (A * t) * (ν₀ + ∫ s in (0 : ℝ)..t, b s * Real.exp (-A * s)) := by rfl

/-- Repaired closed-form log-normalization `γ̃(t) = γ̃₀ - 1/2 ln (S(t) / S₀)` preserving
`γ̃(0) = γ̃₀` whenever `S₀ ≠ 0`. -/
noncomputable def fpSolGammaTilde (A S₀ γ₀ : ℝ) (D : ℝ → ℝ) (t : ℝ) : ℝ :=
  γ₀ - (1 / 2 : ℝ) * Real.log (fpSolS A S₀ D t / S₀)

lemma fpSolGammaTilde_def (A S₀ γ₀ : ℝ) (D : ℝ → ℝ) (t : ℝ) :
    fpSolGammaTilde A S₀ γ₀ D t =
      γ₀ - (1 / 2 : ℝ) * Real.log (fpSolS A S₀ D t / S₀) := by rfl

@[simp, grind =] theorem fpSolS_zero (A S₀ : ℝ) (D : ℝ → ℝ) : fpSolS A S₀ D 0 = S₀ := by
  by_cases hA : A = 0 <;> simp [fpSolS_def, hA]

@[simp, grind =] theorem fpSolNu_zero (A ν₀ : ℝ) (b : ℝ → ℝ) : fpSolNu A ν₀ b 0 = ν₀ := by
  by_cases hA : A = 0 <;> simp [fpSolNu_def, hA]

@[simp, grind =] theorem fpSolGammaTilde_zero {A S₀ : ℝ} (hS₀ : S₀ ≠ 0) (γ₀ : ℝ) (D : ℝ → ℝ) :
    fpSolGammaTilde A S₀ γ₀ D 0 = γ₀ := by
  simp [fpSolGammaTilde_def, div_self hS₀]

/-- Positivity of `fpSolS A S₀ D t` for `0 < S₀`, `0 ≤ t`, and nonnegative `D` on `[0, t]`. -/
theorem fpSolS_pos {A S₀ t : ℝ} {D : ℝ → ℝ} (hS₀ : 0 < S₀) (ht : 0 ≤ t)
    (hD_nn : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ D s) : 0 < fpSolS A S₀ D t := by
  by_cases hA : A = 0
  · simp only [fpSolS_def, ite_eq_left hA]
    have hint : 0 ≤ ∫ s in (0 : ℝ)..t, D s :=
      intervalIntegral.integral_nonneg ht fun s hs ↦ hD_nn s hs
    linarith
  · simp only [fpSolS_def, ite_eq_right hA]
    have hint : 0 ≤ ∫ s in (0 : ℝ)..t, D s * Real.exp (-2 * A * s) :=
      intervalIntegral.integral_nonneg ht fun _ hs ↦
        mul_nonneg (hD_nn _ hs) (Real.exp_nonneg _)
    exact mul_pos (Real.exp_pos _) (by linarith)

/-- `fpSolS` solves `S'(t) = 4 D(t) + 2 A S(t)` for every continuous `D`. -/
theorem hasDerivAt_fpSolS {A S₀ : ℝ} {D : ℝ → ℝ} (hD : Continuous D) (t : ℝ) :
    HasDerivAt (fpSolS A S₀ D) (4 * D t + 2 * A * fpSolS A S₀ D t) t := by
  by_cases hA : A = 0
  · subst hA
    have heq : fpSolS 0 S₀ D = fun s ↦ S₀ + 4 * ∫ u in (0 : ℝ)..s, D u :=
      funext fun s ↦ by simp [fpSolS_def]
    rw [heq]
    have hi : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, D u) (D t) t :=
      intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable 0 t)
        (hD.stronglyMeasurableAtFilter volume (𝓝 t)) hD.continuousAt
    refine ((hi.const_mul (4 : ℝ)).const_add S₀).congr_deriv ?_; simp
  · have heq : fpSolS A S₀ D = fun s ↦ Real.exp (2 * A * s) *
        (S₀ + 4 * ∫ u in (0 : ℝ)..s, D u * Real.exp (-2 * A * u)) := funext fun s ↦ by
      simp [fpSolS_def, hA]
    rw [heq]
    let g : ℝ → ℝ := fun u ↦ D u * Real.exp (-2 * A * u)
    have hg : Continuous g := hD.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hi : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, g u) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
        (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt
    have hfac : HasDerivAt (fun s ↦ S₀ + 4 * ∫ u in (0 : ℝ)..s, g u) (4 * g t) t :=
      (hi.const_mul (4 : ℝ)).const_add S₀
    have hexp : HasDerivAt (fun s ↦ Real.exp (2 * A * s)) (2 * A * Real.exp (2 * A * t)) t := by
      simpa using ((hasDerivAt_id' t).const_mul (2 * A)).exp.congr_deriv (by ring)
    refine (hexp.mul hfac).congr_deriv ?_
    dsimp only [g]
    have h0 : Real.exp (2 * A * t) * Real.exp (-2 * A * t) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination 4 * D t * h0

/-- `fpSolNu` solves `ν'(t) = A ν(t) + b(t)` for every continuous `b`. -/
theorem hasDerivAt_fpSolNu {A ν₀ : ℝ} {b : ℝ → ℝ} (hb : Continuous b) (t : ℝ) :
    HasDerivAt (fpSolNu A ν₀ b) (A * fpSolNu A ν₀ b t + b t) t := by
  by_cases hA : A = 0
  · subst hA
    have heq : fpSolNu 0 ν₀ b = fun s ↦ ν₀ + ∫ u in (0 : ℝ)..s, b u := funext fun s ↦ by
      simp [fpSolNu_def]
    rw [heq]
    have hi : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, b u) (b t) t :=
      intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 t)
        (hb.stronglyMeasurableAtFilter volume (𝓝 t)) hb.continuousAt
    exact (hi.const_add ν₀).congr_deriv (by simp)
  · have heq : fpSolNu A ν₀ b = fun s ↦ Real.exp (A * s) *
        (ν₀ + ∫ u in (0 : ℝ)..s, b u * Real.exp (-A * u)) := funext fun s ↦ by
      simp [fpSolNu_def, hA]
    rw [heq]
    let g : ℝ → ℝ := fun u ↦ b u * Real.exp (-A * u)
    have hg : Continuous g := hb.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hi : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, g u) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
        (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt
    have hfac : HasDerivAt (fun s ↦ ν₀ + ∫ u in (0 : ℝ)..s, g u) (g t) t := hi.const_add ν₀
    have hexp : HasDerivAt (fun s ↦ Real.exp (A * s)) (A * Real.exp (A * t)) t := by
      simpa using ((hasDerivAt_id' t).const_mul A).exp.congr_deriv (by ring)
    refine (hexp.mul hfac).congr_deriv ?_
    dsimp only [g]
    have h0 : Real.exp (A * t) * Real.exp (-A * t) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination b t * h0

/-- `fpSolGammaTilde` solves `γ̃'(t) = -A - 2 D(t) / S(t)` whenever `S₀ ≠ 0` and
`fpSolS A S₀ D t ≠ 0`. -/
theorem hasDerivAt_fpSolGammaTilde {A S₀ γ₀ : ℝ} {D : ℝ → ℝ} (hD : Continuous D) (hS₀ : S₀ ≠ 0)
    {t : ℝ} (hS : fpSolS A S₀ D t ≠ 0) :
    HasDerivAt (fpSolGammaTilde A S₀ γ₀ D) (-A - 2 * D t / fpSolS A S₀ D t) t := by
  have hlog : HasDerivAt (fun s ↦ Real.log (fpSolS A S₀ D s / S₀))
      (((4 * D t + 2 * A * fpSolS A S₀ D t) / S₀) / (fpSolS A S₀ D t / S₀)) t :=
    ((hasDerivAt_fpSolS hD t).div_const S₀).log (div_ne_zero hS hS₀)
  have hfull := (hasDerivAt_const t γ₀).sub (hlog.const_mul (1 / 2 : ℝ))
  refine hfull.congr_deriv ?_
  field_simp [hS, hS₀]; ring

/-- Counterexample witness showing that `γ̃₀ - (1/2) ln S(t)` violates `γ̃(0) = γ̃₀` whenever
`S₀ ≠ 1`, while the normalized formula `fpSolGammaTilde` with `Real.log (fpSolS A S₀ D t / S₀)`
satisfies both the initial condition and the ODE. -/
theorem exists_fokkerPlanck_tildeGamma_mismatch :
    ∃ A S₀ γ₀ : ℝ, ∃ D : ℝ → ℝ, 0 < S₀ ∧
      γ₀ - (1 / 2 : ℝ) * Real.log (fpSolS A S₀ D 0) ≠ γ₀ ∧
      fpSolGammaTilde A S₀ γ₀ D 0 = γ₀ ∧
      ∀ t : ℝ, HasDerivAt (fpSolGammaTilde A S₀ γ₀ D) (-A - 2 * D t / fpSolS A S₀ D t) t := by
  refine ⟨0, 2, 0, fun _ ↦ 0, by norm_num, ?_, fpSolGammaTilde_zero (by norm_num) 0 _,
    fun t ↦ ?_⟩
  · simp only [fpSolS_zero, zero_sub, neg_ne_zero]
    exact mul_ne_zero (by norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  · exact hasDerivAt_fpSolGammaTilde continuous_const (by norm_num) (by simp [fpSolS_def])

/-- Explicit closed-form variance `S(t)` for constant `A ≠ 0` and constant diffusion `D`. -/
noncomputable def fpConstSinS (A D S₀ t : ℝ) : ℝ :=
  Real.exp (2 * A * t) * (S₀ + (2 * D / A) * (1 - Real.exp (-2 * A * t)))

lemma fpConstSinS_def (A D S₀ t : ℝ) :
    fpConstSinS A D S₀ t =
      Real.exp (2 * A * t) * (S₀ + (2 * D / A) * (1 - Real.exp (-2 * A * t))) := by rfl

/-- Explicit closed-form mean `ν(t)` for constant `A ≠ 0` and sinusoidal drift
`b(t) = α + β sin(ω t)`. -/
noncomputable def fpConstSinNu (A α β ω ν₀ t : ℝ) : ℝ :=
  Real.exp (A * t) * (ν₀ + (α / A) * (1 - Real.exp (-A * t)) + β * ω / (A ^ 2 + ω ^ 2)) -
    (β / (A ^ 2 + ω ^ 2)) * (ω * Real.cos (ω * t) + A * Real.sin (ω * t))

lemma fpConstSinNu_def (A α β ω ν₀ t : ℝ) :
    fpConstSinNu A α β ω ν₀ t =
      Real.exp (A * t) * (ν₀ + (α / A) * (1 - Real.exp (-A * t)) + β * ω / (A ^ 2 + ω ^ 2)) -
        (β / (A ^ 2 + ω ^ 2)) * (ω * Real.cos (ω * t) + A * Real.sin (ω * t)) := by rfl

@[simp, grind =] theorem fpConstSinS_zero (A D S₀ : ℝ) : fpConstSinS A D S₀ 0 = S₀ := by
  simp [fpConstSinS_def]

@[simp, grind =] theorem fpConstSinNu_zero (A α β ω ν₀ : ℝ) : fpConstSinNu A α β ω ν₀ 0 = ν₀ := by
  simp [fpConstSinNu_def]; ring

/-- Positivity of `fpConstSinS A D S₀ t` for `0 < A`, `0 ≤ D`, `0 < S₀`, and `0 ≤ t`. -/
theorem fpConstSinS_pos {A D S₀ t : ℝ} (hA : 0 < A) (hD : 0 ≤ D) (hS₀ : 0 < S₀) (ht : 0 ≤ t) :
    0 < fpConstSinS A D S₀ t := by
  rw [fpConstSinS_def]
  have hle : Real.exp (-2 * A * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hterm : 0 ≤ (2 * D / A) * (1 - Real.exp (-2 * A * t)) :=
    mul_nonneg (div_nonneg (by linarith) hA.le) (by linarith)
  exact mul_pos (Real.exp_pos _) (by linarith)

/-- `fpConstSinS A D S₀` solves `S'(t) = 4 D + 2 A S(t)` whenever `A ≠ 0`. -/
theorem hasDerivAt_fpConstSinS {A : ℝ} (hA : A ≠ 0) (D S₀ t : ℝ) :
    HasDerivAt (fpConstSinS A D S₀) (4 * D + 2 * A * fpConstSinS A D S₀ t) t := by
  have heq : fpConstSinS A D S₀ = fun s ↦ (S₀ + 2 * D / A) * Real.exp (2 * A * s) - 2 * D / A := by
    ext s; rw [fpConstSinS_def]
    have hexp0 : Real.exp (2 * A * s) * Real.exp (-2 * A * s) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination -(2 * D / A) * hexp0
  rw [heq]
  have hexp : HasDerivAt (fun s ↦ Real.exp (2 * A * s)) (2 * A * Real.exp (2 * A * t)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (2 * A)).exp.congr_deriv (by ring)
  exact ((hexp.const_mul (S₀ + 2 * D / A)).sub_const (2 * D / A)).congr_deriv
    (by field_simp [hA]; ring)

/-- `fpConstSinNu A α β ω ν₀` solves `ν'(t) = A ν(t) + (α + β sin(ω t))` whenever `A ≠ 0`. -/
theorem hasDerivAt_fpConstSinNu {A : ℝ} (hA : A ≠ 0) (α β ω ν₀ t : ℝ) :
    HasDerivAt (fpConstSinNu A α β ω ν₀)
      (A * fpConstSinNu A α β ω ν₀ t + (α + β * Real.sin (ω * t))) t := by
  have hden : A ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have heq : fpConstSinNu A α β ω ν₀ = fun s ↦
      (ν₀ + α / A + β * ω / (A ^ 2 + ω ^ 2)) * Real.exp (A * s) - α / A -
        (β / (A ^ 2 + ω ^ 2)) * (ω * Real.cos (ω * s) + A * Real.sin (ω * s)) := by
    ext s; rw [fpConstSinNu_def]
    have hexp0 : Real.exp (A * s) * Real.exp (-A * s) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination -(α / A) * hexp0
  rw [heq]
  have h1 : HasDerivAt (fun s ↦ Real.exp (A * s)) (A * Real.exp (A * t)) t := by
    simpa using ((hasDerivAt_id' t).const_mul A).exp.congr_deriv (by ring)
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id' t).const_mul ω)
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id' t).const_mul ω)
  have h2 := ((h1.const_mul (ν₀ + α / A + β * ω / (A ^ 2 + ω ^ 2))).sub_const (α / A)).sub
    (((hcos.const_mul ω).add (hsin.const_mul A)).const_mul (β / (A ^ 2 + ω ^ 2)))
  exact h2.congr_deriv (by field_simp [hA, hden]; ring)

/-- Exact equivalence between the general integral formula `fpSolS` for constant `D` and the
explicit closed-form variance `fpConstSinS` whenever `A ≠ 0`. -/
theorem fpSolS_const_eq_fpConstSinS {A : ℝ} (hA : A ≠ 0) (D S₀ t : ℝ) :
    fpSolS A S₀ (fun _ ↦ D) t = fpConstSinS A D S₀ t := by
  let g : ℝ → ℝ :=
    fun s ↦ Real.exp (-2 * A * s) * (fpSolS A S₀ (fun _ ↦ D) s - fpConstSinS A D S₀ s)
  have hderiv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (-2 * A * u)) (-2 * A * Real.exp (-2 * A * s)) s :=
      (((hasDerivAt_id' s).const_mul (-2 * A)).exp).congr_deriv (by ring)
    have hdiff := (hasDerivAt_fpSolS (A := A) (S₀ := S₀) (D := fun _ ↦ D) continuous_const s).sub
      (hasDerivAt_fpConstSinS hA D S₀ s)
    exact (hexp.mul hdiff).congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hconst
  exact sub_eq_zero.mp ((mul_eq_zero.mp hconst).resolve_left (Real.exp_ne_zero _))

/-- Exact equivalence between the general integral formula `fpSolNu` for sinusoidal drift
`b(s) = α + β sin(ω s)` and the explicit closed-form mean `fpConstSinNu` whenever `A ≠ 0`. -/
theorem fpSolNu_sin_eq_fpConstSinNu {A : ℝ} (hA : A ≠ 0) (α β ω ν₀ t : ℝ) :
    fpSolNu A ν₀ (fun s ↦ α + β * Real.sin (ω * s)) t = fpConstSinNu A α β ω ν₀ t := by
  let b : ℝ → ℝ := fun s ↦ α + β * Real.sin (ω * s)
  have hb : Continuous b := continuous_const.add
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  let g : ℝ → ℝ := fun s ↦ Real.exp (-A * s) * (fpSolNu A ν₀ b s - fpConstSinNu A α β ω ν₀ s)
  have hderiv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (-A * u)) (-A * Real.exp (-A * s)) s :=
      (((hasDerivAt_id' s).const_mul (-A)).exp).congr_deriv (by ring)
    have hdiff := (hasDerivAt_fpSolNu (A := A) (ν₀ := ν₀) hb s).sub
      (hasDerivAt_fpConstSinNu hA α β ω ν₀ s)
    exact (hexp.mul hdiff).congr_deriv (by simp only [Pi.sub_apply, b]; ring)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hconst
  exact sub_eq_zero.mp ((mul_eq_zero.mp hconst).resolve_left (Real.exp_ne_zero _))

end FokkerPlanckSolutions

end Papers.arxiv_2607_15086
