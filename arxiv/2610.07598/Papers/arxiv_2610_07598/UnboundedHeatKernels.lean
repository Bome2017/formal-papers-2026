module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.Counterexamples

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Unbounded-Domain Heat Kernels and Time-Differentiable `L²` Regularity

Explicit `x`-independent odd heat-kernel dipole profiles (`unboundedPhi0`, `unboundedU10`,
`unboundedOmega0`, `unboundedTheta0`), their spatial and temporal derivatives, `C³` smoothness,
`ZeroModeDecay`, and `TimeDiffL2Real` regularity on `D ∈ {ℝ, [0, ∞), [-1, 1]}` for Nangao Zhang,
*Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
(`arXiv:2610.07598`, `arXiv:2610.07598v1`), under standard Lean axioms.

## Main declarations

* `heatTau`, `heatTau_apply`, `one_lt_heatTau`, `three_le_heatTau_of_nonneg`: shifted diffusion
  time `τ_ν(t) = 3 + 4 ν t`.
* `unboundedPhi0`, `unboundedU10`, `unboundedOmega0`, `unboundedTheta0`: odd heat-kernel dipole
  stream, velocity, vorticity, and temperature profiles.
* `dyFun_unboundedPhi0`, `dyyFun_unboundedPhi0`, `dyFun_unboundedU10`, `dyyFun_unboundedU10`,
  `dyFun_unboundedOmega0`, `dyyFun_unboundedOmega0`, `dyFun_unboundedTheta0`,
  `dyyFun_unboundedTheta0`, `hasDerivAt_unboundedPhi0_t`, `hasDerivAt_unboundedU10_t`,
  `hasDerivAt_unboundedOmega0_t`, `hasDerivAt_unboundedTheta0_t`: spatial and temporal heat-PDE
  identities.
* `unboundedPhi0_contDiffOn`, `unboundedU10_contDiffOn`, `unboundedOmega0_contDiffOn`,
  `unboundedTheta0_contDiffOn`, `memLp_unboundedU10`, `zeroModeDecay_unboundedOmega0`,
  `zeroModeDecay_unboundedTheta0`, `timeDiffL2Real_unboundedU10`,
  `timeDiffL2Real_unboundedOmega0`, `timeDiffL2Real_unboundedTheta0`,
  `timeDiffL2Real_dy_and_y_dy_unboundedOmega0`, `timeDiffL2Real_dy_and_y_dy_unboundedTheta0`:
  classical `C³` smoothness, `L²(D)` decay, and Leibniz `C¹_t L²_y(D)` regularity.

## Source correspondence

Corresponds to `arXiv:2610.07598` (`arXiv:2610.07598v1`):
* Section 1, `\eqref{1.3}` and Theorems 1.1–1.2 (`\label{thm1.1}`, `\label{thm1.2}`).
* Section 2, `\eqref{2.4}`, `\eqref{2.14}`, Proposition 2.1.
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex

/-! ### 1. Explicit Odd Heat-Kernel Solutions on `ℝ` and `[0, ∞)` -/

/-- Shifted diffusion time `τ_ν(t) = 3 + 4 ν t`, strictly bounded below by `1` on `t > -1/2`
for all `0 < ν ≤ 1`. -/
noncomputable def heatTau (ν t : ℝ) : ℝ :=
  3 + 4 * ν * t

@[simp]
theorem heatTau_apply (ν t : ℝ) : heatTau ν t = 3 + 4 * ν * t := by rfl

theorem one_lt_heatTau {ν t : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (ht : -1 / 2 < t) :
    1 < heatTau ν t := by
  rw [heatTau_apply]; nlinarith

theorem three_le_heatTau_of_nonneg {ν t : ℝ} (hν0 : 0 ≤ ν) (ht : 0 ≤ t) :
    3 ≤ heatTau ν t := by
  rw [heatTau_apply]; nlinarith

/-- Odd heat-kernel dipole stream profile `A * (τ_ν(t))^(-3/2) * y * exp(-y² / τ_ν(t))`. -/
noncomputable def unboundedPhi0 (A ν t y : ℝ) : ℝ :=
  A * (heatTau ν t) ^ (-(3 / 2 : ℝ)) * y * Real.exp (-y ^ 2 / heatTau ν t)

/-- Horizontal velocity `u₁ = -∂_y φ₀` for the odd heat-kernel dipole solution. -/
noncomputable def unboundedU10 (A ν t y : ℝ) : ℝ :=
  -A * (heatTau ν t) ^ (-(3 / 2 : ℝ)) * (1 - 2 * y ^ 2 / heatTau ν t) *
    Real.exp (-y ^ 2 / heatTau ν t)

/-- Vorticity `ω₀ = ∂_{yy} φ₀` for the odd heat-kernel dipole solution. -/
noncomputable def unboundedOmega0 (A ν t y : ℝ) : ℝ :=
  A * (heatTau ν t) ^ (-(5 / 2 : ℝ)) * (-6 * y + 4 * y ^ 3 / heatTau ν t) *
    Real.exp (-y ^ 2 / heatTau ν t)

/-- Temperature `θ₀ = B * (τ_μ(t))^(-3/2) * y * exp(-y² / τ_μ(t))`. -/
noncomputable def unboundedTheta0 (B μ t y : ℝ) : ℝ :=
  unboundedPhi0 B μ t y

theorem unboundedPhi0_def (A ν t y : ℝ) :
    unboundedPhi0 A ν t y =
      A * (heatTau ν t) ^ (-(3 / 2 : ℝ)) * y * Real.exp (-y ^ 2 / heatTau ν t) := by rfl

theorem unboundedU10_def (A ν t y : ℝ) :
    unboundedU10 A ν t y =
      -A * (heatTau ν t) ^ (-(3 / 2 : ℝ)) * (1 - 2 * y ^ 2 / heatTau ν t) *
        Real.exp (-y ^ 2 / heatTau ν t) := by rfl

theorem unboundedOmega0_def (A ν t y : ℝ) :
    unboundedOmega0 A ν t y =
      A * (heatTau ν t) ^ (-(5 / 2 : ℝ)) * (-6 * y + 4 * y ^ 3 / heatTau ν t) *
        Real.exp (-y ^ 2 / heatTau ν t) := by rfl

theorem unboundedTheta0_def (B μ t y : ℝ) :
    unboundedTheta0 B μ t y = unboundedPhi0 B μ t y := by rfl

/-! ### 2. Spatial and Temporal Derivatives of the Dipole Heat Profile -/

private noncomputable def kernelH (s y : ℝ) : ℝ :=
  s ^ (-(3 / 2 : ℝ)) * y * Real.exp (-y ^ 2 / s)

private noncomputable def kernelHy (s y : ℝ) : ℝ :=
  s ^ (-(3 / 2 : ℝ)) * (1 - 2 * y ^ 2 / s) * Real.exp (-y ^ 2 / s)

private noncomputable def kernelHyy (s y : ℝ) : ℝ :=
  s ^ (-(5 / 2 : ℝ)) * (-6 * y + 4 * y ^ 3 / s) * Real.exp (-y ^ 2 / s)

private noncomputable def kernelHyyy (s y : ℝ) : ℝ :=
  s ^ (-(5 / 2 : ℝ)) * (-6 + 24 * y ^ 2 / s - 8 * y ^ 4 / s ^ 2) * Real.exp (-y ^ 2 / s)

private noncomputable def kernelHyyyy (s y : ℝ) : ℝ :=
  s ^ (-(7 / 2 : ℝ)) * (60 * y - 80 * y ^ 3 / s + 16 * y ^ 5 / s ^ 2) *
    Real.exp (-y ^ 2 / s)

private lemma hasDerivAt_exp_neg_sq_div (s y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.exp (-z ^ 2 / s))
      ((-2 * y / s) * Real.exp (-y ^ 2 / s)) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / s) (-2 * y / s) y := by
    refine (((hasDerivAt_pow 2 y).neg).div_const s).congr_deriv ?_
    ring
  exact (h1.exp).congr_deriv (by ring)

private lemma hasDerivAt_kernelH_y (s y : ℝ) :
    HasDerivAt (kernelH s) (kernelHy s y) y := by
  have h0 : kernelH s = fun z ↦ (s ^ (-(3 / 2 : ℝ)) * z) * Real.exp (-z ^ 2 / s) := rfl
  rw [h0]
  have hp : HasDerivAt (fun z : ℝ ↦ s ^ (-(3 / 2 : ℝ)) * z) (s ^ (-(3 / 2 : ℝ))) y := by
    simpa using (hasDerivAt_id y).const_mul (s ^ (-(3 / 2 : ℝ)))
  refine (hp.mul (hasDerivAt_exp_neg_sq_div s y)).congr_deriv ?_
  dsimp [kernelHy]; ring

private lemma hasDerivAt_kernelHy_y {s : ℝ} (hs : 0 < s) (y : ℝ) :
    HasDerivAt (kernelHy s) (kernelHyy s y) y := by
  have hpow : s ^ (-(3 / 2 : ℝ)) = s * s ^ (-(5 / 2 : ℝ)) := by
    conv_lhs => rw [show -(3 / 2 : ℝ) = 1 + (-(5 / 2 : ℝ)) by norm_num, Real.rpow_add hs]
    rw [Real.rpow_one]
  have h0 : kernelHy s = fun z ↦ (s ^ (-(3 / 2 : ℝ)) * (1 - 2 * z ^ 2 / s)) *
      Real.exp (-z ^ 2 / s) := rfl
  rw [h0]
  have hpoly : HasDerivAt (fun z : ℝ ↦ s ^ (-(3 / 2 : ℝ)) * (1 - 2 * z ^ 2 / s))
      (s ^ (-(3 / 2 : ℝ)) * (-4 * y / s)) y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 - 2 * z ^ 2 / s) (-4 * y / s) y := by
      refine ((hasDerivAt_const y (1 : ℝ)).sub
        (((hasDerivAt_pow 2 y).const_mul 2).div_const s)).congr_deriv ?_
      ring
    exact h1.const_mul _
  refine (hpoly.mul (hasDerivAt_exp_neg_sq_div s y)).congr_deriv ?_
  dsimp [kernelHyy]
  rw [hpow]
  field_simp [hs.ne']
  ring

private lemma hasDerivAt_kernelHyy_y {s : ℝ} (hs : 0 < s) (y : ℝ) :
    HasDerivAt (kernelHyy s) (kernelHyyy s y) y := by
  have h0 : kernelHyy s = fun z ↦ (s ^ (-(5 / 2 : ℝ)) * (-6 * z + 4 * z ^ 3 / s)) *
      Real.exp (-z ^ 2 / s) := rfl
  rw [h0]
  have hpoly : HasDerivAt (fun z : ℝ ↦ s ^ (-(5 / 2 : ℝ)) * (-6 * z + 4 * z ^ 3 / s))
      (s ^ (-(5 / 2 : ℝ)) * (-6 + 12 * y ^ 2 / s)) y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ -6 * z + 4 * z ^ 3 / s) (-6 + 12 * y ^ 2 / s) y := by
      refine (((hasDerivAt_id y).const_mul (-6 : ℝ)).add
        (((hasDerivAt_pow 3 y).const_mul 4).div_const s)).congr_deriv ?_
      dsimp; ring
    exact h1.const_mul _
  refine (hpoly.mul (hasDerivAt_exp_neg_sq_div s y)).congr_deriv ?_
  dsimp [kernelHyyy]
  field_simp [hs.ne']
  ring

private lemma hasDerivAt_kernelHyyy_y {s : ℝ} (hs : 0 < s) (y : ℝ) :
    HasDerivAt (kernelHyyy s) (kernelHyyyy s y) y := by
  have hpow : s ^ (-(5 / 2 : ℝ)) = s * s ^ (-(7 / 2 : ℝ)) := by
    conv_lhs => rw [show -(5 / 2 : ℝ) = 1 + (-(7 / 2 : ℝ)) by norm_num, Real.rpow_add hs]
    rw [Real.rpow_one]
  have h0 : kernelHyyy s = fun z ↦
      (s ^ (-(5 / 2 : ℝ)) * (-6 + 24 * z ^ 2 / s - 8 * z ^ 4 / s ^ 2)) *
        Real.exp (-z ^ 2 / s) := rfl
  rw [h0]
  have hpoly : HasDerivAt (fun z : ℝ ↦ s ^ (-(5 / 2 : ℝ)) *
        (-6 + 24 * z ^ 2 / s - 8 * z ^ 4 / s ^ 2))
      (s ^ (-(5 / 2 : ℝ)) * (48 * y / s - 32 * y ^ 3 / s ^ 2)) y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ -6 + 24 * z ^ 2 / s - 8 * z ^ 4 / s ^ 2)
        (48 * y / s - 32 * y ^ 3 / s ^ 2) y := by
      refine (((hasDerivAt_const y (-6 : ℝ)).add
        (((hasDerivAt_pow 2 y).const_mul 24).div_const s)).sub
        (((hasDerivAt_pow 4 y).const_mul 8).div_const (s ^ 2))).congr_deriv ?_
      ring
    exact h1.const_mul _
  refine (hpoly.mul (hasDerivAt_exp_neg_sq_div s y)).congr_deriv ?_
  dsimp [kernelHyyyy]
  rw [hpow]
  field_simp [hs.ne']
  ring

private lemma hasDerivAt_kernelHyyyy_y {s : ℝ} (hs : 0 < s) (y : ℝ) :
    HasDerivAt (kernelHyyyy s)
      (s ^ (-(7 / 2 : ℝ)) * (60 - 360 * y ^ 2 / s + 240 * y ^ 4 / s ^ 2 -
        32 * y ^ 6 / s ^ 3) * Real.exp (-y ^ 2 / s)) y := by
  have h0 : kernelHyyyy s = fun z ↦
      (s ^ (-(7 / 2 : ℝ)) * (60 * z - 80 * z ^ 3 / s + 16 * z ^ 5 / s ^ 2)) *
        Real.exp (-z ^ 2 / s) := rfl
  rw [h0]
  have hpoly : HasDerivAt (fun z : ℝ ↦ s ^ (-(7 / 2 : ℝ)) *
        (60 * z - 80 * z ^ 3 / s + 16 * z ^ 5 / s ^ 2))
      (s ^ (-(7 / 2 : ℝ)) * (60 - 240 * y ^ 2 / s + 80 * y ^ 4 / s ^ 2)) y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ 60 * z - 80 * z ^ 3 / s + 16 * z ^ 5 / s ^ 2)
        (60 - 240 * y ^ 2 / s + 80 * y ^ 4 / s ^ 2) y := by
      refine ((((hasDerivAt_id y).const_mul (60 : ℝ)).sub
        (((hasDerivAt_pow 3 y).const_mul 80).div_const s)).add
        (((hasDerivAt_pow 5 y).const_mul 16).div_const (s ^ 2))).congr_deriv ?_
      dsimp; ring
    exact h1.const_mul _
  refine (hpoly.mul (hasDerivAt_exp_neg_sq_div s y)).congr_deriv ?_
  field_simp [hs.ne']
  ring

private lemma hasDerivAt_exp_neg_sq_div_t {s : ℝ} (hs : s ≠ 0) (y : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (-y ^ 2 / τ)) ((y ^ 2 / s ^ 2) * Real.exp (-y ^ 2 / s)) s := by
  have hi : HasDerivAt (fun τ ↦ -y ^ 2 * τ⁻¹) (y ^ 2 / s ^ 2) s := by
    refine ((hasDerivAt_inv hs).const_mul (-y ^ 2)).congr_deriv ?_
    ring
  have hdiv : HasDerivAt (fun τ ↦ -y ^ 2 / τ) (y ^ 2 / s ^ 2) s :=
    hi.congr_of_eventuallyEq (.of_forall fun τ ↦ by ring)
  exact (hdiv.exp).congr_deriv (by ring)

private lemma hasDerivAt_kernelH_s {s : ℝ} (hs : 0 < s) (y : ℝ) :
    HasDerivAt (fun τ ↦ kernelH τ y) ((1 / 4 : ℝ) * kernelHyy s y) s := by
  have hpow : s ^ (-(3 / 2 : ℝ) - 1) = s ^ (-(5 / 2 : ℝ)) := by norm_num
  have hpow2 : s ^ (-(3 / 2 : ℝ)) = s * s ^ (-(5 / 2 : ℝ)) := by
    conv_lhs => rw [show -(3 / 2 : ℝ) = 1 + (-(5 / 2 : ℝ)) by norm_num, Real.rpow_add hs]
    rw [Real.rpow_one]
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ ^ (-(3 / 2 : ℝ)) * y)
      ((-(3 / 2 : ℝ) * s ^ (-(5 / 2 : ℝ))) * y) s := by
    have hr := (hasDerivAt_id s).rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hs.ne')
    rw [id_eq, one_mul, hpow] at hr
    exact (hr.mul_const y).congr_deriv (by ring)
  refine (h1.mul (hasDerivAt_exp_neg_sq_div_t hs.ne' y)).congr_deriv ?_
  dsimp [kernelHyy]
  rw [hpow2]
  field_simp [hs.ne']
  ring

private lemma hasDerivAt_kernelHy_s {s : ℝ} (hs : 0 < s) (y : ℝ) :
    HasDerivAt (fun τ ↦ kernelHy τ y) ((1 / 4 : ℝ) * kernelHyyy s y) s := by
  have hpow : s ^ (-(3 / 2 : ℝ) - 1) = s ^ (-(5 / 2 : ℝ)) := by norm_num
  have hpow2 : s ^ (-(3 / 2 : ℝ)) = s * s ^ (-(5 / 2 : ℝ)) := by
    conv_lhs => rw [show -(3 / 2 : ℝ) = 1 + (-(5 / 2 : ℝ)) by norm_num, Real.rpow_add hs]
    rw [Real.rpow_one]
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * s ^ (-(5 / 2 : ℝ))) s := by
    have hr := (hasDerivAt_id s).rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hs.ne')
    rw [id_eq, one_mul, hpow] at hr
    exact hr.congr_deriv (by ring)
  have h2 : HasDerivAt (fun τ ↦ 1 - 2 * y ^ 2 / τ) (2 * y ^ 2 / s ^ 2) s := by
    have hinv : HasDerivAt (fun τ ↦ -2 * y ^ 2 * τ⁻¹) (2 * y ^ 2 / s ^ 2) s :=
      ((hasDerivAt_inv hs.ne').const_mul (-2 * y ^ 2)).congr_deriv (by ring)
    have hadd := (hasDerivAt_const s (1 : ℝ)).add hinv
    refine (hadd.congr_of_eventuallyEq (.of_forall fun τ ↦ ?_)).congr_deriv (by ring)
    change 1 - 2 * y ^ 2 / τ = 1 + -2 * y ^ 2 * τ⁻¹; ring
  refine ((h1.mul h2).mul (hasDerivAt_exp_neg_sq_div_t hs.ne' y)).congr_deriv ?_
  dsimp [kernelHyyy]
  rw [hpow2]
  field_simp [hs.ne']
  ring

private lemma hasDerivAt_kernelHyy_s {s : ℝ} (hs : 0 < s) (y : ℝ) :
    HasDerivAt (fun τ ↦ kernelHyy τ y) ((1 / 4 : ℝ) * kernelHyyyy s y) s := by
  have hpow : s ^ (-(5 / 2 : ℝ) - 1) = s ^ (-(7 / 2 : ℝ)) := by norm_num
  have hpow2 : s ^ (-(5 / 2 : ℝ)) = s * s ^ (-(7 / 2 : ℝ)) := by
    conv_lhs => rw [show -(5 / 2 : ℝ) = 1 + (-(7 / 2 : ℝ)) by norm_num, Real.rpow_add hs]
    rw [Real.rpow_one]
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ ^ (-(5 / 2 : ℝ)))
      (-(5 / 2 : ℝ) * s ^ (-(7 / 2 : ℝ))) s := by
    have hr := (hasDerivAt_id s).rpow_const (p := -(5 / 2 : ℝ)) (Or.inl hs.ne')
    rw [id_eq, one_mul, hpow] at hr
    exact hr.congr_deriv (by ring)
  have h2 : HasDerivAt (fun τ ↦ -6 * y + 4 * y ^ 3 / τ) (-4 * y ^ 3 / s ^ 2) s := by
    have hinv : HasDerivAt (fun τ ↦ 4 * y ^ 3 * τ⁻¹) (-4 * y ^ 3 / s ^ 2) s :=
      ((hasDerivAt_inv hs.ne').const_mul (4 * y ^ 3)).congr_deriv (by ring)
    have hadd := (hasDerivAt_const s (-6 * y)).add hinv
    refine (hadd.congr_of_eventuallyEq (.of_forall fun τ ↦ ?_)).congr_deriv (by ring)
    change -6 * y + 4 * y ^ 3 / τ = -6 * y + 4 * y ^ 3 * τ⁻¹; ring
  refine ((h1.mul h2).mul (hasDerivAt_exp_neg_sq_div_t hs.ne' y)).congr_deriv ?_
  dsimp [kernelHyyyy]
  rw [hpow2]
  field_simp [hs.ne']
  ring

private lemma unboundedPhi0_eq_mul_kernelH (A ν t y : ℝ) :
    unboundedPhi0 A ν t y = A * kernelH (heatTau ν t) y := by
  dsimp [unboundedPhi0, kernelH]; ring

private lemma unboundedU10_eq_mul_kernelHy (A ν t y : ℝ) :
    unboundedU10 A ν t y = -A * kernelHy (heatTau ν t) y := by
  dsimp [unboundedU10, kernelHy]; ring

private lemma unboundedOmega0_eq_mul_kernelHyy (A ν t y : ℝ) :
    unboundedOmega0 A ν t y = A * kernelHyy (heatTau ν t) y := by
  dsimp [unboundedOmega0, kernelHyy]; ring

theorem dyFun_unboundedPhi0 (A ν t : ℝ) :
    dyFun (unboundedPhi0 A ν t) = fun y ↦ -unboundedU10 A ν t y := by
  ext y
  rw [dyFun_apply, show unboundedPhi0 A ν t = fun z ↦ A * kernelH (heatTau ν t) z from
    funext (unboundedPhi0_eq_mul_kernelH A ν t)]
  rw [((hasDerivAt_kernelH_y (heatTau ν t) y).const_mul A).deriv, unboundedU10_eq_mul_kernelHy]
  ring

theorem dyyFun_unboundedPhi0 (A ν t : ℝ) (hs : 0 < heatTau ν t) :
    dyyFun (unboundedPhi0 A ν t) = unboundedOmega0 A ν t := by
  ext y
  rw [dyyFun_apply, show deriv (unboundedPhi0 A ν t) = fun z ↦ -unboundedU10 A ν t z from by
    ext z; rw [← dyFun_apply, dyFun_unboundedPhi0]]
  rw [show (fun z ↦ -unboundedU10 A ν t z) = fun z ↦ A * kernelHy (heatTau ν t) z from
    funext fun z ↦ by rw [unboundedU10_eq_mul_kernelHy]; ring]
  rw [((hasDerivAt_kernelHy_y hs y).const_mul A).deriv, unboundedOmega0_eq_mul_kernelHyy]

theorem dyFun_unboundedU10 (A ν t : ℝ) (hs : 0 < heatTau ν t) :
    dyFun (unboundedU10 A ν t) = fun y ↦ -unboundedOmega0 A ν t y := by
  ext y
  rw [dyFun_apply, show unboundedU10 A ν t = fun z ↦ -A * kernelHy (heatTau ν t) z from
    funext (unboundedU10_eq_mul_kernelHy A ν t)]
  rw [((hasDerivAt_kernelHy_y hs y).const_mul (-A)).deriv, unboundedOmega0_eq_mul_kernelHyy]
  ring

private lemma dyyFun_unboundedU10_kernel (A ν t : ℝ) (hs : 0 < heatTau ν t) :
    dyyFun (unboundedU10 A ν t) = fun y ↦ -A * kernelHyyy (heatTau ν t) y := by
  ext y
  rw [dyyFun_apply, show deriv (unboundedU10 A ν t) = fun z ↦ -unboundedOmega0 A ν t z from by
    ext z; rw [← dyFun_apply, dyFun_unboundedU10 A ν t hs]]
  rw [show (fun z ↦ -unboundedOmega0 A ν t z) = fun z ↦ -A * kernelHyy (heatTau ν t) z from
    funext fun z ↦ by rw [unboundedOmega0_eq_mul_kernelHyy]; ring]
  rw [((hasDerivAt_kernelHyy_y hs y).const_mul (-A)).deriv]

theorem dyyFun_unboundedU10 (A ν t : ℝ) (hs : 0 < heatTau ν t) :
    dyyFun (unboundedU10 A ν t) = fun y ↦
      -A * (heatTau ν t ^ (-(5 / 2 : ℝ)) *
        (-6 + 24 * y ^ 2 / heatTau ν t - 8 * y ^ 4 / heatTau ν t ^ 2) *
        Real.exp (-y ^ 2 / heatTau ν t)) := by
  rw [dyyFun_unboundedU10_kernel A ν t hs]; rfl

private lemma dyFun_unboundedOmega0_kernel (A ν t : ℝ) (hs : 0 < heatTau ν t) :
    dyFun (unboundedOmega0 A ν t) = fun y ↦ A * kernelHyyy (heatTau ν t) y := by
  ext y
  rw [dyFun_apply, show unboundedOmega0 A ν t = fun z ↦ A * kernelHyy (heatTau ν t) z from
    funext (unboundedOmega0_eq_mul_kernelHyy A ν t)]
  rw [((hasDerivAt_kernelHyy_y hs y).const_mul A).deriv]

theorem dyFun_unboundedOmega0 (A ν t : ℝ) (hs : 0 < heatTau ν t) :
    dyFun (unboundedOmega0 A ν t) = fun y ↦
      A * (heatTau ν t ^ (-(5 / 2 : ℝ)) *
        (-6 + 24 * y ^ 2 / heatTau ν t - 8 * y ^ 4 / heatTau ν t ^ 2) *
        Real.exp (-y ^ 2 / heatTau ν t)) := by
  rw [dyFun_unboundedOmega0_kernel A ν t hs]; rfl

private lemma dyyFun_unboundedOmega0_kernel (A ν t : ℝ) (hs : 0 < heatTau ν t) :
    dyyFun (unboundedOmega0 A ν t) = fun y ↦ A * kernelHyyyy (heatTau ν t) y := by
  ext y
  rw [dyyFun_apply, show deriv (unboundedOmega0 A ν t) = fun z ↦ A * kernelHyyy (heatTau ν t) z
    from by ext z; rw [← dyFun_apply, dyFun_unboundedOmega0_kernel A ν t hs]]
  rw [((hasDerivAt_kernelHyyy_y hs y).const_mul A).deriv]

theorem dyyFun_unboundedOmega0 (A ν t : ℝ) (hs : 0 < heatTau ν t) :
    dyyFun (unboundedOmega0 A ν t) = fun y ↦
      A * (heatTau ν t ^ (-(7 / 2 : ℝ)) *
        (60 * y - 80 * y ^ 3 / heatTau ν t + 16 * y ^ 5 / heatTau ν t ^ 2) *
        Real.exp (-y ^ 2 / heatTau ν t)) := by
  rw [dyyFun_unboundedOmega0_kernel A ν t hs]; rfl

theorem dyFun_unboundedTheta0 (B μ t : ℝ) :
    dyFun (unboundedTheta0 B μ t) = fun y ↦ -unboundedU10 B μ t y :=
  dyFun_unboundedPhi0 B μ t

theorem dyyFun_unboundedTheta0 (B μ t : ℝ) (hs : 0 < heatTau μ t) :
    dyyFun (unboundedTheta0 B μ t) = unboundedOmega0 B μ t :=
  dyyFun_unboundedPhi0 B μ t hs

private lemma hasDerivAt_heatTau (ν t : ℝ) : HasDerivAt (heatTau ν) (4 * ν) t := by
  have hadd := (hasDerivAt_const t (3 : ℝ)).add ((hasDerivAt_id t).const_mul (4 * ν))
  refine (hadd.congr_of_eventuallyEq (.of_forall fun τ ↦ ?_)).congr_deriv (by ring)
  change heatTau ν τ = 3 + 4 * ν * id τ; rw [heatTau_apply, id_eq]

theorem hasDerivAt_unboundedPhi0_t (A ν t y : ℝ) (hs : 0 < heatTau ν t) :
    HasDerivAt (fun τ ↦ unboundedPhi0 A ν τ y) (ν * dyyFun (unboundedPhi0 A ν t) y) t := by
  have hc := ((hasDerivAt_kernelH_s hs y).comp t (hasDerivAt_heatTau ν t)).const_mul A
  refine (hc.congr_of_eventuallyEq (.of_forall fun τ ↦
    unboundedPhi0_eq_mul_kernelH A ν τ y)).congr_deriv ?_
  rw [dyyFun_unboundedPhi0 A ν t hs, unboundedOmega0_eq_mul_kernelHyy]; ring

theorem hasDerivAt_unboundedU10_t (A ν t y : ℝ) (hs : 0 < heatTau ν t) :
    HasDerivAt (fun τ ↦ unboundedU10 A ν τ y) (ν * dyyFun (unboundedU10 A ν t) y) t := by
  have hc := ((hasDerivAt_kernelHy_s hs y).comp t (hasDerivAt_heatTau ν t)).const_mul (-A)
  refine (hc.congr_of_eventuallyEq (.of_forall fun τ ↦
    unboundedU10_eq_mul_kernelHy A ν τ y)).congr_deriv ?_
  rw [dyyFun_unboundedU10_kernel A ν t hs]; ring

theorem hasDerivAt_unboundedOmega0_t (A ν t y : ℝ) (hs : 0 < heatTau ν t) :
    HasDerivAt (fun τ ↦ unboundedOmega0 A ν τ y) (ν * dyyFun (unboundedOmega0 A ν t) y) t := by
  have hc := ((hasDerivAt_kernelHyy_s hs y).comp t (hasDerivAt_heatTau ν t)).const_mul A
  refine (hc.congr_of_eventuallyEq (.of_forall fun τ ↦
    unboundedOmega0_eq_mul_kernelHyy A ν τ y)).congr_deriv ?_
  rw [dyyFun_unboundedOmega0_kernel A ν t hs]; ring

theorem hasDerivAt_unboundedTheta0_t (B μ t y : ℝ) (hs : 0 < heatTau μ t) :
    HasDerivAt (fun τ ↦ unboundedTheta0 B μ τ y) (μ * dyyFun (unboundedTheta0 B μ t) y) t :=
  hasDerivAt_unboundedPhi0_t B μ t y hs

/-! ### 3. Gaussian `L²(D)` Bounds, `TimeDiffL2Real`, and Smoothness -/

private lemma abs_pow_mul_exp_neg_div_le (k : ℕ) {S : ℝ} (hS : 0 < S) (y : ℝ) :
    |y| ^ k * Real.exp (-y ^ 2 / S) ≤
      ((Nat.factorial k : ℝ) * (2 * S) ^ k) ^ (1 / 2 : ℝ) * Real.exp (-y ^ 2 / (2 * S)) := by
  have hx : 0 ≤ y ^ 2 / (2 * S) := by positivity
  have hexp : (y ^ 2 / (2 * S)) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (y ^ 2 / (2 * S)) :=
    Real.pow_div_factorial_le_exp (y ^ 2 / (2 * S)) hx k
  have hkfac : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h2k : |y| ^ (2 * k) ≤ (Nat.factorial k : ℝ) * (2 * S) ^ k * Real.exp (y ^ 2 / (2 * S)) := by
    have hpow : (|y| ^ (2 * k)) = (y ^ 2) ^ k := by
      rw [pow_mul, sq_abs]
    rw [hpow]
    have h1 : (y ^ 2) ^ k / ((2 * S) ^ k * (Nat.factorial k : ℝ)) ≤
        Real.exp (y ^ 2 / (2 * S)) := by
      simpa [div_pow, div_div] using hexp
    have hpos : 0 < (2 * S) ^ k * (Nat.factorial k : ℝ) := by positivity
    calc
      (y ^ 2) ^ k =
          ((y ^ 2) ^ k / ((2 * S) ^ k * (Nat.factorial k : ℝ))) *
            ((2 * S) ^ k * (Nat.factorial k : ℝ)) := by
          field_simp [hpos.ne']
      _ ≤ Real.exp (y ^ 2 / (2 * S)) * ((2 * S) ^ k * (Nat.factorial k : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 hpos.le
      _ = (Nat.factorial k : ℝ) * (2 * S) ^ k * Real.exp (y ^ 2 / (2 * S)) := by ring
  have hsqrt : |y| ^ k ≤ ((Nat.factorial k : ℝ) * (2 * S) ^ k) ^ (1 / 2 : ℝ) *
      Real.exp (y ^ 2 / (2 * S)) ^ (1 / 2 : ℝ) := by
    have hsq : |y| ^ k = Real.sqrt (|y| ^ (2 * k)) := by
      rw [mul_comm, pow_mul, Real.sqrt_sq (pow_nonneg (abs_nonneg y) k)]
    rw [hsq, Real.sqrt_eq_rpow, ← Real.mul_rpow (by positivity) (Real.exp_pos _).le]
    exact Real.rpow_le_rpow (by positivity) h2k (by norm_num)
  have hexp_half : Real.exp (y ^ 2 / (2 * S)) ^ (1 / 2 : ℝ) = Real.exp (y ^ 2 / (4 * S)) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hexp_prod : Real.exp (y ^ 2 / (4 * S)) * Real.exp (-y ^ 2 / S) ≤
      Real.exp (-y ^ 2 / (2 * S)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hy0 : 0 ≤ y ^ 2 / S := by positivity
    have hrew : y ^ 2 / (4 * S) + -y ^ 2 / S = -(3 / 4 : ℝ) * (y ^ 2 / S) := by ring
    have hrew2 : -y ^ 2 / (2 * S) = -(1 / 2 : ℝ) * (y ^ 2 / S) := by ring
    rw [hrew, hrew2]; linarith
  rw [hexp_half] at hsqrt
  calc
    |y| ^ k * Real.exp (-y ^ 2 / S)
        ≤ (((Nat.factorial k : ℝ) * (2 * S) ^ k) ^ (1 / 2 : ℝ) * Real.exp (y ^ 2 / (4 * S))) *
            Real.exp (-y ^ 2 / S) :=
          mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos _).le
    _ = ((Nat.factorial k : ℝ) * (2 * S) ^ k) ^ (1 / 2 : ℝ) *
          (Real.exp (y ^ 2 / (4 * S)) * Real.exp (-y ^ 2 / S)) := by ring
    _ ≤ ((Nat.factorial k : ℝ) * (2 * S) ^ k) ^ (1 / 2 : ℝ) * Real.exp (-y ^ 2 / (2 * S)) :=
          mul_le_mul_of_nonneg_left hexp_prod (by positivity)

private lemma memLp_exp_neg_div_two {D : VerticalDomain} {S : ℝ} (hS : 0 < S) :
    MemLp (fun y : ℝ ↦ Real.exp (-y ^ 2 / (2 * S))) 2 D.measure := by
  have hm : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (-y ^ 2 / (2 * S))) D.measure :=
    (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-y ^ 2 / (2 * S))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  have heq : (fun y : ℝ ↦ Real.exp (-y ^ 2 / (2 * S)) ^ 2) =
      fun y : ℝ ↦ Real.exp (-(1 / S) * y ^ 2) := by
    ext y; rw [sq, ← Real.exp_add]; congr 1; ring
  rw [heq]
  have hint : Integrable (fun y : ℝ ↦ Real.exp (-(1 / S) * y ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  rw [VerticalDomain.measure_def]
  exact hint.integrableOn

private lemma memLp_of_le_poly_exp {D : VerticalDomain} {f : ℝ → ℝ}
    (hf : Continuous f) {S : ℝ} (hS : 0 < S) {C : ℝ}
    (hb : ∀ y : ℝ, |f y| ≤ C * Real.exp (-y ^ 2 / (2 * S))) :
    MemLp f 2 D.measure := by
  have hg : MemLp (fun y : ℝ ↦ C * Real.exp (-y ^ 2 / (2 * S))) 2 D.measure :=
    (memLp_exp_neg_div_two hS).const_mul C
  refine hg.of_le hf.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hb y).trans (le_abs_self _)

private lemma memLp_pow_mul_exp_neg_div {D : VerticalDomain} (k : ℕ) {S : ℝ} (hS : 0 < S) :
    MemLp (fun y : ℝ ↦ y ^ k * Real.exp (-y ^ 2 / S)) 2 D.measure := by
  refine memLp_of_le_poly_exp (by fun_prop) hS
    (C := ((Nat.factorial k : ℝ) * (2 * S) ^ k) ^ (1 / 2 : ℝ)) ?_
  intro y
  rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  exact abs_pow_mul_exp_neg_div_le k hS y

private lemma memLp_complex_of_real_bound {D : VerticalDomain} {f : ℝ → ℝ}
    (hf : MemLp f 2 D.measure) :
    MemLp (fun y : ℝ ↦ (f y : ℂ)) 2 D.measure :=
  Complex.ofRealCLM.comp_memLp' hf

private lemma heatTau_pos_of_mem {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    {p : ℝ × ℝ} (hp : -1 / 2 < p.1) : heatTau ν p.1 ≠ 0 := by
  linarith [one_lt_heatTau hν0 hν1 hp]

private lemma heatTau_contDiffOn (ν : ℝ) :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ heatTau ν p.1) {p | -1 / 2 < p.1} := by
  have h : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ (3 : ℝ) + 4 * ν * p.1) := by fun_prop
  exact h.contDiffOn.congr fun p _ ↦ by rw [heatTau_apply]

theorem unboundedPhi0_contDiffOn (A ν : ℝ) (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ unboundedPhi0 A ν p.1 p.2) {p | -1 / 2 < p.1} := by
  have htau := heatTau_contDiffOn ν
  have hrpow : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ (heatTau ν p.1) ^ (-(3 / 2 : ℝ)))
      {p | -1 / 2 < p.1} :=
    htau.rpow_const_of_ne fun p hp ↦ heatTau_pos_of_mem hν0 hν1 hp
  have hexp : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ Real.exp (-p.2 ^ 2 / heatTau ν p.1))
      {p | -1 / 2 < p.1} :=
    (((contDiffOn_snd.pow 2).neg).div htau fun p hp ↦ heatTau_pos_of_mem hν0 hν1 hp).exp
  have hfull : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦
      A * (heatTau ν p.1) ^ (-(3 / 2 : ℝ)) * p.2 * Real.exp (-p.2 ^ 2 / heatTau ν p.1))
      {p | -1 / 2 < p.1} :=
    (((contDiffOn_const.mul hrpow).mul contDiffOn_snd).mul hexp)
  exact hfull.congr fun p _ ↦ rfl

theorem unboundedU10_contDiffOn (A ν : ℝ) (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ unboundedU10 A ν p.1 p.2) {p | -1 / 2 < p.1} := by
  have htau := heatTau_contDiffOn ν
  have hrpow : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ (heatTau ν p.1) ^ (-(3 / 2 : ℝ)))
      {p | -1 / 2 < p.1} :=
    htau.rpow_const_of_ne fun p hp ↦ heatTau_pos_of_mem hν0 hν1 hp
  have hpoly : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ 1 - 2 * p.2 ^ 2 / heatTau ν p.1)
      {p | -1 / 2 < p.1} :=
    contDiffOn_const.sub ((contDiffOn_const.mul (contDiffOn_snd.pow 2)).div htau
      fun p hp ↦ heatTau_pos_of_mem hν0 hν1 hp)
  have hexp : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ Real.exp (-p.2 ^ 2 / heatTau ν p.1))
      {p | -1 / 2 < p.1} :=
    (((contDiffOn_snd.pow 2).neg).div htau fun p hp ↦ heatTau_pos_of_mem hν0 hν1 hp).exp
  have hfull : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦
      -A * (heatTau ν p.1) ^ (-(3 / 2 : ℝ)) * (1 - 2 * p.2 ^ 2 / heatTau ν p.1) *
        Real.exp (-p.2 ^ 2 / heatTau ν p.1)) {p | -1 / 2 < p.1} :=
    (((contDiffOn_const.mul hrpow).mul hpoly).mul hexp)
  exact hfull.congr fun p _ ↦ rfl

theorem unboundedOmega0_contDiffOn (A ν : ℝ) (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ unboundedOmega0 A ν p.1 p.2) {p | -1 / 2 < p.1} := by
  have htau := heatTau_contDiffOn ν
  have hrpow : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ (heatTau ν p.1) ^ (-(5 / 2 : ℝ)))
      {p | -1 / 2 < p.1} :=
    htau.rpow_const_of_ne fun p hp ↦ heatTau_pos_of_mem hν0 hν1 hp
  have hpoly : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ -6 * p.2 + 4 * p.2 ^ 3 / heatTau ν p.1)
      {p | -1 / 2 < p.1} :=
    (contDiffOn_const.mul contDiffOn_snd).add
      ((contDiffOn_const.mul (contDiffOn_snd.pow 3)).div htau
        fun p hp ↦ heatTau_pos_of_mem hν0 hν1 hp)
  have hexp : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ Real.exp (-p.2 ^ 2 / heatTau ν p.1))
      {p | -1 / 2 < p.1} :=
    (((contDiffOn_snd.pow 2).neg).div htau fun p hp ↦ heatTau_pos_of_mem hν0 hν1 hp).exp
  have hfull : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦
      A * (heatTau ν p.1) ^ (-(5 / 2 : ℝ)) * (-6 * p.2 + 4 * p.2 ^ 3 / heatTau ν p.1) *
        Real.exp (-p.2 ^ 2 / heatTau ν p.1)) {p | -1 / 2 < p.1} :=
    (((contDiffOn_const.mul hrpow).mul hpoly).mul hexp)
  exact hfull.congr fun p _ ↦ rfl

theorem unboundedTheta0_contDiffOn (B μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ unboundedTheta0 B μ p.1 p.2) {p | -1 / 2 < p.1} :=
  unboundedPhi0_contDiffOn B μ hμ0 hμ1

private lemma exp_neg_sq_div_le_of_le {s S : ℝ} (hs : 0 < s) (hsS : s ≤ S) (y : ℝ) :
    Real.exp (-y ^ 2 / s) ≤ Real.exp (-y ^ 2 / S) := by
  apply Real.exp_le_exp.mpr
  have h1 : y ^ 2 / S ≤ y ^ 2 / s := div_le_div_of_nonneg_left (sq_nonneg y) hs hsS
  rw [neg_div, neg_div]
  exact neg_le_neg h1

private lemma kernelH_memLp (D : VerticalDomain) {s : ℝ} (hs : 0 < s) :
    MemLp (kernelH s) 2 D.measure := by
  have hm := memLp_pow_mul_exp_neg_div (D := D) 1 hs
  convert hm.const_mul (s ^ (-(3 / 2 : ℝ))) using 1
  ext y; dsimp [kernelH]; ring

private lemma kernelHy_memLp (D : VerticalDomain) {s : ℝ} (hs : 0 < s) :
    MemLp (kernelHy s) 2 D.measure := by
  have h0 := (memLp_pow_mul_exp_neg_div (D := D) 0 hs).const_mul (s ^ (-(3 / 2 : ℝ)))
  have h2 := (memLp_pow_mul_exp_neg_div (D := D) 2 hs).const_mul (-2 * s ^ (-(3 / 2 : ℝ)) / s)
  convert h0.add h2 using 1
  ext y; dsimp [kernelHy]; ring

private lemma kernelHyy_memLp (D : VerticalDomain) {s : ℝ} (hs : 0 < s) :
    MemLp (kernelHyy s) 2 D.measure := by
  have h1 := (memLp_pow_mul_exp_neg_div (D := D) 1 hs).const_mul (-6 * s ^ (-(5 / 2 : ℝ)))
  have h3 := (memLp_pow_mul_exp_neg_div (D := D) 3 hs).const_mul (4 * s ^ (-(5 / 2 : ℝ)) / s)
  convert h1.add h3 using 1
  ext y; dsimp [kernelHyy]; ring

private lemma kernelHyyy_memLp (D : VerticalDomain) {s : ℝ} (hs : 0 < s) :
    MemLp (kernelHyyy s) 2 D.measure := by
  have h0 := (memLp_pow_mul_exp_neg_div (D := D) 0 hs).const_mul (-6 * s ^ (-(5 / 2 : ℝ)))
  have h2 := (memLp_pow_mul_exp_neg_div (D := D) 2 hs).const_mul (24 * s ^ (-(5 / 2 : ℝ)) / s)
  have h4 := (memLp_pow_mul_exp_neg_div (D := D) 4 hs).const_mul
    (-8 * s ^ (-(5 / 2 : ℝ)) / s ^ 2)
  convert (h0.add h2).add h4 using 1
  ext y; dsimp [kernelHyyy]; ring

private lemma kernelHyyyy_memLp (D : VerticalDomain) {s : ℝ} (hs : 0 < s) :
    MemLp (kernelHyyyy s) 2 D.measure := by
  have h1 := (memLp_pow_mul_exp_neg_div (D := D) 1 hs).const_mul (60 * s ^ (-(7 / 2 : ℝ)))
  have h3 := (memLp_pow_mul_exp_neg_div (D := D) 3 hs).const_mul
    (-80 * s ^ (-(7 / 2 : ℝ)) / s)
  have h5 := (memLp_pow_mul_exp_neg_div (D := D) 5 hs).const_mul
    (16 * s ^ (-(7 / 2 : ℝ)) / s ^ 2)
  convert (h1.add h3).add h5 using 1
  ext y; dsimp [kernelHyyyy]; ring

private lemma y_mul_kernelHyy_memLp (D : VerticalDomain) {s : ℝ} (hs : 0 < s) :
    MemLp (fun y ↦ y * kernelHyy s y) 2 D.measure := by
  have h2 := (memLp_pow_mul_exp_neg_div (D := D) 2 hs).const_mul (-6 * s ^ (-(5 / 2 : ℝ)))
  have h4 := (memLp_pow_mul_exp_neg_div (D := D) 4 hs).const_mul (4 * s ^ (-(5 / 2 : ℝ)) / s)
  convert h2.add h4 using 1
  ext y; dsimp [kernelHyy]; ring

private lemma y_mul_kernelHyyy_memLp (D : VerticalDomain) {s : ℝ} (hs : 0 < s) :
    MemLp (fun y ↦ y * kernelHyyy s y) 2 D.measure := by
  have h1 := (memLp_pow_mul_exp_neg_div (D := D) 1 hs).const_mul (-6 * s ^ (-(5 / 2 : ℝ)))
  have h3 := (memLp_pow_mul_exp_neg_div (D := D) 3 hs).const_mul (24 * s ^ (-(5 / 2 : ℝ)) / s)
  have h5 := (memLp_pow_mul_exp_neg_div (D := D) 5 hs).const_mul
    (-8 * s ^ (-(5 / 2 : ℝ)) / s ^ 2)
  convert (h1.add h3).add h5 using 1
  ext y; dsimp [kernelHyyy]; ring

private lemma y_mul_kernelHyyyy_memLp (D : VerticalDomain) {s : ℝ} (hs : 0 < s) :
    MemLp (fun y ↦ y * kernelHyyyy s y) 2 D.measure := by
  have h2 := (memLp_pow_mul_exp_neg_div (D := D) 2 hs).const_mul (60 * s ^ (-(7 / 2 : ℝ)))
  have h4 := (memLp_pow_mul_exp_neg_div (D := D) 4 hs).const_mul
    (-80 * s ^ (-(7 / 2 : ℝ)) / s)
  have h6 := (memLp_pow_mul_exp_neg_div (D := D) 6 hs).const_mul
    (16 * s ^ (-(7 / 2 : ℝ)) / s ^ 2)
  convert (h2.add h4).add h6 using 1
  ext y; dsimp [kernelHyyyy]; ring

theorem memLp_unboundedU10 (D : VerticalDomain) (A ν : ℝ) (hν0 : 0 < ν)
    {t : ℝ} (ht : 0 ≤ t) : MemLp (unboundedU10 A ν t) 2 D.measure := by
  have hs : 0 < heatTau ν t := by linarith [three_le_heatTau_of_nonneg hν0.le ht]
  exact MemLp.ae_eq (.of_forall fun y ↦ (unboundedU10_eq_mul_kernelHy A ν t y).symm)
    ((kernelHy_memLp D hs).const_mul (-A))

private lemma abs_kernel_poly_le_of_tau_bounds {S₁ S₂ : ℝ} (hS₁ : 1 ≤ S₁) (hS₁₂ : S₁ ≤ S₂)
    (a b c : ℝ) (p q r : ℕ) (e : ℝ) (he : e ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc S₁ S₂, ∀ y : ℝ,
      |s ^ e * (a * y ^ p + b * y ^ q / s + c * y ^ r / s ^ 2) * Real.exp (-y ^ 2 / s)| ≤
        C * Real.exp (-y ^ 2 / (2 * S₂)) := by
  have hS₂ : 0 < S₂ := by linarith
  have h1S : 0 < S₁ := by linarith
  let K : ℝ := S₁ ^ e * (|a| * ((Nat.factorial p : ℝ) * (2 * S₂) ^ p) ^ (1 / 2 : ℝ) +
    |b| / S₁ * ((Nat.factorial q : ℝ) * (2 * S₂) ^ q) ^ (1 / 2 : ℝ) +
    |c| / S₁ ^ 2 * ((Nat.factorial r : ℝ) * (2 * S₂) ^ r) ^ (1 / 2 : ℝ))
  refine ⟨K, by positivity, fun s hs y ↦ ?_⟩
  have hs0 : 0 < s := by linarith [hs.1]
  have hse : s ^ e ≤ S₁ ^ e := Real.rpow_le_rpow_of_nonpos h1S hs.1 he
  have hexp : Real.exp (-y ^ 2 / s) ≤ Real.exp (-y ^ 2 / S₂) :=
    exp_neg_sq_div_le_of_le hs0 hs.2 y
  have hpoly : |a * y ^ p + b * y ^ q / s + c * y ^ r / s ^ 2| ≤
      |a| * |y| ^ p + |b| / S₁ * |y| ^ q + |c| / S₁ ^ 2 * |y| ^ r := by
    have hb : |b * y ^ q / s| ≤ |b| / S₁ * |y| ^ q := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos hs0, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (abs_nonneg b) h1S hs.1)
        (by positivity)
    have hc : |c * y ^ r / s ^ 2| ≤ |c| / S₁ ^ 2 * |y| ^ r := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos (sq_pos_of_pos hs0), mul_div_right_comm]
      have hsq : S₁ ^ 2 ≤ s ^ 2 := by nlinarith [hs.1]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (abs_nonneg c) (sq_pos_of_pos h1S) hsq) (by positivity)
    calc
      |a * y ^ p + b * y ^ q / s + c * y ^ r / s ^ 2|
          ≤ |a * y ^ p + b * y ^ q / s| + |c * y ^ r / s ^ 2| := abs_add_le _ _
      _ ≤ |a * y ^ p| + |b * y ^ q / s| + |c * y ^ r / s ^ 2| := by
            linarith [abs_add_le (a * y ^ p) (b * y ^ q / s)]
      _ ≤ |a| * |y| ^ p + |b| / S₁ * |y| ^ q + |c| / S₁ ^ 2 * |y| ^ r := by
            rw [abs_mul, abs_pow]; linarith
  have hpe : (|a| * |y| ^ p + |b| / S₁ * |y| ^ q + |c| / S₁ ^ 2 * |y| ^ r) *
      Real.exp (-y ^ 2 / S₂) ≤
      (|a| * ((Nat.factorial p : ℝ) * (2 * S₂) ^ p) ^ (1 / 2 : ℝ) +
        |b| / S₁ * ((Nat.factorial q : ℝ) * (2 * S₂) ^ q) ^ (1 / 2 : ℝ) +
        |c| / S₁ ^ 2 * ((Nat.factorial r : ℝ) * (2 * S₂) ^ r) ^ (1 / 2 : ℝ)) *
          Real.exp (-y ^ 2 / (2 * S₂)) := by
    have hp := abs_pow_mul_exp_neg_div_le p hS₂ y
    have hq := abs_pow_mul_exp_neg_div_le q hS₂ y
    have hr := abs_pow_mul_exp_neg_div_le r hS₂ y
    have h1 := mul_le_mul_of_nonneg_left hp (abs_nonneg a)
    have h2 := mul_le_mul_of_nonneg_left hq (div_nonneg (abs_nonneg b) h1S.le)
    have h3 := mul_le_mul_of_nonneg_left hr (div_nonneg (abs_nonneg c) (sq_nonneg S₁))
    nlinarith
  rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 e), abs_of_pos (Real.exp_pos _)]
  calc
    s ^ e * |a * y ^ p + b * y ^ q / s + c * y ^ r / s ^ 2| * Real.exp (-y ^ 2 / s)
        ≤ S₁ ^ e * (|a| * |y| ^ p + |b| / S₁ * |y| ^ q + |c| / S₁ ^ 2 * |y| ^ r) *
            Real.exp (-y ^ 2 / S₂) := by
          gcongr
    _ ≤ S₁ ^ e * ((|a| * ((Nat.factorial p : ℝ) * (2 * S₂) ^ p) ^ (1 / 2 : ℝ) +
          |b| / S₁ * ((Nat.factorial q : ℝ) * (2 * S₂) ^ q) ^ (1 / 2 : ℝ) +
          |c| / S₁ ^ 2 * ((Nat.factorial r : ℝ) * (2 * S₂) ^ r) ^ (1 / 2 : ℝ)) *
          Real.exp (-y ^ 2 / (2 * S₂))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hpe (Real.rpow_pos_of_pos h1S e).le
    _ = K * Real.exp (-y ^ 2 / (2 * S₂)) := by dsimp [K]; ring

private lemma timeDiffL2Real_of_exp_bound {D : VerticalDomain} (g : ℝ → ℝ → ℝ)
    (hdt : ∀ t : ℝ, -1 / 2 < t → ∀ y : ℝ, HasDerivAt (fun τ ↦ g τ y)
      (deriv (fun τ ↦ g τ y) t) t)
    (hmem_g : ∀ s : ℝ, 0 ≤ s → ∃ S > 0, ∃ K : ℝ, ∀ y,
      |g s y| ≤ K * Real.exp (-y ^ 2 / (2 * S)))
    (hloc : ∀ t ≥ 0, ∃ S > 0, ∃ K : ℝ, ∀ s ∈ Set.Icc (t - 1 / 4) (t + 1 / 4), ∀ y : ℝ,
      |g s y| ≤ K * Real.exp (-y ^ 2 / (2 * S)) ∧
      |deriv (fun τ ↦ g τ y) s| ≤ K * Real.exp (-y ^ 2 / (2 * S)))
    (hg_cont : ∀ t : ℝ, 0 ≤ t → Continuous (g t))
    (hdt_cont : ∀ t : ℝ, -1 / 2 < t → Continuous (fun y ↦ deriv (fun τ ↦ g τ y) t)) :
    TimeDiffL2Real D g := by
  rw [timeDiffL2Real_def]
  refine ⟨fun t ht y ↦ (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hdt t (by linarith) y)).differentiableAt,
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨S, hS, K, hK⟩ := hmem_g t ht
    exact memLp_complex_of_real_bound (memLp_of_le_poly_exp (hg_cont t ht) hS hK)
  · obtain ⟨S, hS, K, hK⟩ := hloc t ht
    have ht_mem : t ∈ Set.Icc (t - 1 / 4) (t + 1 / 4) := ⟨by linarith, by linarith⟩
    have hfn : (fun y ↦ deriv (fun s ↦ (g s y : ℂ)) t) =
        fun y ↦ ((deriv (fun τ ↦ g τ y) t : ℝ) : ℂ) := funext fun y ↦
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hdt t (by linarith) y)).deriv
    rw [hfn]
    exact memLp_complex_of_real_bound (D := D)
      (memLp_of_le_poly_exp (hdt_cont t (by linarith)) hS fun y ↦ (hK t ht_mem y).2)
  · obtain ⟨S, hS, K, hK⟩ := hloc t ht
    refine ⟨1 / 4, by norm_num, fun y ↦ K * Real.exp (-y ^ 2 / (2 * S)),
      (memLp_exp_neg_div_two hS).const_mul K, fun s hs ↦ ?_⟩
    have hs_mem : s ∈ Set.Icc (t - 1 / 4) (t + 1 / 4) := by
      have habs := abs_lt.mp hs; exact ⟨by linarith, by linarith⟩
    have hs_gt : -1 / 2 < s := by linarith [hs_mem.1]
    refine ⟨fun y ↦ (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      (hdt s hs_gt y)).differentiableAt, fun y _ ↦ ?_⟩
    have hb := hK s hs_mem y
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hb.1
    · have hdC : deriv (fun τ ↦ (g τ y : ℂ)) s = ((deriv (fun τ ↦ g τ y) s : ℝ) : ℂ) :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hdt s hs_gt y)).deriv
      rw [hdC, Complex.norm_real, Real.norm_eq_abs]; exact hb.2

private lemma timeDiffL2Real_mul_y_of_exp_bound {D : VerticalDomain} (g : ℝ → ℝ → ℝ)
    (hdt : ∀ t : ℝ, -1 / 2 < t → ∀ y : ℝ, HasDerivAt (fun τ ↦ g τ y)
      (deriv (fun τ ↦ g τ y) t) t)
    (hmem_g : ∀ s : ℝ, 0 ≤ s → ∃ S > 0, ∃ K : ℝ, ∀ y,
      |g s y| ≤ K * Real.exp (-y ^ 2 / (2 * S)))
    (hloc : ∀ t ≥ 0, ∃ S > 0, ∃ K : ℝ, ∀ s ∈ Set.Icc (t - 1 / 4) (t + 1 / 4), ∀ y : ℝ,
      |g s y| ≤ K * Real.exp (-y ^ 2 / (2 * S)) ∧
      |deriv (fun τ ↦ g τ y) s| ≤ K * Real.exp (-y ^ 2 / (2 * S)))
    (hg_cont : ∀ t : ℝ, 0 ≤ t → Continuous (g t))
    (hdt_cont : ∀ t : ℝ, -1 / 2 < t → Continuous (fun y ↦ deriv (fun τ ↦ g τ y) t)) :
    TimeDiffL2Real D (fun t y ↦ y * g t y) := by
  have hdt' : ∀ t : ℝ, -1 / 2 < t → ∀ y : ℝ, HasDerivAt (fun τ ↦ y * g τ y)
      (deriv (fun τ ↦ y * g τ y) t) t := fun t ht y ↦ by
    have hd := (hdt t ht y).const_mul y; exact hd.deriv ▸ hd
  have hpow : ∀ {S : ℝ}, 0 < S → ∀ {K v : ℝ} {y : ℝ},
      |v| ≤ K * Real.exp (-y ^ 2 / (2 * S)) →
      |y * v| ≤ (K * ((Nat.factorial 1 : ℝ) * (2 * (2 * S)) ^ 1) ^ (1 / 2 : ℝ)) *
        Real.exp (-y ^ 2 / (2 * (2 * S))) := fun {S} hS {K v y} hv ↦ by
    have hp := abs_pow_mul_exp_neg_div_le 1 (S := 2 * S) (by positivity) y
    rw [pow_one] at hp
    have hK : 0 ≤ K := by
      by_contra hneg
      have : K * Real.exp (-y ^ 2 / (2 * S)) < 0 :=
        mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (Real.exp_pos _)
      linarith [abs_nonneg v]
    rw [abs_mul]
    calc
      |y| * |v| ≤ |y| * (K * Real.exp (-y ^ 2 / (2 * S))) :=
        mul_le_mul_of_nonneg_left hv (abs_nonneg y)
      _ = K * (|y| * Real.exp (-y ^ 2 / (2 * S))) := by ring
      _ ≤ K * (((Nat.factorial 1 : ℝ) * (2 * (2 * S)) ^ 1) ^ (1 / 2 : ℝ) *
            Real.exp (-y ^ 2 / (2 * (2 * S)))) :=
          mul_le_mul_of_nonneg_left hp hK
      _ = (K * ((Nat.factorial 1 : ℝ) * (2 * (2 * S)) ^ 1) ^ (1 / 2 : ℝ)) *
            Real.exp (-y ^ 2 / (2 * (2 * S))) := by ring
  refine timeDiffL2Real_of_exp_bound (fun t y ↦ y * g t y) hdt' ?_ ?_
    (fun t ht ↦ continuous_id.mul (hg_cont t ht)) (fun t ht ↦ ?_)
  · intro s hs
    obtain ⟨S, hS, K, hK⟩ := hmem_g s hs
    refine ⟨2 * S, by positivity,
      K * ((Nat.factorial 1 : ℝ) * (2 * (2 * S)) ^ 1) ^ (1 / 2 : ℝ),
      fun y ↦ hpow hS (hK y)⟩
  · intro t ht
    obtain ⟨S, hS, K, hK⟩ := hloc t ht
    refine ⟨2 * S, by positivity,
      K * ((Nat.factorial 1 : ℝ) * (2 * (2 * S)) ^ 1) ^ (1 / 2 : ℝ), fun s hs y ↦ ?_⟩
    have hs_gt : -1 / 2 < s := by linarith [hs.1]
    rw [((hdt s hs_gt y).const_mul y).deriv]
    exact ⟨hpow hS (hK s hs y).1, hpow hS (hK s hs y).2⟩
  · have hfn : (fun y ↦ deriv (fun τ ↦ y * g τ y) t) =
        fun y ↦ y * deriv (fun τ ↦ g τ y) t :=
      funext fun y ↦ ((hdt t ht y).const_mul y).deriv
    rw [hfn]; exact continuous_id.mul (hdt_cont t ht)

private lemma heatTau_mem_Icc {ν t₀ s : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (_ht₀ : 0 ≤ t₀)
    (hs : s ∈ Set.Icc (t₀ - 1 / 4) (t₀ + 1 / 4)) :
    heatTau ν s ∈ Set.Icc 1 (heatTau ν (t₀ + 1 / 4)) := by
  have hs0 : -1 / 2 < s := by linarith [hs.1]
  refine ⟨(one_lt_heatTau hν0 hν1 hs0).le, ?_⟩
  rw [heatTau_apply, heatTau_apply]; nlinarith [hs.2]

theorem timeDiffL2Real_unboundedU10 (D : VerticalDomain) (A ν : ℝ)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    TimeDiffL2Real D (unboundedU10 A ν) := by
  refine timeDiffL2Real_of_exp_bound (unboundedU10 A ν) ?_ ?_ ?_ ?_ ?_
  · intro t ht y
    have htau : 0 < heatTau ν t := by linarith [one_lt_heatTau hν0 hν1 ht]
    have hd := hasDerivAt_unboundedU10_t A ν t y htau
    exact hd.deriv ▸ hd
  · intro s _
    have hs1 : 1 ≤ heatTau ν s := (one_lt_heatTau hν0 hν1 (by linarith)).le
    have hs2 : heatTau ν s ≤ heatTau ν (|s| + 1) := by
      rw [heatTau_apply, heatTau_apply]; nlinarith [le_abs_self s]
    obtain ⟨C, _, hC⟩ := abs_kernel_poly_le_of_tau_bounds (le_refl 1) (hs1.trans hs2) (-A) (2 * A)
      0 0 2 0 (-(3 / 2 : ℝ)) (by norm_num)
    refine ⟨heatTau ν (|s| + 1), by linarith [hs1, hs2], C, fun y ↦ ?_⟩
    refine le_trans (le_of_eq ?_) (hC (heatTau ν s) ⟨hs1, hs2⟩ y)
    dsimp [unboundedU10]; ring_nf
  · intro t ht
    let S₂ : ℝ := heatTau ν (t + 1 / 4)
    have hS₁₂ : 1 ≤ S₂ := (one_lt_heatTau hν0 hν1 (t := t + 1 / 4) (by linarith)).le
    obtain ⟨C₁, hC₁, h₁⟩ := abs_kernel_poly_le_of_tau_bounds (le_refl 1) hS₁₂ (-A) (2 * A) 0
      0 2 0 (-(3 / 2 : ℝ)) (by norm_num)
    obtain ⟨C₂, hC₂, h₂⟩ := abs_kernel_poly_le_of_tau_bounds (le_refl 1) hS₁₂ (6 * A * ν)
      (-24 * A * ν) (8 * A * ν) 0 2 4 (-(5 / 2 : ℝ)) (by norm_num)
    refine ⟨S₂, by linarith, C₁ + C₂, fun s hs y ↦ ?_⟩
    have hτ := heatTau_mem_Icc hν0 hν1 ht hs
    have hs_pos : 0 < heatTau ν s := by linarith [hτ.1]
    rw [(hasDerivAt_unboundedU10_t A ν s y hs_pos).deriv, dyyFun_unboundedU10_kernel A ν s hs_pos]
    have hb1 : |unboundedU10 A ν s y| ≤ C₁ * Real.exp (-y ^ 2 / (2 * S₂)) := by
      refine le_trans (le_of_eq ?_) (h₁ (heatTau ν s) hτ y); dsimp [unboundedU10]; ring_nf
    have hb2 : |-A * kernelHyyy (heatTau ν s) y * ν| ≤ C₂ * Real.exp (-y ^ 2 / (2 * S₂)) := by
      refine le_trans (le_of_eq ?_) (h₂ (heatTau ν s) hτ y); dsimp [kernelHyyy]; ring_nf
    have hexp_pos : 0 ≤ Real.exp (-y ^ 2 / (2 * S₂)) := (Real.exp_pos _).le
    refine ⟨hb1.trans (mul_le_mul_of_nonneg_right (by linarith) hexp_pos), ?_⟩
    rw [show ν * (-A * kernelHyyy (heatTau ν s) y) = -A * kernelHyyy (heatTau ν s) y * ν by ring]
    exact hb2.trans (mul_le_mul_of_nonneg_right (by linarith) hexp_pos)
  · intro t _; rw [show unboundedU10 A ν t = fun y ↦ -A * heatTau ν t ^ (-(3 / 2 : ℝ)) *
      (1 - 2 * y ^ 2 / heatTau ν t) * Real.exp (-y ^ 2 / heatTau ν t) from rfl]; fun_prop
  · intro t ht
    have htau : 0 < heatTau ν t := by linarith [one_lt_heatTau hν0 hν1 ht]
    have hfn : (fun y ↦ deriv (fun τ ↦ unboundedU10 A ν τ y) t) =
        fun y ↦ -A * kernelHyyy (heatTau ν t) y * ν := funext fun y ↦ by
      rw [(hasDerivAt_unboundedU10_t A ν t y htau).deriv,
        dyyFun_unboundedU10_kernel A ν t htau]; ring
    rw [hfn]; simp only [kernelHyyy]; fun_prop

theorem timeDiffL2Real_unboundedOmega0 (D : VerticalDomain) (A ν : ℝ)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    TimeDiffL2Real D (unboundedOmega0 A ν) := by
  refine timeDiffL2Real_of_exp_bound (unboundedOmega0 A ν) ?_ ?_ ?_ ?_ ?_
  · intro t ht y
    have htau : 0 < heatTau ν t := by linarith [one_lt_heatTau hν0 hν1 ht]
    have hd := hasDerivAt_unboundedOmega0_t A ν t y htau
    exact hd.deriv ▸ hd
  · intro s _
    have hs1 : 1 ≤ heatTau ν s := (one_lt_heatTau hν0 hν1 (by linarith)).le
    have hs2 : heatTau ν s ≤ heatTau ν (|s| + 1) := by
      rw [heatTau_apply, heatTau_apply]; nlinarith [le_abs_self s]
    obtain ⟨C, _, hC⟩ := abs_kernel_poly_le_of_tau_bounds (le_refl 1) (hs1.trans hs2) (-6 * A)
      (4 * A) 0 1 3 0 (-(5 / 2 : ℝ)) (by norm_num)
    refine ⟨heatTau ν (|s| + 1), by linarith [hs1, hs2], C, fun y ↦ ?_⟩
    refine le_trans (le_of_eq ?_) (hC (heatTau ν s) ⟨hs1, hs2⟩ y)
    dsimp [unboundedOmega0]; ring_nf
  · intro t ht
    let S₂ : ℝ := heatTau ν (t + 1 / 4)
    have hS₁₂ : 1 ≤ S₂ := (one_lt_heatTau hν0 hν1 (t := t + 1 / 4) (by linarith)).le
    obtain ⟨C₁, hC₁, h₁⟩ := abs_kernel_poly_le_of_tau_bounds (le_refl 1) hS₁₂ (-6 * A) (4 * A) 0
      1 3 0 (-(5 / 2 : ℝ)) (by norm_num)
    obtain ⟨C₂, hC₂, h₂⟩ := abs_kernel_poly_le_of_tau_bounds (le_refl 1) hS₁₂ (60 * A * ν)
      (-80 * A * ν) (16 * A * ν) 1 3 5 (-(7 / 2 : ℝ)) (by norm_num)
    refine ⟨S₂, by linarith, C₁ + C₂, fun s hs y ↦ ?_⟩
    have hτ := heatTau_mem_Icc hν0 hν1 ht hs
    have hs_pos : 0 < heatTau ν s := by linarith [hτ.1]
    rw [(hasDerivAt_unboundedOmega0_t A ν s y hs_pos).deriv,
      dyyFun_unboundedOmega0_kernel A ν s hs_pos]
    have hb1 : |unboundedOmega0 A ν s y| ≤ C₁ * Real.exp (-y ^ 2 / (2 * S₂)) := by
      refine le_trans (le_of_eq ?_) (h₁ (heatTau ν s) hτ y); dsimp [unboundedOmega0]; ring_nf
    have hb2 : |A * kernelHyyyy (heatTau ν s) y * ν| ≤ C₂ * Real.exp (-y ^ 2 / (2 * S₂)) := by
      refine le_trans (le_of_eq ?_) (h₂ (heatTau ν s) hτ y); dsimp [kernelHyyyy]; ring_nf
    refine ⟨hb1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le), ?_⟩
    rw [show ν * (A * kernelHyyyy (heatTau ν s) y) = A * kernelHyyyy (heatTau ν s) y * ν by ring]
    exact hb2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · intro t _; rw [show unboundedOmega0 A ν t = fun y ↦ A * heatTau ν t ^ (-(5 / 2 : ℝ)) *
      (-6 * y + 4 * y ^ 3 / heatTau ν t) * Real.exp (-y ^ 2 / heatTau ν t) from rfl]; fun_prop
  · intro t ht
    have htau : 0 < heatTau ν t := by linarith [one_lt_heatTau hν0 hν1 ht]
    have hfn : (fun y ↦ deriv (fun τ ↦ unboundedOmega0 A ν τ y) t) =
        fun y ↦ A * kernelHyyyy (heatTau ν t) y * ν := funext fun y ↦ by
      rw [(hasDerivAt_unboundedOmega0_t A ν t y htau).deriv,
        dyyFun_unboundedOmega0_kernel A ν t htau]
      ring
    rw [hfn]; simp only [kernelHyyyy]; fun_prop

private lemma hasDerivAt_kernelHyyy_s {s : ℝ} (hs : 0 < s) (y : ℝ) :
    HasDerivAt (fun τ ↦ kernelHyyy τ y)
      (s ^ (-(7 / 2 : ℝ)) * (15 - 90 * y ^ 2 / s + 60 * y ^ 4 / s ^ 2 - 8 * y ^ 6 / s ^ 3) *
        Real.exp (-y ^ 2 / s)) s := by
  have hpow : s ^ (-(5 / 2 : ℝ) - 1) = s ^ (-(7 / 2 : ℝ)) := by norm_num
  have hpow2 : s ^ (-(5 / 2 : ℝ)) = s * s ^ (-(7 / 2 : ℝ)) := by
    conv_lhs => rw [show -(5 / 2 : ℝ) = 1 + (-(7 / 2 : ℝ)) by norm_num, Real.rpow_add hs]
    rw [Real.rpow_one]
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ ^ (-(5 / 2 : ℝ)))
      (-(5 / 2 : ℝ) * s ^ (-(7 / 2 : ℝ))) s := by
    have hr := (hasDerivAt_id s).rpow_const (p := -(5 / 2 : ℝ)) (Or.inl hs.ne')
    rw [id_eq, one_mul, hpow] at hr
    exact hr.congr_deriv (by ring)
  have h2 : HasDerivAt (fun τ ↦ -6 + 24 * y ^ 2 / τ - 8 * y ^ 4 / τ ^ 2)
      (-24 * y ^ 2 / s ^ 2 + 16 * y ^ 4 / s ^ 3) s := by
    have ha : HasDerivAt (fun τ ↦ 24 * y ^ 2 * τ⁻¹) (-24 * y ^ 2 / s ^ 2) s :=
      ((hasDerivAt_inv hs.ne').const_mul (24 * y ^ 2)).congr_deriv (by ring)
    have hb : HasDerivAt (fun τ ↦ -8 * y ^ 4 * (τ ^ 2)⁻¹) (16 * y ^ 4 / s ^ 3) s := by
      have hp := ((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs.ne')).const_mul (-8 * y ^ 4)
      refine hp.congr_deriv ?_; field_simp [hs.ne']; ring
    have hadd := ((hasDerivAt_const s (-6 : ℝ)).add ha).add hb
    refine (hadd.congr_of_eventuallyEq (.of_forall fun τ ↦ ?_)).congr_deriv (by ring)
    change -6 + 24 * y ^ 2 / τ - 8 * y ^ 4 / τ ^ 2 =
      -6 + 24 * y ^ 2 * τ⁻¹ + -8 * y ^ 4 * (τ ^ 2)⁻¹
    ring
  refine ((h1.mul h2).mul (hasDerivAt_exp_neg_sq_div_t hs.ne' y)).congr_deriv ?_
  dsimp [kernelHyyy]; rw [hpow2]; field_simp [hs.ne']; ring

private lemma hasDerivAt_dy_unboundedOmega0_t (A ν t y : ℝ) (ht : -1 / 2 < t)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    HasDerivAt (fun τ ↦ dyFun (unboundedOmega0 A ν τ) y)
      (4 * A * ν * (heatTau ν t) ^ (-(7 / 2 : ℝ)) *
        (15 - 90 * y ^ 2 / heatTau ν t + 60 * y ^ 4 / heatTau ν t ^ 2 -
          8 * y ^ 6 / heatTau ν t ^ 3) *
        Real.exp (-y ^ 2 / heatTau ν t)) t := by
  have htau : 0 < heatTau ν t := by linarith [one_lt_heatTau hν0 hν1 ht]
  have hc := ((hasDerivAt_kernelHyyy_s htau y).comp t (hasDerivAt_heatTau ν t)).const_mul A
  have hev : (fun τ ↦ A * kernelHyyy (heatTau ν τ) y) =ᶠ[nhds t]
      fun τ ↦ dyFun (unboundedOmega0 A ν τ) y := by
    have ho : IsOpen {τ : ℝ | -1 / 2 < τ} := isOpen_lt continuous_const continuous_id
    filter_upwards [ho.mem_nhds ht] with τ hτ
    have hτ0 : 0 < heatTau ν τ := by linarith [one_lt_heatTau hν0 hν1 hτ]
    rw [dyFun_unboundedOmega0_kernel A ν τ hτ0]
  exact (hc.congr_of_eventuallyEq hev.symm).congr_deriv (by ring)

theorem timeDiffL2Real_dy_and_y_dy_unboundedOmega0 (D : VerticalDomain) (A ν : ℝ)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    TimeDiffL2Real D (fun t ↦ dyFun (unboundedOmega0 A ν t)) ∧
    TimeDiffL2Real D (fun t y ↦ y * dyFun (unboundedOmega0 A ν t) y) := by
  have hdt : ∀ t : ℝ, -1 / 2 < t → ∀ y : ℝ,
      HasDerivAt (fun τ ↦ dyFun (unboundedOmega0 A ν τ) y)
        (deriv (fun τ ↦ dyFun (unboundedOmega0 A ν τ) y) t) t := fun t ht y ↦ by
    have hd := hasDerivAt_dy_unboundedOmega0_t A ν t y ht hν0 hν1; exact hd.deriv ▸ hd
  have hmem : ∀ s : ℝ, 0 ≤ s → ∃ S > 0, ∃ K : ℝ, ∀ y,
      |dyFun (unboundedOmega0 A ν s) y| ≤ K * Real.exp (-y ^ 2 / (2 * S)) := fun s _ ↦ by
    have hs1 : 1 ≤ heatTau ν s := (one_lt_heatTau hν0 hν1 (by linarith)).le
    have hs2 : heatTau ν s ≤ heatTau ν (|s| + 1) := by
      rw [heatTau_apply, heatTau_apply]; nlinarith [le_abs_self s]
    obtain ⟨C, _, hC⟩ := abs_kernel_poly_le_of_tau_bounds (le_refl 1) (hs1.trans hs2)
      (-6 * A) (24 * A) (-8 * A) 0 2 4 (-(5 / 2 : ℝ)) (by norm_num)
    refine ⟨heatTau ν (|s| + 1), by linarith [hs1, hs2], C, fun y ↦ ?_⟩
    rw [dyFun_unboundedOmega0_kernel A ν s (by linarith)]
    refine le_trans (le_of_eq ?_) (hC (heatTau ν s) ⟨hs1, hs2⟩ y)
    dsimp [kernelHyyy]; ring_nf
  have hloc : ∀ t ≥ 0, ∃ S > 0, ∃ K : ℝ, ∀ s ∈ Set.Icc (t - 1 / 4) (t + 1 / 4), ∀ y : ℝ,
      |dyFun (unboundedOmega0 A ν s) y| ≤ K * Real.exp (-y ^ 2 / (2 * S)) ∧
      |deriv (fun τ ↦ dyFun (unboundedOmega0 A ν τ) y) s| ≤ K * Real.exp (-y ^ 2 / (2 * S)) := by
    intro t ht
    let S₂ : ℝ := heatTau ν (t + 1 / 4)
    have hS₁₂ : 1 ≤ S₂ := (one_lt_heatTau hν0 hν1 (t := t + 1 / 4) (by linarith)).le
    obtain ⟨C₁, hC₁, h₁⟩ := abs_kernel_poly_le_of_tau_bounds (le_refl 1) hS₁₂
      (-6 * A) (24 * A) (-8 * A) 0 2 4 (-(5 / 2 : ℝ)) (by norm_num)
    obtain ⟨C₂, hC₂, h₂⟩ := abs_kernel_poly_le_of_tau_bounds (le_refl 1) hS₁₂
      (60 * A * ν) (-360 * A * ν) (240 * A * ν) 0 2 4 (-(7 / 2 : ℝ)) (by norm_num)
    obtain ⟨C₃, hC₃, h₃⟩ := abs_kernel_poly_le_of_tau_bounds (le_refl 1) hS₁₂
      (-32 * A * ν) 0 0 6 0 0 (-(13 / 2 : ℝ)) (by norm_num)
    refine ⟨S₂, by linarith, C₁ + C₂ + C₃, fun s hs y ↦ ?_⟩
    have hτ := heatTau_mem_Icc hν0 hν1 ht hs
    have hs_gt : -1 / 2 < s := by linarith [hs.1]
    have hs_pos : 0 < heatTau ν s := by linarith [hτ.1]
    rw [dyFun_unboundedOmega0_kernel A ν s hs_pos,
      (hasDerivAt_dy_unboundedOmega0_t A ν s y hs_gt hν0 hν1).deriv]
    have hb1 : |A * kernelHyyy (heatTau ν s) y| ≤ C₁ * Real.exp (-y ^ 2 / (2 * S₂)) := by
      refine le_trans (le_of_eq ?_) (h₁ (heatTau ν s) hτ y); dsimp [kernelHyyy]; ring_nf
    have hsplit : 4 * A * ν * heatTau ν s ^ (-(7 / 2 : ℝ)) *
        (15 - 90 * y ^ 2 / heatTau ν s + 60 * y ^ 4 / heatTau ν s ^ 2 -
          8 * y ^ 6 / heatTau ν s ^ 3) * Real.exp (-y ^ 2 / heatTau ν s) =
        heatTau ν s ^ (-(7 / 2 : ℝ)) * (60 * A * ν * y ^ 0 + (-360 * A * ν) * y ^ 2 / heatTau ν s +
          240 * A * ν * y ^ 4 / heatTau ν s ^ 2) * Real.exp (-y ^ 2 / heatTau ν s) +
        heatTau ν s ^ (-(13 / 2 : ℝ)) * (-32 * A * ν * y ^ 6 + 0 * y ^ 0 / heatTau ν s +
          0 * y ^ 0 / heatTau ν s ^ 2) * Real.exp (-y ^ 2 / heatTau ν s) := by
      have hpow : heatTau ν s ^ (-(13 / 2 : ℝ)) =
          heatTau ν s ^ (-(7 / 2 : ℝ)) * (heatTau ν s ^ (3 : ℕ))⁻¹ := by
        have hrn : heatTau ν s ^ (-(3 : ℝ)) = (heatTau ν s ^ (3 : ℝ))⁻¹ :=
          Real.rpow_neg hs_pos.le (3 : ℝ)
        have hr3 : heatTau ν s ^ (3 : ℝ) = heatTau ν s ^ (3 : ℕ) := by norm_cast
        rw [show -(13 / 2 : ℝ) = -(7 / 2 : ℝ) + (-(3 : ℝ)) by norm_num,
          Real.rpow_add hs_pos, hrn, hr3]
      rw [hpow]; field_simp [hs_pos.ne']; ring
    have hb2 := h₂ (heatTau ν s) hτ y
    have hb3 := h₃ (heatTau ν s) hτ y
    have hdt_le : |4 * A * ν * heatTau ν s ^ (-(7 / 2 : ℝ)) *
        (15 - 90 * y ^ 2 / heatTau ν s + 60 * y ^ 4 / heatTau ν s ^ 2 -
          8 * y ^ 6 / heatTau ν s ^ 3) * Real.exp (-y ^ 2 / heatTau ν s)| ≤
        (C₂ + C₃) * Real.exp (-y ^ 2 / (2 * S₂)) := by
      rw [hsplit]; exact (abs_add_le _ _).trans (by nlinarith)
    refine ⟨hb1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le),
      hdt_le.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)⟩
  have hgc : ∀ t ≥ 0, Continuous (dyFun (unboundedOmega0 A ν t)) := fun t ht ↦ by
    have htau : 0 < heatTau ν t := by linarith [one_lt_heatTau hν0 hν1 (by linarith : -1 / 2 < t)]
    rw [dyFun_unboundedOmega0_kernel A ν t htau]; simp only [kernelHyyy]; fun_prop
  have hdtc : ∀ t, -1 / 2 < t →
      Continuous (fun y ↦ deriv (fun τ ↦ dyFun (unboundedOmega0 A ν τ) y) t) := fun t ht ↦ by
    rw [show (fun y ↦ deriv (fun τ ↦ dyFun (unboundedOmega0 A ν τ) y) t) =
      fun y ↦ 4 * A * ν * (heatTau ν t) ^ (-(7 / 2 : ℝ)) *
        (15 - 90 * y ^ 2 / heatTau ν t + 60 * y ^ 4 / heatTau ν t ^ 2 -
          8 * y ^ 6 / heatTau ν t ^ 3) * Real.exp (-y ^ 2 / heatTau ν t) from funext fun y ↦
      (hasDerivAt_dy_unboundedOmega0_t A ν t y ht hν0 hν1).deriv]
    fun_prop
  exact ⟨timeDiffL2Real_of_exp_bound _ hdt hmem hloc hgc hdtc,
    timeDiffL2Real_mul_y_of_exp_bound _ hdt hmem hloc hgc hdtc⟩

theorem timeDiffL2Real_unboundedTheta0 (D : VerticalDomain) (B μ : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    TimeDiffL2Real D (unboundedTheta0 B μ) := by
  refine timeDiffL2Real_of_exp_bound (unboundedTheta0 B μ) ?_ ?_ ?_ ?_ ?_
  · intro t ht y
    have htau : 0 < heatTau μ t := by linarith [one_lt_heatTau hμ0 hμ1 ht]
    have hd := hasDerivAt_unboundedPhi0_t B μ t y htau
    exact hd.deriv ▸ hd
  · intro s _
    have hs1 : 1 ≤ heatTau μ s := (one_lt_heatTau hμ0 hμ1 (by linarith)).le
    have hs2 : heatTau μ s ≤ heatTau μ (|s| + 1) := by
      rw [heatTau_apply, heatTau_apply]; nlinarith [le_abs_self s]
    obtain ⟨C, _, hC⟩ := abs_kernel_poly_le_of_tau_bounds (le_refl 1) (hs1.trans hs2) B 0 0
      1 0 0 (-(3 / 2 : ℝ)) (by norm_num)
    refine ⟨heatTau μ (|s| + 1), by linarith [hs1, hs2], C, fun y ↦ ?_⟩
    refine le_trans (le_of_eq ?_) (hC (heatTau μ s) ⟨hs1, hs2⟩ y)
    dsimp [unboundedTheta0, unboundedPhi0]; ring_nf
  · intro t ht
    let S₂ : ℝ := heatTau μ (t + 1 / 4)
    have hS₁₂ : 1 ≤ S₂ := (one_lt_heatTau hμ0 hμ1 (t := t + 1 / 4) (by linarith)).le
    obtain ⟨C₁, hC₁, h₁⟩ := abs_kernel_poly_le_of_tau_bounds (le_refl 1) hS₁₂ B 0 0
      1 0 0 (-(3 / 2 : ℝ)) (by norm_num)
    obtain ⟨C₂, hC₂, h₂⟩ := abs_kernel_poly_le_of_tau_bounds (le_refl 1) hS₁₂ (-6 * B * μ)
      (4 * B * μ) 0 1 3 0 (-(5 / 2 : ℝ)) (by norm_num)
    refine ⟨S₂, by linarith, C₁ + C₂, fun s hs y ↦ ?_⟩
    have hτ := heatTau_mem_Icc hμ0 hμ1 ht hs
    have hs_pos : 0 < heatTau μ s := by linarith [hτ.1]
    have hd := (hasDerivAt_unboundedPhi0_t B μ s y hs_pos).deriv
    rw [show unboundedTheta0 B μ = unboundedPhi0 B μ from rfl, hd,
      dyyFun_unboundedPhi0 B μ s hs_pos, unboundedOmega0_eq_mul_kernelHyy]
    have hb1 : |unboundedPhi0 B μ s y| ≤ C₁ * Real.exp (-y ^ 2 / (2 * S₂)) := by
      refine le_trans (le_of_eq ?_) (h₁ (heatTau μ s) hτ y); dsimp [unboundedPhi0]; ring_nf
    have hb2 : |B * kernelHyy (heatTau μ s) y * μ| ≤ C₂ * Real.exp (-y ^ 2 / (2 * S₂)) := by
      refine le_trans (le_of_eq ?_) (h₂ (heatTau μ s) hτ y); dsimp [kernelHyy]; ring_nf
    refine ⟨hb1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le), ?_⟩
    rw [show μ * (B * kernelHyy (heatTau μ s) y) = B * kernelHyy (heatTau μ s) y * μ by ring]
    exact hb2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · intro t _; rw [show unboundedTheta0 B μ t = fun y ↦ B * heatTau μ t ^ (-(3 / 2 : ℝ)) *
      y * Real.exp (-y ^ 2 / heatTau μ t) from rfl]; fun_prop
  · intro t ht
    have htau : 0 < heatTau μ t := by linarith [one_lt_heatTau hμ0 hμ1 ht]
    have hfn : (fun y ↦ deriv (fun τ ↦ unboundedTheta0 B μ τ y) t) =
        fun y ↦ B * kernelHyy (heatTau μ t) y * μ := funext fun y ↦ by
      rw [show unboundedTheta0 B μ = unboundedPhi0 B μ from rfl,
        (hasDerivAt_unboundedPhi0_t B μ t y htau).deriv,
        dyyFun_unboundedPhi0 B μ t htau, unboundedOmega0_eq_mul_kernelHyy]; ring
    rw [hfn]; simp only [kernelHyy]; fun_prop

theorem timeDiffL2Real_dy_and_y_dy_unboundedTheta0 (D : VerticalDomain) (B μ : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    TimeDiffL2Real D (fun t ↦ dyFun (unboundedTheta0 B μ t)) ∧
    TimeDiffL2Real D (fun t y ↦ y * dyFun (unboundedTheta0 B μ t) y) := by
  have hev : ∀ y : ℝ, (fun τ ↦ dyFun (unboundedTheta0 B μ τ) y) =
      fun τ ↦ -unboundedU10 B μ τ y := fun y ↦
    funext fun τ ↦ by rw [dyFun_unboundedTheta0]
  have hdt1 : ∀ t : ℝ, -1 / 2 < t → ∀ y : ℝ,
      HasDerivAt (fun τ ↦ dyFun (unboundedTheta0 B μ τ) y)
        (-(μ * dyyFun (unboundedU10 B μ t) y)) t := fun t ht y ↦ by
    have htau : 0 < heatTau μ t := by linarith [one_lt_heatTau hμ0 hμ1 ht]
    have hc := (hasDerivAt_unboundedU10_t B μ t y htau).neg
    have hc' : HasDerivAt (fun τ ↦ -unboundedU10 B μ τ y)
        (-(μ * dyyFun (unboundedU10 B μ t) y)) t := hc
    exact hc'.congr_of_eventuallyEq (.of_forall fun τ ↦ congr_fun (hev y) τ)
  have hdt : ∀ t : ℝ, -1 / 2 < t → ∀ y : ℝ,
      HasDerivAt (fun τ ↦ dyFun (unboundedTheta0 B μ τ) y)
        (deriv (fun τ ↦ dyFun (unboundedTheta0 B μ τ) y) t) t := fun t ht y ↦ by
    have hd := hdt1 t ht y; exact hd.deriv ▸ hd
  have hmem : ∀ s : ℝ, 0 ≤ s → ∃ S > 0, ∃ K : ℝ, ∀ y,
      |dyFun (unboundedTheta0 B μ s) y| ≤ K * Real.exp (-y ^ 2 / (2 * S)) := fun s _ ↦ by
    have hs1 : 1 ≤ heatTau μ s := (one_lt_heatTau hμ0 hμ1 (by linarith)).le
    have hs2 : heatTau μ s ≤ heatTau μ (|s| + 1) := by
      rw [heatTau_apply, heatTau_apply]; nlinarith [le_abs_self s]
    obtain ⟨C, _, hC⟩ := abs_kernel_poly_le_of_tau_bounds (le_refl 1) (hs1.trans hs2)
      B (-2 * B) 0 0 2 0 (-(3 / 2 : ℝ)) (by norm_num)
    refine ⟨heatTau μ (|s| + 1), by linarith [hs1, hs2], C, fun y ↦ ?_⟩
    rw [dyFun_unboundedTheta0]
    refine le_trans (le_of_eq ?_) (hC (heatTau μ s) ⟨hs1, hs2⟩ y)
    dsimp [unboundedU10]; ring_nf
  have hloc : ∀ t ≥ 0, ∃ S > 0, ∃ K : ℝ, ∀ s ∈ Set.Icc (t - 1 / 4) (t + 1 / 4), ∀ y : ℝ,
      |dyFun (unboundedTheta0 B μ s) y| ≤ K * Real.exp (-y ^ 2 / (2 * S)) ∧
      |deriv (fun τ ↦ dyFun (unboundedTheta0 B μ τ) y) s| ≤ K * Real.exp (-y ^ 2 / (2 * S)) := by
    intro t ht
    let S₂ : ℝ := heatTau μ (t + 1 / 4)
    have hS₁₂ : 1 ≤ S₂ := (one_lt_heatTau hμ0 hμ1 (t := t + 1 / 4) (by linarith)).le
    obtain ⟨C₁, hC₁, h₁⟩ := abs_kernel_poly_le_of_tau_bounds (le_refl 1) hS₁₂
      B (-2 * B) 0 0 2 0 (-(3 / 2 : ℝ)) (by norm_num)
    obtain ⟨C₂, hC₂, h₂⟩ := abs_kernel_poly_le_of_tau_bounds (le_refl 1) hS₁₂
      (-6 * B * μ) (24 * B * μ) (-8 * B * μ) 0 2 4 (-(5 / 2 : ℝ)) (by norm_num)
    refine ⟨S₂, by linarith, C₁ + C₂, fun s hs y ↦ ?_⟩
    have hτ := heatTau_mem_Icc hμ0 hμ1 ht hs
    have hs_gt : -1 / 2 < s := by linarith [hs.1]
    have hs_pos : 0 < heatTau μ s := by linarith [hτ.1]
    rw [dyFun_unboundedTheta0, (hdt1 s hs_gt y).deriv, dyyFun_unboundedU10_kernel B μ s hs_pos]
    have hb1 : |-unboundedU10 B μ s y| ≤ C₁ * Real.exp (-y ^ 2 / (2 * S₂)) := by
      refine le_trans (le_of_eq ?_) (h₁ (heatTau μ s) hτ y); dsimp [unboundedU10]; ring_nf
    have hb2 : |-(μ * (-B * kernelHyyy (heatTau μ s) y))| ≤ C₂ * Real.exp (-y ^ 2 / (2 * S₂)) := by
      refine le_trans (le_of_eq ?_) (h₂ (heatTau μ s) hτ y); dsimp [kernelHyyy]; ring_nf
    exact ⟨hb1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le),
      hb2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)⟩
  have hgc : ∀ t ≥ 0, Continuous (dyFun (unboundedTheta0 B μ t)) := fun t _ ↦ by
    rw [dyFun_unboundedTheta0]; dsimp [unboundedU10]; fun_prop
  have hdtc : ∀ t, -1 / 2 < t →
      Continuous (fun y ↦ deriv (fun τ ↦ dyFun (unboundedTheta0 B μ τ) y) t) := fun t ht ↦ by
    have htau : 0 < heatTau μ t := by linarith [one_lt_heatTau hμ0 hμ1 ht]
    rw [show (fun y ↦ deriv (fun τ ↦ dyFun (unboundedTheta0 B μ τ) y) t) =
      fun y ↦ -(μ * (-B * kernelHyyy (heatTau μ t) y)) from funext fun y ↦ by
        rw [(hdt1 t ht y).deriv, dyyFun_unboundedU10_kernel B μ t htau]]
    simp only [kernelHyyy]; fun_prop
  exact ⟨timeDiffL2Real_of_exp_bound _ hdt hmem hloc hgc hdtc,
    timeDiffL2Real_mul_y_of_exp_bound _ hdt hmem hloc hgc hdtc⟩

/-! ### 4. `ZeroModeDecay` for Unbounded Dipole Profiles -/

theorem zeroModeDecay_unboundedOmega0 (D : VerticalDomain) (A ν : ℝ)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ZeroModeDecay D (unboundedOmega0 A ν t) := by
  have hs : 0 < heatTau ν t := by linarith [one_lt_heatTau hν0 hν1 (by linarith : -1 / 2 < t)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [funext (unboundedOmega0_eq_mul_kernelHyy A ν t)] using
      (kernelHyy_memLp D hs).const_mul A
  · rw [dyFun_unboundedOmega0_kernel A ν t hs]; exact (kernelHyyy_memLp D hs).const_mul A
  · rw [dyyFun_unboundedOmega0_kernel A ν t hs]; exact (kernelHyyyy_memLp D hs).const_mul A
  · have hd3 : dyFun (dyyFun (unboundedOmega0 A ν t)) =
        fun y ↦ A * (heatTau ν t ^ (-(7 / 2 : ℝ)) * (60 - 360 * y ^ 2 / heatTau ν t +
          240 * y ^ 4 / heatTau ν t ^ 2 - 32 * y ^ 6 / heatTau ν t ^ 3) *
          Real.exp (-y ^ 2 / heatTau ν t)) := by
      ext y; rw [dyyFun_unboundedOmega0_kernel A ν t hs, dyFun_apply]
      exact ((hasDerivAt_kernelHyyyy_y hs y).const_mul A).deriv
    rw [hd3]
    have h0 := (memLp_pow_mul_exp_neg_div (D := D) 0 hs).const_mul (60 : ℝ)
    have h2 := (memLp_pow_mul_exp_neg_div (D := D) 2 hs).const_mul (-360 / heatTau ν t)
    have h4 := (memLp_pow_mul_exp_neg_div (D := D) 4 hs).const_mul (240 / heatTau ν t ^ 2)
    have h6 := (memLp_pow_mul_exp_neg_div (D := D) 6 hs).const_mul (-32 / heatTau ν t ^ 3)
    exact MemLp.ae_eq (.of_forall fun y ↦ by dsimp; ring)
      ((((h0.add h2).add h4).add h6).const_mul (A * heatTau ν t ^ (-(7 / 2 : ℝ))))
  · rw [dyFun_unboundedOmega0_kernel A ν t hs]
    exact MemLp.ae_eq (.of_forall fun y ↦ by dsimp; ring)
      ((y_mul_kernelHyyy_memLp D hs).const_mul A)
  · rw [dyyFun_unboundedOmega0_kernel A ν t hs]
    exact MemLp.ae_eq (.of_forall fun y ↦ by dsimp; ring)
      ((y_mul_kernelHyyyy_memLp D hs).const_mul A)
  · rw [dyFun_unboundedOmega0_kernel A ν t hs, dyyFun_unboundedOmega0_kernel A ν t hs]
    have hd3 : (fun y ↦ y ^ 2 * (A * kernelHyyy (heatTau ν t) y) *
        dyFun (fun y' ↦ A * kernelHyyyy (heatTau ν t) y') y) =
        fun y ↦ A ^ 2 * (y ^ 2 * kernelHyyy (heatTau ν t) y *
          (heatTau ν t ^ (-(7 / 2 : ℝ)) * (60 - 360 * y ^ 2 / heatTau ν t +
            240 * y ^ 4 / heatTau ν t ^ 2 - 32 * y ^ 6 / heatTau ν t ^ 3) *
            Real.exp (-y ^ 2 / heatTau ν t))) := by
      ext y; rw [dyFun_apply, ((hasDerivAt_kernelHyyyy_y hs y).const_mul A).deriv]; ring
    rw [hd3]
    have hleft : MemLp (fun y ↦ y * kernelHyyy (heatTau ν t) y) 2 D.measure :=
      y_mul_kernelHyyy_memLp D hs
    have hright : MemLp (fun y ↦ y * (heatTau ν t ^ (-(7 / 2 : ℝ)) *
        (60 - 360 * y ^ 2 / heatTau ν t + 240 * y ^ 4 / heatTau ν t ^ 2 -
          32 * y ^ 6 / heatTau ν t ^ 3) * Real.exp (-y ^ 2 / heatTau ν t))) 2 D.measure := by
      have h1 := (memLp_pow_mul_exp_neg_div (D := D) 1 hs).const_mul (60 : ℝ)
      have h3 := (memLp_pow_mul_exp_neg_div (D := D) 3 hs).const_mul (-360 / heatTau ν t)
      have h5 := (memLp_pow_mul_exp_neg_div (D := D) 5 hs).const_mul (240 / heatTau ν t ^ 2)
      have h7 := (memLp_pow_mul_exp_neg_div (D := D) 7 hs).const_mul (-32 / heatTau ν t ^ 3)
      exact MemLp.ae_eq (.of_forall fun y ↦ by dsimp; ring)
        ((((h1.add h3).add h5).add h7).const_mul (heatTau ν t ^ (-(7 / 2 : ℝ))))
    have hint := (hleft.integrable_mul hright).const_mul (A ^ 2)
    refine hint.congr (.of_forall fun y ↦ ?_); dsimp; ring

theorem zeroModeDecay_unboundedTheta0 (D : VerticalDomain) (B μ : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ZeroModeDecay D (unboundedTheta0 B μ t) := by
  have hs : 0 < heatTau μ t := by linarith [one_lt_heatTau hμ0 hμ1 (by linarith : -1 / 2 < t)]
  have hd2 : dyyFun (unboundedTheta0 B μ t) = unboundedOmega0 B μ t := dyyFun_unboundedPhi0 B μ t hs
  have hd3 : dyFun (dyyFun (unboundedTheta0 B μ t)) = fun y ↦ B * kernelHyyy (heatTau μ t) y := by
    rw [hd2]; exact dyFun_unboundedOmega0_kernel B μ t hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [show unboundedTheta0 B μ t = fun y ↦ B * kernelH (heatTau μ t) y from
      funext (unboundedPhi0_eq_mul_kernelH B μ t)] using (kernelH_memLp D hs).const_mul B
  · rw [dyFun_unboundedTheta0]
    simpa only [funext (unboundedU10_eq_mul_kernelHy B μ t), neg_mul_eq_neg_mul] using
      (kernelHy_memLp D hs).const_mul (-(-B))
  · rw [hd2]
    simpa only [funext (unboundedOmega0_eq_mul_kernelHyy B μ t)] using
      (kernelHyy_memLp D hs).const_mul B
  · rw [hd3]; exact (kernelHyyy_memLp D hs).const_mul B
  · rw [dyFun_unboundedTheta0]
    have h1 := (memLp_pow_mul_exp_neg_div (D := D) 1 hs).const_mul (heatTau μ t ^ (-(3 / 2 : ℝ)))
    have h3 := (memLp_pow_mul_exp_neg_div (D := D) 3 hs).const_mul
      (-2 * heatTau μ t ^ (-(3 / 2 : ℝ)) / heatTau μ t)
    exact MemLp.ae_eq (.of_forall fun y ↦ by dsimp [unboundedU10]; ring)
      ((h1.add h3).const_mul B)
  · rw [hd2]
    exact MemLp.ae_eq (.of_forall fun y ↦ by dsimp; rw [unboundedOmega0_eq_mul_kernelHyy]; ring)
      ((y_mul_kernelHyy_memLp D hs).const_mul B)
  · rw [dyFun_unboundedTheta0, hd3]
    have hleft : MemLp (fun y ↦ y * kernelHy (heatTau μ t) y) 2 D.measure := by
      have h1 := (memLp_pow_mul_exp_neg_div (D := D) 1 hs).const_mul (heatTau μ t ^ (-(3 / 2 : ℝ)))
      have h3 := (memLp_pow_mul_exp_neg_div (D := D) 3 hs).const_mul
        (-2 * heatTau μ t ^ (-(3 / 2 : ℝ)) / heatTau μ t)
      exact MemLp.ae_eq (.of_forall fun y ↦ by dsimp [kernelHy]; ring) (h1.add h3)
    have hright : MemLp (fun y ↦ y * kernelHyyy (heatTau μ t) y) 2 D.measure :=
      y_mul_kernelHyyy_memLp D hs
    have hint := (hleft.integrable_mul hright).const_mul (B ^ 2)
    refine hint.congr (.of_forall fun y ↦ ?_)
    dsimp [unboundedU10]; rw [show kernelHy (heatTau μ t) y = heatTau μ t ^ (-(3 / 2 : ℝ)) *
      (1 - 2 * y ^ 2 / heatTau μ t) * Real.exp (-y ^ 2 / heatTau μ t) from rfl]; ring

end Papers.arxiv_2610_07598
