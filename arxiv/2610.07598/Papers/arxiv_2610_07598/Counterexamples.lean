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

public import Papers.arxiv_2610_07598.Functionals

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Channel Non-Vacuity Witnesses and Compiled-Statement Counterexample

Global classical `x`-independent solutions of `IsPoiseuilleNSBSolution` on `[-1, 1]` and
counterexample to literal `\eqref{2.24}` under `\eqref{2.4}` for Nangao Zhang,
*Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
(`arXiv:2610.07598`, `arXiv:2610.07598v1`), under standard Lean axioms.

## Main declarations

* `exists_channel_counterexample_literal_zeroOmega`: classical solutions of `\eqref{1.3}` on
  `[-1, 1]` satisfying `\eqref{1.8}`–`\eqref{1.9}` that refute literal `\eqref{2.24}` under
  `\eqref{2.4}`.
* `channel_initial_bounds_and_nondeg`, `isPoiseuilleNSBSolution_channel_explicit`,
  `isPoiseuilleNSBSolution_of_xIndep`: non-degenerate global smooth classical solutions of
  `\eqref{1.3}` on `[-1, 1]` and reusable `x`-independent PDE verification builder.

## Source correspondence

Corresponds to `arXiv:2610.07598` (`arXiv:2610.07598v1`):
* Section 1, `\eqref{1.3}`, `\eqref{1.8}`–`\eqref{1.9}`, Theorem 1.2 (`\label{thm1.2}`).
* Section 2, `\eqref{2.4}`, `\eqref{2.24}`, Proposition 2.3.

## Formalization notes

1. In `\eqref{2.4}`, including the unscaled `\|\partial_y u_0\|^2` term in `\mathcal{D}_{\omega,0}`
   makes `\eqref{2.24}` fail on `x`-independent shear perturbations as `\nu \to 0`
   (`exists_channel_counterexample_literal_zeroOmega`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex

local instance instFactTwoPiPosCounter : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-! ### Threshold Positivity and `x`-Independent Perturbation Scaffolding -/

theorem omegaThreshold_pos {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) :
    0 < omegaThreshold ν μ := by
  rw [omegaThreshold_def]
  exact lt_min (Real.rpow_pos_of_pos hν _)
    (lt_min (Real.rpow_pos_of_pos hμ _) (mul_pos (Real.rpow_pos_of_pos hν _) hμ))

theorem thetaThreshold_pos {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) :
    0 < thetaThreshold ν μ := by
  rw [thetaThreshold_def]
  exact lt_min (Real.rpow_pos_of_pos hν _) (Real.rpow_pos_of_pos hμ _)

theorem zeroModeReal_const_x (g : ℝ → ℝ) : zeroModeReal (fun _ : Torus2Pi ↦ g) = g := by
  ext y; rw [zeroModeReal_def, integral_const]; simp

private lemma xMode_const_x_of_ne (g : ℝ → ℝ) {k : ℤ} (hk : k ≠ 0) :
    xMode (fun _ : Torus2Pi ↦ g) k = 0 := by
  ext y; rw [xMode_def]
  simpa [Pi.single_eq_of_ne hk] using congr_fun (fourierCoeff_const (T := 2 * Real.pi) (g y : ℂ)) k

private lemma xMode_const_x_sub (g : ℝ → ℝ) (k : {k : ℤ // k ≠ 0}) :
    xMode (fun _ y ↦ g y) k.1 = 0 := xMode_const_x_of_ne g k.2

private lemma xMode_const_x_zero (g : ℝ → ℝ) :
    xMode (fun _ : Torus2Pi ↦ g) 0 = fun y ↦ (g y : ℂ) := by
  ext y; rw [xMode_zero_eq_zeroModeReal, zeroModeReal_const_x]

private lemma dxFun_const_x {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (x : Torus2Pi) : dxFun (fun _ : Torus2Pi ↦ c) x = 0 := by
  rw [dxFun_apply, deriv_const]

private lemma lap2D_const_x (g : ℝ → ℝ) (x : Torus2Pi) (y : ℝ) :
    lap2D (fun _ : Torus2Pi ↦ g) x y = dyyFun g y := by
  have h : dxFun (fun _ : Torus2Pi ↦ g y) = fun _ ↦ 0 := funext (dxFun_const_x _)
  rw [lap2D_apply, dxxFun_apply, h, dxFun_const_x, zero_add]

private lemma gradPerp_const_x (g : ℝ → ℝ) (x : Torus2Pi) (y : ℝ) :
    gradPerp (fun _ : Torus2Pi ↦ g) x y = (-dyFun g y, 0) := by
  rw [gradPerp_apply, dxFun_const_x]

private lemma advect2D_const_x (u₁ g : ℝ → ℝ) (x : Torus2Pi) (y : ℝ) :
    advect2D (fun _ y' ↦ (u₁ y', (0 : ℝ))) (fun _ : Torus2Pi ↦ g) x y = 0 := by
  rw [advect2D_apply, dxFun_const_x]; ring

private lemma dyFun_zero_pi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    dyFun (0 : ℝ → F) = 0 := by ext y; simp [dyFun_apply]

private lemma dyyFun_zero_pi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    dyyFun (0 : ℝ → F) = 0 := by ext y; simp [dyyFun_apply]

private lemma yNormSq_zero_pi {F : Type*} [NormedAddCommGroup F] (D : VerticalDomain) :
    yNormSq D (0 : ℝ → F) = 0 := by simp [yNormSq_def]

private lemma yNormSq_zero_fun {F : Type*} [NormedAddCommGroup F] (D : VerticalDomain) :
    yNormSq D (fun _ : ℝ ↦ (0 : F)) = 0 := by simp [yNormSq_def]

private lemma modeGradSq_zero (D : VerticalDomain) (k : ℤ) : modeGradSq D k 0 = 0 := by
  simp [modeGradSq_def, dyFun_zero_pi, yNormSq_zero_pi]

private lemma weightedModeGradSq_zero (D : VerticalDomain) (k : ℤ) :
    weightedModeGradSq D k 0 = 0 := by simp [weightedModeGradSq_def, yNormSq_zero_fun]

private lemma modeOmegaEnergy_zero (D : VerticalDomain) (ν : ℝ) (k : ℤ) :
    modeOmegaEnergy D ν k 0 0 = 0 := by
  simp [modeOmegaEnergy_def, modeGradSq_zero, dyFun_zero_pi, yNormSq_zero_pi, yNormSq_zero_fun,
    yInnerRe_apply, yInner_def]

private lemma modeThetaEnergy_zero (D : VerticalDomain) (μ : ℝ) (k : ℤ) :
    modeThetaEnergy D μ k 0 = 0 := by
  simp [modeThetaEnergy_def, dyFun_zero_pi, yNormSq_zero_pi, yNormSq_zero_fun, yInnerRe_apply,
    yInner_def]

private lemma modeOmegaDissipation_zero (D : VerticalDomain) (ν : ℝ) (k : ℤ) :
    modeOmegaDissipation D ν k 0 0 = 0 := by
  simp [modeOmegaDissipation_def, modeGradSq_zero, weightedModeGradSq_zero, dyFun_zero_pi,
    yNormSq_zero_pi, yNormSq_zero_fun]

private lemma modeThetaDissipation_zero (D : VerticalDomain) (μ : ℝ) (k : ℤ) :
    modeThetaDissipation D μ k 0 = 0 := by
  simp [modeThetaDissipation_def, modeGradSq_zero, weightedModeGradSq_zero, dyFun_zero_pi,
    yNormSq_zero_pi, yNormSq_zero_fun]

private lemma modeAdvectTerm_of_ne_zero {φk fk : ℤ → ℝ → ℂ}
    (hφ : ∀ l ≠ 0, φk l = 0) (hf : ∀ l ≠ 0, fk l = 0) (k l : ℤ) (y : ℝ) :
    modeAdvectTerm φk fk k l y = 0 := by
  rw [modeAdvectTerm_apply]
  have h1 : -dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y) = 0 := by
    by_cases hl : l = 0 <;> [subst hl; rw [hf l hl]] <;> simp
  have h2 : Complex.I * ((k - l : ℤ) : ℂ) * φk (k - l) y * dyFun (fk l) y = 0 := by
    by_cases hkl : k - l = 0 <;> [rw [hkl]; rw [hφ (k - l) hkl]] <;> simp
  rw [h1, h2, add_zero]

private lemma modeAdvect_of_ne_zero {φk fk : ℤ → ℝ → ℂ}
    (hφ : ∀ l ≠ 0, φk l = 0) (hf : ∀ l ≠ 0, fk l = 0) (k : ℤ) : modeAdvect φk fk k = 0 := by
  ext y; rw [modeAdvect_def]; simp_rw [modeAdvectTerm_of_ne_zero hφ hf k]; exact tsum_zero

private lemma zeroFluxRegular_of_ne_zero (D : VerticalDomain) {φk fk : ℤ → ℝ → ℂ}
    (hφ0 : Differentiable ℝ (φk 0)) (hf0 : Differentiable ℝ (fk 0))
    (hφ : ∀ l ≠ 0, φk l = 0) (hf : ∀ l ≠ 0, fk l = 0) : ZeroFluxRegular D φk fk where
  diff_φ l := if hl : l = 0 then hl ▸ hφ0 else (hφ l hl).symm ▸ differentiable_const 0
  diff_f l := if hl : l = 0 then hl ▸ hf0 else (hf l hl).symm ▸ differentiable_const 0
  summable_advect y := by
    simp_rw [modeAdvectTerm_of_ne_zero hφ hf 0 _ y, norm_zero]; exact summable_zero
  summable_flux_zero := by
    have h : (fun l : {l : ℤ // l ≠ 0} ↦ Complex.I * (l.1 : ℂ) * φk l.1 0 * fk (-l.1) 0) = 0 := by
      ext l; rw [hφ l.1 l.2]; simp
    rw [h]; exact summable_zero
  dominated_dy_flux := ⟨fun _ ↦ 0, summable_zero, fun l y ↦ by
    rw [hφ l.1 l.2, hf (-l.1) (neg_ne_zero.mpr l.2)]; simp⟩
  memLp_flux := by
    have h : (fun y : ℝ ↦ (∑' l : {l : ℤ // l ≠ 0},
        Complex.I * (l.1 : ℂ) * φk l.1 y * fk (-l.1) y).re) = 0 := by
      ext y
      have hs : (fun l : {l : ℤ // l ≠ 0} ↦
          Complex.I * (l.1 : ℂ) * φk l.1 y * fk (-l.1) y) = fun _ ↦ 0 := by
        ext l; rw [hφ l.1 l.2]; simp
      rw [hs, tsum_zero, Complex.zero_re]; rfl
    rw [h]; exact MemLp.zero
  diff_advect := by rw [modeAdvect_of_ne_zero hφ hf 0]; exact differentiable_const 0
  memLp_advect := by rw [modeAdvect_of_ne_zero hφ hf 0]; exact MemLp.zero
  memLp_dy_advect := by
    rw [modeAdvect_of_ne_zero hφ hf 0]
    have h : (fun y : ℝ ↦ ((0 : ℝ → ℂ) y).re) = 0 := by ext y; simp
    rw [h, dyFun_zero_pi]; exact MemLp.zero
  memLp_y_advect := by
    rw [modeAdvect_of_ne_zero hφ hf 0]
    have h : (fun y : ℝ ↦ y * ((0 : ℝ → ℂ) y).re) = 0 := by ext y; simp
    rw [h]; exact MemLp.zero

private lemma modeProfileDecay_zero (D : VerticalDomain) : ModeProfileDecay D 0 where
  memLp_g := MemLp.zero
  memLp_dy := by rw [dyFun_zero_pi]; exact MemLp.zero
  memLp_dyy := by rw [dyyFun_zero_pi]; exact MemLp.zero
  memLp_y_g := by
    have h : (fun y : ℝ ↦ (y : ℂ) * (0 : ℝ → ℂ) y) = 0 := by ext y; simp
    rw [h]; exact MemLp.zero
  memLp_y_dy := by
    have h : (fun y : ℝ ↦ (y : ℂ) * dyFun (0 : ℝ → ℂ) y) = 0 := by ext y; simp
    rw [h]; exact MemLp.zero
  memLp_y2_g := by
    have h : (fun y : ℝ ↦ ((y : ℂ) ^ 2) * (0 : ℝ → ℂ) y) = 0 := by ext y; simp
    rw [h]; exact MemLp.zero

private lemma modeProfileRegular_zero (D : VerticalDomain) : ModeProfileRegular D 0 :=
  ⟨modeProfileDecay_zero D, differentiable_const 0,
    by rw [dyFun_zero_pi]; exact differentiable_const 0, fun _ _ ↦ rfl⟩

private lemma timeDiffL2_zero (D : VerticalDomain) : TimeDiffL2 D 0 where
  diffAt_t _ _ _ := differentiableAt_const 0
  memLp_g _ _ := MemLp.zero
  memLp_dt _ _ := by
    simp [deriv_const]
  dominated_loc _ _ :=
    ⟨1, zero_lt_one, 0, MemLp.zero, fun _ _ ↦
      ⟨fun _ ↦ differentiableAt_const 0, fun _ _ ↦ by simp [deriv_const]⟩⟩

theorem nonzeroOmegaEnergy_const_x (D : VerticalDomain) (ν μ m δ₀ t : ℝ) (ω₀ φ₀ : ℝ → ℝ) :
    nonzeroOmegaEnergy D ν μ m δ₀ t (xMode fun _ ↦ ω₀) (xMode fun _ ↦ φ₀) = 0 := by
  rw [nonzeroOmegaEnergy_def]
  simp_rw [xMode_const_x_sub, modeOmegaEnergy_zero, mul_zero, tsum_zero, mul_zero]

theorem nonzeroOmegaDissipation_const_x (D : VerticalDomain) (ν μ m δ₀ t : ℝ)
    (ω₀ φ₀ : ℝ → ℝ) :
    nonzeroOmegaDissipation D ν μ m δ₀ t (xMode fun _ ↦ ω₀) (xMode fun _ ↦ φ₀) = 0 := by
  rw [nonzeroOmegaDissipation_def]
  simp_rw [xMode_const_x_sub, modeOmegaDissipation_zero, mul_zero, tsum_zero, mul_zero]

private lemma dyFun_ofReal (g : ℝ → ℝ) :
    dyFun (fun y : ℝ ↦ (g y : ℂ)) = fun y ↦ ((dyFun g y : ℝ) : ℂ) := by
  ext y; rw [dyFun_apply, dyFun_apply]
  by_cases hd : DifferentiableAt ℝ g y
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd.hasDerivAt).deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun z : ℝ ↦ (g z : ℂ)) y := fun hc ↦
      hd (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hc.hasDerivAt).differentiableAt
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd',
      Complex.ofReal_zero]

private lemma yNorm_ofReal (D : VerticalDomain) (g : ℝ → ℝ) :
    yNorm D (fun y : ℝ ↦ (g y : ℂ)) = yNorm D g := by simp [yNorm_def, yNormSq_def]

private lemma weightedPlancherelNorm_of_ne_zero (D : VerticalDomain) (w : ℤ → ℝ)
    {gk : ℤ → ℝ → ℂ} (hg : ∀ k ≠ 0, gk k = 0) (hw0 : 0 ≤ w 0) :
    weightedPlancherelNorm D w gk = w 0 * yNorm D (gk 0) := by
  rw [weightedPlancherelNorm_def, yNorm_def,
    tsum_eq_single 0 (fun k hk ↦ by simp [hg k hk, yNormSq_zero_pi]),
    Real.sqrt_mul (sq_nonneg (w 0)), Real.sqrt_sq hw0]

theorem initialOmegaNorm_const_x (D : VerticalDomain) (ν m : ℝ) (u₁ ω₀ φ₀ : ℝ → ℝ) :
    initialOmegaNorm D ν m
      (zeroModeReal fun _ y ↦ u₁ y) (zeroModeReal fun _ y ↦ ω₀ y)
      (xMode fun _ y ↦ ω₀ y) (xMode fun _ y ↦ φ₀ y) =
    yNorm D u₁ + yNorm D (fun y ↦ y * dyFun ω₀ y) +
      (yNorm D ω₀ + ν ^ (1 / 4 : ℝ) * yNorm D (dyFun ω₀)) := by
  rw [initialOmegaNorm_def, zeroModeReal_const_x, zeroModeReal_const_x]
  have h1 : nonzeroPlancherelNorm D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
      (fun k y ↦ (y : ℂ) * xMode (fun _ ↦ ω₀) k y) = 0 := by
    rw [nonzeroPlancherelNorm_def]
    simp_rw [xMode_const_x_sub, Pi.zero_apply, mul_zero, yNormSq_zero_fun, mul_zero, tsum_zero,
      Real.sqrt_zero]
  have h2 : nonzeroGradStreamNorm D (m + 1 / 4 : ℝ) (xMode fun _ ↦ φ₀) = 0 := by
    rw [nonzeroGradStreamNorm_def]
    simp_rw [xMode_const_x_sub, modeGradSq_zero, mul_zero, tsum_zero, Real.sqrt_zero]
  rw [h1, h2, weightedPlancherelNorm_of_ne_zero D _ (fun _ ↦ xMode_const_x_of_ne ω₀) (by simp),
    weightedPlancherelNorm_of_ne_zero D _
      (fun k hk ↦ by rw [xMode_const_x_of_ne ω₀ hk, dyFun_zero_pi]) (by simp),
    xMode_const_x_zero, dyFun_ofReal, yNorm_ofReal, yNorm_ofReal]
  simp [japBracket_zero]

theorem initialThetaNorm_const_x (D : VerticalDomain) (μ m : ℝ) (θ₀ : ℝ → ℝ) :
    initialThetaNorm D μ m (zeroModeReal fun _ y ↦ θ₀ y) (xMode fun _ y ↦ θ₀ y) =
    yNorm D (fun y ↦ y * dyFun θ₀ y) +
      (yNorm D θ₀ + μ ^ (1 / 4 : ℝ) * yNorm D (dyFun θ₀)) := by
  rw [initialThetaNorm_def, zeroModeReal_const_x]
  have h1 : nonzeroPlancherelNorm D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
      (fun k y ↦ (y : ℂ) * xMode (fun _ ↦ θ₀) k y) = 0 := by
    rw [nonzeroPlancherelNorm_def]
    simp_rw [xMode_const_x_sub, Pi.zero_apply, mul_zero, yNormSq_zero_fun, mul_zero, tsum_zero,
      Real.sqrt_zero]
  rw [h1, weightedPlancherelNorm_of_ne_zero D _ (fun _ ↦ xMode_const_x_of_ne θ₀) (by simp),
    weightedPlancherelNorm_of_ne_zero D _
      (fun k hk ↦ by rw [xMode_const_x_of_ne θ₀ hk, dyFun_zero_pi]) (by simp),
    xMode_const_x_zero, dyFun_ofReal, yNorm_ofReal, yNorm_ofReal]
  simp [japBracket_zero]

private lemma yInnerRe_modeAdvect_const_x (D : VerticalDomain) (φ₀ g₀ : ℝ → ℝ) (k : ℤ)
    (ψ : ℝ → ℂ) :
    Summable (fun l : ℤ ↦ |yInnerRe D ψ (modeAdvectTerm (xMode fun _ ↦ φ₀)
      (xMode fun _ ↦ g₀) k l)|) ∧
    yInnerRe D ψ (modeAdvect (xMode fun _ ↦ φ₀) (xMode fun _ ↦ g₀) k) =
      ∑' l : ℤ, yInnerRe D ψ (modeAdvectTerm (xMode fun _ ↦ φ₀) (xMode fun _ ↦ g₀) k l) := by
  have ht0 : ∀ l, modeAdvectTerm (xMode fun _ ↦ φ₀) (xMode fun _ ↦ g₀) k l = 0 :=
    fun l ↦ funext (modeAdvectTerm_of_ne_zero (fun _ ↦ xMode_const_x_of_ne φ₀)
      (fun _ ↦ xMode_const_x_of_ne g₀) k l)
  rw [modeAdvect_of_ne_zero (fun _ ↦ xMode_const_x_of_ne φ₀) (fun _ ↦ xMode_const_x_of_ne g₀) k]
  simp [ht0, yInnerRe_apply, yInner_def]

private lemma yInnerRe_dy_modeAdvect_const_x (D : VerticalDomain) (φ₀ g₀ : ℝ → ℝ) (k : ℤ) :
    Summable (fun l : ℤ ↦ |yInnerRe D (dyFun (xMode (fun _ ↦ g₀) k))
      (dyFun (modeAdvectTerm (xMode fun _ ↦ φ₀) (xMode fun _ ↦ g₀) k l))|) ∧
    yInnerRe D (dyFun (xMode (fun _ ↦ g₀) k))
      (dyFun (modeAdvect (xMode fun _ ↦ φ₀) (xMode fun _ ↦ g₀) k)) =
      ∑' l : ℤ, yInnerRe D (dyFun (xMode (fun _ ↦ g₀) k))
        (dyFun (modeAdvectTerm (xMode fun _ ↦ φ₀) (xMode fun _ ↦ g₀) k l)) := by
  have ht0 : ∀ l, modeAdvectTerm (xMode fun _ ↦ φ₀) (xMode fun _ ↦ g₀) k l = 0 :=
    fun l ↦ funext (modeAdvectTerm_of_ne_zero (fun _ ↦ xMode_const_x_of_ne φ₀)
      (fun _ ↦ xMode_const_x_of_ne g₀) k l)
  rw [modeAdvect_of_ne_zero (fun _ ↦ xMode_const_x_of_ne φ₀) (fun _ ↦ xMode_const_x_of_ne g₀) k]
  simp [ht0, dyFun_zero_pi, yInnerRe_apply, yInner_def]

theorem isPoiseuilleNSBSolution_of_xIndep (D : VerticalDomain) (ν μ m : ℝ)
    (u₁ ω₀ φ₀ θ₀ : ℝ → ℝ → ℝ)
    (hsm_u1 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ u₁ p.1 p.2) {p | -1 / 2 < p.1})
    (hsm_ω : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ ω₀ p.1 p.2) {p | -1 / 2 < p.1})
    (hsm_φ : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ φ₀ p.1 p.2) {p | -1 / 2 < p.1})
    (hsm_θ : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ θ₀ p.1 p.2) {p | -1 / 2 < p.1})
    (hvort : ∀ t ≥ 0, ∀ y ∈ D.domainSet, deriv (fun s ↦ ω₀ s y) t = ν * dyyFun (ω₀ t) y)
    (htemp : ∀ t ≥ 0, ∀ y ∈ D.domainSet, deriv (fun s ↦ θ₀ s y) t = μ * dyyFun (θ₀ t) y)
    (hvel : ∀ t ≥ 0, ∀ y ∈ D.domainSet, u₁ t y = -dyFun (φ₀ t) y)
    (hstream : ∀ t ≥ 0, ∀ y ∈ D.domainSet, dyyFun (φ₀ t) y = ω₀ t y)
    (hmom : ∀ t ≥ 0, ∀ y ∈ D.domainSet, deriv (fun s ↦ u₁ s y) t = ν * dyyFun (u₁ t) y)
    (hbdry_φ : ∀ t : ℝ, ∀ y ∈ D.boundarySet, φ₀ t y = 0)
    (hbdry_ω : ∀ t : ℝ, ∀ y ∈ D.boundarySet, ω₀ t y = 0)
    (hbdry_θ : ∀ t : ℝ, ∀ y ∈ D.boundarySet, θ₀ t y = 0)
    (hdiff_φ : ∀ t ≥ 0, Differentiable ℝ (φ₀ t))
    (hdiff_dy_φ : ∀ t ≥ 0, Differentiable ℝ (dyFun (φ₀ t)))
    (hdiff_ω : ∀ t ≥ 0, Differentiable ℝ (ω₀ t))
    (hdiff_θ : ∀ t ≥ 0, Differentiable ℝ (θ₀ t))
    (hmem_u1 : ∀ t ≥ 0, MemLp (u₁ t) 2 D.measure)
    (hdec_ω0 : ∀ t ≥ 0, ZeroModeDecay D (ω₀ t))
    (hdec_θ0 : ∀ t ≥ 0, ZeroModeDecay D (θ₀ t))
    (htime_u1 : TimeDiffL2Real D u₁)
    (htime_ω0 : TimeDiffL2Real D ω₀)
    (htime_dy_ω0 : TimeDiffL2Real D (fun t ↦ dyFun (ω₀ t)))
    (htime_y_dy_ω0 : TimeDiffL2Real D (fun t y ↦ y * dyFun (ω₀ t) y))
    (htime_θ0 : TimeDiffL2Real D θ₀)
    (htime_dy_θ0 : TimeDiffL2Real D (fun t ↦ dyFun (θ₀ t)))
    (htime_y_dy_θ0 : TimeDiffL2Real D (fun t y ↦ y * dyFun (θ₀ t) y))
    (hcont_ω : ContinuousOn (fun τ ↦ zeroOmegaDissipation D ν (ω₀ τ)) (Set.Ici 0))
    (hcont_θ : ContinuousOn (fun τ ↦ zeroThetaDissipation D μ (θ₀ τ)) (Set.Ici 0))
    (hcont_u1 : ContinuousOn (fun τ ↦ ySupNorm D (u₁ τ)) (Set.Ici 0)) :
    IsPoiseuilleNSBSolution D ν μ m
      (fun t _ y ↦ (u₁ t y, 0)) (fun t _ y ↦ ω₀ t y)
      (fun t _ y ↦ φ₀ t y) (fun t _ y ↦ θ₀ t y) where
  smooth_u1 := smoothPeriodicField_def _ ▸
    hsm_u1.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn fun _ hp ↦ hp
  smooth_u2 := smoothPeriodicField_def _ ▸ contDiffOn_const
  smooth_ω := smoothPeriodicField_def _ ▸
    hsm_ω.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn fun _ hp ↦ hp
  smooth_φ := smoothPeriodicField_def _ ▸
    hsm_φ.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn fun _ hp ↦ hp
  smooth_θ := smoothPeriodicField_def _ ▸
    hsm_θ.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn fun _ hp ↦ hp
  vort_eq t ht x y hy := by
    rw [dxFun_const_x, dxFun_const_x, dxFun_const_x, lap2D_const_x, advect2D_const_x,
      hvort t ht y hy]; ring
  temp_eq t ht x y hy := by
    rw [dxFun_const_x, lap2D_const_x, advect2D_const_x, htemp t ht y hy]; ring
  vel_eq t ht x y hy := by rw [gradPerp_const_x, hvel t ht y hy]
  stream_eq t ht x y hy := by rw [lap2D_const_x, hstream t ht y hy]
  horiz_mom_eq := ⟨fun _ _ _ ↦ 0, smoothPeriodicField_def _ ▸ contDiffOn_const,
    fun t ht x y hy ↦ by
      rw [dxFun_const_x, dxFun_const_x, lap2D_const_x, advect2D_const_x, hmom t ht y hy]; ring⟩
  bdry_φ t _ y hy := hbdry_φ t y hy
  bdry_ω t _ y hy := hbdry_ω t y hy
  bdry_θ t _ y hy := hbdry_θ t y hy
  memLp_u01 t ht := by rw [zeroModeReal_const_x]; exact hmem_u1 t ht
  decay_ω0 t ht := by rw [zeroModeReal_const_x]; exact hdec_ω0 t ht
  decay_θ0 t ht := by rw [zeroModeReal_const_x]; exact hdec_θ0 t ht
  decay_ω t _ _ hk := by rw [xMode_const_x_of_ne (ω₀ t) hk]; exact modeProfileDecay_zero D
  decay_φ t _ _ hk := by rw [xMode_const_x_of_ne (φ₀ t) hk]; exact modeProfileDecay_zero D
  decay_θ t _ _ hk := by rw [xMode_const_x_of_ne (θ₀ t) hk]; exact modeProfileDecay_zero D
  memLp_dyy_dt_φ t _ k hk := by
    have h : (fun y : ℝ ↦ deriv (fun s ↦ xMode (fun _ y' ↦ φ₀ s y') k y) t) = 0 := by
      ext y; simp [xMode_const_x_of_ne _ hk]
    rw [h, dyyFun_zero_pi]; exact MemLp.zero
  memLp_advect_ω t _ k _ := by
    rw [modeAdvect_of_ne_zero (fun _ ↦ xMode_const_x_of_ne (φ₀ t))
      (fun _ ↦ xMode_const_x_of_ne (ω₀ t)) k, dyFun_zero_pi]
    exact ⟨MemLp.zero, MemLp.zero⟩
  memLp_advect_θ t _ k _ := by
    rw [modeAdvect_of_ne_zero (fun _ ↦ xMode_const_x_of_ne (φ₀ t))
      (fun _ ↦ xMode_const_x_of_ne (θ₀ t)) k, dyFun_zero_pi]
    exact ⟨MemLp.zero, MemLp.zero⟩
  flux_u t ht := zeroFluxRegular_of_ne_zero D
    (by rw [xMode_const_x_zero]; exact Complex.ofRealCLM.differentiable.comp (hdiff_φ t ht))
    (by rw [xMode_const_x_zero, dyFun_ofReal]
        exact Complex.ofRealCLM.differentiable.comp (hdiff_dy_φ t ht))
    (fun _ ↦ xMode_const_x_of_ne (φ₀ t))
    (fun l hl ↦ by rw [xMode_const_x_of_ne (φ₀ t) hl, dyFun_zero_pi])
  flux_ω t ht := zeroFluxRegular_of_ne_zero D
    (by rw [xMode_const_x_zero]; exact Complex.ofRealCLM.differentiable.comp (hdiff_φ t ht))
    (by rw [xMode_const_x_zero]; exact Complex.ofRealCLM.differentiable.comp (hdiff_ω t ht))
    (fun _ ↦ xMode_const_x_of_ne (φ₀ t)) (fun _ ↦ xMode_const_x_of_ne (ω₀ t))
  flux_θ t ht := zeroFluxRegular_of_ne_zero D
    (by rw [xMode_const_x_zero]; exact Complex.ofRealCLM.differentiable.comp (hdiff_φ t ht))
    (by rw [xMode_const_x_zero]; exact Complex.ofRealCLM.differentiable.comp (hdiff_θ t ht))
    (fun _ ↦ xMode_const_x_of_ne (φ₀ t)) (fun _ ↦ xMode_const_x_of_ne (θ₀ t))
  integrable_y2_dyω0_dyAdvect_ω t _ := by
    rw [modeAdvect_of_ne_zero (fun _ ↦ xMode_const_x_of_ne (φ₀ t))
      (fun _ ↦ xMode_const_x_of_ne (ω₀ t)) 0]; simp
  integrable_y2_dyθ0_dyAdvect_θ t _ := by
    rw [modeAdvect_of_ne_zero (fun _ ↦ xMode_const_x_of_ne (φ₀ t))
      (fun _ ↦ xMode_const_x_of_ne (θ₀ t)) 0]; simp
  time_u01 := by simpa [zeroModeReal_const_x] using htime_u1
  time_ω0 := by simpa [zeroModeReal_const_x] using htime_ω0
  time_dy_ω0 := by simpa [zeroModeReal_const_x] using htime_dy_ω0
  time_y_dy_ω0 := by simpa [zeroModeReal_const_x] using htime_y_dy_ω0
  time_θ0 := by simpa [zeroModeReal_const_x] using htime_θ0
  time_dy_θ0 := by simpa [zeroModeReal_const_x] using htime_dy_θ0
  time_y_dy_θ0 := by simpa [zeroModeReal_const_x] using htime_y_dy_θ0
  time_ω k hk := by
    rw [show (fun t ↦ xMode (fun _ y ↦ ω₀ t y) k) = 0 from
      funext fun t ↦ xMode_const_x_of_ne (ω₀ t) hk]
    exact timeDiffL2_zero D
  time_dy_ω k hk := by
    rw [show (fun t ↦ dyFun (xMode (fun _ y ↦ ω₀ t y) k)) = fun _ _ ↦ 0 from
      funext fun t ↦ by rw [xMode_const_x_of_ne (ω₀ t) hk, dyFun_zero_pi]; rfl]
    exact timeDiffL2_zero D
  time_y_ω k hk := by
    rw [show (fun t (y : ℝ) ↦ (y : ℂ) * xMode (fun _ y' ↦ ω₀ t y') k y) = fun _ _ ↦ 0 from
      funext fun t ↦ funext fun (y : ℝ) ↦ by
        rw [congr_fun (xMode_const_x_of_ne (ω₀ t) hk) y]; simp]
    exact timeDiffL2_zero D
  time_φ k hk := by
    rw [show (fun t ↦ xMode (fun _ y ↦ φ₀ t y) k) = 0 from
      funext fun t ↦ xMode_const_x_of_ne (φ₀ t) hk]
    exact timeDiffL2_zero D
  time_dy_φ k hk := by
    rw [show (fun t ↦ dyFun (xMode (fun _ y ↦ φ₀ t y) k)) = fun _ _ ↦ 0 from
      funext fun t ↦ by rw [xMode_const_x_of_ne (φ₀ t) hk, dyFun_zero_pi]; rfl]
    exact timeDiffL2_zero D
  time_θ k hk := by
    rw [show (fun t ↦ xMode (fun _ y ↦ θ₀ t y) k) = 0 from
      funext fun t ↦ xMode_const_x_of_ne (θ₀ t) hk]
    exact timeDiffL2_zero D
  time_dy_θ k hk := by
    rw [show (fun t ↦ dyFun (xMode (fun _ y ↦ θ₀ t y) k)) = fun _ _ ↦ 0 from
      funext fun t ↦ by rw [xMode_const_x_of_ne (θ₀ t) hk, dyFun_zero_pi]; rfl]
    exact timeDiffL2_zero D
  time_y_θ k hk := by
    rw [show (fun t (y : ℝ) ↦ (y : ℂ) * xMode (fun _ y' ↦ θ₀ t y') k y) = fun _ _ ↦ 0 from
      funext fun t ↦ funext fun (y : ℝ) ↦ by
        rw [congr_fun (xMode_const_x_of_ne (θ₀ t) hk) y]; simp]
    exact timeDiffL2_zero D
  summable_modeOmegaDissipation t _ := by
    simp_rw [xMode_const_x_sub, modeOmegaDissipation_zero, mul_zero]; exact summable_zero
  summable_modeThetaDissipation t _ := by
    simp_rw [xMode_const_x_sub, modeThetaDissipation_zero, mul_zero]; exact summable_zero
  hasDerivAt_unweighted_omegaEnergy t _ := by
    refine ⟨fun _ ↦ 0, fun k hk ↦ ?_, by simp, ?_⟩
    · simp_rw [xMode_const_x_of_ne _ hk, modeOmegaEnergy_zero]; exact hasDerivAt_const t 0
    · simp_rw [xMode_const_x_sub, modeOmegaEnergy_zero, mul_zero, tsum_zero]
      exact hasDerivAt_const t 0
  hasDerivAt_unweighted_thetaEnergy t _ := by
    refine ⟨fun _ ↦ 0, fun k hk ↦ ?_, by simp, ?_⟩
    · simp_rw [xMode_const_x_of_ne _ hk, modeThetaEnergy_zero]; exact hasDerivAt_const t 0
    · simp_rw [xMode_const_x_sub, modeThetaEnergy_zero, mul_zero, tsum_zero]
      exact hasDerivAt_const t 0
  yInnerRe_modeAdvect_θ t _ k _ ψ _ := yInnerRe_modeAdvect_const_x D (φ₀ t) (θ₀ t) k ψ
  yInnerRe_dy_modeAdvect_θ t _ k _ := yInnerRe_dy_modeAdvect_const_x D (φ₀ t) (θ₀ t) k
  yInnerRe_modeAdvect_ω t _ k _ ψ _ := yInnerRe_modeAdvect_const_x D (φ₀ t) (ω₀ t) k ψ
  yInnerRe_dy_modeAdvect_ω t _ k _ := yInnerRe_dy_modeAdvect_const_x D (φ₀ t) (ω₀ t) k
  continuousOn_zeroOmegaDissipation := by simpa [zeroModeReal_const_x] using hcont_ω
  continuousOn_zeroThetaDissipation := by simpa [zeroModeReal_const_x] using hcont_θ
  continuousOn_unweighted_omegaDissipation := by
    simp_rw [xMode_const_x_sub, modeOmegaDissipation_zero, mul_zero, tsum_zero]
    exact continuousOn_const
  continuousOn_unweighted_thetaDissipation := by
    simp_rw [xMode_const_x_sub, modeThetaDissipation_zero, mul_zero, tsum_zero]
    exact continuousOn_const
  continuousOn_sup_u01 := by simpa [zeroModeReal_const_x] using hcont_u1

/-! ### Explicit Channel Solutions and Counterexample on `[-1, 1]` -/

private lemma memLp_channel_of_continuous {F : Type*} [NormedAddCommGroup F] {g : ℝ → F}
    (hg : Continuous g) (p : ENNReal) : MemLp g p VerticalDomain.channel.measure := by
  rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hC))

private lemma timeDiffL2Real_exp_mul_channel (α : ℝ) {h : ℝ → ℝ} (hh : Continuous h) :
    TimeDiffL2Real .channel (fun t y ↦ Real.exp (α * t) * h y) := by
  rw [timeDiffL2Real_def]
  have hdt : ∀ s y, HasDerivAt (fun τ : ℝ ↦ ((Real.exp (α * τ) * h y : ℝ) : ℂ))
      ((α * Real.exp (α * s) * h y : ℝ) : ℂ) s := fun s y ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (α * τ) * h y)
        (α * Real.exp (α * s) * h y) s := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (((hasDerivAt_id s).const_mul α).exp.mul_const (h y))
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1
  refine ⟨fun t _ y ↦ (hdt t y).differentiableAt,
    fun _ _ ↦ memLp_channel_of_continuous (by fun_prop) 2, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · have hfn : (fun y : ℝ ↦ deriv (fun s ↦ ((Real.exp (α * s) * h y : ℝ) : ℂ)) t) =
        fun y ↦ ((α * Real.exp (α * t) * h y : ℝ) : ℂ) := funext fun y ↦ (hdt t y).deriv
    rw [hfn]; exact memLp_channel_of_continuous (by fun_prop) 2
  · let M : ℝ := max (Real.exp (|α| * (|t| + 1))) (|α| * Real.exp (|α| * (|t| + 1)))
    refine ⟨1, zero_lt_one, fun y ↦ M * ‖h y‖,
      memLp_channel_of_continuous (by fun_prop) 2,
      fun s hs ↦ ⟨fun y ↦ (hdt s y).differentiableAt, fun y _ ↦ ?_⟩⟩
    have hexp : Real.exp (α * s) ≤ Real.exp (|α| * (|t| + 1)) := by
      apply Real.exp_le_exp.mpr
      have habs : |s| ≤ |t| + 1 := by linarith [abs_sub_abs_le_abs_sub s t, hs.le]
      exact (le_abs_self _).trans ((abs_mul α s).le.trans (by gcongr))
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hexp.trans (le_max_left _ _)) (norm_nonneg _)
    · rw [(hdt s y).deriv, Complex.norm_real, norm_mul, norm_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hexp (abs_nonneg α)).trans (le_max_right _ _)) (norm_nonneg _)

private lemma dyFun_sin_pi :
    dyFun (fun y : ℝ ↦ Real.sin (Real.pi * y)) = fun y ↦ Real.pi * Real.cos (Real.pi * y) := by
  ext y; rw [dyFun_apply]; simp [mul_comm]

private lemma dyFun_cos_pi :
    dyFun (fun y : ℝ ↦ Real.cos (Real.pi * y)) = fun y ↦ -Real.pi * Real.sin (Real.pi * y) := by
  ext y; rw [dyFun_apply]
  have h := (((hasDerivAt_id y).const_mul Real.pi).cos).deriv
  dsimp only [id] at h; linarith

theorem dyFun_const_mul_real (c : ℝ) {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    dyFun (fun y ↦ c * g y) = fun y ↦ c * dyFun g y := by
  ext y; rw [dyFun_apply, dyFun_apply]; exact ((hg y).hasDerivAt.const_mul c).deriv

private lemma dyyFun_eq_dyFun_dyFun (g : ℝ → ℝ) : dyyFun g = dyFun (dyFun g) := by
  ext y; rw [dyyFun_apply, dyFun_apply]; congr 1; ext z; exact (dyFun_apply g z).symm

theorem dyyFun_const_mul (c : ℝ) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hdg : Differentiable ℝ (dyFun g)) :
    dyyFun (fun y ↦ c * g y) = fun y ↦ c * dyyFun g y := by
  rw [dyyFun_eq_dyFun_dyFun, dyyFun_eq_dyFun_dyFun, dyFun_const_mul_real c hg,
    dyFun_const_mul_real c hdg]

private lemma dyyFun_sin_pi :
    dyyFun (fun y : ℝ ↦ Real.sin (Real.pi * y)) =
      fun y ↦ -Real.pi ^ 2 * Real.sin (Real.pi * y) := by
  rw [dyyFun_eq_dyFun_dyFun, dyFun_sin_pi, dyFun_const_mul_real Real.pi (by fun_prop),
    dyFun_cos_pi]
  ext y; ring

private lemma dyyFun_cos_pi :
    dyyFun (fun y : ℝ ↦ Real.cos (Real.pi * y)) =
      fun y ↦ -Real.pi ^ 2 * Real.cos (Real.pi * y) := by
  rw [dyyFun_eq_dyFun_dyFun, dyFun_cos_pi, dyFun_const_mul_real (-Real.pi) (by fun_prop),
    dyFun_sin_pi]
  ext y; ring

theorem yNormSq_const_mul (D : VerticalDomain) (c : ℝ) (g : ℝ → ℝ) :
    yNormSq D (fun y ↦ c * g y) = c ^ 2 * yNormSq D g := by
  rw [yNormSq_def, yNormSq_def, ← integral_const_mul]
  congr 1; ext y; rw [norm_mul, Real.norm_eq_abs, mul_pow, sq_abs]

theorem yNorm_const_mul_nonneg (D : VerticalDomain) {c : ℝ} (hc : 0 ≤ c) (g : ℝ → ℝ) :
    yNorm D (fun y ↦ c * g y) = c * yNorm D g := by
  rw [yNorm_def, yNorm_def, yNormSq_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem ySupNorm_const_mul_nonneg (D : VerticalDomain) {c : ℝ} (hc : 0 ≤ c) (g : ℝ → ℝ) :
    ySupNorm D (fun y ↦ c * g y) = c * ySupNorm D g := by
  rw [ySupNorm_def, ySupNorm_def]
  change (eLpNorm (c • g) ⊤ D.measure).toReal = _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm,
    Real.norm_of_nonneg hc, ENNReal.toReal_ofReal hc]

private lemma yNormSq_sin_pi_channel :
    yNormSq .channel (fun y : ℝ ↦ Real.sin (Real.pi * y)) = 1 := by
  rw [yNormSq_def, VerticalDomain.measure_def, VerticalDomain.domainSet_channel,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hprim : ∀ y : ℝ, HasDerivAt
      (fun z : ℝ ↦ z / 2 - Real.sin (2 * Real.pi * z) / (4 * Real.pi))
      (‖Real.sin (Real.pi * y)‖ ^ 2) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ z / 2) (1 / 2 : ℝ) y := by
      simpa using (hasDerivAt_id y).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun z : ℝ ↦ Real.sin (2 * Real.pi * z) / (4 * Real.pi))
        (Real.cos (2 * Real.pi * y) / 2) y := by
      have hd := (((hasDerivAt_id y).const_mul (2 * Real.pi)).sin).div_const (4 * Real.pi)
      refine hd.congr_deriv ?_
      dsimp only [id]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
    refine (h1.sub h2).congr_deriv ?_
    rw [Real.norm_eq_abs, sq_abs, Real.sin_sq,
      show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.cos_two_mul]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hprim y)
    (Continuous.intervalIntegrable (by fun_prop) (-1) 1)]
  have hs1 : Real.sin (2 * Real.pi * 1) = 0 := by simp [Real.sin_two_pi]
  have hs2 : Real.sin (2 * Real.pi * (-1 : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (-1 : ℝ) = -(2 * Real.pi * 1) by ring, Real.sin_neg, hs1, neg_zero]
  rw [hs1, hs2]; ring

private lemma zeroModeDecay_const_mul_sin_pi_channel (c : ℝ) :
    ZeroModeDecay .channel (fun y ↦ c * Real.sin (Real.pi * y)) := by
  have hd0 : Differentiable ℝ (fun y : ℝ ↦ Real.sin (Real.pi * y)) := by fun_prop
  have hd0' : Differentiable ℝ (dyFun fun y : ℝ ↦ Real.sin (Real.pi * y)) := by
    rw [dyFun_sin_pi]; fun_prop
  have hd1 : dyFun (fun y ↦ c * Real.sin (Real.pi * y)) =
      fun y ↦ c * Real.pi * Real.cos (Real.pi * y) := by
    rw [dyFun_const_mul_real c hd0, dyFun_sin_pi]; ext y; ring
  have hd2 : dyyFun (fun y ↦ c * Real.sin (Real.pi * y)) =
      fun y ↦ (-c * Real.pi ^ 2) * Real.sin (Real.pi * y) := by
    rw [dyyFun_const_mul c hd0 hd0', dyyFun_sin_pi]; ext y; ring
  have hd3 : dyFun (dyyFun (fun y ↦ c * Real.sin (Real.pi * y))) =
      fun y ↦ -c * Real.pi ^ 3 * Real.cos (Real.pi * y) := by
    rw [hd2, dyFun_const_mul_real _ hd0, dyFun_sin_pi]; ext y; ring
  refine ⟨memLp_channel_of_continuous (by fun_prop) 2,
    hd1 ▸ memLp_channel_of_continuous (by fun_prop) 2,
    hd2 ▸ memLp_channel_of_continuous (by fun_prop) 2,
    hd3 ▸ memLp_channel_of_continuous (by fun_prop) 2, ?_, ?_, ?_⟩
  · simp_rw [congr_fun hd1]; exact memLp_channel_of_continuous (by fun_prop) 2
  · simp_rw [congr_fun hd2]; exact memLp_channel_of_continuous (by fun_prop) 2
  · simp_rw [congr_fun hd1, congr_fun hd3]
    exact memLp_one_iff_integrable.mp (memLp_channel_of_continuous (by fun_prop) 1)

private noncomputable def sepExp (c α : ℝ) (g : ℝ → ℝ) (t y : ℝ) : ℝ :=
  c * Real.exp (α * t) * g y

private lemma dyFun_sepExp (c α : ℝ) {g : ℝ → ℝ} (hg : Differentiable ℝ g) (t : ℝ) :
    dyFun (sepExp c α g t) = sepExp c α (dyFun g) t :=
  dyFun_const_mul_real (c * Real.exp (α * t)) hg

private lemma dyyFun_sepExp (c α : ℝ) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hdg : Differentiable ℝ (dyFun g)) (t : ℝ) :
    dyyFun (sepExp c α g t) = sepExp c α (dyyFun g) t :=
  dyyFun_const_mul (c * Real.exp (α * t)) hg hdg

private lemma dt_sepExp (c α : ℝ) (g : ℝ → ℝ) (t y : ℝ) :
    deriv (fun s ↦ sepExp c α g s y) t = α * sepExp c α g t y := by
  refine ((((hasDerivAt_id t).const_mul α).exp.const_mul c).mul_const (g y)
    |>.congr_deriv ?_).deriv
  dsimp only [id, sepExp]; ring

private lemma timeDiffL2Real_sepExp (c α : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    TimeDiffL2Real .channel (sepExp c α g) := by
  convert timeDiffL2Real_exp_mul_channel α (h := fun y ↦ c * g y) (by fun_prop) using 1
  ext t y; simp [sepExp]; ring

/-- Explicit decaying channel heat-mode stream function `A exp(-ν π² t) sin(π y)`. -/
noncomputable def channelPhi0 (A ν t y : ℝ) : ℝ :=
  sepExp A (-ν * Real.pi ^ 2) (fun y ↦ Real.sin (Real.pi * y)) t y

/-- Explicit decaying channel heat-mode horizontal velocity `-A π exp(-ν π² t) cos(π y)`. -/
noncomputable def channelU10 (A ν t y : ℝ) : ℝ :=
  sepExp (-A * Real.pi) (-ν * Real.pi ^ 2) (fun y ↦ Real.cos (Real.pi * y)) t y

/-- Explicit decaying channel heat-mode vorticity `-A π² exp(-ν π² t) sin(π y)`. -/
noncomputable def channelOmega0 (A ν t y : ℝ) : ℝ :=
  sepExp (-A * Real.pi ^ 2) (-ν * Real.pi ^ 2) (fun y ↦ Real.sin (Real.pi * y)) t y

/-- Explicit decaying channel heat-mode temperature `B exp(-μ π² t) sin(π y)`. -/
noncomputable def channelTheta0 (B μ t y : ℝ) : ℝ :=
  sepExp B (-μ * Real.pi ^ 2) (fun y ↦ Real.sin (Real.pi * y)) t y

theorem isPoiseuilleNSBSolution_channel_explicit (ν μ m A B : ℝ) :
    IsPoiseuilleNSBSolution .channel ν μ m
      (fun t _ y ↦ (channelU10 A ν t y, 0)) (fun t _ y ↦ channelOmega0 A ν t y)
      (fun t _ y ↦ channelPhi0 A ν t y) (fun t _ y ↦ channelTheta0 B μ t y) := by
  have hd_sin : Differentiable ℝ (fun y : ℝ ↦ Real.sin (Real.pi * y)) := by fun_prop
  have hd_sin' : Differentiable ℝ (dyFun fun y : ℝ ↦ Real.sin (Real.pi * y)) := by
    rw [dyFun_sin_pi]; fun_prop
  have hd_cos : Differentiable ℝ (fun y : ℝ ↦ Real.cos (Real.pi * y)) := by fun_prop
  have hd_cos' : Differentiable ℝ (dyFun fun y : ℝ ↦ Real.cos (Real.pi * y)) := by
    rw [dyFun_cos_pi]; fun_prop
  have hsin_bdry : ∀ y ∈ VerticalDomain.channel.boundarySet, Real.sin (Real.pi * y) = 0 := by
    intro y hy; rw [VerticalDomain.boundarySet_channel] at hy
    rcases hy with rfl | rfl <;> simp [Real.sin_pi]
  apply isPoiseuilleNSBSolution_of_xIndep .channel ν μ m
    (channelU10 A ν) (channelOmega0 A ν) (channelPhi0 A ν) (channelTheta0 B μ)
    (by unfold channelU10 sepExp; fun_prop) (by unfold channelOmega0 sepExp; fun_prop)
    (by unfold channelPhi0 sepExp; fun_prop) (by unfold channelTheta0 sepExp; fun_prop)
  · intro t _ y _
    rw [show channelOmega0 A ν = sepExp (-A * Real.pi ^ 2) (-ν * Real.pi ^ 2)
      (fun z ↦ Real.sin (Real.pi * z)) from rfl, dt_sepExp, dyyFun_sepExp _ _ hd_sin hd_sin',
      dyyFun_sin_pi]
    simp [sepExp]; ring
  · intro t _ y _
    rw [show channelTheta0 B μ = sepExp B (-μ * Real.pi ^ 2)
      (fun z ↦ Real.sin (Real.pi * z)) from rfl, dt_sepExp, dyyFun_sepExp _ _ hd_sin hd_sin',
      dyyFun_sin_pi]
    simp [sepExp]; ring
  · intro t _ y _
    rw [show channelPhi0 A ν t = sepExp A (-ν * Real.pi ^ 2)
      (fun z ↦ Real.sin (Real.pi * z)) t from rfl, dyFun_sepExp _ _ hd_sin, dyFun_sin_pi]
    simp [channelU10, sepExp]; ring
  · intro t _ y _
    rw [show channelPhi0 A ν t = sepExp A (-ν * Real.pi ^ 2)
      (fun z ↦ Real.sin (Real.pi * z)) t from rfl, dyyFun_sepExp _ _ hd_sin hd_sin',
      dyyFun_sin_pi]
    simp [channelOmega0, sepExp]; ring
  · intro t _ y _
    rw [show channelU10 A ν = sepExp (-A * Real.pi) (-ν * Real.pi ^ 2)
      (fun z ↦ Real.cos (Real.pi * z)) from rfl, dt_sepExp, dyyFun_sepExp _ _ hd_cos hd_cos',
      dyyFun_cos_pi]
    simp [sepExp]; ring
  · intro t y hy; simp [channelPhi0, sepExp, hsin_bdry y hy]
  · intro t y hy; simp [channelOmega0, sepExp, hsin_bdry y hy]
  · intro t y hy; simp [channelTheta0, sepExp, hsin_bdry y hy]
  · intro t _; unfold channelPhi0 sepExp; fun_prop
  · intro t _
    rw [show channelPhi0 A ν t = sepExp A (-ν * Real.pi ^ 2) (fun y ↦ Real.sin (Real.pi * y)) t
      from rfl, dyFun_sepExp _ _ hd_sin, dyFun_sin_pi]
    unfold sepExp; fun_prop
  · intro t _; unfold channelOmega0 sepExp; fun_prop
  · intro t _; unfold channelTheta0 sepExp; fun_prop
  · intro t _; exact memLp_channel_of_continuous (by unfold channelU10 sepExp; fun_prop) 2
  · intro t _
    exact zeroModeDecay_const_mul_sin_pi_channel
      (-A * Real.pi ^ 2 * Real.exp (-ν * Real.pi ^ 2 * t))
  · intro t _; exact zeroModeDecay_const_mul_sin_pi_channel (B * Real.exp (-μ * Real.pi ^ 2 * t))
  · exact timeDiffL2Real_sepExp _ _ (by fun_prop)
  · exact timeDiffL2Real_sepExp _ _ (by fun_prop)
  · have hdy : (fun t ↦ dyFun (channelOmega0 A ν t)) =
        sepExp (-A * Real.pi ^ 2) (-ν * Real.pi ^ 2) (dyFun fun y ↦ Real.sin (Real.pi * y)) :=
      funext fun t ↦ dyFun_sepExp _ _ hd_sin t
    rw [hdy]; exact timeDiffL2Real_sepExp _ _ (by rw [dyFun_sin_pi]; fun_prop)
  · convert timeDiffL2Real_sepExp (-A * Real.pi ^ 2) (-ν * Real.pi ^ 2)
      (g := fun y ↦ y * dyFun (fun z ↦ Real.sin (Real.pi * z)) y)
      (by rw [dyFun_sin_pi]; fun_prop) using 1
    ext t y
    rw [show channelOmega0 A ν t = sepExp (-A * Real.pi ^ 2) (-ν * Real.pi ^ 2)
      (fun z ↦ Real.sin (Real.pi * z)) t from rfl, dyFun_sepExp _ _ hd_sin]
    simp [sepExp]; ring
  · exact timeDiffL2Real_sepExp _ _ (by fun_prop)
  · have hdy : (fun t ↦ dyFun (channelTheta0 B μ t)) =
        sepExp B (-μ * Real.pi ^ 2) (dyFun fun y ↦ Real.sin (Real.pi * y)) :=
      funext fun t ↦ dyFun_sepExp _ _ hd_sin t
    rw [hdy]; exact timeDiffL2Real_sepExp _ _ (by rw [dyFun_sin_pi]; fun_prop)
  · convert timeDiffL2Real_sepExp B (-μ * Real.pi ^ 2)
      (g := fun y ↦ y * dyFun (fun z ↦ Real.sin (Real.pi * z)) y)
      (by rw [dyFun_sin_pi]; fun_prop) using 1
    ext t y
    rw [show channelTheta0 B μ t = sepExp B (-μ * Real.pi ^ 2)
      (fun z ↦ Real.sin (Real.pi * z)) t from rfl, dyFun_sepExp _ _ hd_sin]
    simp [sepExp]; ring
  · have h : (fun τ ↦ zeroOmegaDissipation .channel ν (channelOmega0 A ν τ)) =
        fun τ ↦ Real.exp (-ν * Real.pi ^ 2 * τ) ^ 2 *
          zeroOmegaDissipation .channel ν (channelOmega0 A ν 0) := funext fun τ ↦ by
      have hs : channelOmega0 A ν τ =
          fun y ↦ Real.exp (-ν * Real.pi ^ 2 * τ) * channelOmega0 A ν 0 y := by
        ext y; simp [channelOmega0, sepExp]; ring
      have hd0 : Differentiable ℝ (channelOmega0 A ν 0) := by unfold channelOmega0 sepExp; fun_prop
      have hd0' : Differentiable ℝ (dyFun (channelOmega0 A ν 0)) := by
        rw [show channelOmega0 A ν 0 = sepExp (-A * Real.pi ^ 2) (-ν * Real.pi ^ 2)
          (fun y ↦ Real.sin (Real.pi * y)) 0 from rfl, dyFun_sepExp _ _ hd_sin, dyFun_sin_pi]
        unfold sepExp; fun_prop
      rw [zeroOmegaDissipation_def, zeroOmegaDissipation_def, hs, dyFun_const_mul_real _ hd0,
        dyyFun_const_mul _ hd0 hd0',
        show (fun y ↦ y * (Real.exp (-ν * Real.pi ^ 2 * τ) * dyyFun (channelOmega0 A ν 0) y)) =
          fun y ↦ Real.exp (-ν * Real.pi ^ 2 * τ) * (y * dyyFun (channelOmega0 A ν 0) y)
          by ext y; ring,
        yNormSq_const_mul, yNormSq_const_mul, yNormSq_const_mul]; ring
    exact h ▸ (by fun_prop : Continuous _).continuousOn
  · have h : (fun τ ↦ zeroThetaDissipation .channel μ (channelTheta0 B μ τ)) =
        fun τ ↦ Real.exp (-μ * Real.pi ^ 2 * τ) ^ 2 *
          zeroThetaDissipation .channel μ (channelTheta0 B μ 0) := funext fun τ ↦ by
      have hs : channelTheta0 B μ τ =
          fun y ↦ Real.exp (-μ * Real.pi ^ 2 * τ) * channelTheta0 B μ 0 y := by
        ext y; simp [channelTheta0, sepExp]; ring
      have hd0 : Differentiable ℝ (channelTheta0 B μ 0) := by unfold channelTheta0 sepExp; fun_prop
      have hd0' : Differentiable ℝ (dyFun (channelTheta0 B μ 0)) := by
        rw [show channelTheta0 B μ 0 = sepExp B (-μ * Real.pi ^ 2)
          (fun y ↦ Real.sin (Real.pi * y)) 0 from rfl, dyFun_sepExp _ _ hd_sin, dyFun_sin_pi]
        unfold sepExp; fun_prop
      rw [zeroThetaDissipation_def, zeroThetaDissipation_def, hs, dyFun_const_mul_real _ hd0,
        dyyFun_const_mul _ hd0 hd0',
        show (fun y ↦ y * (Real.exp (-μ * Real.pi ^ 2 * τ) * dyyFun (channelTheta0 B μ 0) y)) =
          fun y ↦ Real.exp (-μ * Real.pi ^ 2 * τ) * (y * dyyFun (channelTheta0 B μ 0) y)
          by ext y; ring,
        yNormSq_const_mul, yNormSq_const_mul, yNormSq_const_mul]; ring
    exact h ▸ (by fun_prop : Continuous _).continuousOn
  · have h : (fun τ ↦ ySupNorm .channel (channelU10 A ν τ)) =
        fun τ ↦ Real.exp (-ν * Real.pi ^ 2 * τ) * ySupNorm .channel (channelU10 A ν 0) :=
      funext fun τ ↦ by
        rw [show channelU10 A ν τ = fun y ↦ Real.exp (-ν * Real.pi ^ 2 * τ) * channelU10 A ν 0 y
          by ext y; simp [channelU10, sepExp]; ring,
          ySupNorm_const_mul_nonneg .channel (Real.exp_pos _).le]
    exact h ▸ (by fun_prop : Continuous _).continuousOn

theorem channel_initial_bounds_and_nondeg (ν μ m : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hν : 0 < ν) (hμ : 0 < μ) :
    ∃ A > 0, ∃ B > 0,
      initialOmegaNorm .channel ν m (zeroModeReal fun _ y ↦ channelU10 A ν 0 y)
        (zeroModeReal fun _ y ↦ channelOmega0 A ν 0 y)
        (xMode fun _ y ↦ channelOmega0 A ν 0 y) (xMode fun _ y ↦ channelPhi0 A ν 0 y) ≤
          ε₀ * omegaThreshold ν μ ∧
      initialThetaNorm .channel μ m (zeroModeReal fun _ y ↦ channelTheta0 B μ 0 y)
        (xMode fun _ y ↦ channelTheta0 B μ 0 y) ≤ ε₀ * thetaThreshold ν μ ∧
      0 < yNormSq .channel (zeroModeReal fun _ y ↦ channelOmega0 A ν 0 y) ∧
      0 < yNormSq .channel (zeroModeReal fun _ y ↦ channelTheta0 B μ 0 y) ∧
      (fun (_ : Torus2Pi) y ↦ channelOmega0 A ν 0 y) ≠ 0 ∧
      (fun (_ : Torus2Pi) y ↦ channelTheta0 B μ 0 y) ≠ 0 := by
  let ψω : ℝ → ℝ := fun y ↦ -Real.pi ^ 2 * Real.sin (Real.pi * y)
  let ψu : ℝ → ℝ := fun y ↦ -Real.pi * Real.cos (Real.pi * y)
  let ψθ : ℝ → ℝ := fun y ↦ Real.sin (Real.pi * y)
  let Nω1 : ℝ := yNorm .channel ψu + yNorm .channel (fun y ↦ y * dyFun ψω y) +
    (yNorm .channel ψω + ν ^ (1 / 4 : ℝ) * yNorm .channel (dyFun ψω)) + 1
  let Nθ1 : ℝ := yNorm .channel (fun y ↦ y * dyFun ψθ y) +
    (yNorm .channel ψθ + μ ^ (1 / 4 : ℝ) * yNorm .channel (dyFun ψθ)) + 1
  have hNω1 : 0 < Nω1 := by
    dsimp [Nω1]; positivity [yNorm_nonneg .channel ψu,
      yNorm_nonneg .channel (fun y ↦ y * dyFun ψω y), yNorm_nonneg .channel ψω,
      yNorm_nonneg .channel (dyFun ψω)]
  have hNθ1 : 0 < Nθ1 := by
    dsimp [Nθ1]; positivity [yNorm_nonneg .channel (fun y ↦ y * dyFun ψθ y),
      yNorm_nonneg .channel ψθ, yNorm_nonneg .channel (dyFun ψθ)]
  let A : ℝ := ε₀ * omegaThreshold ν μ / Nω1
  let B : ℝ := ε₀ * thetaThreshold ν μ / Nθ1
  have hA : 0 < A := div_pos (mul_pos hε₀ (omegaThreshold_pos hν hμ)) hNω1
  have hB : 0 < B := div_pos (mul_pos hε₀ (thetaThreshold_pos hν hμ)) hNθ1
  have hu0 : channelU10 A ν 0 = fun y ↦ A * ψu y := by
    ext y; simp [channelU10, sepExp, ψu]; ring
  have hω0 : channelOmega0 A ν 0 = fun y ↦ A * ψω y := by
    ext y; simp [channelOmega0, sepExp, ψω]; ring
  have hθ0 : channelTheta0 B μ 0 = fun y ↦ B * ψθ y := by ext y; simp [channelTheta0, sepExp, ψθ]
  have hdyω0 : dyFun (channelOmega0 A ν 0) = fun y ↦ A * dyFun ψω y := by
    rw [hω0]; exact dyFun_const_mul_real A (by unfold ψω; fun_prop)
  have hdyθ0 : dyFun (channelTheta0 B μ 0) = fun y ↦ B * dyFun ψθ y := by
    rw [hθ0]; exact dyFun_const_mul_real B (by unfold ψθ; fun_prop)
  refine ⟨A, hA, B, hB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [initialOmegaNorm_const_x, hdyω0, hu0, hω0,
      show (fun y ↦ y * (A * dyFun ψω y)) = fun y ↦ A * (y * dyFun ψω y) by ext y; ring,
      yNorm_const_mul_nonneg .channel hA.le, yNorm_const_mul_nonneg .channel hA.le,
      yNorm_const_mul_nonneg .channel hA.le, yNorm_const_mul_nonneg .channel hA.le]
    calc
      _ ≤ A * Nω1 := by dsimp [Nω1]; nlinarith
      _ = ε₀ * omegaThreshold ν μ := div_mul_cancel₀ _ hNω1.ne'
  · rw [initialThetaNorm_const_x, hdyθ0, hθ0,
      show (fun y ↦ y * (B * dyFun ψθ y)) = fun y ↦ B * (y * dyFun ψθ y) by ext y; ring,
      yNorm_const_mul_nonneg .channel hB.le, yNorm_const_mul_nonneg .channel hB.le,
      yNorm_const_mul_nonneg .channel hB.le]
    calc
      _ ≤ B * Nθ1 := by dsimp [Nθ1]; nlinarith
      _ = ε₀ * thetaThreshold ν μ := div_mul_cancel₀ _ hNθ1.ne'
  · rw [zeroModeReal_const_x, show channelOmega0 A ν 0 = fun y ↦ (-A * Real.pi ^ 2) * ψθ y
      by ext y; simp [channelOmega0, sepExp, ψθ], yNormSq_const_mul, yNormSq_sin_pi_channel]
    have : 0 < A * Real.pi ^ 2 := by positivity
    nlinarith
  · rw [zeroModeReal_const_x, hθ0, yNormSq_const_mul, yNormSq_sin_pi_channel]
    positivity
  · intro hz
    have hv := congr_fun (congr_fun hz 0) (1 / 2 : ℝ)
    simp only [channelOmega0, sepExp, mul_zero, Real.exp_zero, mul_one, Pi.zero_apply] at hv
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two] at hv
    have : 0 < A * Real.pi ^ 2 := by positivity
    linarith
  · intro hz
    have hv := congr_fun (congr_fun hz 0) (1 / 2 : ℝ)
    simp only [channelTheta0, sepExp, mul_zero, Real.exp_zero, mul_one, Pi.zero_apply] at hv
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two] at hv
    linarith

/-- For any anisotropic regularity exponent `m`, channel decay parameter `δ₀`, constant `C`, and
smallness parameter `ε₀ > 0`, there exist diffusivities `0 < ν, μ ≤ 1` and a non-degenerate
classical solution of the Poiseuille perturbation system on `[-1, 1]` satisfying the initial
smallness bounds such that at `t = 0` the literal zero-mode vorticity dissipation functional with
the unscaled `‖∂_y u_0^1‖²` term violates the weighted zero-mode vorticity energy inequality with
constant `C`. -/
theorem exists_channel_counterexample_literal_zeroOmega (m δ₀ C : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ν μ : ℝ, 0 < ν ∧ ν ≤ 1 ∧ 0 < μ ∧ μ ≤ 1 ∧
      ∃ (u : ℝ → Torus2Pi → ℝ → ℝ × ℝ) (ω φ θ : ℝ → Torus2Pi → ℝ → ℝ),
        IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ ∧
        initialOmegaNorm .channel ν m (zeroModeReal fun x y ↦ (u 0 x y).1)
          (zeroModeReal (ω 0)) (xMode (ω 0)) (xMode (φ 0)) ≤ ε₀ * omegaThreshold ν μ ∧
        initialThetaNorm .channel μ m (zeroModeReal (θ 0)) (xMode (θ 0)) ≤
          ε₀ * thetaThreshold ν μ ∧
        ω 0 ≠ 0 ∧ θ 0 ≠ 0 ∧
        C * (ν ^ (-(1 / 2 : ℝ)) *
          (nonzeroOmegaEnergy .channel ν μ m δ₀ 0 (xMode (ω 0)) (xMode (φ 0))) ^ (1 / 2 : ℝ) *
          (zeroOmegaDissipationLiteral .channel ν (zeroModeReal fun x y ↦ (u 0 x y).1)
            (zeroModeReal (ω 0))) ^ (1 / 2 : ℝ) *
          (nonzeroOmegaDissipation .channel ν μ m δ₀ 0 (xMode (ω 0))
            (xMode (φ 0))) ^ (1 / 2 : ℝ)) <
          deriv (fun s ↦ Real.exp (2 * δ₀ * kappaMin ν μ * s) *
            zeroOmegaEnergy .channel ν (zeroModeReal (ω s))) 0 +
            (1 / 3 : ℝ) * zeroOmegaDissipationLiteral .channel ν
              (zeroModeReal fun x y ↦ (u 0 x y).1) (zeroModeReal (ω 0)) := by
  let ψω : ℝ → ℝ := fun y ↦ -Real.pi ^ 2 * Real.sin (Real.pi * y)
  have hdψω : Differentiable ℝ ψω := by unfold ψω; fun_prop
  let Emax : ℝ := (1 / 4 : ℝ) *
    (2 * yNormSq .channel ψω + yNormSq .channel (fun y ↦ y * dyFun ψω y) +
      2 * yNormSq .channel (dyFun ψω))
  let K : ℝ := 2 * (|δ₀| + Real.pi ^ 2) * Emax + 1
  have hK_pos : 0 < K := by
    dsimp [K, Emax]; positivity [yNormSq_nonneg .channel ψω,
      yNormSq_nonneg .channel (fun y ↦ y * dyFun ψω y), yNormSq_nonneg .channel (dyFun ψω)]
  let ν : ℝ := min 1 (Real.pi ^ 4 / (6 * K))
  have hν_pos : 0 < ν := lt_min zero_lt_one (div_pos (by positivity) (by positivity))
  have hν_le : ν ≤ 1 := min_le_left _ _
  have hKν : ν * K ≤ Real.pi ^ 4 / 6 := by
    calc
      ν * K ≤ (Real.pi ^ 4 / (6 * K)) * K :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hK_pos.le
      _ = Real.pi ^ 4 / 6 := by have := hK_pos.ne'; field_simp
  obtain ⟨A, hA, B, _, hbω, hbθ, _, _, hωne, hθne⟩ :=
    channel_initial_bounds_and_nondeg ν ν m hε₀ hν_pos hν_pos
  refine ⟨ν, ν, hν_pos, hν_le, hν_pos, hν_le,
    (fun t _ y ↦ (channelU10 A ν t y, 0)), (fun t _ y ↦ channelOmega0 A ν t y),
    (fun t _ y ↦ channelPhi0 A ν t y), (fun t _ y ↦ channelTheta0 B ν t y),
    isPoiseuilleNSBSolution_channel_explicit ν ν m A B, hbω, hbθ, hωne, hθne, ?_⟩
  simp only [nonzeroOmegaEnergy_const_x, nonzeroOmegaDissipation_const_x,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero, zero_mul]
  let E0 : ℝ := zeroOmegaEnergy .channel ν (channelOmega0 A ν 0)
  have hEs : (fun s : ℝ ↦ Real.exp (2 * δ₀ * kappaMin ν ν * s) *
      zeroOmegaEnergy .channel ν (zeroModeReal fun _ y ↦ channelOmega0 A ν s y)) =
      fun s ↦ Real.exp ((2 * δ₀ * ν - 2 * ν * Real.pi ^ 2) * s) * E0 := funext fun s ↦ by
    rw [zeroModeReal_const_x, kappaMin_apply, min_self]
    have hωs : channelOmega0 A ν s =
        fun y ↦ Real.exp (-ν * Real.pi ^ 2 * s) * channelOmega0 A ν 0 y := by
      ext y; simp [channelOmega0, sepExp]; ring
    have hd0 : Differentiable ℝ (channelOmega0 A ν 0) := by unfold channelOmega0 sepExp; fun_prop
    have hdys : dyFun (channelOmega0 A ν s) =
        fun y ↦ Real.exp (-ν * Real.pi ^ 2 * s) * dyFun (channelOmega0 A ν 0) y := by
      rw [hωs]; exact dyFun_const_mul_real _ hd0
    dsimp [E0]
    rw [zeroOmegaEnergy_def, zeroOmegaEnergy_def, hωs, dyFun_const_mul_real _ hd0,
      show (fun y ↦ y * (Real.exp (-ν * Real.pi ^ 2 * s) * dyFun (channelOmega0 A ν 0) y)) =
        fun y ↦ Real.exp (-ν * Real.pi ^ 2 * s) * (y * dyFun (channelOmega0 A ν 0) y)
        by ext y; ring,
      yNormSq_const_mul, yNormSq_const_mul, yNormSq_const_mul]
    have hexp : Real.exp (2 * δ₀ * ν * s) * Real.exp (-ν * Real.pi ^ 2 * s) ^ 2 =
        Real.exp ((2 * δ₀ * ν - 2 * ν * Real.pi ^ 2) * s) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  rw [hEs, show deriv (fun s ↦ Real.exp ((2 * δ₀ * ν - 2 * ν * Real.pi ^ 2) * s) * E0) 0 =
    (2 * δ₀ * ν - 2 * ν * Real.pi ^ 2) * E0 by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul
        (2 * δ₀ * ν - 2 * ν * Real.pi ^ 2)).exp.mul_const E0).deriv,
    zeroModeReal_const_x, zeroModeReal_const_x, zeroOmegaDissipationLiteral_def]
  have hω0 : channelOmega0 A ν 0 = fun y ↦ A * ψω y := by
    ext y; simp [channelOmega0, sepExp, ψω]; ring
  have hE0_le : E0 ≤ A ^ 2 * Emax := by
    dsimp [E0, Emax]
    rw [zeroOmegaEnergy_def, hω0, dyFun_const_mul_real A hdψω,
      show (fun y ↦ y * (A * dyFun ψω y)) = fun y ↦ A * (y * dyFun ψω y) by ext y; ring,
      yNormSq_const_mul .channel A ψω,
      yNormSq_const_mul .channel A (fun y ↦ y * dyFun ψω y),
      yNormSq_const_mul .channel A (dyFun ψω)]
    have hνhalf : ν ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hν_pos.le hν_le (by positivity)
    have hns := yNormSq_nonneg .channel (dyFun ψω)
    have hmul : ν ^ (1 / 2 : ℝ) * yNormSq .channel (dyFun ψω) ≤
        1 * yNormSq .channel (dyFun ψω) := mul_le_mul_of_nonneg_right hνhalf hns
    nlinarith [sq_nonneg A, mul_le_mul_of_nonneg_left hmul (sq_nonneg A)]
  have hE0_nonneg : 0 ≤ E0 := by
    dsimp [E0]; rw [zeroOmegaEnergy_def]
    positivity [yNormSq_nonneg .channel (channelOmega0 A ν 0),
      yNormSq_nonneg .channel (fun y ↦ y * dyFun (channelOmega0 A ν 0) y),
      yNormSq_nonneg .channel (dyFun (channelOmega0 A ν 0)),
      Real.rpow_nonneg hν_pos.le (1 / 2 : ℝ)]
  have hdiss_nonneg : 0 ≤ zeroOmegaDissipation .channel ν (channelOmega0 A ν 0) := by
    rw [zeroOmegaDissipation_def]
    positivity [yNormSq_nonneg .channel (dyFun (channelOmega0 A ν 0)),
      yNormSq_nonneg .channel (fun y ↦ y * dyyFun (channelOmega0 A ν 0) y),
      yNormSq_nonneg .channel (dyyFun (channelOmega0 A ν 0)),
      Real.rpow_nonneg hν_pos.le (3 / 2 : ℝ)]
  have hyu0 : yNormSq .channel (dyFun (channelU10 A ν 0)) = A ^ 2 * Real.pi ^ 4 := by
    have hdyu : dyFun (channelU10 A ν 0) = fun y ↦ (A * Real.pi ^ 2) * Real.sin (Real.pi * y) := by
      rw [show channelU10 A ν 0 = fun y ↦ (-A * Real.pi) * Real.cos (Real.pi * y)
        by ext y; simp [channelU10, sepExp], dyFun_const_mul_real _ (by fun_prop), dyFun_cos_pi]
      ext y; ring
    rw [hdyu, yNormSq_const_mul, yNormSq_sin_pi_channel]; ring
  have hderiv_lb : -(A ^ 2 * (ν * K)) ≤ (2 * δ₀ * ν - 2 * ν * Real.pi ^ 2) * E0 := by
    have hcoef : -2 * (|δ₀| + Real.pi ^ 2) * ν ≤ 2 * δ₀ * ν - 2 * ν * Real.pi ^ 2 := by
      nlinarith [neg_abs_le δ₀]
    calc
      -(A ^ 2 * (ν * K)) ≤ (-2 * (|δ₀| + Real.pi ^ 2) * ν) * (A ^ 2 * Emax) := by
        dsimp [K]; nlinarith [sq_nonneg A]
      _ ≤ (-2 * (|δ₀| + Real.pi ^ 2) * ν) * E0 :=
        mul_le_mul_of_nonpos_left hE0_le (by
          have : 0 ≤ |δ₀| + Real.pi ^ 2 := by positivity
          nlinarith)
      _ ≤ (2 * δ₀ * ν - 2 * ν * Real.pi ^ 2) * E0 :=
        mul_le_mul_of_nonneg_right hcoef hE0_nonneg
  rw [hyu0]
  have hA2 : 0 < A ^ 2 := sq_pos_of_pos hA
  have hpi4 : (0 : ℝ) < Real.pi ^ 4 := by positivity
  nlinarith

end Papers.arxiv_2610_07598
