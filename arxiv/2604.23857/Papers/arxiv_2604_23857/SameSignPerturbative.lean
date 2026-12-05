module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswathy K. R., Rickmoy Samanta,
   "Dissipative Vortex Binaries in Compact Fluid Domains with Geometric Corrections",
   arXiv:2604.23857 (v2), https://arxiv.org/abs/2604.23857v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23857.TorusGeometricCorrections
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perturbative Solutions for Equal Same-Sign Dissipative Binaries on a Torus

Formalizes Section 5.1 (`\label{perts}`, equal same-sign binary) of Aswathy K. R. and Rickmoy
Samanta, *Dissipative Vortex Binaries in Compact Fluid Domains with Geometric Corrections*
(`arXiv:2604.23857v2`):

- **Zeroth-order spiral and phase**: `sameSignZerothSqR`, `sameSignZerothTheta`,
  `sameSignPhasePhi`, and `sameSignPhasePhi_zerothSqR`.
- **Oscillatory quadratures and first-order radial solution**: `sameSignOscS`, `sameSignOscC`,
  `sameSignPerturbSqR`, `sameSignPerturbSqR_zero`, `sameSignPerturbSqR_zero_geom`,
  `hasDerivAt_sameSignPerturbSqR`, and `sameSignPerturbSqR_ode_residual` ($O(a^2 + b^2)$).
- **Linearized angular correction, repair, and counterexamples**: `sameSignThetaCorrIntegrand`,
  `sameSignThetaCorrIntegral`, `sameSignThetaCorrRepaired`, `hasDerivAt_sameSignThetaCorrRepaired`,
  `sameSignThetaCorrIntegral_eq_repaired`, `sameSignPerturbTheta`,
  `hasDerivAt_sameSignPerturbTheta`, printed `\label{eq:thetaCorr_closed}` (`sameSignFcPrinted`,
  `sameSignFsPrinted`, `sameSignThetaCorrPrinted`), counterexamples
  `sameSignThetaCorrPrinted_zero_ne_zero_on_exp_neg_pi` and
  `not_hasDerivAt_sameSignThetaCorrPrinted_on_exp_neg_pi` on $\rho = e^{-\pi}$, and witness
  `sameSignPerturbative_exp_neg_pi_witness`.

## Formalization notes

In Eq. `\label{eq:thetaCorr_closed}`, the printed closed form for $\theta_{\mathrm{corr}}(t)$ is
nonzero at $t = 0$ and fails to differentiate to `sameSignThetaCorrIntegrand`
(`sameSignThetaCorrPrinted_zero_ne_zero_on_exp_neg_pi`,
`not_hasDerivAt_sameSignThetaCorrPrinted_on_exp_neg_pi`). `sameSignThetaCorrRepaired` provides the
exact antiderivative vanishing at $t = 0$ (`sameSignThetaCorrIntegral_eq_repaired`).
-/

namespace Papers.arxiv_2604_23857

public section

/-! ### Zeroth-Order Planar Solution and Phase -/

/-- Zeroth-order planar squared separation `R₀(t) = Rᵢ + (2 Γ γ / π) t`. -/
noncomputable def sameSignZerothSqR (Γ γ Rᵢ t : ℝ) : ℝ := Rᵢ + 2 * Γ * γ / Real.pi * t

theorem sameSignZerothSqR_def :
    sameSignZerothSqR = fun Γ γ Rᵢ t ↦ Rᵢ + 2 * Γ * γ / Real.pi * t := by rfl

@[simp] theorem sameSignZerothSqR_apply (Γ γ Rᵢ t : ℝ) :
    sameSignZerothSqR Γ γ Rᵢ t = Rᵢ + 2 * Γ * γ / Real.pi * t := by rfl

theorem sameSignZerothSqR_zero (Γ γ Rᵢ : ℝ) : sameSignZerothSqR Γ γ Rᵢ 0 = Rᵢ := by
  simp [sameSignZerothSqR_apply]

/-- Positivity `R₀(t) > 0` for `Γ > 0`, `γ > 0`, `Rᵢ > 0`, and `t ≥ 0`. -/
theorem sameSignZerothSqR_pos {Γ γ Rᵢ t : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ) (hRᵢ : 0 < Rᵢ)
    (ht : 0 ≤ t) : 0 < sameSignZerothSqR Γ γ Rᵢ t := by rw [sameSignZerothSqR_apply]; positivity

/-- Time derivative `dR₀/dt = 2 Γ γ / π`. -/
theorem hasDerivAt_sameSignZerothSqR (Γ γ Rᵢ t : ℝ) :
    HasDerivAt (sameSignZerothSqR Γ γ Rᵢ) (2 * Γ * γ / Real.pi) t := by
  rw [sameSignZerothSqR_def]
  exact ((hasDerivAt_const t Rᵢ).add
    ((hasDerivAt_id t).const_mul (2 * Γ * γ / Real.pi))).congr_deriv (by ring)

/-- Zeroth-order planar spiral angle `θ₀(t) = θᵢ + (1 / (2 γ)) log(R₀(t) / Rᵢ)`. -/
noncomputable def sameSignZerothTheta (Γ γ Rᵢ θᵢ t : ℝ) : ℝ :=
  θᵢ + (1 / (2 * γ)) * Real.log (sameSignZerothSqR Γ γ Rᵢ t / Rᵢ)

theorem sameSignZerothTheta_def : sameSignZerothTheta = fun Γ γ Rᵢ θᵢ t ↦
    θᵢ + (1 / (2 * γ)) * Real.log (sameSignZerothSqR Γ γ Rᵢ t / Rᵢ) := by rfl

@[simp] theorem sameSignZerothTheta_apply (Γ γ Rᵢ θᵢ t : ℝ) : sameSignZerothTheta Γ γ Rᵢ θᵢ t =
    θᵢ + (1 / (2 * γ)) * Real.log (sameSignZerothSqR Γ γ Rᵢ t / Rᵢ) := by rfl

theorem sameSignZerothTheta_zero (Γ γ Rᵢ θᵢ : ℝ) :
    sameSignZerothTheta Γ γ Rᵢ θᵢ 0 = θᵢ := by
  by_cases hRᵢ : Rᵢ = 0 <;> simp [sameSignZerothTheta_apply, hRᵢ]

/-- Phase function `Φ(R) = 2 θᵢ + (1 / γ) log(R / Rᵢ)`. -/
noncomputable def sameSignPhasePhi (γ Rᵢ θᵢ R : ℝ) : ℝ := 2 * θᵢ + (1 / γ) * Real.log (R / Rᵢ)

theorem sameSignPhasePhi_def :
    sameSignPhasePhi = fun γ Rᵢ θᵢ R ↦ 2 * θᵢ + (1 / γ) * Real.log (R / Rᵢ) := by rfl

@[simp] theorem sameSignPhasePhi_apply (γ Rᵢ θᵢ R : ℝ) :
    sameSignPhasePhi γ Rᵢ θᵢ R = 2 * θᵢ + (1 / γ) * Real.log (R / Rᵢ) := by rfl

/-- At $R = R_i$, the local phase equals $2\theta_i$. -/
theorem sameSignPhasePhi_self (γ Rᵢ θᵢ : ℝ) : sameSignPhasePhi γ Rᵢ θᵢ Rᵢ = 2 * θᵢ := by
  by_cases hRᵢ : Rᵢ = 0 <;> simp [sameSignPhasePhi_apply, hRᵢ]

/-- Exact phase relation `Φ(R₀(t)) = 2 θ₀(t)`. -/
theorem sameSignPhasePhi_zerothSqR (Γ γ Rᵢ θᵢ t : ℝ) :
    sameSignPhasePhi γ Rᵢ θᵢ (sameSignZerothSqR Γ γ Rᵢ t) =
      2 * sameSignZerothTheta Γ γ Rᵢ θᵢ t := by
  simp only [sameSignPhasePhi_apply, sameSignZerothTheta_apply, one_div, mul_inv]; ring

private lemma hasDerivAt_sameSignPhasePhi {γ Rᵢ θᵢ R : ℝ}
    (hγ : γ ≠ 0) (hRᵢ : Rᵢ ≠ 0) (hR : R ≠ 0) :
    HasDerivAt (sameSignPhasePhi γ Rᵢ θᵢ) (1 / (γ * R)) R := by
  have hg : HasDerivAt (fun r : ℝ ↦ r / Rᵢ) (1 / Rᵢ) R := by
    simpa using (hasDerivAt_id R).div_const Rᵢ
  have hlog := (Real.hasDerivAt_log (div_ne_zero hR hRᵢ)).comp R hg
  rw [sameSignPhasePhi_def]
  refine ((hlog.const_mul (1 / γ)).const_add (2 * θᵢ)).congr_deriv ?_
  field_simp [hγ, hRᵢ, hR]

/-- Time derivative `dθ₀/dt = Γ / (π R₀(t))` when `γ ≠ 0`, `Rᵢ ≠ 0`, and `R₀(t) ≠ 0`. -/
theorem hasDerivAt_sameSignZerothTheta {Γ γ Rᵢ θᵢ t : ℝ}
    (hγ : γ ≠ 0) (hRᵢ : Rᵢ ≠ 0) (hR₀ : sameSignZerothSqR Γ γ Rᵢ t ≠ 0) :
    HasDerivAt (sameSignZerothTheta Γ γ Rᵢ θᵢ)
      (Γ / (Real.pi * sameSignZerothSqR Γ γ Rᵢ t)) t := by
  have hΦ := (hasDerivAt_sameSignPhasePhi (θᵢ := θᵢ) hγ hRᵢ hR₀).comp t
    (hasDerivAt_sameSignZerothSqR Γ γ Rᵢ t)
  have hfn : sameSignZerothTheta Γ γ Rᵢ θᵢ =
      fun s ↦ (1 / 2 : ℝ) * (sameSignPhasePhi γ Rᵢ θᵢ ∘ sameSignZerothSqR Γ γ Rᵢ) s := by
    ext s; simp only [Function.comp_def, sameSignPhasePhi_zerothSqR]; ring
  rw [hfn]
  refine (hΦ.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  field_simp [hγ, hR₀, Real.pi_ne_zero]

/-! ### Oscillatory Auxiliary Functions and First-Order Radial Solution -/

/-- Oscillatory sine quadrature `\mathcal{S}(R)`. -/
noncomputable def sameSignOscS (γ Rᵢ θᵢ R : ℝ) : ℝ :=
  (R ^ 2 / (4 + γ⁻¹ ^ 2)) *
    (2 * Real.sin (sameSignPhasePhi γ Rᵢ θᵢ R) - γ⁻¹ * Real.cos (sameSignPhasePhi γ Rᵢ θᵢ R))

theorem sameSignOscS_def : sameSignOscS = fun γ Rᵢ θᵢ R ↦ (R ^ 2 / (4 + γ⁻¹ ^ 2)) *
    (2 * Real.sin (sameSignPhasePhi γ Rᵢ θᵢ R) -
      γ⁻¹ * Real.cos (sameSignPhasePhi γ Rᵢ θᵢ R)) := by rfl

@[simp] theorem sameSignOscS_apply (γ Rᵢ θᵢ R : ℝ) : sameSignOscS γ Rᵢ θᵢ R =
    (R ^ 2 / (4 + γ⁻¹ ^ 2)) * (2 * Real.sin (sameSignPhasePhi γ Rᵢ θᵢ R) -
      γ⁻¹ * Real.cos (sameSignPhasePhi γ Rᵢ θᵢ R)) := by rfl

/-- Oscillatory cosine quadrature `\mathcal{C}(R)`. -/
noncomputable def sameSignOscC (γ Rᵢ θᵢ R : ℝ) : ℝ :=
  (R ^ 2 / (4 + γ⁻¹ ^ 2)) *
    (2 * Real.cos (sameSignPhasePhi γ Rᵢ θᵢ R) + γ⁻¹ * Real.sin (sameSignPhasePhi γ Rᵢ θᵢ R))

theorem sameSignOscC_def : sameSignOscC = fun γ Rᵢ θᵢ R ↦ (R ^ 2 / (4 + γ⁻¹ ^ 2)) *
    (2 * Real.cos (sameSignPhasePhi γ Rᵢ θᵢ R) +
      γ⁻¹ * Real.sin (sameSignPhasePhi γ Rᵢ θᵢ R)) := by rfl

@[simp] theorem sameSignOscC_apply (γ Rᵢ θᵢ R : ℝ) : sameSignOscC γ Rᵢ θᵢ R =
    (R ^ 2 / (4 + γ⁻¹ ^ 2)) * (2 * Real.cos (sameSignPhasePhi γ Rᵢ θᵢ R) +
      γ⁻¹ * Real.sin (sameSignPhasePhi γ Rᵢ θᵢ R)) := by rfl

/-- Radial derivative `d\mathcal{S}/dR = R \sin \Phi(R)`. -/
theorem hasDerivAt_sameSignOscS {γ Rᵢ θᵢ R : ℝ} (hγ : γ ≠ 0) (hRᵢ : Rᵢ ≠ 0) (hR : R ≠ 0) :
    HasDerivAt (sameSignOscS γ Rᵢ θᵢ) (R * Real.sin (sameSignPhasePhi γ Rᵢ θᵢ R)) R := by
  have hΦ := hasDerivAt_sameSignPhasePhi (θᵢ := θᵢ) hγ hRᵢ hR
  have hsin := (Real.hasDerivAt_sin (sameSignPhasePhi γ Rᵢ θᵢ R)).comp R hΦ
  have hcos := (Real.hasDerivAt_cos (sameSignPhasePhi γ Rᵢ θᵢ R)).comp R hΦ
  have hsq := ((hasDerivAt_id R).pow 2).div_const (4 + γ⁻¹ ^ 2)
  rw [sameSignOscS_def]
  refine (hsq.mul ((hsin.const_mul 2).sub (hcos.const_mul γ⁻¹))).congr_deriv ?_
  have hden : (4 : ℝ) + γ⁻¹ ^ 2 ≠ 0 := by positivity
  simp only [Pi.sub_apply, Pi.pow_apply, id_eq, Function.comp_def]
  field_simp [hγ, hR, hden]; ring

/-- Radial derivative `d\mathcal{C}/dR = R \cos \Phi(R)`. -/
theorem hasDerivAt_sameSignOscC {γ Rᵢ θᵢ R : ℝ} (hγ : γ ≠ 0) (hRᵢ : Rᵢ ≠ 0) (hR : R ≠ 0) :
    HasDerivAt (sameSignOscC γ Rᵢ θᵢ) (R * Real.cos (sameSignPhasePhi γ Rᵢ θᵢ R)) R := by
  have hΦ := hasDerivAt_sameSignPhasePhi (θᵢ := θᵢ) hγ hRᵢ hR
  have hcos := (Real.hasDerivAt_cos (sameSignPhasePhi γ Rᵢ θᵢ R)).comp R hΦ
  have hsin := (Real.hasDerivAt_sin (sameSignPhasePhi γ Rᵢ θᵢ R)).comp R hΦ
  have hsq := ((hasDerivAt_id R).pow 2).div_const (4 + γ⁻¹ ^ 2)
  rw [sameSignOscC_def]
  refine (hsq.mul ((hcos.const_mul 2).add (hsin.const_mul γ⁻¹))).congr_deriv ?_
  have hden : (4 : ℝ) + γ⁻¹ ^ 2 ≠ 0 := by positivity
  simp only [Pi.add_apply, Pi.pow_apply, id_eq, Function.comp_def]
  field_simp [hγ, hR, hden]; ring

/-- First-order torus-corrected squared separation `R(t)` for an equal same-sign binary. -/
noncomputable def sameSignPerturbSqR (Γ γ a b Rᵢ θᵢ t : ℝ) : ℝ :=
  sameSignZerothSqR Γ γ Rᵢ t - Real.pi * b * ((sameSignZerothSqR Γ γ Rᵢ t) ^ 2 - Rᵢ ^ 2) -
    (2 * Real.pi * a / γ) *
      (sameSignOscS γ Rᵢ θᵢ (sameSignZerothSqR Γ γ Rᵢ t) - sameSignOscS γ Rᵢ θᵢ Rᵢ) -
    2 * Real.pi * a *
      (sameSignOscC γ Rᵢ θᵢ (sameSignZerothSqR Γ γ Rᵢ t) - sameSignOscC γ Rᵢ θᵢ Rᵢ)

theorem sameSignPerturbSqR_def : sameSignPerturbSqR = fun Γ γ a b Rᵢ θᵢ t ↦
    sameSignZerothSqR Γ γ Rᵢ t - Real.pi * b * ((sameSignZerothSqR Γ γ Rᵢ t) ^ 2 - Rᵢ ^ 2) -
      (2 * Real.pi * a / γ) *
        (sameSignOscS γ Rᵢ θᵢ (sameSignZerothSqR Γ γ Rᵢ t) - sameSignOscS γ Rᵢ θᵢ Rᵢ) -
      2 * Real.pi * a *
        (sameSignOscC γ Rᵢ θᵢ (sameSignZerothSqR Γ γ Rᵢ t) - sameSignOscC γ Rᵢ θᵢ Rᵢ) := by rfl

@[simp] theorem sameSignPerturbSqR_apply (Γ γ a b Rᵢ θᵢ t : ℝ) :
    sameSignPerturbSqR Γ γ a b Rᵢ θᵢ t =
      sameSignZerothSqR Γ γ Rᵢ t - Real.pi * b * ((sameSignZerothSqR Γ γ Rᵢ t) ^ 2 - Rᵢ ^ 2) -
        (2 * Real.pi * a / γ) *
          (sameSignOscS γ Rᵢ θᵢ (sameSignZerothSqR Γ γ Rᵢ t) - sameSignOscS γ Rᵢ θᵢ Rᵢ) -
        2 * Real.pi * a *
          (sameSignOscC γ Rᵢ θᵢ (sameSignZerothSqR Γ γ Rᵢ t) - sameSignOscC γ Rᵢ θᵢ Rᵢ) := by rfl

theorem sameSignPerturbSqR_zero (Γ γ a b Rᵢ θᵢ : ℝ) :
    sameSignPerturbSqR Γ γ a b Rᵢ θᵢ 0 = Rᵢ := by
  simp [sameSignPerturbSqR_apply]

theorem sameSignPerturbSqR_zero_geom (Γ γ Rᵢ θᵢ t : ℝ) :
    sameSignPerturbSqR Γ γ 0 0 Rᵢ θᵢ t = sameSignZerothSqR Γ γ Rᵢ t := by
  simp [sameSignPerturbSqR_apply]

/-- Exact time derivative `dR/dt = sameSignTorusSqRDot Γ γ a b (R₀(t)) (θ₀(t))`. -/
theorem hasDerivAt_sameSignPerturbSqR {Γ γ a b Rᵢ θᵢ t : ℝ}
    (hγ : γ ≠ 0) (hRᵢ : 0 < Rᵢ) (hR₀ : 0 < sameSignZerothSqR Γ γ Rᵢ t) :
    HasDerivAt (sameSignPerturbSqR Γ γ a b Rᵢ θᵢ)
      (sameSignTorusSqRDot Γ γ a b (sameSignZerothSqR Γ γ Rᵢ t)
        (sameSignZerothTheta Γ γ Rᵢ θᵢ t)) t := by
  let R₀ : ℝ → ℝ := sameSignZerothSqR Γ γ Rᵢ
  have hR₀' := hasDerivAt_sameSignZerothSqR Γ γ Rᵢ t
  have hquad := (hR₀'.pow 2).sub_const (Rᵢ ^ 2)
  have hS := ((hasDerivAt_sameSignOscS (θᵢ := θᵢ) hγ hRᵢ.ne' hR₀.ne').comp t hR₀').sub_const
    (sameSignOscS γ Rᵢ θᵢ Rᵢ)
  have hC := ((hasDerivAt_sameSignOscC (θᵢ := θᵢ) hγ hRᵢ.ne' hR₀.ne').comp t hR₀').sub_const
    (sameSignOscC γ Rᵢ θᵢ Rᵢ)
  rw [sameSignPerturbSqR_def]
  refine (((hR₀'.sub (hquad.const_mul (Real.pi * b))).sub
    (hS.const_mul (2 * Real.pi * a / γ))).sub (hC.const_mul (2 * Real.pi * a))).congr_deriv ?_
  rw [sameSignTorusSqRDot_apply, ← sameSignPhasePhi_zerothSqR Γ γ Rᵢ θᵢ t]
  field_simp [hγ, Real.pi_ne_zero]; ring

/-- Quadratic ODE residual bound: `|dR/dt - sameSignTorusSqRDot ... R(t) θ₀(t)| ≤ C (a² + b²)`
with `C ≥ 0` independent of `a` and `b`. -/
theorem sameSignPerturbSqR_ode_residual {Γ γ Rᵢ θᵢ t : ℝ}
    (hγ : γ ≠ 0) (hRᵢ : 0 < Rᵢ) (hR₀ : 0 < sameSignZerothSqR Γ γ Rᵢ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ,
      |deriv (sameSignPerturbSqR Γ γ a b Rᵢ θᵢ) t -
        sameSignTorusSqRDot Γ γ a b (sameSignPerturbSqR Γ γ a b Rᵢ θᵢ t)
          (sameSignZerothTheta Γ γ Rᵢ θᵢ t)| ≤ C * (a ^ 2 + b ^ 2) := by
  let R₀ : ℝ := sameSignZerothSqR Γ γ Rᵢ t
  let θ₀ : ℝ := sameSignZerothTheta Γ γ Rᵢ θᵢ t
  let A₀ : ℝ := -(2 * Real.pi / γ) * (sameSignOscS γ Rᵢ θᵢ R₀ - sameSignOscS γ Rᵢ θᵢ Rᵢ) -
    2 * Real.pi * (sameSignOscC γ Rᵢ θᵢ R₀ - sameSignOscC γ Rᵢ θᵢ Rᵢ)
  let B₀ : ℝ := -Real.pi * (R₀ ^ 2 - Rᵢ ^ 2)
  let u : ℝ := 4 * Γ * (Real.sin (2 * θ₀) + γ * Real.cos (2 * θ₀))
  let v : ℝ := 4 * Γ * γ
  refine ⟨|u * A₀| + |u * B₀ + v * A₀| + |v * B₀|, by positivity, fun a b ↦ ?_⟩
  rw [(hasDerivAt_sameSignPerturbSqR (a := a) (b := b) hγ hRᵢ hR₀).deriv]
  have hdiff : sameSignTorusSqRDot Γ γ a b R₀ θ₀ -
      sameSignTorusSqRDot Γ γ a b (sameSignPerturbSqR Γ γ a b Rᵢ θᵢ t) θ₀ =
      (u * A₀) * a ^ 2 + (u * B₀ + v * A₀) * (a * b) + (v * B₀) * b ^ 2 := by
    simp only [sameSignTorusSqRDot_apply, sameSignPerturbSqR_apply, R₀, θ₀, A₀, B₀, u, v]; ring
  rw [hdiff]
  have hab : |a * b| ≤ a ^ 2 + b ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have ha2 : a ^ 2 ≤ a ^ 2 + b ^ 2 := le_add_of_nonneg_right (sq_nonneg b)
  have hb2 : b ^ 2 ≤ a ^ 2 + b ^ 2 := le_add_of_nonneg_left (sq_nonneg a)
  calc |(u * A₀) * a ^ 2 + (u * B₀ + v * A₀) * (a * b) + (v * B₀) * b ^ 2|
      ≤ |(u * A₀) * a ^ 2 + (u * B₀ + v * A₀) * (a * b)| + |(v * B₀) * b ^ 2| := abs_add_le _ _
    _ ≤ (|(u * A₀) * a ^ 2| + |(u * B₀ + v * A₀) * (a * b)|) + |(v * B₀) * b ^ 2| := by
        gcongr; exact abs_add_le _ _
    _ = |u * A₀| * a ^ 2 + |u * B₀ + v * A₀| * |a * b| + |v * B₀| * b ^ 2 := by
        simp only [abs_mul, abs_sq]
    _ ≤ |u * A₀| * (a ^ 2 + b ^ 2) + |u * B₀ + v * A₀| * (a ^ 2 + b ^ 2) +
          |v * B₀| * (a ^ 2 + b ^ 2) := by gcongr
    _ = (|u * A₀| + |u * B₀ + v * A₀| + |v * B₀|) * (a ^ 2 + b ^ 2) := by ring

/-! ### Linearized Angular Correction and Closed-Form Repair -/

/-- Integrand of the linearized angular correction `\theta_{\mathrm{corr}}(t)`. -/
noncomputable def sameSignThetaCorrIntegrand (Γ γ a b Rᵢ θᵢ s : ℝ) : ℝ :=
  -(Γ / (Real.pi * (sameSignZerothSqR Γ γ Rᵢ s) ^ 2)) *
      (sameSignPerturbSqR Γ γ a b Rᵢ θᵢ s - sameSignZerothSqR Γ γ Rᵢ s) -
    2 * Γ * b - 2 * Γ * a * Real.cos (2 * sameSignZerothTheta Γ γ Rᵢ θᵢ s) +
    2 * Γ * γ * a * Real.sin (2 * sameSignZerothTheta Γ γ Rᵢ θᵢ s)

theorem sameSignThetaCorrIntegrand_def : sameSignThetaCorrIntegrand = fun Γ γ a b Rᵢ θᵢ s ↦
    -(Γ / (Real.pi * (sameSignZerothSqR Γ γ Rᵢ s) ^ 2)) *
        (sameSignPerturbSqR Γ γ a b Rᵢ θᵢ s - sameSignZerothSqR Γ γ Rᵢ s) -
      2 * Γ * b - 2 * Γ * a * Real.cos (2 * sameSignZerothTheta Γ γ Rᵢ θᵢ s) +
      2 * Γ * γ * a * Real.sin (2 * sameSignZerothTheta Γ γ Rᵢ θᵢ s) := by rfl

@[simp] theorem sameSignThetaCorrIntegrand_apply (Γ γ a b Rᵢ θᵢ s : ℝ) :
    sameSignThetaCorrIntegrand Γ γ a b Rᵢ θᵢ s =
      -(Γ / (Real.pi * (sameSignZerothSqR Γ γ Rᵢ s) ^ 2)) *
          (sameSignPerturbSqR Γ γ a b Rᵢ θᵢ s - sameSignZerothSqR Γ γ Rᵢ s) -
        2 * Γ * b - 2 * Γ * a * Real.cos (2 * sameSignZerothTheta Γ γ Rᵢ θᵢ s) +
        2 * Γ * γ * a * Real.sin (2 * sameSignZerothTheta Γ γ Rᵢ θᵢ s) := by rfl

/-- Integral definition `\theta_{\mathrm{corr}}(t) = \int_0^t \mathrm{integrand}(s)\,ds`. -/
noncomputable def sameSignThetaCorrIntegral (Γ γ a b Rᵢ θᵢ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, sameSignThetaCorrIntegrand Γ γ a b Rᵢ θᵢ s

theorem sameSignThetaCorrIntegral_def : sameSignThetaCorrIntegral = fun Γ γ a b Rᵢ θᵢ t ↦
    ∫ s in (0 : ℝ)..t, sameSignThetaCorrIntegrand Γ γ a b Rᵢ θᵢ s := by rfl

@[simp] theorem sameSignThetaCorrIntegral_apply (Γ γ a b Rᵢ θᵢ t : ℝ) :
    sameSignThetaCorrIntegral Γ γ a b Rᵢ θᵢ t =
      ∫ s in (0 : ℝ)..t, sameSignThetaCorrIntegrand Γ γ a b Rᵢ θᵢ s := by rfl

theorem sameSignThetaCorrIntegral_zero (Γ γ a b Rᵢ θᵢ : ℝ) :
    sameSignThetaCorrIntegral Γ γ a b Rᵢ θᵢ 0 = 0 := by simp [sameSignThetaCorrIntegral_apply]

/-- Repaired exact closed-form antiderivative for `\theta_{\mathrm{corr}}(t)` vanishing at `0`. -/
noncomputable def sameSignThetaCorrRepaired (Γ γ a b Rᵢ θᵢ t : ℝ) : ℝ :=
  let R := sameSignZerothSqR Γ γ Rᵢ t
  let Φ := sameSignPhasePhi γ Rᵢ θᵢ R
  (-(Real.pi * b * (R ^ 2 - Rᵢ ^ 2)) / (2 * γ * R) -
    2 * Real.pi * a * R * (3 * γ * Real.cos Φ + (1 - 2 * γ ^ 2) * Real.sin Φ) / (1 + 4 * γ ^ 2) +
    Real.pi * a * Rᵢ * (Real.cos (2 * θᵢ) / γ - Real.sin (2 * θᵢ)) +
    Real.pi * a * Rᵢ ^ 2 * ((2 * γ ^ 2 - 1) * Real.cos (2 * θᵢ) + 3 * γ * Real.sin (2 * θᵢ)) /
      (R * γ * (1 + 4 * γ ^ 2)))

theorem sameSignThetaCorrRepaired_def : sameSignThetaCorrRepaired = fun Γ γ a b Rᵢ θᵢ t ↦
    let R := sameSignZerothSqR Γ γ Rᵢ t
    let Φ := sameSignPhasePhi γ Rᵢ θᵢ R
    (-(Real.pi * b * (R ^ 2 - Rᵢ ^ 2)) / (2 * γ * R) -
      2 * Real.pi * a * R * (3 * γ * Real.cos Φ + (1 - 2 * γ ^ 2) * Real.sin Φ) /
        (1 + 4 * γ ^ 2) +
      Real.pi * a * Rᵢ * (Real.cos (2 * θᵢ) / γ - Real.sin (2 * θᵢ)) +
      Real.pi * a * Rᵢ ^ 2 * ((2 * γ ^ 2 - 1) * Real.cos (2 * θᵢ) + 3 * γ * Real.sin (2 * θᵢ)) /
        (R * γ * (1 + 4 * γ ^ 2))) := by rfl

@[simp] theorem sameSignThetaCorrRepaired_apply (Γ γ a b Rᵢ θᵢ t : ℝ) :
    sameSignThetaCorrRepaired Γ γ a b Rᵢ θᵢ t =
      let R := sameSignZerothSqR Γ γ Rᵢ t
      let Φ := sameSignPhasePhi γ Rᵢ θᵢ R
      (-(Real.pi * b * (R ^ 2 - Rᵢ ^ 2)) / (2 * γ * R) -
        2 * Real.pi * a * R * (3 * γ * Real.cos Φ + (1 - 2 * γ ^ 2) * Real.sin Φ) /
          (1 + 4 * γ ^ 2) +
        Real.pi * a * Rᵢ * (Real.cos (2 * θᵢ) / γ - Real.sin (2 * θᵢ)) +
        Real.pi * a * Rᵢ ^ 2 *
            ((2 * γ ^ 2 - 1) * Real.cos (2 * θᵢ) + 3 * γ * Real.sin (2 * θᵢ)) /
          (R * γ * (1 + 4 * γ ^ 2))) := by rfl

/-- Exact initial vanishing `sameSignThetaCorrRepaired Γ γ a b Rᵢ θᵢ 0 = 0` for `γ ≠ 0`. -/
theorem sameSignThetaCorrRepaired_zero (Γ γ a b Rᵢ θᵢ : ℝ) (hγ : γ ≠ 0) :
    sameSignThetaCorrRepaired Γ γ a b Rᵢ θᵢ 0 = 0 := by
  by_cases hRᵢ : Rᵢ = 0
  · simp [sameSignThetaCorrRepaired_apply, hRᵢ]
  · simp only [sameSignThetaCorrRepaired_apply, sameSignZerothSqR_zero, sameSignPhasePhi_self]
    have hden : (1 : ℝ) + 4 * γ ^ 2 ≠ 0 := by positivity
    field_simp [hγ, hRᵢ, hden]; ring

theorem sameSignThetaCorrRepaired_zero_geom (Γ γ Rᵢ θᵢ t : ℝ) :
    sameSignThetaCorrRepaired Γ γ 0 0 Rᵢ θᵢ t = 0 := by simp [sameSignThetaCorrRepaired_apply]

private lemma hasDerivAt_thetaCorr_term1 {Γ γ b Rᵢ t : ℝ}
    (hγ : γ ≠ 0) (hR₀ : sameSignZerothSqR Γ γ Rᵢ t ≠ 0) :
    let R₀ : ℝ → ℝ := sameSignZerothSqR Γ γ Rᵢ
    HasDerivAt (fun s ↦ -(Real.pi * b * (R₀ s ^ 2 - Rᵢ ^ 2)) / (2 * γ * R₀ s))
      (-Γ * b * (R₀ t ^ 2 + Rᵢ ^ 2) / R₀ t ^ 2) t := by
  intro R₀
  have hR₀' := hasDerivAt_sameSignZerothSqR Γ γ Rᵢ t
  have hnum := ((hR₀'.pow 2).sub_const (Rᵢ ^ 2)).const_mul (Real.pi * b) |>.neg
  have hden_ne : 2 * γ * R₀ t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hγ) hR₀
  refine (hnum.div (hR₀'.const_mul (2 * γ)) hden_ne).congr_deriv ?_
  dsimp only [R₀]; simp only [Pi.neg_apply, Pi.pow_apply]
  field_simp [hγ, hR₀, Real.pi_ne_zero]; ring

private lemma hasDerivAt_thetaCorr_term2 {Γ γ a Rᵢ θᵢ t : ℝ}
    (hγ : γ ≠ 0) (hRᵢ : Rᵢ ≠ 0) (hR₀ : sameSignZerothSqR Γ γ Rᵢ t ≠ 0) :
    let R₀ : ℝ → ℝ := sameSignZerothSqR Γ γ Rᵢ
    let Φ₀ : ℝ → ℝ := fun s ↦ sameSignPhasePhi γ Rᵢ θᵢ (R₀ s)
    HasDerivAt
      (fun s ↦ 2 * Real.pi * a * R₀ s *
        (3 * γ * Real.cos (Φ₀ s) + (1 - 2 * γ ^ 2) * Real.sin (Φ₀ s)) / (1 + 4 * γ ^ 2))
      (4 * Γ * a * (1 + γ ^ 2) * (Real.cos (Φ₀ t) - 2 * γ * Real.sin (Φ₀ t)) /
        (1 + 4 * γ ^ 2)) t := by
  intro R₀ Φ₀
  have hR₀' := hasDerivAt_sameSignZerothSqR Γ γ Rᵢ t
  have hΦ₀' : HasDerivAt Φ₀ (2 * Γ / (Real.pi * R₀ t)) t := by
    refine ((hasDerivAt_sameSignPhasePhi (θᵢ := θᵢ) hγ hRᵢ hR₀).comp t hR₀').congr_deriv ?_
    dsimp only [R₀]; field_simp [hγ, hR₀, Real.pi_ne_zero]
  have hcos := (Real.hasDerivAt_cos (Φ₀ t)).comp t hΦ₀'
  have hsin := (Real.hasDerivAt_sin (Φ₀ t)).comp t hΦ₀'
  have hprod := (hR₀'.const_mul (2 * Real.pi * a)).mul
    ((hcos.const_mul (3 * γ)).add (hsin.const_mul (1 - 2 * γ ^ 2)))
  refine (hprod.div_const (1 + 4 * γ ^ 2)).congr_deriv ?_
  have hden : (1 : ℝ) + 4 * γ ^ 2 ≠ 0 := by positivity
  dsimp only [R₀, Φ₀, Function.comp_def]; simp only [Pi.add_apply]
  field_simp [hR₀, Real.pi_ne_zero, hden]; ring

private lemma hasDerivAt_thetaCorr_term4 {Γ γ a Rᵢ θᵢ t : ℝ}
    (hγ : γ ≠ 0) (hR₀ : sameSignZerothSqR Γ γ Rᵢ t ≠ 0) :
    let R₀ : ℝ → ℝ := sameSignZerothSqR Γ γ Rᵢ
    HasDerivAt
      (fun s ↦ Real.pi * a * Rᵢ ^ 2 *
        ((2 * γ ^ 2 - 1) * Real.cos (2 * θᵢ) + 3 * γ * Real.sin (2 * θᵢ)) /
        (R₀ s * γ * (1 + 4 * γ ^ 2)))
      (-2 * Γ * a * Rᵢ ^ 2 *
        ((2 * γ ^ 2 - 1) * Real.cos (2 * θᵢ) + 3 * γ * Real.sin (2 * θᵢ)) /
        (R₀ t ^ 2 * (1 + 4 * γ ^ 2))) t := by
  intro R₀
  have hden' := ((hasDerivAt_sameSignZerothSqR Γ γ Rᵢ t).mul_const γ).mul_const (1 + 4 * γ ^ 2)
  have hden_ne : R₀ t * γ * (1 + 4 * γ ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hR₀ hγ) (by positivity)
  have hfn : (fun s ↦ Real.pi * a * Rᵢ ^ 2 *
      ((2 * γ ^ 2 - 1) * Real.cos (2 * θᵢ) + 3 * γ * Real.sin (2 * θᵢ)) /
      (R₀ s * γ * (1 + 4 * γ ^ 2))) =
      (fun s ↦ Real.pi * a * Rᵢ ^ 2 *
        ((2 * γ ^ 2 - 1) * Real.cos (2 * θᵢ) + 3 * γ * Real.sin (2 * θᵢ)) *
        (R₀ s * γ * (1 + 4 * γ ^ 2))⁻¹) := by ext s; rw [div_eq_mul_inv]
  rw [hfn]
  refine ((hden'.inv hden_ne).const_mul _).congr_deriv ?_
  have hden1 : (1 : ℝ) + 4 * γ ^ 2 ≠ 0 := by positivity
  dsimp only [R₀]
  field_simp [hγ, hR₀, Real.pi_ne_zero, hden1]

/-- Fundamental derivative identity: `sameSignThetaCorrRepaired` differentiates to
`sameSignThetaCorrIntegrand` whenever `γ ≠ 0`, `Rᵢ > 0`, and `R₀(t) > 0`. -/
theorem hasDerivAt_sameSignThetaCorrRepaired {Γ γ a b Rᵢ θᵢ t : ℝ}
    (hγ : γ ≠ 0) (hRᵢ : 0 < Rᵢ) (hR₀ : 0 < sameSignZerothSqR Γ γ Rᵢ t) :
    HasDerivAt (sameSignThetaCorrRepaired Γ γ a b Rᵢ θᵢ)
      (sameSignThetaCorrIntegrand Γ γ a b Rᵢ θᵢ t) t := by
  have h1 := hasDerivAt_thetaCorr_term1 (Γ := Γ) (b := b) hγ hR₀.ne'
  have h2 := hasDerivAt_thetaCorr_term2 (Γ := Γ) (a := a) (θᵢ := θᵢ) hγ hRᵢ.ne' hR₀.ne'
  have h3 := hasDerivAt_const t (Real.pi * a * Rᵢ * (Real.cos (2 * θᵢ) / γ - Real.sin (2 * θᵢ)))
  have h4 := hasDerivAt_thetaCorr_term4 (Γ := Γ) (a := a) (Rᵢ := Rᵢ) (θᵢ := θᵢ) hγ hR₀.ne'
  rw [sameSignThetaCorrRepaired_def]
  refine (((h1.sub h2).add h3).add h4).congr_deriv ?_
  simp only [sameSignThetaCorrIntegrand_apply, sameSignPerturbSqR_apply, sameSignOscS_apply,
    sameSignOscC_apply, ← sameSignPhasePhi_zerothSqR Γ γ Rᵢ θᵢ t, sameSignPhasePhi_self]
  have hden1 : (4 : ℝ) + γ⁻¹ ^ 2 ≠ 0 := by positivity
  have hden2 : (1 : ℝ) + 4 * γ ^ 2 ≠ 0 := by positivity
  field_simp [hγ, hRᵢ.ne', hR₀.ne', Real.pi_ne_zero, hden1, hden2]; ring

/-- Continuity of `sameSignThetaCorrIntegrand` on `[0, t]` for `Γ > 0`, `γ > 0`, `Rᵢ > 0`, `0 ≤ t`.
-/
theorem continuousOn_sameSignThetaCorrIntegrand {Γ γ a b Rᵢ θᵢ t : ℝ}
    (hΓ : 0 < Γ) (hγ : 0 < γ) (hRᵢ : 0 < Rᵢ) (ht : 0 ≤ t) :
    ContinuousOn (sameSignThetaCorrIntegrand Γ γ a b Rᵢ θᵢ) (Set.uIcc 0 t) := by
  rw [sameSignThetaCorrIntegrand_def]
  have hR₀ : ContinuousOn (sameSignZerothSqR Γ γ Rᵢ) (Set.uIcc 0 t) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hR₀_ne : ∀ s ∈ Set.uIcc (0 : ℝ) t, sameSignZerothSqR Γ γ Rᵢ s ≠ 0 := fun s hs ↦ by
    rw [Set.uIcc_of_le ht] at hs; exact (sameSignZerothSqR_pos hΓ hγ hRᵢ hs.1).ne'
  have hlog : ContinuousOn (fun s ↦ Real.log (sameSignZerothSqR Γ γ Rᵢ s / Rᵢ)) (Set.uIcc 0 t) :=
    Real.continuousOn_log.comp (hR₀.div_const Rᵢ) (fun s hs ↦ div_ne_zero (hR₀_ne s hs) hRᵢ.ne')
  have hθ₀ : ContinuousOn (sameSignZerothTheta Γ γ Rᵢ θᵢ) (Set.uIcc 0 t) := by
    rw [sameSignZerothTheta_def]; exact continuousOn_const.add (continuousOn_const.mul hlog)
  have hΦ₀ : ContinuousOn (fun s ↦ sameSignPhasePhi γ Rᵢ θᵢ (sameSignZerothSqR Γ γ Rᵢ s))
      (Set.uIcc 0 t) := by
    simp_rw [sameSignPhasePhi_zerothSqR]; exact continuousOn_const.mul hθ₀
  have hsin := Real.continuous_sin.comp_continuousOn hΦ₀
  have hcos := Real.continuous_cos.comp_continuousOn hΦ₀
  have hS : ContinuousOn (fun s ↦ sameSignOscS γ Rᵢ θᵢ (sameSignZerothSqR Γ γ Rᵢ s))
      (Set.uIcc 0 t) := by
    simp_rw [sameSignOscS_apply]
    exact ((hR₀.pow 2).div_const _).mul
      ((continuousOn_const.mul hsin).sub (continuousOn_const.mul hcos))
  have hC : ContinuousOn (fun s ↦ sameSignOscC γ Rᵢ θᵢ (sameSignZerothSqR Γ γ Rᵢ s))
      (Set.uIcc 0 t) := by
    simp_rw [sameSignOscC_apply]
    exact ((hR₀.pow 2).div_const _).mul
      ((continuousOn_const.mul hcos).add (continuousOn_const.mul hsin))
  have hR : ContinuousOn (sameSignPerturbSqR Γ γ a b Rᵢ θᵢ) (Set.uIcc 0 t) := by
    rw [sameSignPerturbSqR_def]
    exact ((hR₀.sub (continuousOn_const.mul ((hR₀.pow 2).sub continuousOn_const))).sub
      (continuousOn_const.mul (hS.sub continuousOn_const))).sub
      (continuousOn_const.mul (hC.sub continuousOn_const))
  have hden : ∀ s ∈ Set.uIcc (0 : ℝ) t, Real.pi * sameSignZerothSqR Γ γ Rᵢ s ^ 2 ≠ 0 :=
    fun s hs ↦ mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (hR₀_ne s hs))
  exact (((continuousOn_const.div (continuousOn_const.mul (hR₀.pow 2)) hden).neg.mul
    (hR.sub hR₀)).sub continuousOn_const).sub (continuousOn_const.mul
      (Real.continuous_cos.comp_continuousOn (continuousOn_const.mul hθ₀))) |>.add
    (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hθ₀)))

/-- Exact FTC evaluation `sameSignThetaCorrIntegral = sameSignThetaCorrRepaired` for `Γ > 0`,
`γ > 0`, `Rᵢ > 0`, and `0 ≤ t`. -/
theorem sameSignThetaCorrIntegral_eq_repaired {Γ γ a b Rᵢ θᵢ t : ℝ}
    (hΓ : 0 < Γ) (hγ : 0 < γ) (hRᵢ : 0 < Rᵢ) (ht : 0 ≤ t) :
    sameSignThetaCorrIntegral Γ γ a b Rᵢ θᵢ t =
      sameSignThetaCorrRepaired Γ γ a b Rᵢ θᵢ t := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (sameSignThetaCorrRepaired Γ γ a b Rᵢ θᵢ)
        (sameSignThetaCorrIntegrand Γ γ a b Rᵢ θᵢ s) s := by
    intro s hs; rw [Set.uIcc_of_le ht] at hs
    exact hasDerivAt_sameSignThetaCorrRepaired hγ.ne' hRᵢ (sameSignZerothSqR_pos hΓ hγ hRᵢ hs.1)
  have hint : IntervalIntegrable (sameSignThetaCorrIntegrand Γ γ a b Rᵢ θᵢ)
      MeasureTheory.volume 0 t :=
    (continuousOn_sameSignThetaCorrIntegrand hΓ hγ hRᵢ ht).intervalIntegrable
  rw [sameSignThetaCorrIntegral_apply,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    sameSignThetaCorrRepaired_zero Γ γ a b Rᵢ θᵢ hγ.ne', sub_zero]

/-- Full first-order torus-corrected angular trajectory
`\theta(t) = \theta_0(t) + \theta_{\mathrm{corr}}^{\mathrm{repaired}}(t)`. -/
noncomputable def sameSignPerturbTheta (Γ γ a b Rᵢ θᵢ t : ℝ) : ℝ :=
  sameSignZerothTheta Γ γ Rᵢ θᵢ t + sameSignThetaCorrRepaired Γ γ a b Rᵢ θᵢ t

theorem sameSignPerturbTheta_def : sameSignPerturbTheta = fun Γ γ a b Rᵢ θᵢ t ↦
    sameSignZerothTheta Γ γ Rᵢ θᵢ t + sameSignThetaCorrRepaired Γ γ a b Rᵢ θᵢ t := by rfl

@[simp] theorem sameSignPerturbTheta_apply (Γ γ a b Rᵢ θᵢ t : ℝ) :
    sameSignPerturbTheta Γ γ a b Rᵢ θᵢ t =
      sameSignZerothTheta Γ γ Rᵢ θᵢ t + sameSignThetaCorrRepaired Γ γ a b Rᵢ θᵢ t := by rfl

theorem sameSignPerturbTheta_zero (Γ γ a b Rᵢ θᵢ : ℝ) (hγ : γ ≠ 0) :
    sameSignPerturbTheta Γ γ a b Rᵢ θᵢ 0 = θᵢ := by
  rw [sameSignPerturbTheta_apply, sameSignZerothTheta_zero,
    sameSignThetaCorrRepaired_zero Γ γ a b Rᵢ θᵢ hγ, add_zero]

theorem sameSignPerturbTheta_zero_geom (Γ γ Rᵢ θᵢ t : ℝ) :
    sameSignPerturbTheta Γ γ 0 0 Rᵢ θᵢ t = sameSignZerothTheta Γ γ Rᵢ θᵢ t := by
  simp [sameSignPerturbTheta_apply]

/-- Exact time derivative of `sameSignPerturbTheta`. -/
theorem hasDerivAt_sameSignPerturbTheta {Γ γ a b Rᵢ θᵢ t : ℝ}
    (hγ : γ ≠ 0) (hRᵢ : 0 < Rᵢ) (hR₀ : 0 < sameSignZerothSqR Γ γ Rᵢ t) :
    HasDerivAt (sameSignPerturbTheta Γ γ a b Rᵢ θᵢ)
      (Γ / (Real.pi * sameSignZerothSqR Γ γ Rᵢ t) +
        sameSignThetaCorrIntegrand Γ γ a b Rᵢ θᵢ t) t := by
  rw [sameSignPerturbTheta_def]
  exact (hasDerivAt_sameSignZerothTheta hγ hRᵢ.ne' hR₀.ne').add
    (hasDerivAt_sameSignThetaCorrRepaired hγ hRᵢ hR₀)

/-! ### Printed Eq. `\label{eq:thetaCorr_closed}` and Counterexamples on `ρ = e^{-π}` -/

/-- Printed cosine oscillatory coefficient `\mathcal{F}_c(t)` from `\label{eq:thetaCorr_closed}`. -/
noncomputable def sameSignFcPrinted (Γ γ Rᵢ θᵢ t : ℝ) : ℝ :=
  let Φ := sameSignPhasePhi γ Rᵢ θᵢ (sameSignZerothSqR Γ γ Rᵢ t)
  ((Real.pi * Rᵢ + 2 * Γ * γ * t) ^ 2 * Real.cos Φ +
    Real.pi * Rᵢ * (3 * γ * Real.pi * Rᵢ + Γ * t) -
    (Real.pi * Rᵢ + 2 * Γ * γ * t) ^ 2 * Real.sin Φ)

theorem sameSignFcPrinted_def : sameSignFcPrinted = fun Γ γ Rᵢ θᵢ t ↦
    let Φ := sameSignPhasePhi γ Rᵢ θᵢ (sameSignZerothSqR Γ γ Rᵢ t)
    ((Real.pi * Rᵢ + 2 * Γ * γ * t) ^ 2 * Real.cos Φ +
      Real.pi * Rᵢ * (3 * γ * Real.pi * Rᵢ + Γ * t) -
      (Real.pi * Rᵢ + 2 * Γ * γ * t) ^ 2 * Real.sin Φ) := by rfl

@[simp] theorem sameSignFcPrinted_apply (Γ γ Rᵢ θᵢ t : ℝ) : sameSignFcPrinted Γ γ Rᵢ θᵢ t =
    let Φ := sameSignPhasePhi γ Rᵢ θᵢ (sameSignZerothSqR Γ γ Rᵢ t)
    ((Real.pi * Rᵢ + 2 * Γ * γ * t) ^ 2 * Real.cos Φ +
      Real.pi * Rᵢ * (3 * γ * Real.pi * Rᵢ + Γ * t) -
      (Real.pi * Rᵢ + 2 * Γ * γ * t) ^ 2 * Real.sin Φ) := by rfl

/-- Printed sine oscillatory coefficient `\mathcal{F}_s(t)` from `\label{eq:thetaCorr_closed}`. -/
noncomputable def sameSignFsPrinted (Γ γ Rᵢ θᵢ t : ℝ) : ℝ :=
  let Φ := sameSignPhasePhi γ Rᵢ θᵢ (sameSignZerothSqR Γ γ Rᵢ t)
  ((Real.pi * Rᵢ + 2 * Γ * γ * t) ^ 2 * Real.sin Φ +
    Real.pi * Rᵢ * (γ * Real.pi * Rᵢ + Γ * t) +
    (Real.pi * Rᵢ + 2 * Γ * γ * t) ^ 2 * Real.cos Φ)

theorem sameSignFsPrinted_def : sameSignFsPrinted = fun Γ γ Rᵢ θᵢ t ↦
    let Φ := sameSignPhasePhi γ Rᵢ θᵢ (sameSignZerothSqR Γ γ Rᵢ t)
    ((Real.pi * Rᵢ + 2 * Γ * γ * t) ^ 2 * Real.sin Φ +
      Real.pi * Rᵢ * (γ * Real.pi * Rᵢ + Γ * t) +
      (Real.pi * Rᵢ + 2 * Γ * γ * t) ^ 2 * Real.cos Φ) := by rfl

@[simp] theorem sameSignFsPrinted_apply (Γ γ Rᵢ θᵢ t : ℝ) : sameSignFsPrinted Γ γ Rᵢ θᵢ t =
    let Φ := sameSignPhasePhi γ Rᵢ θᵢ (sameSignZerothSqR Γ γ Rᵢ t)
    ((Real.pi * Rᵢ + 2 * Γ * γ * t) ^ 2 * Real.sin Φ +
      Real.pi * Rᵢ * (γ * Real.pi * Rᵢ + Γ * t) +
      (Real.pi * Rᵢ + 2 * Γ * γ * t) ^ 2 * Real.cos Φ) := by rfl

/-- Printed closed-form angular correction from Eq. `\label{eq:thetaCorr_closed}`. -/
noncomputable def sameSignThetaCorrPrinted (Γ γ a b Rᵢ θᵢ t : ℝ) : ℝ :=
  (-2 * Γ * γ * b * (sameSignZerothSqR Γ γ Rᵢ t - Rᵢ) +
    a * sameSignFcPrinted Γ γ Rᵢ θᵢ t * Real.cos (2 * θᵢ) +
    a * sameSignFsPrinted Γ γ Rᵢ θᵢ t * Real.sin (2 * θᵢ)) /
    ((1 + 4 * γ ^ 2) * sameSignZerothSqR Γ γ Rᵢ t)

theorem sameSignThetaCorrPrinted_def : sameSignThetaCorrPrinted = fun Γ γ a b Rᵢ θᵢ t ↦
    (-2 * Γ * γ * b * (sameSignZerothSqR Γ γ Rᵢ t - Rᵢ) +
      a * sameSignFcPrinted Γ γ Rᵢ θᵢ t * Real.cos (2 * θᵢ) +
      a * sameSignFsPrinted Γ γ Rᵢ θᵢ t * Real.sin (2 * θᵢ)) /
      ((1 + 4 * γ ^ 2) * sameSignZerothSqR Γ γ Rᵢ t) := by rfl

@[simp] theorem sameSignThetaCorrPrinted_apply (Γ γ a b Rᵢ θᵢ t : ℝ) :
    sameSignThetaCorrPrinted Γ γ a b Rᵢ θᵢ t =
      (-2 * Γ * γ * b * (sameSignZerothSqR Γ γ Rᵢ t - Rᵢ) +
        a * sameSignFcPrinted Γ γ Rᵢ θᵢ t * Real.cos (2 * θᵢ) +
        a * sameSignFsPrinted Γ γ Rᵢ θᵢ t * Real.sin (2 * θᵢ)) /
        ((1 + 4 * γ ^ 2) * sameSignZerothSqR Γ γ Rᵢ t) := by rfl

/-- Counterexample at `t = 0, θᵢ = 0` on `ρ = e^{-π}`: `sameSignThetaCorrPrinted` is nonzero for
every `γ > 0` and `Rᵢ > 0`, whereas `sameSignThetaCorrIntegral` vanishes at `t = 0`. -/
theorem sameSignThetaCorrPrinted_zero_ne_zero_on_exp_neg_pi
    (Γ : ℝ) {γ Rᵢ : ℝ} (hγ : 0 < γ) (hRᵢ : 0 < Rᵢ) :
    sameSignThetaCorrPrinted Γ γ (torusCoeffA (Real.exp (-Real.pi)))
      (torusCoeffB (Real.exp (-Real.pi))) Rᵢ 0 0 ≠ 0 := by
  have ha : torusCoeffA (Real.exp (-Real.pi)) < 0 := torusCoeffA_exp_neg_pi_neg
  have hden : (1 : ℝ) + 4 * γ ^ 2 ≠ 0 := by positivity
  have hval : sameSignThetaCorrPrinted Γ γ (torusCoeffA (Real.exp (-Real.pi)))
      (torusCoeffB (Real.exp (-Real.pi))) Rᵢ 0 0 =
      torusCoeffA (Real.exp (-Real.pi)) * (1 + 3 * γ) * Real.pi ^ 2 * Rᵢ /
        (1 + 4 * γ ^ 2) := by
    simp only [sameSignThetaCorrPrinted_apply, sameSignFcPrinted_apply, sameSignFsPrinted_apply,
      sameSignZerothSqR_zero, sameSignPhasePhi_self, mul_zero, add_zero, sub_self, Real.cos_zero,
      Real.sin_zero, mul_one]
    field_simp [hRᵢ.ne', hden]; ring
  rw [hval]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ha.ne (by positivity)) (pow_ne_zero 2 Real.pi_ne_zero))
      hRᵢ.ne') hden

private lemma hasDerivAt_sameSignThetaCorrPrinted_zero (Γ γ a b Rᵢ : ℝ)
    (hγ : γ ≠ 0) (hRᵢ : 0 < Rᵢ) :
    HasDerivAt (sameSignThetaCorrPrinted Γ γ a b Rᵢ 0)
      ((-4 * Γ ^ 2 * γ ^ 2 * b / Real.pi -
        Real.pi * Γ * a * Rᵢ * (1 - 2 * γ + 6 * γ ^ 2)) /
        ((1 + 4 * γ ^ 2) * Rᵢ)) 0 := by
  have hR₀' := hasDerivAt_sameSignZerothSqR Γ γ Rᵢ 0
  have hΦ₀' : HasDerivAt (fun s ↦ sameSignPhasePhi γ Rᵢ 0 (sameSignZerothSqR Γ γ Rᵢ s))
      (2 * Γ / (Real.pi * Rᵢ)) 0 := by
    refine ((hasDerivAt_sameSignPhasePhi (θᵢ := 0) hγ hRᵢ.ne'
      (by rw [sameSignZerothSqR_zero]; exact hRᵢ.ne')).comp 0 hR₀').congr_deriv ?_
    simp only [sameSignZerothSqR_zero]; field_simp [hγ, hRᵢ.ne', Real.pi_ne_zero]
  have hsq := ((hasDerivAt_const (0 : ℝ) (Real.pi * Rᵢ)).add
    ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Γ * γ))).pow 2
  have hFc : HasDerivAt (sameSignFcPrinted Γ γ Rᵢ 0) ((4 * γ - 1) * Real.pi * Γ * Rᵢ) 0 := by
    rw [sameSignFcPrinted_def]
    refine (((hsq.mul ((Real.hasDerivAt_cos _).comp 0 hΦ₀')).add
      (((hasDerivAt_const (0 : ℝ) (3 * γ * Real.pi * Rᵢ)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul Γ)).const_mul (Real.pi * Rᵢ))).sub
      (hsq.mul ((Real.hasDerivAt_sin _).comp 0 hΦ₀'))).congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply, id_eq, Function.comp_def, sameSignZerothSqR_zero,
      sameSignPhasePhi_self, mul_zero, add_zero, Real.cos_zero, Real.sin_zero]
    field_simp [hRᵢ.ne', Real.pi_ne_zero]; ring
  have hnum : HasDerivAt
      (fun s ↦ -2 * Γ * γ * b * (sameSignZerothSqR Γ γ Rᵢ s - Rᵢ) +
        a * sameSignFcPrinted Γ γ Rᵢ 0 s * Real.cos (2 * 0) +
        a * sameSignFsPrinted Γ γ Rᵢ 0 s * Real.sin (2 * 0))
      (-2 * Γ * γ * b * (2 * Γ * γ / Real.pi) + a * ((4 * γ - 1) * Real.pi * Γ * Rᵢ)) 0 := by
    have hfn : (fun s ↦ -2 * Γ * γ * b * (sameSignZerothSqR Γ γ Rᵢ s - Rᵢ) +
        a * sameSignFcPrinted Γ γ Rᵢ 0 s * Real.cos (2 * 0) +
        a * sameSignFsPrinted Γ γ Rᵢ 0 s * Real.sin (2 * 0)) =
        (fun s ↦ -2 * Γ * γ * b * (sameSignZerothSqR Γ γ Rᵢ s - Rᵢ) +
          a * sameSignFcPrinted Γ γ Rᵢ 0 s) := by ext s; simp
    rw [hfn]
    exact (((hR₀'.sub_const Rᵢ).const_mul (-2 * Γ * γ * b)).add
      (hFc.const_mul a)).congr_deriv (by ring)
  have hden_ne : (1 + 4 * γ ^ 2) * sameSignZerothSqR Γ γ Rᵢ 0 ≠ 0 := by
    rw [sameSignZerothSqR_zero]; exact mul_ne_zero (by positivity) hRᵢ.ne'
  rw [sameSignThetaCorrPrinted_def]
  refine (hnum.div (hR₀'.const_mul (1 + 4 * γ ^ 2)) hden_ne).congr_deriv ?_
  simp only [sameSignZerothSqR_zero, sameSignFcPrinted_apply, sameSignPhasePhi_self,
    mul_zero, add_zero, sub_self, Real.cos_zero, Real.sin_zero, mul_one]
  have hden1 : (1 : ℝ) + 4 * γ ^ 2 ≠ 0 := by positivity
  field_simp [hRᵢ.ne', Real.pi_ne_zero, hden1]; ring

/-- Exact characterization of when `sameSignThetaCorrPrinted Γ γ a b Rᵢ 0` matches the integrand
derivative at `t = 0`. -/
theorem hasDerivAt_sameSignThetaCorrPrinted_zero_iff (Γ γ a b Rᵢ : ℝ)
    (hγ : γ ≠ 0) (hRᵢ : 0 < Rᵢ) :
    HasDerivAt (sameSignThetaCorrPrinted Γ γ a b Rᵢ 0)
      (sameSignThetaCorrIntegrand Γ γ a b Rᵢ 0 0) 0 ↔
      Γ * (4 * Γ * γ ^ 2 * b + Real.pi ^ 2 * a * Rᵢ * (1 - 2 * γ + 6 * γ ^ 2) -
        2 * Real.pi * (1 + 4 * γ ^ 2) * Rᵢ * (a + b)) = 0 := by
  have hd := hasDerivAt_sameSignThetaCorrPrinted_zero Γ γ a b Rᵢ hγ hRᵢ
  have hint : sameSignThetaCorrIntegrand Γ γ a b Rᵢ 0 0 = -2 * Γ * (a + b) := by
    simp only [sameSignThetaCorrIntegrand_apply, sameSignPerturbSqR_zero, sameSignZerothSqR_zero,
      sameSignZerothTheta_zero, sub_self, mul_zero, zero_sub, Real.cos_zero, Real.sin_zero, mul_one]
    ring
  rw [hint]
  have hden1 : (1 : ℝ) + 4 * γ ^ 2 ≠ 0 := by positivity
  constructor
  · intro h; have heq := hd.unique h
    field_simp [hRᵢ.ne', Real.pi_ne_zero, hden1] at heq; linear_combination -heq
  · intro h; refine hd.congr_deriv ?_
    field_simp [hRᵢ.ne', Real.pi_ne_zero, hden1]; linear_combination -h

/-- Counterexample on `ρ = e^{-π}`: `sameSignThetaCorrPrinted` does not have derivative equal to
`sameSignThetaCorrIntegrand` at `t = 0` off the accidental crossing curve
`4 Γ γ² b + π² a Rᵢ (1 - 2γ + 6γ²) = 2π (1 + 4γ²) Rᵢ (a + b)`. -/
theorem not_hasDerivAt_sameSignThetaCorrPrinted_on_exp_neg_pi
    {Γ γ Rᵢ : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ) (hRᵢ : 0 < Rᵢ)
    (hne : 4 * Γ * γ ^ 2 * torusCoeffB (Real.exp (-Real.pi)) +
      Real.pi ^ 2 * torusCoeffA (Real.exp (-Real.pi)) * Rᵢ * (1 - 2 * γ + 6 * γ ^ 2) ≠
      2 * Real.pi * (1 + 4 * γ ^ 2) * Rᵢ *
        (torusCoeffA (Real.exp (-Real.pi)) + torusCoeffB (Real.exp (-Real.pi)))) :
    ¬ HasDerivAt
      (sameSignThetaCorrPrinted Γ γ (torusCoeffA (Real.exp (-Real.pi)))
        (torusCoeffB (Real.exp (-Real.pi))) Rᵢ 0)
      (sameSignThetaCorrIntegrand Γ γ (torusCoeffA (Real.exp (-Real.pi)))
        (torusCoeffB (Real.exp (-Real.pi))) Rᵢ 0 0)
      0 := by
  rw [hasDerivAt_sameSignThetaCorrPrinted_zero_iff Γ γ (torusCoeffA (Real.exp (-Real.pi)))
    (torusCoeffB (Real.exp (-Real.pi))) Rᵢ hγ.ne' hRᵢ, mul_eq_zero, sub_eq_zero]
  push Not
  exact ⟨hΓ.ne', hne⟩

/-- Unconditional derivative counterexample on `ρ = e^{-π}` across the open parameter region
`0 < Γ ≤ 2 π Rᵢ`, `γ > 0`, `Rᵢ > 0`. -/
theorem not_hasDerivAt_sameSignThetaCorrPrinted_on_exp_neg_pi_of_le
    {Γ γ Rᵢ : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ) (hRᵢ : 0 < Rᵢ)
    (hΓ_le : Γ ≤ 2 * Real.pi * Rᵢ) :
    ¬ HasDerivAt
      (sameSignThetaCorrPrinted Γ γ (torusCoeffA (Real.exp (-Real.pi)))
        (torusCoeffB (Real.exp (-Real.pi))) Rᵢ 0)
      (sameSignThetaCorrIntegrand Γ γ (torusCoeffA (Real.exp (-Real.pi)))
        (torusCoeffB (Real.exp (-Real.pi))) Rᵢ 0 0)
      0 := by
  refine not_hasDerivAt_sameSignThetaCorrPrinted_on_exp_neg_pi hΓ hγ hRᵢ ?_
  set a := torusCoeffA (Real.exp (-Real.pi))
  set b := torusCoeffB (Real.exp (-Real.pi))
  have ha : a < 0 := torusCoeffA_exp_neg_pi_neg
  have hb : 0 < b := torusCoeffB_exp_neg_pi_pos
  have hpi : 3 < Real.pi := by
    have h := Real.sin_lt (by positivity : 0 < Real.pi / 6); rw [Real.sin_pi_div_six] at h; linarith
  have ha_term : 0 < a * (2 * (1 + 4 * γ ^ 2) - Real.pi * (1 - 2 * γ + 6 * γ ^ 2)) :=
    mul_pos_of_neg_of_neg ha (by nlinarith [sq_nonneg ((6 * Real.pi - 8) * γ - Real.pi)])
  have hb_term : 4 * Γ * γ ^ 2 * b < 2 * Real.pi * Rᵢ * (1 + 4 * γ ^ 2) * b :=
    mul_lt_mul_of_pos_right (by nlinarith [sq_nonneg γ, Real.pi_pos]) hb
  have hid : 2 * Real.pi * (1 + 4 * γ ^ 2) * Rᵢ * (a + b) -
      (4 * Γ * γ ^ 2 * b + Real.pi ^ 2 * a * Rᵢ * (1 - 2 * γ + 6 * γ ^ 2)) =
      Real.pi * Rᵢ * (a * (2 * (1 + 4 * γ ^ 2) - Real.pi * (1 - 2 * γ + 6 * γ ^ 2))) +
        (2 * Real.pi * Rᵢ * (1 + 4 * γ ^ 2) * b - 4 * Γ * γ ^ 2 * b) := by ring
  exact (show 4 * Γ * γ ^ 2 * b + Real.pi ^ 2 * a * Rᵢ * (1 - 2 * γ + 6 * γ ^ 2) <
    2 * Real.pi * (1 + 4 * γ ^ 2) * Rᵢ * (a + b) by nlinarith [Real.pi_pos]).ne

/-- Non-vacuity witness on `ρ = e^{-π}` at `(Γ, γ, Rᵢ, θᵢ) = (1, 1, 1, 0)` jointly inhabiting
the positivity hypotheses, the repaired FTC angular identity, and both counterexamples to
`\label{eq:thetaCorr_closed}`. -/
theorem sameSignPerturbative_exp_neg_pi_witness :
    let a := torusCoeffA (Real.exp (-Real.pi))
    let b := torusCoeffB (Real.exp (-Real.pi))
    a < 0 ∧ 0 < b ∧ 0 < sameSignZerothSqR 1 1 1 1 ∧
      sameSignThetaCorrIntegral 1 1 a b 1 0 1 = sameSignThetaCorrRepaired 1 1 a b 1 0 1 ∧
      sameSignThetaCorrPrinted 1 1 a b 1 0 0 ≠ 0 ∧
      ¬ HasDerivAt (sameSignThetaCorrPrinted 1 1 a b 1 0)
        (sameSignThetaCorrIntegrand 1 1 a b 1 0 0) 0 :=
  ⟨torusCoeffA_exp_neg_pi_neg, torusCoeffB_exp_neg_pi_pos,
    sameSignZerothSqR_pos zero_lt_one zero_lt_one zero_lt_one zero_le_one,
    sameSignThetaCorrIntegral_eq_repaired zero_lt_one zero_lt_one zero_lt_one zero_le_one,
    sameSignThetaCorrPrinted_zero_ne_zero_on_exp_neg_pi 1 zero_lt_one zero_lt_one,
    not_hasDerivAt_sameSignThetaCorrPrinted_on_exp_neg_pi_of_le zero_lt_one zero_lt_one
      zero_lt_one (by nlinarith [Real.two_le_pi])⟩

end

end Papers.arxiv_2604_23857
