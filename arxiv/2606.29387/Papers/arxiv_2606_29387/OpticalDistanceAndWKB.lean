module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "Dipole
   Diffusion Error in Thin Geometry: Optical Thickness Laws for Grid-Free Subsurface
   Scattering", arXiv:2606.29387 (v1), https://arxiv.org/abs/2606.29387v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_29387.Medium
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Optical Distance, WKB Eikonal/Transport Expansion, and Born Inverse Sensitivity

Formalizes Section 3.1 (`\label{sec:optical}`, lines 557–640) and Section 8 (`\label{sec:inverse}`,
lines 1010–1075) of Alpay and Basaran (`arXiv:2606.29387v1`).

## Main declarations

- `slabSurvivalWeight` and `ScatteringMedium.slabSurvival`: boundary-value survival weight
  $u(z) = \cosh(\kappa z) / \cosh(\kappa T)$ solving $u'' - c\,u = 0$ with $u'(0) = 0$ and
  $u(T) = 1$, together with the front-face identity $u(0) = \mathrm{sech}\tau$
  (`\eqref{eq:sech}`) and single-crossing / round-trip exponential decay rates $e^{-\tau}$ and
  $e^{-2\tau}$.
- `slabAgmonDistance`: 1D Agmon optical distance $\tau_\star(z) = \int_z^T \sqrt{c(s)}\,ds$
  (`\eqref{eq:agmon}`), reducing to $\kappa (T - z)$ for homogeneous $c \equiv \kappa^2$ and
  solving the 1D eikonal equation $(S'(z))^2 = c(z)$ with $S(T) = 0$.
- `laplacian_sub_mul_wkb` and `laplacian_sub_mul_wkb_of_eikonal_transport`: exact 3D WKB expansion
  of $(\Delta - c(x))(A(x) e^{-S(x)})$ and residual collapse to $e^{-S(x)} \Delta A(x)$ under
  the eikonal equation $\|\nabla S(x)\|^2 = c(x)$ (`\eqref{eq:eikonal}`) and transport equation
  $2\langle \nabla S(x), \nabla A(x)\rangle + A(x)\Delta S(x) = 0$.
- `bornKernelIntegrand`, `bornKernelIntegrand_bound`, `bornKernelIntegrand_singlePass_bound`,
  `maxRecoverableDepth`, and `signal_gt_noise_iff_depth_lt`: Frechet/Born sensitivity integrand
  $-G(x)\,\phi(x)\,\delta c(x)$ (`\eqref{eq:born}`), exponential attenuation bounds, and maximum
  recoverable inclusion depth $\delta_{\max} = \kappa^{-1} \ln(S_0 / \eta)$.

## Source correspondence

- `main.tex`, Section 3.1 (`\label{sec:optical}`, lines 557–640,
  Equations `\eqref{eq:sech}`, `\eqref{eq:agmon}`, `\eqref{eq:eikonal}`) and Section 8
  (`\label{sec:inverse}`, lines 1010–1075, Equation `\eqref{eq:born}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_29387

open Asymptotics Filter Gradient InnerProductSpace Laplacian MeasureTheory Set Topology

/-! ### Homogeneous slab survival boundary-value problem (`\eqref{eq:sech}`) -/

/-- Survival probability weight $u(z) = \cosh(\kappa z) / \cosh(\kappa T)$ of a killed Brownian
path started at depth $z$ in a homogeneous slab $[0, T]$ with reflecting front face $z = 0$ and
absorbing far face $z = T$. -/
def slabSurvivalWeight (κ T z : ℝ) : ℝ :=
  Real.cosh (κ * z) / Real.cosh (κ * T)

theorem slabSurvivalWeight_def (κ T z : ℝ) :
    slabSurvivalWeight κ T z = Real.cosh (κ * z) / Real.cosh (κ * T) := rfl

namespace ScatteringMedium

/-- Survival probability weight $u(z) = \cosh(\kappa z) / \cosh(\kappa T)$ for a homogeneous
scattering medium with transport coefficient $\kappa = m.\mathrm{transportCoeff}$. -/
def slabSurvival (m : ScatteringMedium) (T z : ℝ) : ℝ :=
  slabSurvivalWeight m.transportCoeff T z

theorem slabSurvival_def (m : ScatteringMedium) (T z : ℝ) :
    m.slabSurvival T z = slabSurvivalWeight m.transportCoeff T z := rfl

theorem slabSurvival_eq (m : ScatteringMedium) (T z : ℝ) :
    m.slabSurvival T z = Real.cosh (m.transportCoeff * z) / Real.cosh (m.transportCoeff * T) := rfl

end ScatteringMedium

/-- First derivative of the slab survival weight:
$u'(z) = \kappa \sinh(\kappa z) / \cosh(\kappa T)$. -/
theorem hasDerivAt_slabSurvivalWeight (κ T z : ℝ) :
    HasDerivAt (slabSurvivalWeight κ T) (κ * Real.sinh (κ * z) / Real.cosh (κ * T)) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ κ * x) κ z := by
    simpa using (hasDerivAt_id z).const_mul κ
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.cosh (κ * x)) (Real.sinh (κ * z) * κ) z :=
    (Real.hasDerivAt_cosh (κ * z)).comp z h1
  have h3 := h2.div_const (Real.cosh (κ * T))
  convert h3 using 1
  · ext y
    rfl
  · ring

theorem deriv_slabSurvivalWeight (κ T z : ℝ) :
    deriv (slabSurvivalWeight κ T) z = κ * Real.sinh (κ * z) / Real.cosh (κ * T) :=
  (hasDerivAt_slabSurvivalWeight κ T z).deriv

/-- Second derivative of the slab survival weight:
$u''(z) = \kappa^2 u(z)$. -/
theorem hasDerivAt_deriv_slabSurvivalWeight (κ T z : ℝ) :
    HasDerivAt (deriv (slabSurvivalWeight κ T)) (κ ^ 2 * slabSurvivalWeight κ T z) z := by
  have hfn : deriv (slabSurvivalWeight κ T) =
      fun y : ℝ ↦ κ * Real.sinh (κ * y) / Real.cosh (κ * T) := by
    ext y
    exact deriv_slabSurvivalWeight κ T y
  rw [hfn]
  have h1 : HasDerivAt (fun x : ℝ ↦ κ * x) κ z := by
    simpa using (hasDerivAt_id z).const_mul κ
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.sinh (κ * x)) (Real.cosh (κ * z) * κ) z :=
    (Real.hasDerivAt_sinh (κ * z)).comp z h1
  have h3 := (h2.const_mul κ).div_const (Real.cosh (κ * T))
  convert h3 using 1
  rw [slabSurvivalWeight_def]
  ring

/-- The slab survival weight solves the homogeneous screened-Poisson ODE
$u''(z) - \kappa^2 u(z) = 0$ for all $z \in \mathbb{R}$. -/
theorem deriv_deriv_slabSurvivalWeight_sub (κ T z : ℝ) :
    deriv (deriv (slabSurvivalWeight κ T)) z - κ ^ 2 * slabSurvivalWeight κ T z = 0 := by
  rw [(hasDerivAt_deriv_slabSurvivalWeight κ T z).deriv, sub_self]

/-- Reflecting front-surface Neumann boundary condition $u'(0) = 0$. -/
@[simp]
theorem deriv_slabSurvivalWeight_zero (κ T : ℝ) :
    deriv (slabSurvivalWeight κ T) 0 = 0 := by
  rw [deriv_slabSurvivalWeight]
  simp

/-- Absorbing far-face Dirichlet boundary condition $u(T) = 1$. -/
@[simp]
theorem slabSurvivalWeight_self (κ T : ℝ) :
    slabSurvivalWeight κ T T = 1 := by
  rw [slabSurvivalWeight_def, div_self (Real.cosh_pos (κ * T)).ne']

namespace ScatteringMedium

/-- The medium survival function solves $u''(z) - c\,u(z) = 0$ with
$c = m.\mathrm{screeningConst}$. -/
theorem deriv_deriv_slabSurvival_sub (m : ScatteringMedium) (T z : ℝ) :
    deriv (deriv (m.slabSurvival T)) z - m.screeningConst * m.slabSurvival T z = 0 := by
  have hfn : m.slabSurvival T = slabSurvivalWeight m.transportCoeff T := rfl
  rw [hfn, ← m.transportCoeff_sq]
  exact deriv_deriv_slabSurvivalWeight_sub m.transportCoeff T z

/-- Reflecting front-surface condition $u'(0) = 0$ for a scattering medium. -/
@[simp]
theorem deriv_slabSurvival_zero (m : ScatteringMedium) (T : ℝ) :
    deriv (m.slabSurvival T) 0 = 0 :=
  deriv_slabSurvivalWeight_zero m.transportCoeff T

/-- Absorbing far-face condition $u(T) = 1$ for a scattering medium. -/
@[simp]
theorem slabSurvival_self (m : ScatteringMedium) (T : ℝ) :
    m.slabSurvival T T = 1 :=
  slabSurvivalWeight_self m.transportCoeff T

end ScatteringMedium

/-- Front-surface survival probability $u(0) = \mathrm{sech}(\kappa T) = 1 / \cosh(\kappa T)$
(`\eqref{eq:sech}`). -/
@[simp]
theorem slabSurvivalWeight_zero (κ T : ℝ) :
    slabSurvivalWeight κ T 0 = 1 / Real.cosh (κ * T) := by
  rw [slabSurvivalWeight_def, mul_zero, Real.cosh_zero]

theorem slabSurvivalWeight_zero_pos (κ T : ℝ) :
    0 < slabSurvivalWeight κ T 0 := by
  rw [slabSurvivalWeight_zero]
  exact one_div_pos.mpr (Real.cosh_pos (κ * T))

theorem slabSurvivalWeight_zero_le_one (κ T : ℝ) :
    slabSurvivalWeight κ T 0 ≤ 1 := by
  rw [slabSurvivalWeight_zero]
  exact div_le_one_of_le₀ (Real.one_le_cosh (κ * T)) (Real.cosh_pos (κ * T)).le

/-- Front-surface survival probability in terms of optical thickness $\tau = T / \ell_d$
(`\eqref{eq:sech}`). -/
theorem ScatteringMedium.slabSurvival_zero (m : ScatteringMedium) (T : ℝ) :
    m.slabSurvival T 0 = 1 / Real.cosh (T / m.diffusionLength) := by
  rw [ScatteringMedium.slabSurvival_def, slabSurvivalWeight_zero,
    ScatteringMedium.diffusionLength_def]
  congr 1
  field_simp

/-- Exact hyperbolic identity $1 / \cosh \tau = 2 e^{-\tau} / (1 + e^{-2\tau})$. -/
private lemma one_div_cosh_eq (τ : ℝ) :
    1 / Real.cosh τ = 2 * Real.exp (-τ) / (1 + Real.exp (-2 * τ)) := by
  rw [Real.cosh_eq]
  have hexp1 : Real.exp (-τ) * Real.exp τ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp2 : Real.exp (-τ) * Real.exp (-τ) = Real.exp (-2 * τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpos1 : 0 < Real.exp τ + Real.exp (-τ) := by positivity
  have hpos2 : 0 < 1 + Real.exp (-2 * τ) := by positivity
  rw [one_div_div, div_eq_div_iff hpos1.ne' hpos2.ne']
  calc
    2 * (1 + Real.exp (-2 * τ))
      = 2 * (Real.exp (-τ) * Real.exp τ) + 2 * (Real.exp (-τ) * Real.exp (-τ)) := by
          rw [hexp1, hexp2]
          ring
    _ = 2 * Real.exp (-τ) * (Real.exp τ + Real.exp (-τ)) := by ring

/-- Single-crossing lower bound $e^{-\tau} \le \mathrm{sech} \tau$ for $\tau \ge 0$. -/
theorem exp_neg_le_slabSurvivalWeight_zero {κ T : ℝ} (hτ : 0 ≤ κ * T) :
    Real.exp (-(κ * T)) ≤ slabSurvivalWeight κ T 0 := by
  rw [slabSurvivalWeight_zero, one_div_cosh_eq]
  have hden_pos : 0 < 1 + Real.exp (-2 * (κ * T)) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hexp_le : Real.exp (-2 * (κ * T)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [Real.exp_pos (-(κ * T))]

/-- Single-crossing upper bound $\mathrm{sech} \tau \le 2 e^{-\tau}$. -/
theorem slabSurvivalWeight_zero_le_two_mul_exp_neg (κ T : ℝ) :
    slabSurvivalWeight κ T 0 ≤ 2 * Real.exp (-(κ * T)) := by
  rw [slabSurvivalWeight_zero, one_div_cosh_eq]
  have hden_ge : 1 ≤ 1 + Real.exp (-2 * (κ * T)) := by
    linarith [Real.exp_pos (-2 * (κ * T))]
  exact div_le_self (by positivity) hden_ge

/-- Exact residual bound $|u(0) - 2 e^{-\tau}| \le 2 e^{-3\tau}$ for all $\tau = \kappa T$. -/
theorem abs_slabSurvivalWeight_zero_sub_le (κ T : ℝ) :
    |slabSurvivalWeight κ T 0 - 2 * Real.exp (-(κ * T))| ≤ 2 * Real.exp (-3 * (κ * T)) := by
  set τ := κ * T
  rw [slabSurvivalWeight_zero, one_div_cosh_eq]
  have hden_pos : 0 < 1 + Real.exp (-2 * τ) := by positivity
  have hden_ge : 1 ≤ 1 + Real.exp (-2 * τ) := by linarith [Real.exp_pos (-2 * τ)]
  have hexp3 : Real.exp (-τ) * Real.exp (-2 * τ) = Real.exp (-3 * τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hdiff : 2 * Real.exp (-τ) / (1 + Real.exp (-2 * τ)) - 2 * Real.exp (-τ) =
      -(2 * Real.exp (-3 * τ) / (1 + Real.exp (-2 * τ))) := by
    have hne : 1 + Real.exp (-2 * τ) ≠ 0 := hden_pos.ne'
    calc
      2 * Real.exp (-τ) / (1 + Real.exp (-2 * τ)) - 2 * Real.exp (-τ)
        = (2 * Real.exp (-τ) - 2 * Real.exp (-τ) * (1 + Real.exp (-2 * τ))) /
            (1 + Real.exp (-2 * τ)) := by field_simp
      _ = -(2 * (Real.exp (-τ) * Real.exp (-2 * τ))) / (1 + Real.exp (-2 * τ)) := by ring
      _ = -(2 * Real.exp (-3 * τ) / (1 + Real.exp (-2 * τ))) := by rw [hexp3]; ring
  rw [hdiff, abs_neg, abs_of_pos (div_pos (by positivity) hden_pos)]
  exact div_le_self (by positivity) hden_ge

/-- Thick-slab single-crossing asymptotic $u(0) - 2 e^{-\tau} = \mathcal{O}(e^{-3\tau})$ as
$T \to \infty$. -/
theorem slabSurvivalWeight_zero_sub_isBigO (κ : ℝ) :
    (fun T ↦ slabSurvivalWeight κ T 0 - 2 * Real.exp (-(κ * T))) =O[atTop]
      fun T ↦ Real.exp (-3 * (κ * T)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards with T
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact abs_slabSurvivalWeight_zero_sub_le κ T

/-- Round-trip residual bound $|u(0)^2 - 4 e^{-2\tau}| \le 8 e^{-4\tau}$ for all
$\tau = \kappa T$. -/
theorem abs_slabSurvivalWeight_zero_sq_sub_le (κ T : ℝ) :
    |slabSurvivalWeight κ T 0 ^ 2 - 4 * Real.exp (-2 * (κ * T))| ≤
      8 * Real.exp (-4 * (κ * T)) := by
  set τ := κ * T
  have hsq_exp : 4 * Real.exp (-2 * τ) = (2 * Real.exp (-τ)) ^ 2 := by
    have h1 : Real.exp (-2 * τ) = Real.exp (-τ) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [h1]
    ring
  rw [hsq_exp, sq_sub_sq, abs_mul]
  have h1 : |slabSurvivalWeight κ T 0 - 2 * Real.exp (-τ)| ≤ 2 * Real.exp (-3 * τ) :=
    abs_slabSurvivalWeight_zero_sub_le κ T
  have h2 : |slabSurvivalWeight κ T 0 + 2 * Real.exp (-τ)| ≤ 4 * Real.exp (-τ) := by
    have hpos : 0 < slabSurvivalWeight κ T 0 + 2 * Real.exp (-τ) :=
      add_pos (slabSurvivalWeight_zero_pos κ T) (by positivity)
    rw [abs_of_pos hpos]
    linarith [slabSurvivalWeight_zero_le_two_mul_exp_neg κ T]
  have hexp4 : Real.exp (-τ) * Real.exp (-3 * τ) = Real.exp (-4 * τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    |slabSurvivalWeight κ T 0 + 2 * Real.exp (-τ)| *
        |slabSurvivalWeight κ T 0 - 2 * Real.exp (-τ)|
      ≤ (4 * Real.exp (-τ)) * (2 * Real.exp (-3 * τ)) :=
        mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
    _ = 8 * (Real.exp (-τ) * Real.exp (-3 * τ)) := by ring
    _ = 8 * Real.exp (-4 * τ) := by rw [hexp4]

/-- Thick-slab round-trip asymptotic $u(0)^2 - 4 e^{-2\tau} = \mathcal{O}(e^{-4\tau})$ as
$T \to \infty$, matching the round-trip reflectance-error rate $e^{-2\tau}$. -/
theorem slabSurvivalWeight_zero_sq_sub_isBigO (κ : ℝ) :
    (fun T ↦ slabSurvivalWeight κ T 0 ^ 2 - 4 * Real.exp (-2 * (κ * T))) =O[atTop]
      fun T ↦ Real.exp (-4 * (κ * T)) := by
  refine IsBigO.of_bound 8 ?_
  filter_upwards with T
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact abs_slabSurvivalWeight_zero_sq_sub_le κ T

/-- Thick-slab single-crossing asymptotic for a scattering medium:
$u(0) - 2 e^{-\kappa T} = \mathcal{O}(e^{-3\kappa T})$ as $T \to \infty$. -/
theorem ScatteringMedium.slabSurvival_zero_sub_isBigO (m : ScatteringMedium) :
    (fun T ↦ m.slabSurvival T 0 - 2 * Real.exp (-(m.transportCoeff * T))) =O[atTop]
      fun T ↦ Real.exp (-3 * (m.transportCoeff * T)) :=
  slabSurvivalWeight_zero_sub_isBigO m.transportCoeff

/-- Thick-slab round-trip asymptotic for a scattering medium:
$u(0)^2 - 4 e^{-2\kappa T} = \mathcal{O}(e^{-4\kappa T})$ as $T \to \infty$. -/
theorem ScatteringMedium.slabSurvival_zero_sq_sub_isBigO (m : ScatteringMedium) :
    (fun T ↦ m.slabSurvival T 0 ^ 2 - 4 * Real.exp (-2 * (m.transportCoeff * T))) =O[atTop]
      fun T ↦ Real.exp (-4 * (m.transportCoeff * T)) :=
  slabSurvivalWeight_zero_sq_sub_isBigO m.transportCoeff

/-! ### 1D Agmon optical distance (`\eqref{eq:agmon}`) -/

/-- 1D Agmon optical distance $\tau_\star(z) = \int_z^T \sqrt{c(s)}\,ds$ from depth $z$ to the
far boundary $T$ in a depth-varying medium with screening profile $c$ (`\eqref{eq:agmon}`). -/
def slabAgmonDistance (c : ℝ → ℝ) (z T : ℝ) : ℝ :=
  ∫ s in z..T, Real.sqrt (c s)

theorem slabAgmonDistance_def (c : ℝ → ℝ) (z T : ℝ) :
    slabAgmonDistance c z T = ∫ s in z..T, Real.sqrt (c s) := rfl

/-- Zero optical distance at the far boundary $z = T$: $S(T) = 0$ (`\eqref{eq:eikonal}`). -/
@[simp]
theorem slabAgmonDistance_self (c : ℝ → ℝ) (T : ℝ) :
    slabAgmonDistance c T T = 0 := by
  simp [slabAgmonDistance_def]

/-- In a homogeneous medium $c(s) \equiv \kappa^2$ ($\kappa \ge 0$), the 1D Agmon distance reduces
to $\kappa (T - z)$. -/
theorem slabAgmonDistance_const {κ : ℝ} (hκ : 0 ≤ κ) (z T : ℝ) :
    slabAgmonDistance (fun _ ↦ κ ^ 2) z T = κ * (T - z) := by
  rw [slabAgmonDistance_def]
  simp only [Real.sqrt_sq hκ, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- At $z = 0$ in a homogeneous medium $c(s) \equiv \kappa^2$ ($\kappa \ge 0$), the Agmon distance
recovers the homogeneous slab optical thickness $\tau = \kappa T$. -/
theorem slabAgmonDistance_const_zero {κ : ℝ} (hκ : 0 ≤ κ) (T : ℝ) :
    slabAgmonDistance (fun _ ↦ κ ^ 2) 0 T = κ * T := by
  rw [slabAgmonDistance_const hκ, sub_zero]

/-- Derivative of the 1D Agmon optical distance with respect to depth $z$:
$S'(z) = -\sqrt{c(z)}$ for continuous $c$. -/
theorem hasDerivAt_slabAgmonDistance {c : ℝ → ℝ} (hc : Continuous c) (z T : ℝ) :
    HasDerivAt (fun x ↦ slabAgmonDistance c x T) (-Real.sqrt (c z)) z := by
  have hcont : Continuous (fun s ↦ Real.sqrt (c s)) := hc.sqrt
  have h1 : HasDerivAt (fun x ↦ ∫ s in T..x, Real.sqrt (c s)) (Real.sqrt (c z)) z :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable T z)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  convert h1.neg using 1
  ext x
  rw [slabAgmonDistance_def, intervalIntegral.integral_symm]
  rfl

theorem deriv_slabAgmonDistance {c : ℝ → ℝ} (hc : Continuous c) (z T : ℝ) :
    deriv (fun x ↦ slabAgmonDistance c x T) z = -Real.sqrt (c z) :=
  (hasDerivAt_slabAgmonDistance hc z T).deriv

/-- 1D eikonal equation $(S'(z))^2 = c(z)$ satisfied by the Agmon optical distance
$S(z) = \tau_\star(z)$ (`\eqref{eq:eikonal}`). -/
theorem deriv_slabAgmonDistance_sq {c : ℝ → ℝ} (hc : Continuous c) {z : ℝ} (hcz : 0 ≤ c z)
    (T : ℝ) :
    (deriv (fun x ↦ slabAgmonDistance c x T) z) ^ 2 = c z := by
  rw [deriv_slabAgmonDistance hc z T, neg_sq, Real.sq_sqrt hcz]

/-- Strict positivity of the Agmon optical distance $\tau_\star(z) > 0$ for $z < T$ when $c > 0$
is continuous. -/
theorem slabAgmonDistance_pos {c : ℝ → ℝ} (hc : Continuous c) (hc_pos : ∀ s, 0 < c s)
    {z T : ℝ} (hzT : z < T) :
    0 < slabAgmonDistance c z T := by
  rw [slabAgmonDistance_def]
  exact intervalIntegral.integral_pos hzT hc.sqrt.continuousOn
    (fun s _ ↦ (Real.sqrt_pos.mpr (hc_pos s)).le)
    ⟨z, Set.left_mem_Icc.mpr hzT.le, Real.sqrt_pos.mpr (hc_pos z)⟩

/-- Strict antitonicity of the remaining Agmon distance $z \mapsto \tau_\star(z)$ as $z$
approaches the far face $T$ when $c > 0$ is continuous. -/
theorem slabAgmonDistance_strictAnti_left {c : ℝ → ℝ} (hc : Continuous c) (hc_pos : ∀ s, 0 < c s)
    (T : ℝ) :
    StrictAnti (fun z ↦ slabAgmonDistance c z T) := by
  intro z₁ z₂ hz
  have hcont : Continuous (fun s ↦ Real.sqrt (c s)) := hc.sqrt
  have hsplit : slabAgmonDistance c z₁ T =
      slabAgmonDistance c z₁ z₂ + slabAgmonDistance c z₂ T := by
    rw [slabAgmonDistance_def, slabAgmonDistance_def, slabAgmonDistance_def,
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable z₁ z₂) (hcont.intervalIntegrable z₂ T)]
  linarith [slabAgmonDistance_pos hc hc_pos hz]

/-- Strict monotonicity of the Agmon optical distance $T \mapsto \tau_\star(z)$ in the far-face
depth $T$ when $c > 0$ is continuous. -/
theorem slabAgmonDistance_strictMono_right {c : ℝ → ℝ} (hc : Continuous c) (hc_pos : ∀ s, 0 < c s)
    (z : ℝ) :
    StrictMono (fun T ↦ slabAgmonDistance c z T) := by
  intro T₁ T₂ hT
  have hcont : Continuous (fun s ↦ Real.sqrt (c s)) := hc.sqrt
  have hsplit : slabAgmonDistance c z T₂ =
      slabAgmonDistance c z T₁ + slabAgmonDistance c T₁ T₂ := by
    rw [slabAgmonDistance_def, slabAgmonDistance_def, slabAgmonDistance_def,
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable z T₁) (hcont.intervalIntegrable T₁ T₂)]
  linarith [slabAgmonDistance_pos hc hc_pos hT]

/-! ### 3D WKB eikonal and transport expansion (`\eqref{eq:eikonal}`) -/

private lemma contDiffAt_exp_neg_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E → ℝ} {x : E} (hS : ContDiffAt ℝ 2 S x) :
    ContDiffAt ℝ 2 (fun y ↦ Real.exp (-S y)) x := by
  have hexp : ContDiff ℝ 2 (fun t : ℝ ↦ Real.exp (-t)) :=
    Real.contDiff_exp.comp contDiff_neg
  exact hexp.contDiffAt.comp x hS

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
  simpa using (hasDerivAt_neg t).exp

private lemma gradient_exp_neg_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {S : E → ℝ} {x : E} (hS : ContDiffAt ℝ 2 S x) :
    ∇ (fun y ↦ Real.exp (-S y)) x = (-Real.exp (-S x)) • ∇ S x := by
  have hS_diff : DifferentiableAt ℝ S x := hS.differentiableAt (by norm_num)
  have hS_fderiv : HasFDerivAt S (InnerProductSpace.toDual ℝ E (∇ S x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hS_diff.hasGradientAt
  have hcomp : HasFDerivAt (fun y ↦ Real.exp (-S y))
      (InnerProductSpace.toDual ℝ E ((-Real.exp (-S x)) • ∇ S x)) x := by
    simpa only [Function.comp_def, map_smul] using
      (hasDerivAt_exp_neg (S x)).comp_hasFDerivAt x hS_fderiv
  exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient

private lemma laplacian_exp_neg_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : E → ℝ} {x : E} (hS : ContDiffAt ℝ 2 S x) :
    Δ (fun y ↦ Real.exp (-S y)) x =
      Real.exp (-S x) * ‖∇ S x‖ ^ 2 - Real.exp (-S x) * Δ S x := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have hF : ContDiff ℝ 2 F := Real.contDiff_exp.comp contDiff_neg
  have hF_deriv1 : deriv F = fun t ↦ -Real.exp (-t) := by
    ext t
    exact (hasDerivAt_exp_neg t).deriv
  have hF_deriv2 : deriv (deriv F) (S x) = Real.exp (-S x) := by
    rw [hF_deriv1]
    have hd : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-S x)) (S x) := by
      convert (hasDerivAt_exp_neg (S x)).neg using 1
      ring
    exact hd.deriv
  have hcomp := hF.contDiffAt.laplacian_comp hS
  change Δ (F ∘ S) x = _
  rw [hcomp, hF_deriv2, hF_deriv1]
  ring

/-- Exact 3D WKB expansion of the screened-Poisson operator $(\Delta - c(x))$ applied to the
ansatz $u(x) = A(x) e^{-S(x)}$ for $C^2$ amplitude $A$ and phase $S$:
$$(\Delta - c(x))(A(x) e^{-S(x)}) = e^{-S(x)} \Big[ \big(\|\nabla S(x)\|^2 - c(x)\big) A(x)
  - \big(2 \langle \nabla S(x), \nabla A(x) \rangle + A(x) \Delta S(x)\big)
  + \Delta A(x) \Big].$$ -/
theorem laplacian_sub_mul_wkb (c A S : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (hA : ContDiffAt ℝ 2 A x) (hS : ContDiffAt ℝ 2 S x) :
    Δ (fun y ↦ A y * Real.exp (-S y)) x - c x * (A x * Real.exp (-S x)) =
      Real.exp (-S x) *
        ((‖∇ S x‖ ^ 2 - c x) * A x - (2 * ⟪∇ S x, ∇ A x⟫_ℝ + A x * Δ S x) + Δ A x) := by
  have hexp_c2 : ContDiffAt ℝ 2 (fun y ↦ Real.exp (-S y)) x := contDiffAt_exp_neg_comp hS
  rw [hA.laplacian_fun_mul hexp_c2, laplacian_exp_neg_comp hS, gradient_exp_neg_comp hS,
    inner_smul_right, real_inner_comm (∇ A x) (∇ S x)]
  ring

/-- When the phase $S$ solves the eikonal equation $\|\nabla S(x)\|^2 = c(x)$ (`\eqref{eq:eikonal}`)
and the amplitude $A$ solves the transport equation
$2 \langle \nabla S(x), \nabla A(x) \rangle + A(x) \Delta S(x) = 0$, the screened-Poisson WKB
residual collapses strictly to $(\Delta - c(x))(A(x) e^{-S(x)}) = e^{-S(x)} \Delta A(x)$. -/
theorem laplacian_sub_mul_wkb_of_eikonal_transport (c A S : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (hA : ContDiffAt ℝ 2 A x) (hS : ContDiffAt ℝ 2 S x)
    (heikonal : ‖∇ S x‖ ^ 2 = c x)
    (htransport : 2 * ⟪∇ S x, ∇ A x⟫_ℝ + A x * Δ S x = 0) :
    Δ (fun y ↦ A y * Real.exp (-S y)) x - c x * (A x * Real.exp (-S x)) =
      Real.exp (-S x) * Δ A x := by
  rw [laplacian_sub_mul_wkb c A S x hA hS, heikonal, htransport]
  ring

/-! ### Inverse problem Born sensitivity and resolution depth (`\eqref{eq:born}`) -/

/-- Frechet/Born sensitivity integrand $-G(x_d, x)\,\phi(x)\,\delta c(x)$ linearizing the
screened-Poisson measurement map with respect to a contrast perturbation $\delta c$
(`\eqref{eq:born}`). -/
def bornKernelIntegrand (G phi dc : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(G x * phi x * dc x)

theorem bornKernelIntegrand_def (G phi dc : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    bornKernelIntegrand G phi dc x = -(G x * phi x * dc x) := rfl

/-- Boundary-only two-way Born kernel bound: if $|G(x)| \le C_G e^{-\kappa \delta}$,
$|\phi(x)| \le C_\phi e^{-\kappa \delta}$, and $|\delta c(x)| \le M_{\delta c}$ on an inclusion
at depth $\delta$, then
$|G(x)\,\phi(x)\,\delta c(x)| \le C_G C_\phi M_{\delta c} e^{-2\kappa \delta}$. -/
theorem bornKernelIntegrand_bound {G phi dc : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {CG Cphi normDc κ δ : ℝ}
    (hG : |G x| ≤ CG * Real.exp (-κ * δ))
    (hphi : |phi x| ≤ Cphi * Real.exp (-κ * δ))
    (hdc : |dc x| ≤ normDc) :
    |bornKernelIntegrand G phi dc x| ≤ CG * Cphi * normDc * Real.exp (-2 * κ * δ) := by
  have hCG : 0 ≤ CG := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hG) (Real.exp_pos _)
  have hCphi : 0 ≤ Cphi := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hphi) (Real.exp_pos _)
  have hnormDc : 0 ≤ normDc := (abs_nonneg _).trans hdc
  rw [bornKernelIntegrand_def, abs_neg, abs_mul, abs_mul]
  have hexp2 : Real.exp (-κ * δ) * Real.exp (-κ * δ) = Real.exp (-2 * κ * δ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    |G x| * |phi x| * |dc x|
      ≤ (CG * Real.exp (-κ * δ)) * (Cphi * Real.exp (-κ * δ)) * normDc :=
        mul_le_mul (mul_le_mul hG hphi (abs_nonneg _) (by positivity)) hdc (abs_nonneg _)
          (by positivity)
    _ = CG * Cphi * normDc * (Real.exp (-κ * δ) * Real.exp (-κ * δ)) := by ring
    _ = CG * Cphi * normDc * Real.exp (-2 * κ * δ) := by rw [hexp2]

/-- Single-pass Born kernel bound: when the detector Green's function decays as
$|G(x)| \le C_G e^{-\kappa \delta}$ while the local fluence is bounded by $|\phi(x)| \le C_\phi$
and $|\delta c(x)| \le M_{\delta c}$, the Born sensitivity decays at the single-pass rate
$e^{-\kappa \delta}$ (line 1047). -/
theorem bornKernelIntegrand_singlePass_bound {G phi dc : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {CG Cphi normDc κ δ : ℝ}
    (hG : |G x| ≤ CG * Real.exp (-κ * δ))
    (hphi : |phi x| ≤ Cphi)
    (hdc : |dc x| ≤ normDc) :
    |bornKernelIntegrand G phi dc x| ≤ CG * Cphi * normDc * Real.exp (-κ * δ) := by
  have hCG : 0 ≤ CG := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hG) (Real.exp_pos _)
  have hCphi : 0 ≤ Cphi := (abs_nonneg _).trans hphi
  have hnormDc : 0 ≤ normDc := (abs_nonneg _).trans hdc
  rw [bornKernelIntegrand_def, abs_neg, abs_mul, abs_mul]
  calc
    |G x| * |phi x| * |dc x|
      ≤ (CG * Real.exp (-κ * δ)) * Cphi * normDc :=
        mul_le_mul (mul_le_mul hG hphi (abs_nonneg _) (by positivity)) hdc (abs_nonneg _)
          (by positivity)
    _ = CG * Cphi * normDc * Real.exp (-κ * δ) := by ring

/-- Maximum recoverable inclusion depth $\delta_{\max} = \kappa^{-1} \ln(S_0 / \eta)$ at which
the exponentially decaying Born signal $S_0 e^{-\kappa \delta}$ meets the measurement noise floor
$\eta$ (line 1050). -/
def maxRecoverableDepth (κ S₀ noiseFloor : ℝ) : ℝ :=
  (1 / κ) * Real.log (S₀ / noiseFloor)

theorem maxRecoverableDepth_def (κ S₀ noiseFloor : ℝ) :
    maxRecoverableDepth κ S₀ noiseFloor = (1 / κ) * Real.log (S₀ / noiseFloor) := rfl

/-- At the critical depth $\delta = \delta_{\max}$, the Born signal equals the noise floor:
$S_0 e^{-\kappa \delta_{\max}} = \eta$. -/
theorem signal_at_maxRecoverableDepth {κ S₀ noiseFloor : ℝ}
    (hκ : κ ≠ 0) (hS₀ : 0 < S₀) (hη : 0 < noiseFloor) :
    S₀ * Real.exp (-κ * maxRecoverableDepth κ S₀ noiseFloor) = noiseFloor := by
  rw [maxRecoverableDepth_def]
  have harg : -κ * ((1 / κ) * Real.log (S₀ / noiseFloor)) = -Real.log (S₀ / noiseFloor) := by
    field_simp
  rw [harg, Real.exp_neg, Real.exp_log (div_pos hS₀ hη)]
  field_simp

/-- Resolution criterion (line 1049): for $\kappa > 0$, $S_0 > 0$, and $\eta > 0$, the Born signal
$S_0 e^{-\kappa \delta}$ exceeds the noise floor $\eta$ if and only if
$\delta < \delta_{\max}$. -/
theorem signal_gt_noise_iff_depth_lt {κ S₀ noiseFloor δ : ℝ}
    (hκ : 0 < κ) (hS₀ : 0 < S₀) (hη : 0 < noiseFloor) :
    noiseFloor < S₀ * Real.exp (-κ * δ) ↔ δ < maxRecoverableDepth κ S₀ noiseFloor := by
  rw [maxRecoverableDepth_def, mul_comm S₀, ← div_lt_iff₀ hS₀,
    ← Real.log_lt_iff_lt_exp (div_pos hη hS₀), Real.log_div hη.ne' hS₀.ne',
    Real.log_div hS₀.ne' hη.ne', one_div, inv_mul_eq_div, lt_div_iff₀' hκ]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2606_29387

end
