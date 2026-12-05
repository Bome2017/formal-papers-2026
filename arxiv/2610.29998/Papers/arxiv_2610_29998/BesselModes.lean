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

public import Papers.arxiv_2610_29998.WhittakerReduction
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexOrderExt

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Fourier--Rapidity Transform, Analytic Continuation, and Real-Time Bessel Modes

Formalization of the rapidity Fourier integral transform and real-time Bessel modes in Section
4.3 of Parameshwar R. Pasnoori, *Generalized Coordinate Bethe Ansatz and
Quantum Integrability of the Time-Dependent Massive Thirring Model* (`arXiv:2610.29998v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_29998.dampedBesselModeR`,
  `Papers.arxiv_2610_29998.dampedBesselModeL`,
  `Papers.arxiv_2610_29998.dampedBesselModeSpinor`: damped modified Bessel mode functions.
* `Papers.arxiv_2610_29998.integrable_dampedFourierBeta`,
  `Papers.arxiv_2610_29998.dampedFourierBeta_eq_macdonaldK`: convergence and evaluation of the
  rapidity-Fourier transform on $\{\mathrm{Re}\, z > 0\}$ in terms of `Complex.macdonaldK`.
* `Papers.arxiv_2610_29998.analyticOnNhd_dampedBesselModeSpinor`,
  `Papers.arxiv_2610_29998.eq_dampedBesselModeSpinor_of_analyticOnNhd_slitPlane`,
  `Papers.arxiv_2610_29998.eq_besselModeSpinor_of_analyticOnNhd_slitPlane`: uniqueness of
  analytic continuation on `Complex.slitPlane` to real time $z = \mathrm{i} m_b(t) / \kappa$.
* `Papers.arxiv_2610_29998.besselModeR`, `Papers.arxiv_2610_29998.besselModeL`,
  `Papers.arxiv_2610_29998.besselModeSpinor`,
  `Papers.arxiv_2610_29998.besselMode_satisfiesMomentumDirac`,
  `Papers.arxiv_2610_29998.besselMode_satisfiesSpatialDirac`,
  `Papers.arxiv_2610_29998.besselMode_satisfiesChiFirst`,
  `Papers.arxiv_2610_29998.besselMode_chi_secondOrder`,
  `Papers.arxiv_2610_29998.besselMode_chiPlus_eq_whittakerM_add_whittakerWSlit`: real-time
  Bessel modes and verification of the Dirac, chiral, and Whittaker equations.

## Source correspondence

Formalizes lines 1212--1237 of
`NewversionMT_JHEP.tex` (`arXiv:2610.29998v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29998

open Filter MeasureTheory Set
open scoped Topology

/-- Damped right-moving Bessel mode amplitude
$2 e^{\kappa t / 2} K_{1/2 + \mathrm{i} k / \kappa}(z)$. -/
noncomputable def dampedBesselModeR (κ k : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  2 * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
    Complex.macdonaldK (1 / 2 + Complex.I * (k : ℂ) / (κ : ℂ)) z

theorem dampedBesselModeR_def (κ k : ℝ) (z : ℂ) (t : ℝ) :
    dampedBesselModeR κ k z t =
      2 * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
        Complex.macdonaldK (1 / 2 + Complex.I * (k : ℂ) / (κ : ℂ)) z := by rfl

/-- Damped left-moving Bessel mode amplitude
$-2\mathrm{i} e^{\kappa t / 2} K_{-1/2 + \mathrm{i} k / \kappa}(z)$. -/
noncomputable def dampedBesselModeL (κ k : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  -2 * Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
    Complex.macdonaldK (-(1 / 2 : ℂ) + Complex.I * (k : ℂ) / (κ : ℂ)) z

theorem dampedBesselModeL_def (κ k : ℝ) (z : ℂ) (t : ℝ) :
    dampedBesselModeL κ k z t =
      -2 * Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
        Complex.macdonaldK (-(1 / 2 : ℂ) + Complex.I * (k : ℂ) / (κ : ℂ)) z := by rfl

/-- Damped Fourier-transformed Bessel mode spinor
$e^{\mathrm{i} k x} (R_k(z, t), L_k(z, t))$. -/
noncomputable def dampedBesselModeSpinor (κ k : ℝ) (z : ℂ) (x t : ℝ) : SpinorComp → ℂ
  | .R => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * dampedBesselModeR κ k z t
  | .L => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * dampedBesselModeL κ k z t

theorem dampedBesselModeSpinor_def (κ k : ℝ) (z : ℂ) (x t : ℝ) (c : SpinorComp) :
    dampedBesselModeSpinor κ k z x t c = match c with
      | .R => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * dampedBesselModeR κ k z t
      | .L => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * dampedBesselModeL κ k z t := by
  cases c <;> rfl

@[simp]
theorem dampedBesselModeSpinor_apply_R (κ k : ℝ) (z : ℂ) (x t : ℝ) :
    dampedBesselModeSpinor κ k z x t .R =
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * dampedBesselModeR κ k z t := by rfl

@[simp]
theorem dampedBesselModeSpinor_apply_L (κ k : ℝ) (z : ℂ) (x t : ℝ) :
    dampedBesselModeSpinor κ k z x t .L =
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * dampedBesselModeL κ k z t := by rfl

private lemma fourierBeta_integrand_shift {κ : ℝ} (hκ : κ ≠ 0) (k : ℝ) (z : ℂ) (v x t : ℝ)
    (c : SpinorComp) :
    Complex.exp (Complex.I * (k : ℂ) * ((v + κ * x : ℝ) : ℂ) / (κ : ℂ)) *
        dampedHatSpinor κ z (v + κ * x) x t c =
      match c with
      | .R =>
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
          Complex.exp (-z * Complex.cosh (v : ℂ) +
            (1 / 2 + Complex.I * (k : ℂ) / (κ : ℂ)) * (v : ℂ))
      | .L =>
        -Complex.I * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
          Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
          Complex.exp (-z * Complex.cosh (v : ℂ) +
            (-(1 / 2 : ℂ) + Complex.I * (k : ℂ) / (κ : ℂ)) * (v : ℂ)) := by
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  cases c
  · rw [dampedHatSpinor_apply_R, show v + κ * x - κ * x = v by ring, Complex.ofReal_cosh]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, mul_assoc, ← Complex.exp_add]
    congr 1; field_simp [hκC]; ring
  · rw [dampedHatSpinor_apply_L, show v + κ * x - κ * x = v by ring, Complex.ofReal_cosh]
    simp only [Complex.ofReal_add, Complex.ofReal_mul]
    rw [show -(((v : ℂ) + (κ : ℂ) * (x : ℂ)) - (κ : ℂ) * (x : ℂ)) / 2 = -((v : ℂ) / 2) by ring,
      show Complex.exp (Complex.I * (k : ℂ) * ((v : ℂ) + (κ : ℂ) * (x : ℂ)) / (κ : ℂ)) *
        (-Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) * Complex.exp (-((v : ℂ) / 2)) *
          Complex.exp (-z * Complex.cosh (v : ℂ))) =
        -Complex.I * Complex.exp (Complex.I * (k : ℂ) * ((v : ℂ) + (κ : ℂ) * (x : ℂ)) / (κ : ℂ) +
          (κ : ℂ) * (t : ℂ) / 2 + (-((v : ℂ) / 2) + -z * Complex.cosh (v : ℂ))) by
      rw [Complex.exp_add, Complex.exp_add, Complex.exp_add]; ring]
    simp only [mul_assoc, ← Complex.exp_add]
    congr 2; field_simp [hκC]; ring

/-- Integrability of the rapidity-Fourier integrand for $\mathrm{Re}\, z > 0$. -/
theorem integrable_dampedFourierBeta {κ : ℝ} (hκ : κ ≠ 0) (k : ℝ) {z : ℂ} (hz : 0 < z.re)
    (x t : ℝ) (c : SpinorComp) :
    Integrable (fun β : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * (β : ℂ) / (κ : ℂ)) *
        dampedHatSpinor κ z β x t c) := by
  have hshift : Integrable (fun v : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * ((v + κ * x : ℝ) : ℂ) / (κ : ℂ)) *
        dampedHatSpinor κ z (v + κ * x) x t c) := by
    rw [show (fun v : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * ((v + κ * x : ℝ) : ℂ) / (κ : ℂ)) *
          dampedHatSpinor κ z (v + κ * x) x t c) = _ from
      funext fun v ↦ fourierBeta_integrand_shift hκ k z v x t c]
    cases c <;> exact ((Complex.macdonaldKIntegrable_def _ _).mp
      (Complex.macdonaldKIntegrable_iff.mpr hz)).const_mul _
  simpa only [sub_add_cancel] using hshift.comp_sub_right (κ * x)

/-- Convergent Fourier--rapidity Bessel integral (Eqs. `eq:Fourierbeta`, `eq:BesselIntegral`) for
$\mathrm{Re}\, z > 0$ and $\kappa \ne 0$. -/
theorem dampedFourierBeta_eq_macdonaldK {κ : ℝ} (hκ : κ ≠ 0) (k : ℝ) {z : ℂ} (hz : 0 < z.re)
    (x t : ℝ) (c : SpinorComp) :
    (∫ β : ℝ, Complex.exp (Complex.I * (k : ℂ) * (β : ℂ) / (κ : ℂ)) *
        dampedHatSpinor κ z β x t c) =
      dampedBesselModeSpinor κ k z x t c := by
  rw [← MeasureTheory.integral_add_right_eq_self _ (κ * x),
    show (fun v : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * ((v + κ * x : ℝ) : ℂ) / (κ : ℂ)) *
        dampedHatSpinor κ z (v + κ * x) x t c) = _ from
      funext fun v ↦ fourierBeta_integrand_shift hκ k z v x t c]
  cases c
  · rw [MeasureTheory.integral_const_mul, ← Complex.macdonaldK_eq_bilateral_integral hz,
      dampedBesselModeSpinor_apply_R, dampedBesselModeR_def]; ring
  · rw [MeasureTheory.integral_const_mul, ← Complex.macdonaldK_eq_bilateral_integral hz,
      dampedBesselModeSpinor_apply_L, dampedBesselModeL_def]; ring

/-- Analyticity of `dampedBesselModeSpinor κ k z x t c` with respect to `z ∈ Complex.slitPlane`. -/
theorem analyticOnNhd_dampedBesselModeSpinor (κ k x t : ℝ) (c : SpinorComp) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ dampedBesselModeSpinor κ k z x t c) Complex.slitPlane := by
  cases c
  · simp only [dampedBesselModeSpinor_apply_R, dampedBesselModeR_def]
    exact analyticOnNhd_const.mul (analyticOnNhd_const.mul (Complex.analyticOnNhd_macdonaldK _))
  · simp only [dampedBesselModeSpinor_apply_L, dampedBesselModeL_def]
    exact analyticOnNhd_const.mul (analyticOnNhd_const.mul (Complex.analyticOnNhd_macdonaldK _))

/-- Real-time right-moving Bessel mode
$R_k(t) = 2 e^{\kappa t / 2} K_{1/2 + \mathrm{i} k / \kappa}(\mathrm{i} m_b(t) / \kappa)$. -/
noncomputable def besselModeR (m₀ κ k t : ℝ) : ℂ :=
  dampedBesselModeR κ k (Complex.I * (expMass m₀ κ t : ℂ) / (κ : ℂ)) t

theorem besselModeR_def (m₀ κ k t : ℝ) :
    besselModeR m₀ κ k t =
      2 * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
        Complex.macdonaldK (1 / 2 + Complex.I * (k : ℂ) / (κ : ℂ))
          (Complex.I * (expMass m₀ κ t : ℂ) / (κ : ℂ)) := by rfl

/-- Real-time left-moving Bessel mode
$L_k(t) = -2\mathrm{i} e^{\kappa t / 2}
K_{-1/2 + \mathrm{i} k / \kappa}(\mathrm{i} m_b(t) / \kappa)$. -/
noncomputable def besselModeL (m₀ κ k t : ℝ) : ℂ :=
  dampedBesselModeL κ k (Complex.I * (expMass m₀ κ t : ℂ) / (κ : ℂ)) t

theorem besselModeL_def (m₀ κ k t : ℝ) :
    besselModeL m₀ κ k t =
      -2 * Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
        Complex.macdonaldK (-(1 / 2 : ℂ) + Complex.I * (k : ℂ) / (κ : ℂ))
          (Complex.I * (expMass m₀ κ t : ℂ) / (κ : ℂ)) := by rfl

/-- Full real-time momentum-resolved Bessel mode spinor
$\mathcal{F}_k(x, t) = e^{\mathrm{i} k x} (R_k(t), L_k(t))$ (Eq. `eq:Besselmodes`). -/
noncomputable def besselModeSpinor (m₀ κ k x t : ℝ) : SpinorComp → ℂ
  | .R => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * besselModeR m₀ κ k t
  | .L => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * besselModeL m₀ κ k t

theorem besselModeSpinor_def (m₀ κ k x t : ℝ) (c : SpinorComp) :
    besselModeSpinor m₀ κ k x t c = match c with
      | .R => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * besselModeR m₀ κ k t
      | .L => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * besselModeL m₀ κ k t := by
  cases c <;> rfl

@[simp]
theorem besselModeSpinor_apply_R (m₀ κ k x t : ℝ) :
    besselModeSpinor m₀ κ k x t .R =
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * besselModeR m₀ κ k t := by rfl

@[simp]
theorem besselModeSpinor_apply_L (m₀ κ k x t : ℝ) :
    besselModeSpinor m₀ κ k x t .L =
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * besselModeL m₀ κ k t := by rfl

theorem dampedBesselModeSpinor_at_realTime (m₀ κ k x t : ℝ) (c : SpinorComp) :
    dampedBesselModeSpinor κ k (Complex.I * (expMass m₀ κ t : ℂ) / (κ : ℂ)) x t c =
      besselModeSpinor m₀ κ k x t c := by
  cases c <;> rfl

theorem realTimeZ_mem_slitPlane {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0) (t : ℝ) :
    Complex.I * (expMass m₀ κ t : ℂ) / (κ : ℂ) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
  rw [show Complex.I * (expMass m₀ κ t : ℂ) / (κ : ℂ) =
    (((expMass m₀ κ t / κ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  simp [div_ne_zero (expMass_ne_zero hm₀ κ t) hκ]

/-- Analytic continuation uniqueness on `Complex.slitPlane`: any function holomorphic on
`Complex.slitPlane` agreeing with the rapidity-Fourier integral on $\{\mathrm{Re}\, z > 0\}$
equals `dampedBesselModeSpinor` everywhere on `Complex.slitPlane`. -/
theorem eq_dampedBesselModeSpinor_of_analyticOnNhd_slitPlane {κ : ℝ} (hκ : κ ≠ 0) (k x t : ℝ)
    (c : SpinorComp) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F Complex.slitPlane)
    (hre : ∀ z : ℂ, 0 < z.re →
      F z = ∫ β : ℝ, Complex.exp (Complex.I * (k : ℂ) * (β : ℂ) / (κ : ℂ)) *
        dampedHatSpinor κ z β x t c)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    F z = dampedBesselModeSpinor κ k z x t c := by
  refine hF.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_dampedBesselModeSpinor κ k x t c)
    (Complex.starConvex_one_slitPlane.isPathConnected
      Complex.one_mem_slitPlane).isConnected.isPreconnected
    Complex.one_mem_slitPlane ?_ hz
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (by simp : (0 : ℝ) < (1 : ℂ).re)] with w hw
  rw [hre w hw, dampedFourierBeta_eq_macdonaldK hκ k hw x t c]

/-- Real-time evaluation of analytic continuation: any function holomorphic on `Complex.slitPlane`
matching the damped rapidity-Fourier integral for $\mathrm{Re}\, z > 0$ evaluates to
`besselModeSpinor m₀ κ k x t c` at $z = \mathrm{i} m_b(t) / \kappa$. -/
theorem eq_besselModeSpinor_of_analyticOnNhd_slitPlane {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0)
    (k x t : ℝ) (c : SpinorComp) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F Complex.slitPlane)
    (hre : ∀ z : ℂ, 0 < z.re →
      F z = ∫ β : ℝ, Complex.exp (Complex.I * (k : ℂ) * (β : ℂ) / (κ : ℂ)) *
        dampedHatSpinor κ z β x t c) :
    F (Complex.I * (expMass m₀ κ t : ℂ) / (κ : ℂ)) = besselModeSpinor m₀ κ k x t c := by
  rw [← dampedBesselModeSpinor_at_realTime m₀ κ k x t c]
  exact eq_dampedBesselModeSpinor_of_analyticOnNhd_slitPlane hκ k x t c hF hre
    (realTimeZ_mem_slitPlane hm₀ hκ t)

private lemma hasDerivAt_expMass (m₀ κ t : ℝ) :
    HasDerivAt (expMass m₀ κ) (κ * expMass m₀ κ t) t := by
  have hd := (((hasDerivAt_id' t).const_mul κ).exp).const_mul m₀
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    expMass_def m₀ κ s)).congr_deriv (by rw [expMass_def]; ring)

private lemma hasDerivAt_realTimeZ (m₀ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.I * (expMass m₀ κ s : ℂ) / (κ : ℂ))
      (Complex.I * (expMass m₀ κ t : ℂ)) t :=
  (((hasDerivAt_expMass m₀ κ t).ofReal_comp.const_mul Complex.I).div_const (κ : ℂ)).congr_deriv
    (by push_cast; field_simp [Complex.ofReal_ne_zero.mpr hκ])

private lemma hasDerivAt_macdonaldK_lowering (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (Complex.macdonaldK ν)
      (-(ν / z) * Complex.macdonaldK ν z - Complex.macdonaldK (ν - 1) z) z :=
  (Complex.hasDerivAt_macdonaldK ν hz).congr_deriv
    (by linear_combination -Complex.macdonaldK_add_one_sub_macdonaldK_sub_one ν hz / 2)

private lemma hasDerivAt_macdonaldK_raising (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (Complex.macdonaldK ν)
      ((ν / z) * Complex.macdonaldK ν z - Complex.macdonaldK (ν + 1) z) z :=
  (Complex.hasDerivAt_macdonaldK ν hz).congr_deriv
    (by linear_combination Complex.macdonaldK_add_one_sub_macdonaldK_sub_one ν hz / 2)

/-- Real-time Bessel modes satisfy the momentum-space Dirac ODE `eq:modeDirac` for all $m_* \ne 0$,
$\kappa \ne 0$, $k \in \mathbb{R}$. -/
theorem besselMode_satisfiesMomentumDirac {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0) (k : ℝ) :
    SatisfiesMomentumDirac (expMass m₀ κ) k (besselModeR m₀ κ k) (besselModeL m₀ κ k) := by
  set ν : ℂ := 1 / 2 + Complex.I * (k : ℂ) / (κ : ℂ)
  set μ : ℂ := -(1 / 2 : ℂ) + Complex.I * (k : ℂ) / (κ : ℂ)
  have hν_sub : ν - 1 = μ := by dsimp [ν, μ]; ring
  have hμ_add : μ + 1 = ν := by dsimp [ν, μ]; ring
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hz_mem : ∀ t : ℝ, Complex.I * (expMass m₀ κ t : ℂ) / (κ : ℂ) ∈ Complex.slitPlane :=
    realTimeZ_mem_slitPlane hm₀ hκ
  have hKν : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ ↦ Complex.macdonaldK ν (Complex.I * (expMass m₀ κ s : ℂ) / (κ : ℂ)))
      (-(κ : ℂ) * ν * Complex.macdonaldK ν (Complex.I * (expMass m₀ κ t : ℂ) / (κ : ℂ)) -
        Complex.I * (expMass m₀ κ t : ℂ) *
          Complex.macdonaldK μ (Complex.I * (expMass m₀ κ t : ℂ) / (κ : ℂ))) t := fun t ↦ by
    have hm_ne : (expMass m₀ κ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (expMass_ne_zero hm₀ κ t)
    refine ((hasDerivAt_macdonaldK_lowering ν (hz_mem t)).scomp t
      (hasDerivAt_realTimeZ m₀ hκ t)).congr_deriv ?_
    rw [smul_eq_mul, hν_sub]; field_simp [hκC, hm_ne, Complex.I_ne_zero]
  have hKμ : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ ↦ Complex.macdonaldK μ (Complex.I * (expMass m₀ κ s : ℂ) / (κ : ℂ)))
      ((κ : ℂ) * μ * Complex.macdonaldK μ (Complex.I * (expMass m₀ κ t : ℂ) / (κ : ℂ)) -
        Complex.I * (expMass m₀ κ t : ℂ) *
          Complex.macdonaldK ν (Complex.I * (expMass m₀ κ t : ℂ) / (κ : ℂ))) t := fun t ↦ by
    have hm_ne : (expMass m₀ κ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (expMass_ne_zero hm₀ κ t)
    refine ((hasDerivAt_macdonaldK_raising μ (hz_mem t)).scomp t
      (hasDerivAt_realTimeZ m₀ hκ t)).congr_deriv ?_
    rw [smul_eq_mul, hμ_add]; field_simp [hκC, hm_ne, Complex.I_ne_zero]
  have he : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp ((κ : ℂ) * (s : ℂ) / 2))
      ((κ : ℂ) / 2 * Complex.exp ((κ : ℂ) * (t : ℂ) / 2)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (κ : ℂ) * (s : ℂ) / 2) ((κ : ℂ) / 2) t := by
      simpa using ((hasDerivAt_id' t).ofReal_comp.const_mul (κ : ℂ)).div_const 2
    simpa [mul_comm] using hlin.cexp
  have hR : ∀ t : ℝ, HasDerivAt (besselModeR m₀ κ k)
      (-Complex.I * (k : ℂ) * besselModeR m₀ κ k t +
        (expMass m₀ κ t : ℂ) * besselModeL m₀ κ k t) t := fun t ↦ by
    refine ((((he t).const_mul 2).mul (hKν t)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ besselModeR_def m₀ κ k s)).congr_deriv ?_
    rw [besselModeR_def, besselModeL_def]; dsimp only [ν, μ]; field_simp [hκC]; ring
  have hL : ∀ t : ℝ, HasDerivAt (besselModeL m₀ κ k)
      (Complex.I * (k : ℂ) * besselModeL m₀ κ k t -
        (expMass m₀ κ t : ℂ) * besselModeR m₀ κ k t) t := fun t ↦ by
    refine ((((he t).const_mul (-2 * Complex.I)).mul (hKμ t)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ besselModeL_def m₀ κ k s)).congr_deriv ?_
    rw [besselModeR_def, besselModeL_def]; dsimp only [ν, μ]
    field_simp [hκC]; ring_nf; simp only [Complex.I_sq]; ring
  exact (satisfiesMomentumDirac_def _ _ _ _).mpr
    ⟨fun t ↦ (hR t).differentiableAt, fun t ↦ (hL t).differentiableAt,
      fun t ↦ (hR t).deriv, fun t ↦ (hL t).deriv⟩

/-- Real-time Bessel modes satisfy the spatial plane-wave Dirac PDE. -/
theorem besselMode_satisfiesSpatialDirac {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0) (k : ℝ) :
    (∀ x t c, DifferentiableAt ℝ (fun x' ↦ besselModeSpinor m₀ κ k x' t c) x) ∧
    (∀ x t c, DifferentiableAt ℝ (fun t' ↦ besselModeSpinor m₀ κ k x t' c) t) ∧
    (∀ x t, deriv (fun x' ↦ besselModeSpinor m₀ κ k x' t .R) x +
      deriv (fun t' ↦ besselModeSpinor m₀ κ k x t' .R) t =
        (expMass m₀ κ t : ℂ) * besselModeSpinor m₀ κ k x t .L) ∧
    (∀ x t, deriv (fun x' ↦ besselModeSpinor m₀ κ k x' t .L) x -
      deriv (fun t' ↦ besselModeSpinor m₀ κ k x t' .L) t =
        (expMass m₀ κ t : ℂ) * besselModeSpinor m₀ κ k x t .R) := by
  rw [show besselModeSpinor m₀ κ k =
      momentumPlaneWave k (besselModeR m₀ κ k) (besselModeL m₀ κ k) from
    funext fun x ↦ funext fun t ↦ funext fun c ↦ by
      cases c <;> simp [besselModeSpinor_apply_R, besselModeSpinor_apply_L,
        momentumPlaneWave_R, momentumPlaneWave_L]]
  exact (satisfiesMomentumDirac_iff_spatialDirac (expMass m₀ κ) k
    (besselModeR m₀ κ k) (besselModeL m₀ κ k)).mp
    (besselMode_satisfiesMomentumDirac hm₀ hκ k)

/-- Chiral combinations of `besselModeR` and `besselModeL` satisfy `eq:chifirst`. -/
theorem besselMode_satisfiesChiFirst {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0) (k : ℝ) :
    SatisfiesChiFirst (expMass m₀ κ) k
      (chiPlus (besselModeR m₀ κ k) (besselModeL m₀ κ k))
      (chiMinus (besselModeR m₀ κ k) (besselModeL m₀ κ k)) :=
  (satisfiesMomentumDirac_iff_chiFirst (expMass m₀ κ) k
    (besselModeR m₀ κ k) (besselModeL m₀ κ k)).mp
    (besselMode_satisfiesMomentumDirac hm₀ hκ k)

/-- Chiral combinations of `besselModeR` and `besselModeL` satisfy the second-order ODEs
`eq:chipartners`. -/
theorem besselMode_chi_secondOrder {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0) (k : ℝ) :
    Differentiable ℝ (deriv (chiPlus (besselModeR m₀ κ k) (besselModeL m₀ κ k))) ∧
    Differentiable ℝ (deriv (chiMinus (besselModeR m₀ κ k) (besselModeL m₀ κ k))) ∧
    (∀ t : ℝ, deriv (deriv (chiPlus (besselModeR m₀ κ k) (besselModeL m₀ κ k))) t +
      ((k : ℂ) ^ 2 + (expMass m₀ κ t : ℂ) ^ 2 -
        Complex.I * ((deriv (expMass m₀ κ) t : ℝ) : ℂ)) *
        chiPlus (besselModeR m₀ κ k) (besselModeL m₀ κ k) t = 0) ∧
    (∀ t : ℝ, deriv (deriv (chiMinus (besselModeR m₀ κ k) (besselModeL m₀ κ k))) t +
      ((k : ℂ) ^ 2 + (expMass m₀ κ t : ℂ) ^ 2 +
        Complex.I * ((deriv (expMass m₀ κ) t : ℝ) : ℂ)) *
        chiMinus (besselModeR m₀ κ k) (besselModeL m₀ κ k) t = 0) :=
  chi_secondOrder_of_chiFirst (fun t ↦ (hasDerivAt_expMass m₀ κ t).differentiableAt)
    (besselMode_satisfiesChiFirst hm₀ hκ k)

/-- Explicit Whittaker expansion of `chiPlus (besselModeR m₀ κ k) (besselModeL m₀ κ k)`
(Eq. `eq:Whittakersolution`). -/
theorem besselMode_chiPlus_eq_whittakerM_add_whittakerWSlit {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0)
    (k : ℝ) :
    ∃! p : ℂ × ℂ, ∀ t : ℝ,
      chiPlus (besselModeR m₀ κ k) (besselModeL m₀ κ k) t =
        whittakerVar m₀ κ t ^ (-(1 / 2 : ℂ)) *
          (p.1 * Complex.whittakerM (-(1 / 2 : ℂ)) (whittakerBW k κ) (whittakerVar m₀ κ t) +
            p.2 * Complex.whittakerWSlit (-(1 / 2 : ℂ)) (whittakerBW k κ)
              (whittakerVar m₀ κ t)) := by
  have h2 := besselMode_chi_secondOrder hm₀ hκ k
  exact chiPlus_eq_whittakerM_add_whittakerWSlit hm₀ hκ k
    (besselMode_satisfiesChiFirst hm₀ hκ k).differentiable_plus h2.1 h2.2.2.1

end Papers.arxiv_2610_29998
