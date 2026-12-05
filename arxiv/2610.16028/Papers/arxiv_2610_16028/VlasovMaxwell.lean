module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chengyu Fan, Nicolas Crouseilles, Jingwei Hu,
"Explicit charge-conserving and modified energy-conserving PIC methods using the SAV approach",
arXiv:2610.16028 (v1), https://arxiv.org/abs/2610.16028v1. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2610_16028.VlasovAmpere

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1D2V SAV Vlasov–Maxwell System and Scheme VM-I

This module formalizes Section 3.1 (`\label{VM_SAV}`, eqs. (3.1)–(3.4))
and Subsection 3.2 (`\label{subsec:VM-I}`, eqs. (3.5)–(3.9), Proposition 3.1) of Fan, Crouseilles,
and Hu (`arXiv:2610.16028v1`):

- **1D2V Yee-lattice particle–mesh couplings & semi-discrete conservation**: longitudinal current
  $J_{x,i+1/2}$ at cell centers, transverse current $J_{y,i}$ at cell interfaces, particle
  interpolants $E_{x,p}, E_{y,p}, B_p$, periodic summation-by-parts for the 1D Yee curl
  $\sum_i B_{i+1/2}(E_{y,i+1}-E_{y,i}) = -\sum_i E_{y,i}(B_{i+1/2}-B_{i-1/2})$, semi-discrete
  modified energy conservation, and semi-discrete Gauss-law invariance.
- **Scheme VM-I & periodic tridiagonal field solver**: closed-form predictor velocity solve
  `(3.5a)`–`(3.5b)`, closed-form midpoint magnetic-rotation velocity update `(3.5g)`–`(3.5h)`,
  equivalence of the implicit Maxwell curl system `(3.5e)`–`(3.5f)` with the symmetric positive
  definite periodic tridiagonal system `(3.9)` with $k = \Delta t^2 / (4\Delta x^2)$, and exact
  conservation of discrete modified energy and discrete Gauss's law (Proposition 3.1).

## Main declarations

- **Yee couplings & semi-discrete system**: `vmCurrentX`, `vmCurrentY`, `vmParticleEx`,
  `vmParticleEy`, `vmParticleB`, `vmKineticEnergy`, `vmMagneticEnergy`, `vmModifiedEnergy`,
  `sum_vmParticleEx_eq_sum_vmCurrentX`, `sum_vmParticleEy_eq_sum_vmCurrentY`, `sum_yee_curl_sbp`,
  `hasDerivAt_vmSemiDiscreteEnergy`, `hasDerivAt_vmSemiDiscreteGaussResidual`.
- **Scheme VM-I & Proposition 3.1**: `vm1PredictorVx`, `vm1PredictorVy`, `vm1Predictor_spec`,
  `vm1NextVx`, `vm1NextVy`, `vm1NextV_spec`, `vm1StaggeredCurrentY`, `vm1TridiagOp`,
  `vm1TridiagRHS`, `vm1_field_iff_tridiagonal`, `vm1TridiagOp_inner_eq`,
  `vm1TridiagOp_injective`, `IsVM1Step`, `vm1Step`, `vm1Step_isVM1Step`,
  `vm1_modifiedEnergy_preserved_step`, `vm1_modifiedEnergy_preserved`,
  `vm1_gaussLaw_preserved_step`, `vm1_gaussLaw_preserved`, `vm1_nondegenerate_step_witness`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2610_16028

open scoped BigOperators

section YeeCouplingVM

/-- Longitudinal current density $J_{x,i+1/2} = \frac{1}{\Delta x}\sum_{p=1}^{N_p} \omega_p v_{x,p}
S^m_{\mathrm{per}}(x_{i+1/2} - x_p)$ at cell centers (`eq. (3.4a)`). -/
def vmCurrentX (dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω x vx : Fin Np → ℝ) (i : ZMod Nx) : ℝ :=
  vaCurrentDensity dx m ω x vx i

@[simp, grind =]
lemma vmCurrentX_apply (dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω x vx : Fin Np → ℝ) (i : ZMod Nx) :
    vmCurrentX dx m ω x vx i =
      (1 / dx) * ∑ p : Fin Np, ω p * vx p * periodicBSpline dx Nx m (cellCenterNode dx i - x p) :=
  rfl

/-- Transverse current density $J_{y,i} = \frac{1}{\Delta x}\sum_{p=1}^{N_p} \omega_p v_{y,p}
S^m_{\mathrm{per}}(x_i - x_p)$ at cell interfaces (`eq. (3.4a)`). -/
def vmCurrentY (dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω x vy : Fin Np → ℝ) (i : ZMod Nx) : ℝ :=
  (1 / dx) * ∑ p : Fin Np, ω p * vy p * periodicBSpline dx Nx m (interfaceNode dx i - x p)

@[simp, grind =]
lemma vmCurrentY_apply (dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω x vy : Fin Np → ℝ) (i : ZMod Nx) :
    vmCurrentY dx m ω x vy i =
      (1 / dx) * ∑ p : Fin Np, ω p * vy p * periodicBSpline dx Nx m (interfaceNode dx i - x p) :=
  rfl

/-- Longitudinal electric field $E_{x,p} = \sum_{i=0}^{N_x-1} E_{x,i+1/2}
S^m_{\mathrm{per}}(x_p - x_{i+1/2})$ interpolated at particle position $x_p$ (`eq. (3.4b)`). -/
def vmParticleEx (dx : ℝ) {Nx : ℕ} [NeZero Nx] (m : ℕ) (Ex : ZMod Nx → ℝ) (xp : ℝ) : ℝ :=
  vaParticleField dx m Ex xp

@[simp, grind =]
lemma vmParticleEx_apply (dx : ℝ) {Nx : ℕ} [NeZero Nx] (m : ℕ) (Ex : ZMod Nx → ℝ) (xp : ℝ) :
    vmParticleEx dx m Ex xp =
      ∑ i : ZMod Nx, Ex i * periodicBSpline dx Nx m (xp - cellCenterNode dx i) :=
  rfl

/-- Transverse electric field $E_{y,p} = \sum_{i=0}^{N_x-1} E_{y,i}
S^m_{\mathrm{per}}(x_p - x_i)$ interpolated at particle position $x_p$ (`eq. (3.4b)`). -/
def vmParticleEy (dx : ℝ) {Nx : ℕ} [NeZero Nx] (m : ℕ) (Ey : ZMod Nx → ℝ) (xp : ℝ) : ℝ :=
  ∑ i : ZMod Nx, Ey i * periodicBSpline dx Nx m (xp - interfaceNode dx i)

@[simp, grind =]
lemma vmParticleEy_apply (dx : ℝ) {Nx : ℕ} [NeZero Nx] (m : ℕ) (Ey : ZMod Nx → ℝ) (xp : ℝ) :
    vmParticleEy dx m Ey xp =
      ∑ i : ZMod Nx, Ey i * periodicBSpline dx Nx m (xp - interfaceNode dx i) :=
  rfl

/-- Out-of-plane magnetic field $B_p = \sum_{i=0}^{N_x-1} B_{i+1/2}
S^m_{\mathrm{per}}(x_p - x_{i+1/2})$ interpolated at particle position $x_p$ (`eq. (3.4c)`). -/
def vmParticleB (dx : ℝ) {Nx : ℕ} [NeZero Nx] (m : ℕ) (B : ZMod Nx → ℝ) (xp : ℝ) : ℝ :=
  vaParticleField dx m B xp

@[simp, grind =]
lemma vmParticleB_apply (dx : ℝ) {Nx : ℕ} [NeZero Nx] (m : ℕ) (B : ZMod Nx → ℝ) (xp : ℝ) :
    vmParticleB dx m B xp =
      ∑ i : ZMod Nx, B i * periodicBSpline dx Nx m (xp - cellCenterNode dx i) :=
  rfl

/-- 1D2V particle kinetic energy $\frac{1}{2}\sum_{p=1}^{N_p}\omega_p (v_{x,p}^2 + v_{y,p}^2)$. -/
def vmKineticEnergy {Np : ℕ} (ω vx vy : Fin Np → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p : Fin Np, ω p * (vx p ^ 2 + vy p ^ 2)

theorem vmKineticEnergy_def {Np : ℕ} (ω vx vy : Fin Np → ℝ) :
    vmKineticEnergy ω vx vy = (1 / 2 : ℝ) * ∑ p : Fin Np, ω p * (vx p ^ 2 + vy p ^ 2) := rfl

/-- Discrete magnetic field energy $\frac{1}{2}\sum_{i=0}^{N_x-1} B_{i+1/2}^2 \Delta x$. -/
def vmMagneticEnergy (dx : ℝ) {Nx : ℕ} [NeZero Nx] (B : ZMod Nx → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ZMod Nx, B i ^ 2 * dx

theorem vmMagneticEnergy_def (dx : ℝ) {Nx : ℕ} [NeZero Nx] (B : ZMod Nx → ℝ) :
    vmMagneticEnergy dx B = (1 / 2 : ℝ) * ∑ i : ZMod Nx, B i ^ 2 * dx := rfl

/-- Total modified energy of the 1D2V SAV-VM system (`Proposition 3.1`):
$\tilde{\mathcal{E}}_T = \frac{1}{2}\sum_{p=1}^{N_p} \omega_p (v_{x,p}^2 + v_{y,p}^2)
+ r_x^2 + r_y^2 - 2C_0 + \frac{1}{2}\sum_{i=0}^{N_x-1} B_{i+1/2}^2 \Delta x$. -/
def vmModifiedEnergy (dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (ω vx vy : Fin Np → ℝ)
    (B : ZMod Nx → ℝ) (rx ry C0 : ℝ) : ℝ :=
  vmKineticEnergy ω vx vy + rx ^ 2 + ry ^ 2 - 2 * C0 + vmMagneticEnergy dx B

theorem vmModifiedEnergy_def (dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (ω vx vy : Fin Np → ℝ)
    (B : ZMod Nx → ℝ) (rx ry C0 : ℝ) :
    vmModifiedEnergy dx ω vx vy B rx ry C0 =
      vmKineticEnergy ω vx vy + rx ^ 2 + ry ^ 2 - 2 * C0 + vmMagneticEnergy dx B := rfl

/-- Particle–mesh duality for the longitudinal electric field:
$\sum_p \omega_p v_{x,p} E_{x,p} = \sum_i E_{x,i+1/2} J_{x,i+1/2} \Delta x$. -/
theorem sum_vmParticleEx_eq_sum_vmCurrentX {dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx]
    (m : ℕ) (ω x vx : Fin Np → ℝ) (Ex : ZMod Nx → ℝ) :
    (∑ p : Fin Np, ω p * vx p * vmParticleEx dx m Ex (x p)) =
      ∑ i : ZMod Nx, Ex i * vmCurrentX dx m ω x vx i * dx := by
  dsimp only [vmParticleEx, vmCurrentX]
  exact sum_particleField_eq_sum_currentDensity hdx m ω x vx Ex

/-- Particle–mesh duality for the transverse electric field:
$\sum_p \omega_p v_{y,p} E_{y,p} = \sum_i E_{y,i} J_{y,i} \Delta x$. -/
theorem sum_vmParticleEy_eq_sum_vmCurrentY {dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx]
    (m : ℕ) (ω x vy : Fin Np → ℝ) (Ey : ZMod Nx → ℝ) :
    (∑ p : Fin Np, ω p * vy p * vmParticleEy dx m Ey (x p)) =
      ∑ i : ZMod Nx, Ey i * vmCurrentY dx m ω x vy i * dx := by
  simp only [vmParticleEy_apply, vmCurrentY_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ p : Fin Np,
      ω p * vy p * (Ey i * periodicBSpline dx Nx m (x p - interfaceNode dx i)) =
      (Ey i * (1 / dx) * dx) * (ω p * vy p * periodicBSpline dx Nx m (interfaceNode dx i - x p)) :=
    fun p ↦ by
      rw [← periodicBSpline_neg dx Nx m (interfaceNode dx i - x p),
        (by ring : -(interfaceNode dx i - x p) = x p - interfaceNode dx i)]
      field_simp
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Periodic summation-by-parts identity on the 1D Yee lattice:
$\sum_{i=0}^{N_x-1} B_{i+1/2}(E_{y,i+1} - E_{y,i}) =
-\sum_{i=0}^{N_x-1} E_{y,i}(B_{i+1/2} - B_{i-1/2})$. -/
theorem sum_yee_curl_sbp {Nx : ℕ} [NeZero Nx] (B Ey : ZMod Nx → ℝ) :
    (∑ i : ZMod Nx, B i * (Ey (i + 1) - Ey i)) =
      -∑ i : ZMod Nx, Ey i * (B i - B (i - 1)) := by
  have hshift : (∑ i : ZMod Nx, B i * Ey (i + 1)) = ∑ i : ZMod Nx, B (i - 1) * Ey i := by
    refine Fintype.sum_bijective (fun i : ZMod Nx ↦ i + 1) (Equiv.addRight (1 : ZMod Nx)).bijective
      _ _ fun i ↦ ?_
    rw [add_sub_cancel_right]
  have h1 : (∑ i : ZMod Nx, B i * (Ey (i + 1) - Ey i)) =
      (∑ i : ZMod Nx, B i * Ey (i + 1)) - ∑ i : ZMod Nx, B i * Ey i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have h2 : (∑ i : ZMod Nx, Ey i * (B i - B (i - 1))) =
      (∑ i : ZMod Nx, B i * Ey i) - ∑ i : ZMod Nx, B (i - 1) * Ey i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1 <;>
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Semi-discrete SAV-VM modified energy conservation (`\label{VM_semidiscrete}`, eq. (3.3)):
along any trajectory satisfying `(3.3b)`–`(3.3h)` with $r_x(t) \ne 0$, $r_y(t) \ne 0$, and
$\Delta x \ne 0$, the time derivative of $\tilde{\mathcal{E}}_T(t)$ vanishes identically. -/
theorem hasDerivAt_vmSemiDiscreteEnergy {dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx] (m : ℕ)
    (ω : Fin Np → ℝ) (x vx vy : ℝ → Fin Np → ℝ) (Ex Ey B : ℝ → ZMod Nx → ℝ)
    (rx ry : ℝ → ℝ) (C0 t : ℝ)
    (hrx : rx t ≠ 0) (hry : ry t ≠ 0)
    (hvx : ∀ p : Fin Np, HasDerivAt (fun s ↦ vx s p)
      (vmParticleEx dx m (Ex t) (x t p) + vmParticleB dx m (B t) (x t p) * vy t p) t)
    (hvy : ∀ p : Fin Np, HasDerivAt (fun s ↦ vy s p)
      (vmParticleEy dx m (Ey t) (x t p) - vmParticleB dx m (B t) (x t p) * vx t p) t)
    (hB : ∀ i : ZMod Nx, HasDerivAt (fun s ↦ B s i) (-(Ey t (i + 1) - Ey t i) / dx) t)
    (hdrx : HasDerivAt rx
      (-(1 / (2 * rx t)) * ∑ i : ZMod Nx, Ex t i * vmCurrentX dx m ω (x t) (vx t) i * dx) t)
    (hdry : HasDerivAt ry
      (-(1 / (2 * ry t)) * ∑ i : ZMod Nx,
        Ey t i * (vmCurrentY dx m ω (x t) (vy t) i + (B t i - B t (i - 1)) / dx) * dx) t) :
    HasDerivAt (fun s ↦ vmModifiedEnergy dx ω (vx s) (vy s) (B s) (rx s) (ry s) C0) 0 t := by
  have hkin := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin Np))) fun p _ ↦
    (((hvx p).pow 2).fun_add ((hvy p).pow 2)).const_mul (ω p)).const_mul (1 / 2 : ℝ)
  have hmag := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (ZMod Nx))) fun i _ ↦
    ((hB i).pow 2).mul_const dx).const_mul (1 / 2 : ℝ)
  have htot := (((hkin.fun_add (hdrx.pow 2)).fun_add (hdry.pow 2)).sub_const (2 * C0)).fun_add hmag
  have hp1 : ∀ u : ℝ, u ^ (2 - 1) = u := fun u ↦ pow_one u
  have hsumX := sum_vmParticleEx_eq_sum_vmCurrentX hdx m ω (x t) (vx t) (Ex t)
  have hsumY := sum_vmParticleEy_eq_sum_vmCurrentY hdx m ω (x t) (vy t) (Ey t)
  have hsbp := sum_yee_curl_sbp (B t) (Ey t)
  have hkin_simp : (1 / 2 : ℝ) * (∑ p : Fin Np, ω p *
      (((2 : ℕ) : ℝ) * vx t p ^ (2 - 1) *
          (vmParticleEx dx m (Ex t) (x t p) + vmParticleB dx m (B t) (x t p) * vy t p) +
        ((2 : ℕ) : ℝ) * vy t p ^ (2 - 1) *
          (vmParticleEy dx m (Ey t) (x t p) - vmParticleB dx m (B t) (x t p) * vx t p))) =
      (∑ i : ZMod Nx, Ex t i * vmCurrentX dx m ω (x t) (vx t) i * dx) +
        ∑ i : ZMod Nx, Ey t i * vmCurrentY dx m ω (x t) (vy t) i * dx := by
    simp_rw [hp1, Nat.cast_ofNat]
    have hsplit : (1 / 2 : ℝ) * (∑ p : Fin Np, ω p *
        (2 * vx t p * (vmParticleEx dx m (Ex t) (x t p) + vmParticleB dx m (B t) (x t p) * vy t p) +
          2 * vy t p *
            (vmParticleEy dx m (Ey t) (x t p) - vmParticleB dx m (B t) (x t p) * vx t p))) =
        (∑ p : Fin Np, ω p * vx t p * vmParticleEx dx m (Ex t) (x t p)) +
          ∑ p : Fin Np, ω p * vy t p * vmParticleEy dx m (Ey t) (x t p) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsplit, hsumX, hsumY]
  have hmag_simp : (1 / 2 : ℝ) * (∑ i : ZMod Nx, ((2 : ℕ) : ℝ) * B t i ^ (2 - 1) *
      (-(Ey t (i + 1) - Ey t i) / dx) * dx) =
      ∑ i : ZMod Nx, Ey t i * (B t i - B t (i - 1)) := by
    simp_rw [hp1, Nat.cast_ofNat]
    have hterm : ∀ i : ZMod Nx,
        2 * B t i * (-(Ey t (i + 1) - Ey t i) / dx) * dx =
          (-2) * (B t i * (Ey t (i + 1) - Ey t i)) := fun i ↦ by field_simp
    simp_rw [hterm, ← Finset.mul_sum, hsbp]
    ring
  have hry_simp : ((2 : ℕ) : ℝ) * ry t ^ (2 - 1) * (-(1 / (2 * ry t)) * ∑ i : ZMod Nx,
      Ey t i * (vmCurrentY dx m ω (x t) (vy t) i + (B t i - B t (i - 1)) / dx) * dx) =
      -(∑ i : ZMod Nx, Ey t i * vmCurrentY dx m ω (x t) (vy t) i * dx) -
        ∑ i : ZMod Nx, Ey t i * (B t i - B t (i - 1)) := by
    simp_rw [hp1, Nat.cast_ofNat]
    have hterm : ∀ i : ZMod Nx,
        Ey t i * (vmCurrentY dx m ω (x t) (vy t) i + (B t i - B t (i - 1)) / dx) * dx =
          Ey t i * vmCurrentY dx m ω (x t) (vy t) i * dx +
            Ey t i * (B t i - B t (i - 1)) := fun i ↦ by field_simp
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    have hcancel : ∀ U V : ℝ, 2 * ry t * (-(1 / (2 * ry t)) * (U + V)) = -U - V :=
      fun U V ↦ by field_simp; ring
    exact hcancel _ _
  have hrx_simp : ((2 : ℕ) : ℝ) * rx t ^ (2 - 1) * (-(1 / (2 * rx t)) * ∑ i : ZMod Nx,
      Ex t i * vmCurrentX dx m ω (x t) (vx t) i * dx) =
      -(∑ i : ZMod Nx, Ex t i * vmCurrentX dx m ω (x t) (vx t) i * dx) := by
    simp_rw [hp1, Nat.cast_ofNat]
    have hcancel : ∀ U : ℝ, 2 * rx t * (-(1 / (2 * rx t)) * U) = -U :=
      fun U ↦ by field_simp
    exact hcancel _
  have hzero : (1 / 2 : ℝ) * (∑ p : Fin Np, ω p *
      (((2 : ℕ) : ℝ) * vx t p ^ (2 - 1) *
          (vmParticleEx dx m (Ex t) (x t p) + vmParticleB dx m (B t) (x t p) * vy t p) +
        ((2 : ℕ) : ℝ) * vy t p ^ (2 - 1) *
          (vmParticleEy dx m (Ey t) (x t p) - vmParticleB dx m (B t) (x t p) * vx t p))) +
      ((2 : ℕ) : ℝ) * rx t ^ (2 - 1) * (-(1 / (2 * rx t)) * ∑ i : ZMod Nx,
        Ex t i * vmCurrentX dx m ω (x t) (vx t) i * dx) +
      ((2 : ℕ) : ℝ) * ry t ^ (2 - 1) * (-(1 / (2 * ry t)) * ∑ i : ZMod Nx,
        Ey t i * (vmCurrentY dx m ω (x t) (vy t) i + (B t i - B t (i - 1)) / dx) * dx) +
      (1 / 2 : ℝ) * (∑ i : ZMod Nx, ((2 : ℕ) : ℝ) * B t i ^ (2 - 1) *
        (-(Ey t (i + 1) - Ey t i) / dx) * dx) = 0 := by
    rw [hkin_simp, hrx_simp, hry_simp, hmag_simp]
    ring
  simpa only [vmModifiedEnergy, vmKineticEnergy, vmMagneticEnergy, Pi.pow_apply] using hzero ▸ htot

/-- Semi-discrete SAV-VM Gauss-law invariance: along
$\dot{x}_p = v_{x,p}$ and $\dot{E}_{x,i+1/2} = -\tilde{J}_{x,i+1/2}$, the discrete Gauss residual
$(E_{x,i+1/2}(t) - E_{x,i-1/2}(t)) - \Delta x(\rho_i(t) - 1)$ has zero time derivative. -/
theorem hasDerivAt_vmSemiDiscreteGaussResidual {dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (hdx : 0 < dx)
    {m : ℕ} (hm : 2 ≤ m) (ω : Fin Np → ℝ) (x vx : ℝ → Fin Np → ℝ) (Ex : ℝ → ZMod Nx → ℝ)
    (i : ZMod Nx) (t : ℝ)
    (hx : ∀ p : Fin Np, HasDerivAt (fun s ↦ x s p) (vx t p) t)
    (hEx : ∀ j : ZMod Nx, HasDerivAt (fun s ↦ Ex s j)
      (-vmCurrentX dx (m - 1) ω (x t) (vx t) j) t) :
    HasDerivAt
      (fun s ↦ (Ex s i - Ex s (i - 1)) - dx * (vaChargeDensity dx m ω (x s) i - 1)) 0 t := by
  simp only [vmCurrentX, vaCurrentDensity_apply, ← neg_mul] at hEx
  exact hasDerivAt_vaSemiDiscreteGaussResidual hdx hm ω x vx Ex i t hx hEx

end YeeCouplingVM

section SchemeVM1

/-- Explicit $x$-component of the predictor velocity $v_{x,p}^*$ solving `(3.5a)`–`(3.5b)`:
$v_{x,p}^* = \frac{v_{x,p}^n + \frac{\Delta t}{2} E_{x,p}^n +
\frac{\Delta t}{2} B_p^n (v_{y,p}^n + \frac{\Delta t}{2} E_{y,p}^n)}
{1 + (\frac{\Delta t}{2} B_p^n)^2}$. -/
def vm1PredictorVx (dt vx vy Ex Ey B : ℝ) : ℝ :=
  (vx + (dt / 2) * Ex + (dt / 2) * B * (vy + (dt / 2) * Ey)) / (1 + ((dt / 2) * B) ^ 2)

/-- Explicit $y$-component of the predictor velocity $v_{y,p}^*$ solving `(3.5a)`–`(3.5b)`:
$v_{y,p}^* = \frac{v_{y,p}^n + \frac{\Delta t}{2} E_{y,p}^n -
\frac{\Delta t}{2} B_p^n (v_{x,p}^n + \frac{\Delta t}{2} E_{x,p}^n)}
{1 + (\frac{\Delta t}{2} B_p^n)^2}$. -/
def vm1PredictorVy (dt vx vy Ex Ey B : ℝ) : ℝ :=
  (vy + (dt / 2) * Ey - (dt / 2) * B * (vx + (dt / 2) * Ex)) / (1 + ((dt / 2) * B) ^ 2)

/-- Closed-form predictor velocity `(vm1PredictorVx, vm1PredictorVy)` solves `(3.5a)`–`(3.5b)`
unconditionally since $1 + (\frac{\Delta t}{2} B)^2 > 0$. -/
theorem vm1Predictor_spec (dt vx vy Ex Ey B : ℝ) :
    let vxs := vm1PredictorVx dt vx vy Ex Ey B
    let vys := vm1PredictorVy dt vx vy Ex Ey B
    vxs - vx = (dt / 2) * (Ex + vys * B) ∧
      vys - vy = (dt / 2) * (Ey - vxs * B) := by
  dsimp only [vm1PredictorVx, vm1PredictorVy]
  have hden : (1 + ((dt / 2) * B) ^ 2) ≠ 0 := by positivity
  constructor <;> · field_simp; ring

/-- Explicit $x$-component of the updated velocity $v_{x,p}^{n+1}$ solving `(3.5g)`–`(3.5h)`:
$v_{x,p}^{n+1} - v_{x,p}^n = \Delta t E_{x,p}^{n+1/2} + \Delta t B_p^{n+1/2} v_{y,p}^{n+1/2}$. -/
def vm1NextVx (dt vx vy ExMid EyMid BMid : ℝ) : ℝ :=
  vx + (dt * (ExMid + BMid * vy) + (dt / 2) * BMid * dt * (EyMid - BMid * vx)) /
    (1 + ((dt / 2) * BMid) ^ 2)

/-- Explicit $y$-component of the updated velocity $v_{y,p}^{n+1}$ solving `(3.5g)`–`(3.5h)`:
$v_{y,p}^{n+1} - v_{y,p}^n = \Delta t E_{y,p}^{n+1/2} - \Delta t B_p^{n+1/2} v_{x,p}^{n+1/2}$. -/
def vm1NextVy (dt vx vy ExMid EyMid BMid : ℝ) : ℝ :=
  vy + (dt * (EyMid - BMid * vx) - (dt / 2) * BMid * dt * (ExMid + BMid * vy)) /
    (1 + ((dt / 2) * BMid) ^ 2)

/-- Closed-form velocity update `(vm1NextVx, vm1NextVy)` solves the implicit midpoint Lorentz
rotation `(3.5g)`–`(3.5h)` unconditionally since $1 + (\frac{\Delta t}{2} B_p^{n+1/2})^2 > 0$. -/
theorem vm1NextV_spec (dt vx vy ExMid EyMid BMid : ℝ) :
    let vx1 := vm1NextVx dt vx vy ExMid EyMid BMid
    let vy1 := vm1NextVy dt vx vy ExMid EyMid BMid
    vx1 - vx = dt * ExMid + dt * BMid * ((vy + vy1) / 2) ∧
      vy1 - vy = dt * EyMid - dt * BMid * ((vx + vx1) / 2) := by
  dsimp only [vm1NextVx, vm1NextVy]
  have hden : (1 + ((dt / 2) * BMid) ^ 2) ≠ 0 := by positivity
  constructor <;> · field_simp; ring

/-- Staggered transverse current $J_{y,i}^{*,n+1/2} = \frac{1}{\Delta x}\sum_{p=1}^{N_p}
\omega_p v_{y,p}^* S^m_{\mathrm{per}}(x_i - x_p^{n+1/2})$ (`eq. (3.6b)`). -/
def vm1StaggeredCurrentY (dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω xMid vys : Fin Np → ℝ)
    (i : ZMod Nx) : ℝ :=
  (1 / dx) * ∑ p : Fin Np, ω p * vys p * periodicBSpline dx Nx m (interfaceNode dx i - xMid p)

/-- Periodic tridiagonal linear operator
$(-k u_{i-1} + (1 + 2k) u_i - k u_{i+1})_{i \in \mathbb{Z}_{N_x}}$ on the left-hand side
of `(3.9)`. -/
def vm1TridiagOp (k : ℝ) {Nx : ℕ} (u : ZMod Nx → ℝ) (i : ZMod Nx) : ℝ :=
  -k * u (i - 1) + (1 + 2 * k) * u i - k * u (i + 1)

/-- Right-hand side of the periodic tridiagonal field system `(3.9)` with
$k = \frac{\Delta t^2}{4\Delta x^2}$. -/
def vm1TridiagRHS (dt dx : ℝ) {Nx : ℕ} (Ey0 B0 JyStar : ZMod Nx → ℝ) (i : ZMod Nx) : ℝ :=
  let k := dt ^ 2 / (4 * dx ^ 2)
  k * Ey0 (i - 1) + (1 - 2 * k) * Ey0 i + k * Ey0 (i + 1) -
    dt * JyStar i - (dt / dx) * (B0 i - B0 (i - 1))

theorem vm1TridiagRHS_apply (dt dx : ℝ) {Nx : ℕ} (Ey0 B0 JyStar : ZMod Nx → ℝ) (i : ZMod Nx) :
    vm1TridiagRHS dt dx Ey0 B0 JyStar i =
      let k := dt ^ 2 / (4 * dx ^ 2)
      k * Ey0 (i - 1) + (1 - 2 * k) * Ey0 i + k * Ey0 (i + 1) -
        dt * JyStar i - (dt / dx) * (B0 i - B0 (i - 1)) := rfl

/-- Equivalence of the coupled implicit transverse Maxwell equations `(3.5e)`–`(3.5f)` with
the periodic tridiagonal linear system `(3.9)` for $E_y^{n+1}$ (`eqs. (3.5e)–(3.9)`). -/
theorem vm1_field_iff_tridiagonal {dt dx : ℝ} (hdx : dx ≠ 0) {Nx : ℕ}
    (Ey0 Ey1 B0 B1 JyStar : ZMod Nx → ℝ) :
    ((∀ i : ZMod Nx, Ey1 i - Ey0 i =
        -dt * JyStar i - (((B0 i + B1 i) / 2 - (B0 (i - 1) + B1 (i - 1)) / 2) / dx) * dt) ∧
      (∀ i : ZMod Nx, B1 i - B0 i =
        -dt * (((Ey0 (i + 1) + Ey1 (i + 1)) / 2 - (Ey0 i + Ey1 i) / 2) / dx))) ↔
    ((∀ i : ZMod Nx, vm1TridiagOp (dt ^ 2 / (4 * dx ^ 2)) Ey1 i =
        vm1TridiagRHS dt dx Ey0 B0 JyStar i) ∧
      (∀ i : ZMod Nx, B1 i =
        B0 i - dt * (((Ey0 (i + 1) + Ey1 (i + 1)) / 2 - (Ey0 i + Ey1 i) / 2) / dx))) := by
  constructor
  · rintro ⟨hEy, hB⟩
    have hB_eq : ∀ i : ZMod Nx, B1 i =
        B0 i - dt * (((Ey0 (i + 1) + Ey1 (i + 1)) / 2 - (Ey0 i + Ey1 i) / 2) / dx) := fun i ↦ by
      linarith [hB i]
    refine ⟨fun i ↦ ?_, hB_eq⟩
    have hEyi := hEy i
    rw [hB_eq i, hB_eq (i - 1), sub_add_cancel] at hEyi
    dsimp only [vm1TridiagOp, vm1TridiagRHS]
    have h_alg : Ey1 i - Ey0 i -
        (-dt * JyStar i -
          ((B0 i + (B0 i - dt * (((Ey0 (i + 1) + Ey1 (i + 1)) / 2 - (Ey0 i + Ey1 i) / 2) / dx))) /
              2 -
            (B0 (i - 1) + (B0 (i - 1) - dt * (((Ey0 i + Ey1 i) / 2 -
              (Ey0 (i - 1) + Ey1 (i - 1)) / 2) / dx))) / 2) / dx * dt) = 0 := by
      linarith
    have h_diff : vm1TridiagOp (dt ^ 2 / (4 * dx ^ 2)) Ey1 i -
        vm1TridiagRHS dt dx Ey0 B0 JyStar i = 0 := by
      dsimp only [vm1TridiagOp, vm1TridiagRHS]
      calc
        _ = Ey1 i - Ey0 i - (-dt * JyStar i -
            ((B0 i + (B0 i - dt * (((Ey0 (i + 1) + Ey1 (i + 1)) / 2 - (Ey0 i + Ey1 i) / 2) / dx))) /
                2 -
              (B0 (i - 1) + (B0 (i - 1) - dt * (((Ey0 i + Ey1 i) / 2 -
                (Ey0 (i - 1) + Ey1 (i - 1)) / 2) / dx))) / 2) / dx * dt) := by
          field_simp; ring
        _ = 0 := h_alg
    exact sub_eq_zero.mp h_diff
  · rintro ⟨hTri, hB_eq⟩
    refine ⟨fun i ↦ ?_, fun i ↦ by linarith [hB_eq i]⟩
    have hT := hTri i
    rw [hB_eq i, hB_eq (i - 1), sub_add_cancel]
    have h_diff : Ey1 i - Ey0 i - (-dt * JyStar i -
        ((B0 i + (B0 i - dt * (((Ey0 (i + 1) + Ey1 (i + 1)) / 2 - (Ey0 i + Ey1 i) / 2) / dx))) /
            2 -
          (B0 (i - 1) + (B0 (i - 1) - dt * (((Ey0 i + Ey1 i) / 2 -
            (Ey0 (i - 1) + Ey1 (i - 1)) / 2) / dx))) / 2) / dx * dt) = 0 := by
      calc
        _ = vm1TridiagOp (dt ^ 2 / (4 * dx ^ 2)) Ey1 i -
            vm1TridiagRHS dt dx Ey0 B0 JyStar i := by
          dsimp only [vm1TridiagOp, vm1TridiagRHS]
          field_simp; ring
        _ = 0 := sub_eq_zero.mpr hT
    linarith

/-- Energy identity for the periodic tridiagonal operator `vm1TridiagOp`:
$\sum_i u_i (L_k u)_i = \sum_i u_i^2 + k \sum_i (u_{i+1} - u_i)^2$. -/
theorem vm1TridiagOp_inner_eq (k : ℝ) {Nx : ℕ} [NeZero Nx] (u : ZMod Nx → ℝ) :
    (∑ i : ZMod Nx, u i * vm1TridiagOp k u i) =
      (∑ i : ZMod Nx, u i ^ 2) + k * ∑ i : ZMod Nx, (u (i + 1) - u i) ^ 2 := by
  have hshift1 : (∑ i : ZMod Nx, u i * u (i - 1)) = ∑ i : ZMod Nx, u (i + 1) * u i := by
    refine Fintype.sum_bijective (fun i : ZMod Nx ↦ i - 1) (Equiv.subRight (1 : ZMod Nx)).bijective
      _ _ fun i ↦ ?_
    rw [sub_add_cancel]
  have hL : (∑ i : ZMod Nx, u i * vm1TridiagOp k u i) =
      (∑ i : ZMod Nx, u i ^ 2) +
        k * (2 * (∑ i : ZMod Nx, u i ^ 2) - (∑ i : ZMod Nx, u i * u (i - 1)) -
          ∑ i : ZMod Nx, u i * u (i + 1)) := by
    have hterm : ∀ i : ZMod Nx, u i * vm1TridiagOp k u i =
        u i ^ 2 + k * (2 * u i ^ 2) - k * (u i * u (i - 1)) - k * (u i * u (i + 1)) := fun i ↦ by
      dsimp only [vm1TridiagOp]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hR : (∑ i : ZMod Nx, (u (i + 1) - u i) ^ 2) =
      (∑ i : ZMod Nx, u (i + 1) ^ 2) + (∑ i : ZMod Nx, u i ^ 2) -
        2 * ∑ i : ZMod Nx, u (i + 1) * u i := by
    have hsq : ∀ i : ZMod Nx,
        (u (i + 1) - u i) ^ 2 = u (i + 1) ^ 2 + u i ^ 2 - 2 * (u (i + 1) * u i) :=
      fun i ↦ by ring
    simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hshift2 : (∑ i : ZMod Nx, u (i + 1) ^ 2) = ∑ i : ZMod Nx, u i ^ 2 :=
    Fintype.sum_bijective (fun i : ZMod Nx ↦ i + 1) (Equiv.addRight (1 : ZMod Nx)).bijective
      _ _ fun _ ↦ rfl
  have hcomm : (∑ i : ZMod Nx, u i * u (i + 1)) = ∑ i : ZMod Nx, u (i + 1) * u i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hL, hR, hshift1, hshift2, hcomm]
  ring

/-- For $k \ge 0$ (in particular $k = \Delta t^2 / (4\Delta x^2)$), the periodic tridiagonal
operator `vm1TridiagOp k` is strictly positive definite and hence injective. -/
theorem vm1TridiagOp_injective {k : ℝ} (hk : 0 ≤ k) {Nx : ℕ} [NeZero Nx] :
    Function.Injective (vm1TridiagOp k (Nx := Nx)) := by
  intro u v huv
  have hdiff : vm1TridiagOp k (fun i ↦ u i - v i) = 0 := by
    ext i; have hi := congr_fun huv i
    dsimp only [vm1TridiagOp] at hi ⊢; simp only [Pi.zero_apply]; linarith
  have hinner := vm1TridiagOp_inner_eq k (fun i ↦ u i - v i)
  rw [hdiff] at hinner
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hinner
  have hsum1 : 0 ≤ ∑ i : ZMod Nx, (u i - v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hsum2 : 0 ≤ ∑ i : ZMod Nx, ((u (i + 1) - v (i + 1)) - (u i - v i)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hzero_sum : (∑ i : ZMod Nx, (u i - v i) ^ 2) = 0 := by nlinarith
  ext i
  have hsq_zero : (u i - v i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hzero_sum i (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

/-- One full time step of Scheme VM-I (`\label{subsec:VM-I}`, eqs. `(3.5a)`–`(3.5j)`):
relates $(x^n, v_x^n, v_y^n, E_x^n, E_y^n, B^n, r_x^n, r_y^n)$ to
$(x^{n+1}, v_x^{n+1}, v_y^{n+1}, E_x^{n+1}, E_y^{n+1}, B^{n+1}, r_x^{n+1}, r_y^{n+1})$. -/
def IsVM1Step (dt dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω : Fin Np → ℝ)
    (x0 vx0 vy0 : Fin Np → ℝ) (Ex0 Ey0 B0 : ZMod Nx → ℝ) (rx0 ry0 : ℝ)
    (x1 vx1 vy1 : Fin Np → ℝ) (Ex1 Ey1 B1 : ZMod Nx → ℝ) (rx1 ry1 : ℝ) : Prop :=
  let vxs : Fin Np → ℝ := fun p ↦
    vm1PredictorVx dt (vx0 p) (vy0 p) (vmParticleEx dx m Ex0 (x0 p))
      (vmParticleEy dx m Ey0 (x0 p)) (vmParticleB dx m B0 (x0 p))
  let vys : Fin Np → ℝ := fun p ↦
    vm1PredictorVy dt (vx0 p) (vy0 p) (vmParticleEx dx m Ex0 (x0 p))
      (vmParticleEy dx m Ey0 (x0 p)) (vmParticleB dx m B0 (x0 p))
  let xMid : Fin Np → ℝ := fun p ↦ (x0 p + x1 p) / 2
  let vxMid : Fin Np → ℝ := fun p ↦ (vx0 p + vx1 p) / 2
  let vyMid : Fin Np → ℝ := fun p ↦ (vy0 p + vy1 p) / 2
  let ExMid : ZMod Nx → ℝ := fun i ↦ (Ex0 i + Ex1 i) / 2
  let EyMid : ZMod Nx → ℝ := fun i ↦ (Ey0 i + Ey1 i) / 2
  let BMid : ZMod Nx → ℝ := fun i ↦ (B0 i + B1 i) / 2
  let rxMid : ℝ := (rx0 + rx1) / 2
  let ryMid : ℝ := (ry0 + ry1) / 2
  (∀ p : Fin Np, x1 p - x0 p = dt * vxs p) ∧
  (∀ i : ZMod Nx, Ex1 i - Ex0 i = -dt * vbCurrent dt dx m ω x0 x1 i) ∧
  (∀ i : ZMod Nx, Ey1 i - Ey0 i =
    -dt * vm1StaggeredCurrentY dx m ω xMid vys i - ((BMid i - BMid (i - 1)) / dx) * dt) ∧
  (∀ i : ZMod Nx, B1 i - B0 i = -dt * ((EyMid (i + 1) - EyMid i) / dx)) ∧
  (∀ p : Fin Np, vx1 p - vx0 p =
    dt * vmParticleEx dx m ExMid (xMid p) + dt * vmParticleB dx m BMid (xMid p) * vyMid p) ∧
  (∀ p : Fin Np, vy1 p - vy0 p =
    dt * vmParticleEy dx m EyMid (xMid p) - dt * vmParticleB dx m BMid (xMid p) * vxMid p) ∧
  (rx1 - rx0 = -(dt / (2 * rxMid)) *
    ∑ i : ZMod Nx, ∑ p : Fin Np,
      ω p * ExMid i * vxMid p * periodicBSpline dx Nx m (cellCenterNode dx i - xMid p)) ∧
  (ry1 - ry0 =
    -(dt / (2 * ryMid)) *
      ∑ i : ZMod Nx, ∑ p : Fin Np,
        ω p * EyMid i * vyMid p * periodicBSpline dx Nx m (interfaceNode dx i - xMid p) -
    (dt / (2 * ryMid)) *
      ∑ i : ZMod Nx, EyMid i * (BMid i - BMid (i - 1)))

/-- Constructive one-step update map of Scheme VM-I given the tridiagonal transverse electric field
solution `Ey1` of `(3.9)`. -/
def vm1Step (dt dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω : Fin Np → ℝ)
    (x0 vx0 vy0 : Fin Np → ℝ) (Ex0 Ey0 B0 : ZMod Nx → ℝ) (rx0 ry0 : ℝ)
    (Ey1 : ZMod Nx → ℝ) :
    (Fin Np → ℝ) × (Fin Np → ℝ) × (Fin Np → ℝ) ×
      (ZMod Nx → ℝ) × (ZMod Nx → ℝ) × (ZMod Nx → ℝ) × ℝ × ℝ :=
  let vxs : Fin Np → ℝ := fun p ↦
    vm1PredictorVx dt (vx0 p) (vy0 p) (vmParticleEx dx m Ex0 (x0 p))
      (vmParticleEy dx m Ey0 (x0 p)) (vmParticleB dx m B0 (x0 p))
  let x1 : Fin Np → ℝ := fun p ↦ x0 p + dt * vxs p
  let Ex1 : ZMod Nx → ℝ := fun i ↦ Ex0 i - dt * vbCurrent dt dx m ω x0 x1 i
  let EyMid : ZMod Nx → ℝ := fun i ↦ (Ey0 i + Ey1 i) / 2
  let B1 : ZMod Nx → ℝ := fun i ↦ B0 i - dt * ((EyMid (i + 1) - EyMid i) / dx)
  let xMid : Fin Np → ℝ := fun p ↦ (x0 p + x1 p) / 2
  let ExMid : ZMod Nx → ℝ := fun i ↦ (Ex0 i + Ex1 i) / 2
  let BMid : ZMod Nx → ℝ := fun i ↦ (B0 i + B1 i) / 2
  let vx1 : Fin Np → ℝ := fun p ↦
    vm1NextVx dt (vx0 p) (vy0 p) (vmParticleEx dx m ExMid (xMid p))
      (vmParticleEy dx m EyMid (xMid p)) (vmParticleB dx m BMid (xMid p))
  let vy1 : Fin Np → ℝ := fun p ↦
    vm1NextVy dt (vx0 p) (vy0 p) (vmParticleEx dx m ExMid (xMid p))
      (vmParticleEy dx m EyMid (xMid p)) (vmParticleB dx m BMid (xMid p))
  let vxMid : Fin Np → ℝ := fun p ↦ (vx0 p + vx1 p) / 2
  let vyMid : Fin Np → ℝ := fun p ↦ (vy0 p + vy1 p) / 2
  let Sx : ℝ := ∑ i : ZMod Nx, ∑ p : Fin Np,
    ω p * ExMid i * vxMid p * periodicBSpline dx Nx m (cellCenterNode dx i - xMid p)
  let Sy : ℝ :=
    (∑ i : ZMod Nx, ∑ p : Fin Np,
      ω p * EyMid i * vyMid p * periodicBSpline dx Nx m (interfaceNode dx i - xMid p)) +
    (∑ i : ZMod Nx, EyMid i * (BMid i - BMid (i - 1)))
  let rx1 : ℝ := rx0 - dt * Sx / (rx0 + Real.sqrt (rx0 ^ 2 - dt * Sx))
  let ry1 : ℝ := ry0 - dt * Sy / (ry0 + Real.sqrt (ry0 ^ 2 - dt * Sy))
  (x1, vx1, vy1, Ex1, Ey1, B1, rx1, ry1)

/-- When `Ey1` solves the tridiagonal system `(3.9)`, `rx0 > 0`, `ry0 > 0`, and the radicands
`rx0 ^ 2 - dt * Sx > 0` and `ry0 ^ 2 - dt * Sy > 0`, `vm1Step` satisfies `IsVM1Step`. -/
theorem vm1Step_isVM1Step {dt dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx] (m : ℕ)
    (ω : Fin Np → ℝ)
    (x0 vx0 vy0 : Fin Np → ℝ) (Ex0 Ey0 B0 : ZMod Nx → ℝ) (rx0 ry0 : ℝ) (Ey1 : ZMod Nx → ℝ)
    (hrx0 : 0 < rx0) (hry0 : 0 < ry0)
    (hTri : ∀ i : ZMod Nx,
      let vxs : Fin Np → ℝ := fun p ↦
        vm1PredictorVx dt (vx0 p) (vy0 p) (vmParticleEx dx m Ex0 (x0 p))
          (vmParticleEy dx m Ey0 (x0 p)) (vmParticleB dx m B0 (x0 p))
      let vys : Fin Np → ℝ := fun p ↦
        vm1PredictorVy dt (vx0 p) (vy0 p) (vmParticleEx dx m Ex0 (x0 p))
          (vmParticleEy dx m Ey0 (x0 p)) (vmParticleB dx m B0 (x0 p))
      let x1 : Fin Np → ℝ := fun p ↦ x0 p + dt * vxs p
      let xMid : Fin Np → ℝ := fun p ↦ (x0 p + x1 p) / 2
      vm1TridiagOp (dt ^ 2 / (4 * dx ^ 2)) Ey1 i =
        vm1TridiagRHS dt dx Ey0 B0 (vm1StaggeredCurrentY dx m ω xMid vys) i)
    (hradx :
      let out := vm1Step dt dx m ω x0 vx0 vy0 Ex0 Ey0 B0 rx0 ry0 Ey1
      let x1 := out.1; let vx1 := out.2.1; let Ex1 := out.2.2.2.1
      let xMid := fun p ↦ (x0 p + x1 p) / 2; let vxMid := fun p ↦ (vx0 p + vx1 p) / 2
      let ExMid := fun i ↦ (Ex0 i + Ex1 i) / 2
      0 < rx0 ^ 2 - dt * ∑ i : ZMod Nx, ∑ p : Fin Np,
        ω p * ExMid i * vxMid p * periodicBSpline dx Nx m (cellCenterNode dx i - xMid p))
    (hrady :
      let out := vm1Step dt dx m ω x0 vx0 vy0 Ex0 Ey0 B0 rx0 ry0 Ey1
      let x1 := out.1; let vy1 := out.2.2.1; let B1 := out.2.2.2.2.2.1
      let xMid := fun p ↦ (x0 p + x1 p) / 2; let vyMid := fun p ↦ (vy0 p + vy1 p) / 2
      let EyMid := fun i ↦ (Ey0 i + Ey1 i) / 2; let BMid := fun i ↦ (B0 i + B1 i) / 2
      0 < ry0 ^ 2 - dt * ((∑ i : ZMod Nx, ∑ p : Fin Np,
        ω p * EyMid i * vyMid p * periodicBSpline dx Nx m (interfaceNode dx i - xMid p)) +
        ∑ i : ZMod Nx, EyMid i * (BMid i - BMid (i - 1)))) :
    let out := vm1Step dt dx m ω x0 vx0 vy0 Ex0 Ey0 B0 rx0 ry0 Ey1
    IsVM1Step dt dx m ω x0 vx0 vy0 Ex0 Ey0 B0 rx0 ry0
      out.1 out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2.1 out.2.2.2.2.2.1
      out.2.2.2.2.2.2.1 out.2.2.2.2.2.2.2 := by
  dsimp only [vm1Step, IsVM1Step] at hradx hrady ⊢
  set vxs : Fin Np → ℝ := fun p ↦
    vm1PredictorVx dt (vx0 p) (vy0 p) (vmParticleEx dx m Ex0 (x0 p))
      (vmParticleEy dx m Ey0 (x0 p)) (vmParticleB dx m B0 (x0 p))
  set vys : Fin Np → ℝ := fun p ↦
    vm1PredictorVy dt (vx0 p) (vy0 p) (vmParticleEx dx m Ex0 (x0 p))
      (vmParticleEy dx m Ey0 (x0 p)) (vmParticleB dx m B0 (x0 p))
  set x1 : Fin Np → ℝ := fun p ↦ x0 p + dt * vxs p
  set Ex1 : ZMod Nx → ℝ := fun i ↦ Ex0 i - dt * vbCurrent dt dx m ω x0 x1 i
  set EyMid : ZMod Nx → ℝ := fun i ↦ (Ey0 i + Ey1 i) / 2
  set B1 : ZMod Nx → ℝ := fun i ↦ B0 i - dt * ((EyMid (i + 1) - EyMid i) / dx)
  have hfield := (vm1_field_iff_tridiagonal hdx Ey0 Ey1 B0 B1
    (vm1StaggeredCurrentY dx m ω (fun p ↦ (x0 p + x1 p) / 2) vys)).mpr ⟨hTri, fun _ ↦ rfl⟩
  refine ⟨fun p ↦ by ring, fun i ↦ by ring, hfield.1, hfield.2, ?_, ?_, ?_, ?_⟩
  · intro p
    exact (vm1NextV_spec dt (vx0 p) (vy0 p)
      (vmParticleEx dx m (fun i ↦ (Ex0 i + Ex1 i) / 2) ((x0 p + x1 p) / 2))
      (vmParticleEy dx m EyMid ((x0 p + x1 p) / 2))
      (vmParticleB dx m (fun i ↦ (B0 i + B1 i) / 2) ((x0 p + x1 p) / 2))).1
  · intro p
    exact (vm1NextV_spec dt (vx0 p) (vy0 p)
      (vmParticleEx dx m (fun i ↦ (Ex0 i + Ex1 i) / 2) ((x0 p + x1 p) / 2))
      (vmParticleEy dx m EyMid ((x0 p + x1 p) / 2))
      (vmParticleB dx m (fun i ↦ (B0 i + B1 i) / 2) ((x0 p + x1 p) / 2))).2
  · set Sx : ℝ := ∑ i : ZMod Nx, ∑ p : Fin Np,
      ω p * ((Ex0 i + Ex1 i) / 2) * ((vx0 p +
        vm1NextVx dt (vx0 p) (vy0 p)
          (vmParticleEx dx m (fun i ↦ (Ex0 i + Ex1 i) / 2) ((x0 p + x1 p) / 2))
          (vmParticleEy dx m EyMid ((x0 p + x1 p) / 2))
          (vmParticleB dx m (fun i ↦ (B0 i + B1 i) / 2) ((x0 p + x1 p) / 2))) / 2) *
        periodicBSpline dx Nx m (cellCenterNode dx i - (x0 p + x1 p) / 2)
    have hden : rx0 + Real.sqrt (rx0 ^ 2 - dt * Sx) ≠ 0 := by
      have : 0 < Real.sqrt (rx0 ^ 2 - dt * Sx) := Real.sqrt_pos.mpr hradx
      linarith
    have hsq : Real.sqrt (rx0 ^ 2 - dt * Sx) ^ 2 = rx0 ^ 2 - dt * Sx :=
      Real.sq_sqrt hradx.le
    have hden2 : rx0 * (rx0 + Real.sqrt (rx0 ^ 2 - dt * Sx)) +
        (rx0 * (rx0 + Real.sqrt (rx0 ^ 2 - dt * Sx)) - dt * Sx) ≠ 0 := by
      have hid : rx0 * (rx0 + Real.sqrt (rx0 ^ 2 - dt * Sx)) +
          (rx0 * (rx0 + Real.sqrt (rx0 ^ 2 - dt * Sx)) - dt * Sx) =
          (rx0 + Real.sqrt (rx0 ^ 2 - dt * Sx)) ^ 2 := by
        ring_nf; rw [hsq]; ring
      rw [hid]
      exact pow_ne_zero 2 hden
    field_simp
    ring_nf
    rw [hsq]
    ring
  · set Sy : ℝ :=
      (∑ i : ZMod Nx, ∑ p : Fin Np,
        ω p * EyMid i * ((vy0 p +
          vm1NextVy dt (vx0 p) (vy0 p)
            (vmParticleEx dx m (fun i ↦ (Ex0 i + Ex1 i) / 2) ((x0 p + x1 p) / 2))
            (vmParticleEy dx m EyMid ((x0 p + x1 p) / 2))
            (vmParticleB dx m (fun i ↦ (B0 i + B1 i) / 2) ((x0 p + x1 p) / 2))) / 2) *
          periodicBSpline dx Nx m (interfaceNode dx i - (x0 p + x1 p) / 2)) +
      (∑ i : ZMod Nx, EyMid i * ((B0 i + B1 i) / 2 - (B0 (i - 1) + B1 (i - 1)) / 2))
    have hden : ry0 + Real.sqrt (ry0 ^ 2 - dt * Sy) ≠ 0 := by
      have : 0 < Real.sqrt (ry0 ^ 2 - dt * Sy) := Real.sqrt_pos.mpr hrady
      linarith
    have hsq : Real.sqrt (ry0 ^ 2 - dt * Sy) ^ 2 = ry0 ^ 2 - dt * Sy :=
      Real.sq_sqrt hrady.le
    have hden2 : ry0 * (ry0 + Real.sqrt (ry0 ^ 2 - dt * Sy)) +
        (ry0 * (ry0 + Real.sqrt (ry0 ^ 2 - dt * Sy)) - dt * Sy) ≠ 0 := by
      have hid : ry0 * (ry0 + Real.sqrt (ry0 ^ 2 - dt * Sy)) +
          (ry0 * (ry0 + Real.sqrt (ry0 ^ 2 - dt * Sy)) - dt * Sy) =
          (ry0 + Real.sqrt (ry0 ^ 2 - dt * Sy)) ^ 2 := by
        ring_nf; rw [hsq]; ring
      rw [hid]
      exact pow_ne_zero 2 hden
    have hrhs :
        -(dt / (2 * ((ry0 + (ry0 - dt * Sy / (ry0 + Real.sqrt (ry0 ^ 2 - dt * Sy)))) / 2))) *
          (∑ i : ZMod Nx, ∑ p : Fin Np,
            ω p * EyMid i * ((vy0 p +
              vm1NextVy dt (vx0 p) (vy0 p)
                (vmParticleEx dx m (fun i ↦ (Ex0 i + Ex1 i) / 2) ((x0 p + x1 p) / 2))
                (vmParticleEy dx m EyMid ((x0 p + x1 p) / 2))
                (vmParticleB dx m (fun i ↦ (B0 i + B1 i) / 2) ((x0 p + x1 p) / 2))) / 2) *
              periodicBSpline dx Nx m (interfaceNode dx i - (x0 p + x1 p) / 2)) -
        (dt / (2 * ((ry0 + (ry0 - dt * Sy / (ry0 + Real.sqrt (ry0 ^ 2 - dt * Sy)))) / 2))) *
          (∑ i : ZMod Nx, EyMid i * ((B0 i + B1 i) / 2 - (B0 (i - 1) + B1 (i - 1)) / 2)) =
        -(dt / (2 * ((ry0 + (ry0 - dt * Sy / (ry0 + Real.sqrt (ry0 ^ 2 - dt * Sy)))) / 2))) *
          Sy := by
      dsimp only [Sy]; ring
    rw [hrhs]
    field_simp
    ring_nf
    rw [hsq]
    ring

/-- **Proposition 3.1 (Modified energy conservation, single step)**: along any step of Scheme
VM-I with $\Delta x \ne 0$ and $r_x^{n+1/2} \ne 0$, $r_y^{n+1/2} \ne 0$, the total modified
energy $\tilde{\mathcal{E}}_T^{n+1} = \tilde{\mathcal{E}}_T^n$ is preserved exactly. -/
theorem vm1_modifiedEnergy_preserved_step {dt dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx]
    (m : ℕ) (ω : Fin Np → ℝ)
    (x0 vx0 vy0 : Fin Np → ℝ) (Ex0 Ey0 B0 : ZMod Nx → ℝ) (rx0 ry0 C0 : ℝ)
    (x1 vx1 vy1 : Fin Np → ℝ) (Ex1 Ey1 B1 : ZMod Nx → ℝ) (rx1 ry1 : ℝ)
    (hrxMid : (rx0 + rx1) / 2 ≠ 0) (hryMid : (ry0 + ry1) / 2 ≠ 0)
    (hstep : IsVM1Step dt dx m ω x0 vx0 vy0 Ex0 Ey0 B0 rx0 ry0 x1 vx1 vy1 Ex1 Ey1 B1 rx1 ry1) :
    vmModifiedEnergy dx ω vx1 vy1 B1 rx1 ry1 C0 =
      vmModifiedEnergy dx ω vx0 vy0 B0 rx0 ry0 C0 := by
  rcases hstep with ⟨_, _, _, hB, hvx, hvy, hrx, hry⟩
  dsimp only at hB hvx hvy hrx hry
  set xMid : Fin Np → ℝ := fun p ↦ (x0 p + x1 p) / 2
  set vxMid : Fin Np → ℝ := fun p ↦ (vx0 p + vx1 p) / 2
  set vyMid : Fin Np → ℝ := fun p ↦ (vy0 p + vy1 p) / 2
  set ExMid : ZMod Nx → ℝ := fun i ↦ (Ex0 i + Ex1 i) / 2
  set EyMid : ZMod Nx → ℝ := fun i ↦ (Ey0 i + Ey1 i) / 2
  set BMid : ZMod Nx → ℝ := fun i ↦ (B0 i + B1 i) / 2
  have hkin_diff : vmKineticEnergy ω vx1 vy1 - vmKineticEnergy ω vx0 vy0 =
      dt * (∑ p : Fin Np, ω p * vxMid p * vmParticleEx dx m ExMid (xMid p)) +
      dt * (∑ p : Fin Np, ω p * vyMid p * vmParticleEy dx m EyMid (xMid p)) := by
    have hterm : ∀ p : Fin Np,
        (1 / 2 : ℝ) * (ω p * (vx1 p ^ 2 + vy1 p ^ 2)) -
          (1 / 2 : ℝ) * (ω p * (vx0 p ^ 2 + vy0 p ^ 2)) =
        dt * (ω p * vxMid p * vmParticleEx dx m ExMid (xMid p)) +
          dt * (ω p * vyMid p * vmParticleEy dx m EyMid (xMid p)) := by
      intro p
      have hsqx : vx1 p ^ 2 - vx0 p ^ 2 = 2 * vxMid p * (vx1 p - vx0 p) := by
        dsimp only [vxMid]; ring
      have hsqy : vy1 p ^ 2 - vy0 p ^ 2 = 2 * vyMid p * (vy1 p - vy0 p) := by
        dsimp only [vyMid]; ring
      have h1 : (1 / 2 : ℝ) * (ω p * (vx1 p ^ 2 + vy1 p ^ 2)) -
          (1 / 2 : ℝ) * (ω p * (vx0 p ^ 2 + vy0 p ^ 2)) =
          ω p * vxMid p * (vx1 p - vx0 p) + ω p * vyMid p * (vy1 p - vy0 p) := by
        calc
          _ = (1 / 2 : ℝ) * ω p * ((vx1 p ^ 2 - vx0 p ^ 2) + (vy1 p ^ 2 - vy0 p ^ 2)) := by ring
          _ = (1 / 2 : ℝ) * ω p * (2 * vxMid p * (vx1 p - vx0 p) +
              2 * vyMid p * (vy1 p - vy0 p)) := by rw [hsqx, hsqy]
          _ = ω p * vxMid p * (vx1 p - vx0 p) + ω p * vyMid p * (vy1 p - vy0 p) := by ring
      rw [h1, hvx p, hvy p]; ring
    dsimp only [vmKineticEnergy]
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_congr rfl fun p _ ↦ by rw [mul_sub, hterm p],
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hrx_diff : rx1 ^ 2 - rx0 ^ 2 =
      -dt * (∑ p : Fin Np, ω p * vxMid p * vmParticleEx dx m ExMid (xMid p)) := by
    have hsq : rx1 ^ 2 - rx0 ^ 2 = 2 * ((rx0 + rx1) / 2) * (rx1 - rx0) := by ring
    rw [hsq, hrx]
    have hswap : (∑ i : ZMod Nx, ∑ p : Fin Np,
        ω p * ExMid i * vxMid p * periodicBSpline dx Nx m (cellCenterNode dx i - xMid p)) =
        ∑ p : Fin Np, ω p * vxMid p * vmParticleEx dx m ExMid (xMid p) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [vmParticleEx_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← periodicBSpline_neg dx Nx m (cellCenterNode dx i - xMid p),
        (by ring : -(cellCenterNode dx i - xMid p) = xMid p - cellCenterNode dx i)]
      ring
    have hrx_ne : rx0 + rx1 ≠ 0 := by
      intro h0; apply hrxMid; rw [h0, zero_div]
    have h1 : 2 * ((rx0 + rx1) / 2) * (-(dt / (2 * ((rx0 + rx1) / 2)))) = -dt := by
      field_simp
    rw [hswap, ← mul_assoc, h1]
  have hry_diff : ry1 ^ 2 - ry0 ^ 2 =
      -dt * (∑ p : Fin Np, ω p * vyMid p * vmParticleEy dx m EyMid (xMid p)) -
      dt * (∑ i : ZMod Nx, EyMid i * (BMid i - BMid (i - 1))) := by
    have hsq : ry1 ^ 2 - ry0 ^ 2 = 2 * ((ry0 + ry1) / 2) * (ry1 - ry0) := by ring
    rw [hsq, hry]
    have hswap : (∑ i : ZMod Nx, ∑ p : Fin Np,
        ω p * EyMid i * vyMid p * periodicBSpline dx Nx m (interfaceNode dx i - xMid p)) =
        ∑ p : Fin Np, ω p * vyMid p * vmParticleEy dx m EyMid (xMid p) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [vmParticleEy_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← periodicBSpline_neg dx Nx m (interfaceNode dx i - xMid p),
        (by ring : -(interfaceNode dx i - xMid p) = xMid p - interfaceNode dx i)]
      ring
    have hry_ne : ry0 + ry1 ≠ 0 := by
      intro h0; apply hryMid; rw [h0, zero_div]
    have h1 : 2 * ((ry0 + ry1) / 2) * (-(dt / (2 * ((ry0 + ry1) / 2)))) = -dt := by
      field_simp
    have h2 : 2 * ((ry0 + ry1) / 2) * (dt / (2 * ((ry0 + ry1) / 2))) = dt := by
      field_simp
    rw [hswap, mul_sub, ← mul_assoc, h1, ← mul_assoc, h2]
  have hmag_diff : vmMagneticEnergy dx B1 - vmMagneticEnergy dx B0 =
      dt * (∑ i : ZMod Nx, EyMid i * (BMid i - BMid (i - 1))) := by
    simp only [vmMagneticEnergy]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : ZMod Nx, B1 i ^ 2 * dx - B0 i ^ 2 * dx =
        2 * dx * (BMid i * (B1 i - B0 i)) := fun i ↦ by dsimp only [BMid]; ring
    simp_rw [hterm, hB]
    have hterm2 : ∀ i : ZMod Nx, 2 * dx * (BMid i * (-dt * ((EyMid (i + 1) - EyMid i) / dx))) =
        (-2 * dt) * (BMid i * (EyMid (i + 1) - EyMid i)) := fun i ↦ by field_simp
    have hsum2 : (∑ i : ZMod Nx, 2 * dx * (BMid i * (-dt * ((EyMid (i + 1) - EyMid i) / dx)))) =
        ∑ i : ZMod Nx, (-2 * dt) * (BMid i * (EyMid (i + 1) - EyMid i)) :=
      Finset.sum_congr rfl fun i _ ↦ hterm2 i
    rw [hsum2, ← Finset.mul_sum, sum_yee_curl_sbp BMid EyMid]
    ring
  dsimp only [vmModifiedEnergy]
  linarith

/-- **Proposition 3.1 (Modified energy conservation over $n$ steps)**: for any sequence of VM-I
iterates with nonvanishing midpoint SAVs, $\tilde{\mathcal{E}}_T^n = \tilde{\mathcal{E}}_T^0$ for
all $n \in \mathbb{N}$. -/
theorem vm1_modifiedEnergy_preserved {dt dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx]
    (m : ℕ) (ω : Fin Np → ℝ)
    (x vx vy : ℕ → Fin Np → ℝ) (Ex Ey B : ℕ → ZMod Nx → ℝ) (rx ry : ℕ → ℝ) (C0 : ℝ)
    (hsteps : ∀ n : ℕ,
      (rx n + rx (n + 1)) / 2 ≠ 0 ∧ (ry n + ry (n + 1)) / 2 ≠ 0 ∧
      IsVM1Step dt dx m ω (x n) (vx n) (vy n) (Ex n) (Ey n) (B n) (rx n) (ry n)
        (x (n + 1)) (vx (n + 1)) (vy (n + 1)) (Ex (n + 1)) (Ey (n + 1)) (B (n + 1))
        (rx (n + 1)) (ry (n + 1))) (n : ℕ) :
    vmModifiedEnergy dx ω (vx n) (vy n) (B n) (rx n) (ry n) C0 =
      vmModifiedEnergy dx ω (vx 0) (vy 0) (B 0) (rx 0) (ry 0) C0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rcases hsteps k with ⟨hrxk, hryk, hsk⟩
    exact (vm1_modifiedEnergy_preserved_step hdx m ω (x k) (vx k) (vy k) (Ex k) (Ey k) (B k)
      (rx k) (ry k) C0 (x (k + 1)) (vx (k + 1)) (vy (k + 1)) (Ex (k + 1)) (Ey (k + 1))
      (B (k + 1)) (rx (k + 1)) (ry (k + 1)) hrxk hryk hsk).trans ih

/-- **Proposition 3.1 (Discrete Gauss-law preservation, single step)**: when `dt ≠ 0`, `0 < dx`,
`[NeZero Nx]`, `2 ≤ m`, and $E_x^n$ satisfies Gauss's law, $E_x^{n+1}$ satisfies Gauss's law
$E_{x,i+1/2}^{n+1} - E_{x,i-1/2}^{n+1} = \Delta x(\rho_i^{n+1} - 1)$. -/
theorem vm1_gaussLaw_preserved_step {dt dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (hdt : dt ≠ 0)
    (hdx : 0 < dx) {m : ℕ} (hm : 2 ≤ m) (ω : Fin Np → ℝ)
    (x0 vx0 vy0 : Fin Np → ℝ) (Ex0 Ey0 B0 : ZMod Nx → ℝ) (rx0 ry0 : ℝ)
    (x1 vx1 vy1 : Fin Np → ℝ) (Ex1 Ey1 B1 : ZMod Nx → ℝ) (rx1 ry1 : ℝ)
    (hstep : IsVM1Step dt dx m ω x0 vx0 vy0 Ex0 Ey0 B0 rx0 ry0 x1 vx1 vy1 Ex1 Ey1 B1 rx1 ry1)
    (hgauss0 : SatisfiesDiscreteGaussLaw dx Ex0 (vaChargeDensity dx m ω x0)) :
    SatisfiesDiscreteGaussLaw dx Ex1 (vaChargeDensity dx m ω x1) := by
  rcases hstep with ⟨_, hEx, _⟩
  intro i
  have hcont := vaChargeDensity_sub_eq_vbCurrent_diff hdt hdx (by omega : 1 ≤ m) ω x0 x1 i
  have hEi := hEx i; have hEim1 := hEx (i - 1); have hgi := hgauss0 i
  have hdx_ne : dx ≠ 0 := hdx.ne'
  have hEdiff : Ex1 i - Ex1 (i - 1) = (Ex0 i - Ex0 (i - 1)) -
      dt * (vbCurrent dt dx m ω x0 x1 i - vbCurrent dt dx m ω x0 x1 (i - 1)) := by
    linarith
  have hmul : dx * (vaChargeDensity dx m ω x1 i - vaChargeDensity dx m ω x0 i) =
      -dt * (vbCurrent dt dx m ω x0 x1 i - vbCurrent dt dx m ω x0 x1 (i - 1)) := by
    rw [hcont]; field_simp
  linarith

/-- **Proposition 3.1 (Discrete Gauss-law preservation over $n$ steps)**:
$E_{x,i+1/2}^n - E_{x,i-1/2}^n = \Delta x(\rho_i^n - 1)$ holds for all $n \in \mathbb{N}$. -/
theorem vm1_gaussLaw_preserved {dt dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (hdt : dt ≠ 0) (hdx : 0 < dx)
    {m : ℕ} (hm : 2 ≤ m) (ω : Fin Np → ℝ)
    (x vx vy : ℕ → Fin Np → ℝ) (Ex Ey B : ℕ → ZMod Nx → ℝ) (rx ry : ℕ → ℝ)
    (hsteps : ∀ n : ℕ, IsVM1Step dt dx m ω (x n) (vx n) (vy n) (Ex n) (Ey n) (B n) (rx n) (ry n)
      (x (n + 1)) (vx (n + 1)) (vy (n + 1)) (Ex (n + 1)) (Ey (n + 1)) (B (n + 1))
      (rx (n + 1)) (ry (n + 1)))
    (hgauss0 : SatisfiesDiscreteGaussLaw dx (Ex 0) (vaChargeDensity dx m ω (x 0))) (n : ℕ) :
    SatisfiesDiscreteGaussLaw dx (Ex n) (vaChargeDensity dx m ω (x n)) := by
  induction n with
  | zero => exact hgauss0
  | succ k ih =>
    exact vm1_gaussLaw_preserved_step hdt hdx hm ω (x k) (vx k) (vy k) (Ex k) (Ey k) (B k)
      (rx k) (ry k) (x (k + 1)) (vx (k + 1)) (vy (k + 1)) (Ex (k + 1)) (Ey (k + 1))
      (B (k + 1)) (rx (k + 1)) (ry (k + 1)) (hsteps k) ih

/-- Non-vacuity witness for Scheme VM-I: on a 2-cell periodic domain ($N_x = 2$, $\Delta x = 1$)
with 2 equal-weight particles ($N_p = 2$, $\omega_p = 1$, $m = 2$, $\Delta t = 1/10$, $C_0 = 2$),
nonzero velocities ($v_{x,0} = \pm 1/2$, $v_{y,0} = \pm 1/3$), and nonzero guide magnetic field
($B_0 \equiv 1/5$), the initial discrete Poisson field satisfies Gauss's law, $E_y^{n+1} \equiv 0$
solves the periodic tridiagonal field system `(3.9)`, and `vm1Step` satisfies `IsVM1Step` with
exact conservation of modified energy and Gauss's law. -/
theorem vm1_nondegenerate_step_witness :
    let dx : ℝ := 1
    let dt : ℝ := 1 / 10
    let m : ℕ := 2
    let C0 : ℝ := 2
    let ω : Fin 2 → ℝ := fun _ ↦ 1
    let x0 : Fin 2 → ℝ := ![1 / 2, 3 / 2]
    let vx0 : Fin 2 → ℝ := ![1 / 2, -1 / 2]
    let vy0 : Fin 2 → ℝ := ![1 / 3, -1 / 3]
    let Ex0 : ZMod 2 → ℝ := discretePoissonField dx (vaChargeDensity dx m ω x0)
    let Ey0 : ZMod 2 → ℝ := fun _ ↦ 0
    let B0 : ZMod 2 → ℝ := fun _ ↦ 1 / 5
    let rx0 : ℝ := 2
    let ry0 : ℝ := 2
    let Ey1 : ZMod 2 → ℝ := fun _ ↦ 0
    let out := vm1Step dt dx m ω x0 vx0 vy0 Ex0 Ey0 B0 rx0 ry0 Ey1
    SatisfiesDiscreteGaussLaw dx Ex0 (vaChargeDensity dx m ω x0) ∧
    (let x1 := out.1; let vx1 := out.2.1; let Ex1 := out.2.2.2.1
     let xMid := fun p ↦ (x0 p + x1 p) / 2; let vxMid := fun p ↦ (vx0 p + vx1 p) / 2
     let ExMid := fun i ↦ (Ex0 i + Ex1 i) / 2
     0 < rx0 ^ 2 - dt * ∑ i : ZMod 2, ∑ p : Fin 2,
       ω p * ExMid i * vxMid p * periodicBSpline dx 2 m (cellCenterNode dx i - xMid p) →
     let vy1 := out.2.2.1; let B1 := out.2.2.2.2.2.1
     let vyMid := fun p ↦ (vy0 p + vy1 p) / 2
     let EyMid := fun i ↦ (Ey0 i + Ey1 i) / 2; let BMid := fun i ↦ (B0 i + B1 i) / 2
     0 < ry0 ^ 2 - dt * ((∑ i : ZMod 2, ∑ p : Fin 2,
       ω p * EyMid i * vyMid p * periodicBSpline dx 2 m (interfaceNode dx i - xMid p)) +
       ∑ i : ZMod 2, EyMid i * (BMid i - BMid (i - 1))) →
     (rx0 + out.2.2.2.2.2.2.1) / 2 ≠ 0 →
     (ry0 + out.2.2.2.2.2.2.2) / 2 ≠ 0 →
     IsVM1Step dt dx m ω x0 vx0 vy0 Ex0 Ey0 B0 rx0 ry0
       out.1 out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2.1 out.2.2.2.2.2.1
       out.2.2.2.2.2.2.1 out.2.2.2.2.2.2.2 ∧
     SatisfiesDiscreteGaussLaw dx out.2.2.2.1 (vaChargeDensity dx m ω out.1) ∧
     vmModifiedEnergy dx ω out.2.1 out.2.2.1 out.2.2.2.2.2.1
       out.2.2.2.2.2.2.1 out.2.2.2.2.2.2.2 C0 =
       vmModifiedEnergy dx ω vx0 vy0 B0 rx0 ry0 C0) := by
  intro dx dt m C0 ω x0 vx0 vy0 Ex0 Ey0 B0 rx0 ry0 Ey1 out
  have hdx : (0 : ℝ) < dx := by dsimp only [dx]; norm_num
  have hneutral : (∑ i : ZMod 2, (vaChargeDensity dx m ω x0 i - 1)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have htot := sum_vaChargeDensity_mul_dx (Nx := 2) hdx (by norm_num : 1 ≤ m) ω x0
    simp only [dx, mul_one, ω, Fin.sum_univ_two] at htot
    norm_num at htot ⊢; linarith
  have hgauss0 : SatisfiesDiscreteGaussLaw dx Ex0 (vaChargeDensity dx m ω x0) :=
    (discretePoisson_spec (by norm_num : dx ≠ 0) (vaChargeDensity dx m ω x0) hneutral).2.2
  refine ⟨hgauss0, fun hradx hrady hrxMid hryMid ↦ ?_⟩
  have hEx0_zero : ∀ i : ZMod 2, Ex0 i = 0 := by
    have hhalf : periodicBSpline dx 2 m (1 / 2) = 1 / 2 := by
      have hp := sum_periodicBSpline_interfaceNode (Nx := 2) hdx (by norm_num : 1 ≤ m) (1 / 2 : ℝ)
      have h01 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [h01, Finset.sum_pair (by decide)] at hp
      have h0 : interfaceNode dx (0 : ZMod 2) - 1 / 2 = -(1 / 2 : ℝ) := by
        rw [interfaceNode_apply]; dsimp only [dx]; simp
      have h1 : interfaceNode dx (1 : ZMod 2) - 1 / 2 = (1 / 2 : ℝ) := by
        rw [interfaceNode_apply]; dsimp only [dx]; simp [ZMod.val_one]; ring
      rw [h0, h1, periodicBSpline_neg] at hp
      linarith
    have hmhalf : periodicBSpline dx 2 m (-(1 / 2)) = 1 / 2 := by
      rw [periodicBSpline_neg, hhalf]
    have hρ0 : vaChargeDensity dx m ω x0 (0 : ZMod 2) = 1 := by
      rw [vaChargeDensity_apply]
      dsimp only [dx, ω, x0]
      rw [Fin.sum_univ_two]
      have ha0 : interfaceNode 1 (0 : ZMod 2) - (![(1 : ℝ) / 2, 3 / 2] 0) = -(1 / 2 : ℝ) := by
        rw [interfaceNode_apply]; simp
      have ha1 : interfaceNode 1 (0 : ZMod 2) - (![(1 : ℝ) / 2, 3 / 2] 1) =
          (1 / 2 : ℝ) - (2 : ℕ) * (1 : ℝ) := by
        rw [interfaceNode_apply]; simp; ring
      rw [ha0, ha1]
      have hper := periodicBSpline_add_period (by norm_num : (0 : ℝ) < 1) (Nx := 2) (m := m)
        ((1 / 2 : ℝ) - (2 : ℕ) * (1 : ℝ))
      rw [sub_add_cancel] at hper
      have h1 : periodicBSpline 1 2 m (1 / 2) = 1 / 2 := hhalf
      have h2 : periodicBSpline 1 2 m (-(1 / 2)) = 1 / 2 := hmhalf
      rw [← hper, h1, h2]; norm_num
    have hρ1 : vaChargeDensity dx m ω x0 (1 : ZMod 2) = 1 := by
      rw [vaChargeDensity_apply]
      dsimp only [dx, ω, x0]
      rw [Fin.sum_univ_two]
      have ha0 : interfaceNode 1 (1 : ZMod 2) - (![(1 : ℝ) / 2, 3 / 2] 0) = (1 / 2 : ℝ) := by
        rw [interfaceNode_apply]; simp [ZMod.val_one]; ring
      have ha1 : interfaceNode 1 (1 : ZMod 2) - (![(1 : ℝ) / 2, 3 / 2] 1) = -(1 / 2 : ℝ) := by
        rw [interfaceNode_apply]; simp [ZMod.val_one]; ring
      rw [ha0, ha1]
      have h1 : periodicBSpline 1 2 m (1 / 2) = 1 / 2 := hhalf
      have h2 : periodicBSpline 1 2 m (-(1 / 2)) = 1 / 2 := hmhalf
      rw [h1, h2]; norm_num
    have hρ : ∀ i : ZMod 2, vaChargeDensity dx m ω x0 i = 1 := by
      rintro ⟨_ | _ | k, hk⟩
      · exact hρ0
      · exact hρ1
      · simp at hk
    intro i
    exact discretePoissonField_eq_zero_of_eq_one dx hρ i
  have hTri : ∀ i : ZMod 2,
      let vxs : Fin 2 → ℝ := fun p ↦
        vm1PredictorVx dt (vx0 p) (vy0 p) (vmParticleEx dx m Ex0 (x0 p))
          (vmParticleEy dx m Ey0 (x0 p)) (vmParticleB dx m B0 (x0 p))
      let vys : Fin 2 → ℝ := fun p ↦
        vm1PredictorVy dt (vx0 p) (vy0 p) (vmParticleEx dx m Ex0 (x0 p))
          (vmParticleEy dx m Ey0 (x0 p)) (vmParticleB dx m B0 (x0 p))
      let x1 : Fin 2 → ℝ := fun p ↦ x0 p + dt * vxs p
      let xMid : Fin 2 → ℝ := fun p ↦ (x0 p + x1 p) / 2
      vm1TridiagOp (dt ^ 2 / (4 * dx ^ 2)) Ey1 i =
        vm1TridiagRHS dt dx Ey0 B0 (vm1StaggeredCurrentY dx m ω xMid vys) i := by
    intro i
    dsimp only [vm1TridiagOp, vm1TridiagRHS, vm1StaggeredCurrentY, Ey1, Ey0, B0]
    simp only [mul_zero, add_zero, sub_zero, zero_sub]
    suffices hJ : (∑ p : Fin 2, ω p *
        vm1PredictorVy dt (vx0 p) (vy0 p) (vmParticleEx dx m Ex0 (x0 p))
          (vmParticleEy dx m Ey0 (x0 p)) (vmParticleB dx m B0 (x0 p)) *
        periodicBSpline dx 2 m (interfaceNode dx i -
          (x0 p + (x0 p + dt * vm1PredictorVx dt (vx0 p) (vy0 p)
            (vmParticleEx dx m Ex0 (x0 p)) (vmParticleEy dx m Ey0 (x0 p))
            (vmParticleB dx m B0 (x0 p)))) / 2)) = 0 by
      rw [hJ]; ring
    have hExP : ∀ p : Fin 2, vmParticleEx dx m Ex0 (x0 p) = 0 := fun p ↦ by
      simp only [vmParticleEx_apply, hEx0_zero, zero_mul, Finset.sum_const_zero]
    have hEyP : ∀ p : Fin 2, vmParticleEy dx m Ey0 (x0 p) = 0 := fun p ↦ by
      simp only [vmParticleEy_apply, Ey0, zero_mul, Finset.sum_const_zero]
    have hBP : ∀ p : Fin 2, vmParticleB dx m B0 (x0 p) = 1 / 5 := fun p ↦ by
      simp only [vmParticleB_apply, B0]
      have hsym : (∑ i : ZMod 2, periodicBSpline dx 2 m (x0 p - cellCenterNode dx i)) =
          ∑ i : ZMod 2, periodicBSpline dx 2 m (cellCenterNode dx i - x0 p) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← periodicBSpline_neg]; congr 1; ring
      rw [← Finset.mul_sum, hsym, sum_periodicBSpline_cellCenterNode hdx (by norm_num : 1 ≤ m),
        mul_one]
    simp only [hExP, hEyP, hBP, Fin.sum_univ_two, ω, one_mul]
    have hvx_opp :
        vm1PredictorVx dt (vx0 1) (vy0 1) 0 0 (1 / 5) =
          -vm1PredictorVx dt (vx0 0) (vy0 0) 0 0 (1 / 5) := by
      dsimp only [vm1PredictorVx, vx0, vy0]; simp; ring
    have hvy_opp :
        vm1PredictorVy dt (vx0 1) (vy0 1) 0 0 (1 / 5) =
          -vm1PredictorVy dt (vx0 0) (vy0 0) 0 0 (1 / 5) := by
      dsimp only [vm1PredictorVy, vx0, vy0]; simp; ring
    rw [hvx_opp, hvy_opp]
    have hsp0 :
        periodicBSpline dx 2 m (interfaceNode dx (0 : ZMod 2) - (x0 1 + (x0 1 +
          dt * -vm1PredictorVx dt (vx0 0) (vy0 0) 0 0 (1 / 5))) / 2) =
        periodicBSpline dx 2 m (interfaceNode dx (0 : ZMod 2) - (x0 0 + (x0 0 +
          dt * vm1PredictorVx dt (vx0 0) (vy0 0) 0 0 (1 / 5))) / 2) := by
      have ha : interfaceNode dx (0 : ZMod 2) - (x0 1 + (x0 1 +
          dt * -vm1PredictorVx dt (vx0 0) (vy0 0) 0 0 (1 / 5))) / 2 =
          -(interfaceNode dx (0 : ZMod 2) - (x0 0 + (x0 0 +
            dt * vm1PredictorVx dt (vx0 0) (vy0 0) 0 0 (1 / 5))) / 2) - (2 : ℕ) * dx := by
        rw [interfaceNode_apply]; simp [x0, dx]; ring
      rw [ha]
      have hper := periodicBSpline_add_period hdx (Nx := 2) (m := m)
        (-(interfaceNode dx (0 : ZMod 2) - (x0 0 + (x0 0 +
          dt * vm1PredictorVx dt (vx0 0) (vy0 0) 0 0 (1 / 5))) / 2) - (2 : ℕ) * dx)
      rw [sub_add_cancel] at hper
      rw [← hper, periodicBSpline_neg]
    have hsp1 :
        periodicBSpline dx 2 m (interfaceNode dx (1 : ZMod 2) - (x0 1 + (x0 1 +
          dt * -vm1PredictorVx dt (vx0 0) (vy0 0) 0 0 (1 / 5))) / 2) =
        periodicBSpline dx 2 m (interfaceNode dx (1 : ZMod 2) - (x0 0 + (x0 0 +
          dt * vm1PredictorVx dt (vx0 0) (vy0 0) 0 0 (1 / 5))) / 2) := by
      have ha : interfaceNode dx (1 : ZMod 2) - (x0 1 + (x0 1 +
          dt * -vm1PredictorVx dt (vx0 0) (vy0 0) 0 0 (1 / 5))) / 2 =
          -(interfaceNode dx (1 : ZMod 2) - (x0 0 + (x0 0 +
            dt * vm1PredictorVx dt (vx0 0) (vy0 0) 0 0 (1 / 5))) / 2) := by
        rw [interfaceNode_apply]; simp [x0, dx, ZMod.val_one]; ring
      rw [ha, periodicBSpline_neg]
    have hsp :
        periodicBSpline dx 2 m (interfaceNode dx i - (x0 1 + (x0 1 +
          dt * -vm1PredictorVx dt (vx0 0) (vy0 0) 0 0 (1 / 5))) / 2) =
        periodicBSpline dx 2 m (interfaceNode dx i - (x0 0 + (x0 0 +
          dt * vm1PredictorVx dt (vx0 0) (vy0 0) 0 0 (1 / 5))) / 2) := by
      rcases i with ⟨_ | _ | k, hk⟩
      · exact hsp0
      · exact hsp1
      · simp at hk
    rw [hsp]; ring
  have hstep := vm1Step_isVM1Step (by norm_num : dx ≠ 0) m ω x0 vx0 vy0 Ex0 Ey0 B0 rx0 ry0 Ey1
    (by norm_num) (by norm_num) hTri hradx hrady
  exact ⟨hstep,
    vm1_gaussLaw_preserved_step (by norm_num : dt ≠ 0) hdx (by norm_num : 2 ≤ m) ω x0 vx0 vy0
      Ex0 Ey0 B0 rx0 ry0 _ _ _ _ _ _ _ _ hstep hgauss0,
    vm1_modifiedEnergy_preserved_step (by norm_num : dx ≠ 0) m ω x0 vx0 vy0 Ex0 Ey0 B0 rx0 ry0 C0
      _ _ _ _ _ _ _ _ hrxMid hryMid hstep⟩

end SchemeVM1

end Papers.arxiv_2610_16028
