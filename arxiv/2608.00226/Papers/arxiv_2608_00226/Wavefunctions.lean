module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Ken Lu, "Analytical Charge Density
   Profile of Vortex Core in Weak-Coupling Superconductor", arXiv:2608.00226 (v1),
   https://arxiv.org/abs/2608.00226v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Caroli–de Gennes–Matricon Radial Wavefunctions and BKJT Slow-Mode Envelopes

Radial Bogoliubov–de Gennes (BdG) bound-state wavefunctions and Bardeen–Kümmel–Jacobs–Tewordt
(BKJT) slow-mode envelope equations for a single vortex line in a weak-coupling two-dimensional
$s$-wave superconductor with a step-like gap profile $\Delta(r) = \Delta_\infty \Theta(r - \xi)$.

## Main declarations

* `cdgmAngularMomentum`, `coherenceLength`, `cdgmEnergy`: half-integer CdGM angular momentum
  $\mu = m + 1/2$, coherence length $\xi = 2 E_{\mathrm{F}} / (\pi k_{\mathrm{F}} \Delta_\infty)$,
  and CdGM bound-state energy $E_\mu = \mu \Delta_\infty^2 / E_{\mathrm{F}}$.
* `innerWavevectorPlus`, `innerWavevectorMinus`, `innerElectronWavefn`, `innerHoleWavefn`:
  interior wavevectors $k_\pm = k_{\mathrm{F}} \pm k_{\mathrm{F}} E / (2 E_{\mathrm{F}})$ and
  exact Bessel solutions $f_+(r) = C_\mu J_m(k_+ r)$, $f_-(r) = C_\mu J_{m+1}(k_- r)$.
* `innerHoleWavefn_zero`, `innerElectronWavefn_zero_zero`, `innerElectronWavefn_zero_of_pos`:
  vortex-line boundary behavior $f_-(0) = 0$ for all modes and $f_+(0) = C_\mu \delta_{m,0}$.
* `innerElectronWavefn_bessel_ode`, `innerHoleWavefn_bessel_ode`: verification that $f_+$ and
  $f_-$ solve the decoupled radial Bessel differential equations inside the step-gap core.
* `turningPoint`, `bkjtCoord`, `bkjtCoord_coherenceLength`, `bkjtInnerEta`,
  `hasDerivAt_bkjtInnerEta`, `abs_outer_xi1_deriv_le_half`: BKJT slow-mode coordinate $x(r)$,
  evaluation $x_c = \sqrt{4/\pi^2 - b^2}$ at $r = \xi$, exact interior phase $\eta(x)$, and the
  outer decay slope bound $|d\xi_1/dx| \le 1/2$.
* `coreEdgeMixingAngle`, `coreEdgeMixingAngle_eq_arctan`, `coreEdgeMixingAngle_zero`,
  `hasDerivAt_coreEdgeMixingAngle_zero`, `outerDecayRate`, `outerDecayRate_eq_xi1_deriv`:
  core-edge mixing angle $\eta_c(b)$, small-$b$ expansion
  $\eta_c(b) = \pi/2 - \frac{\pi^2 - 4}{2\pi} b + O(b^2)$, and outer exponential decay rate
  $\kappa_\mu = \sin\eta_c / (\pi \xi)$.
* `wkbInnerNormIntegral`, `integrableOn_wkbOuterNorm`, `wkbOuterNormIntegral`: WKB
  cycle-averaged interior and exterior normalization integrals $I_{\mathrm{in}}(\mu)$ and
  $I_{\mathrm{out}}(\mu)$.

## Source correspondence

* `vortex_density_arxiv.tex` (`arXiv:2608.00226v1`, Section II):
  - `\label{eq:radial}`: `innerWavevectorPlus_sq`, `innerWavevectorMinus_sq`,
    `innerElectronWavefn_bessel_ode`, `innerHoleWavefn_bessel_ode`.
  - `\label{eq:bkjt_x}`: `turningPoint`, `bkjtCoord`, `bkjtCoord_turningPoint`,
    `bkjtCoord_coherenceLength`.
  - `\label{eq:eta_ode}`, `\label{eq:xi1_ode}`: `bkjtFluxTerm`, `bkjtInnerEta`,
    `hasDerivAt_bkjtInnerEta`, `abs_outer_xi1_deriv_le_half`.
  - `\label{eq:inner_bessel}`: `innerWavevectorPlus`, `innerWavevectorMinus`,
    `innerElectronWavefn`, `innerHoleWavefn`, `innerHoleWavefn_zero`,
    `innerElectronWavefn_zero_zero`, `innerElectronWavefn_zero_of_pos`.
  - `\label{eq:eta_taylor}`, `\label{eq:kappa_xi}`:
    `coreEdgeMixingAngle`, `coreEdgeMixingAngle_eq_arctan`, `coreEdgeMixingAngle_zero`,
    `hasDerivAt_coreEdgeMixingAngle_zero`, `coreEdgeMixingAngleLinear`,
    `outerDecayCoeffLinear`, `outerDecayRate`, `outerDecayRate_eq_xi1_deriv`,
    `outerDecayRate_mul_coherenceLength`.
  - `\label{eq:Iin}`, `\label{eq:Iout}`: `wkbInnerCycleAvg`, `wkbOuterCycleAvg`,
    `wkbInnerNorm`, `wkbOuterNorm`, `wkbInnerNormIntegral`, `wkbInnerNorm_eq_ladder`,
    `integrableOn_wkbOuterNorm`, `wkbOuterNormIntegral`, `wkbOuterNorm_eq_mixingAngle`.

## Formalization Notes

* In `vortex_density_arxiv.tex:225`, the energy term inside the radial
  bracket omits the dimensional factor $2m/\hbar^2$ and drops the $O(E^2)$ term $q^2$ when
  matching to $k_\pm = k_{\mathrm{F}} \pm q$; `innerWavevectorPlus_sq`
  and `innerWavevectorMinus_sq` record the exact identity
  $k_\pm^2 = k_{\mathrm{F}}^2 \pm k_{\mathrm{F}}^2 E / E_{\mathrm{F}} + q^2$.
* In `vortex_density_arxiv.tex:380`, the intermediate expression writes
  $\xi_1'(x_c)(k_{\mathrm{F}}\Delta_\infty / 2 E_{\mathrm{F}})$ with an extraneous factor of $1/2$
  (compare $\kappa_\mu = \tfrac{1}{2}\sin\eta_c \cdot k_{\mathrm{F}}\Delta/\EF$ in
  `vortex_density_arxiv.tex:435`); `outerDecayRate_eq_xi1_deriv` formalizes the exact identity
  $(1/2 \sin\eta_c)(k_{\mathrm{F}}\Delta_\infty / E_{\mathrm{F}}) = \sin\eta_c / (\pi\xi)$.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real ContDiff Topology

namespace Papers.arxiv_2608_00226

/-! ### 1. CdGM Angular Momentum, Coherence Length, and Inner Bessel Wavefunctions -/

/-- Half-integer Caroli–de Gennes–Matricon (CdGM) angular momentum quantum number
$\mu = m + 1/2$ indexed by $m \in \mathbb{N}$ (`m = 0` gives the lowest bound state $\mu = 1/2$). -/
def cdgmAngularMomentum (m : ℕ) : ℝ :=
  (m : ℝ) + 1 / 2

theorem cdgmAngularMomentum_def (m : ℕ) :
    cdgmAngularMomentum m = (m : ℝ) + 1 / 2 := by
  rfl

theorem cdgmAngularMomentum_sub_half (m : ℕ) : cdgmAngularMomentum m - 1 / 2 = (m : ℝ) := by
  simp [cdgmAngularMomentum]

theorem cdgmAngularMomentum_add_half (m : ℕ) : cdgmAngularMomentum m + 1 / 2 = (m : ℝ) + 1 := by
  simp only [cdgmAngularMomentum]; ring

theorem cdgmAngularMomentum_pos (m : ℕ) : 0 < cdgmAngularMomentum m := by
  unfold cdgmAngularMomentum
  positivity

theorem two_mul_cdgmAngularMomentum (m : ℕ) :
    2 * cdgmAngularMomentum m = 2 * (m : ℝ) + 1 := by
  simp only [cdgmAngularMomentum]; ring

/-- Superconducting coherence length $\xi = 2 E_{\mathrm{F}} / (\pi k_{\mathrm{F}} \Delta_\infty)$
set by the bulk gap $\Delta_\infty$, Fermi energy $E_{\mathrm{F}}$, and Fermi wavevector
$k_{\mathrm{F}}$. -/
def coherenceLength (EF kF ΔInf : ℝ) : ℝ :=
  2 * EF / (Real.pi * kF * ΔInf)

theorem coherenceLength_pos {EF kF ΔInf : ℝ} (hEF : 0 < EF) (hkF : 0 < kF) (hΔ : 0 < ΔInf) :
    0 < coherenceLength EF kF ΔInf := by
  unfold coherenceLength
  positivity

/-- CdGM bound-state energy $E_\mu = \mu \Delta_\infty^2 / E_{\mathrm{F}}$ for mode index
$m \in \mathbb{N}$ with $\mu = m + 1/2$. -/
def cdgmEnergy (m : ℕ) (ΔInf EF : ℝ) : ℝ :=
  cdgmAngularMomentum m * ΔInf ^ 2 / EF

/-- Electron-component radial wavevector
$k_+ = k_{\mathrm{F}} + k_{\mathrm{F}} E / (2 E_{\mathrm{F}})$ inside the step-gap core. -/
def innerWavevectorPlus (kF E EF : ℝ) : ℝ :=
  kF + kF * E / (2 * EF)

/-- Hole-component radial wavevector $k_- = k_{\mathrm{F}} - k_{\mathrm{F}} E / (2 E_{\mathrm{F}})$
inside the step-gap core. -/
def innerWavevectorMinus (kF E EF : ℝ) : ℝ :=
  kF - kF * E / (2 * EF)

/-- Exact squared electron wavevector
$k_+^2 = k_{\mathrm{F}}^2 + k_{\mathrm{F}}^2 E / E_{\mathrm{F}} + q^2$
with $q = k_{\mathrm{F}} E / (2 E_{\mathrm{F}})$. -/
theorem innerWavevectorPlus_sq {kF E EF : ℝ} (hEF : EF ≠ 0) :
    innerWavevectorPlus kF E EF ^ 2 =
      kF ^ 2 + kF ^ 2 * E / EF + (kF * E / (2 * EF)) ^ 2 := by
  unfold innerWavevectorPlus
  field_simp [hEF]
  ring

/-- Exact squared hole wavevector
$k_-^2 = k_{\mathrm{F}}^2 - k_{\mathrm{F}}^2 E / E_{\mathrm{F}} + q^2$
with $q = k_{\mathrm{F}} E / (2 E_{\mathrm{F}})$. -/
theorem innerWavevectorMinus_sq {kF E EF : ℝ} (hEF : EF ≠ 0) :
    innerWavevectorMinus kF E EF ^ 2 =
      kF ^ 2 - kF ^ 2 * E / EF + (kF * E / (2 * EF)) ^ 2 := by
  unfold innerWavevectorMinus
  field_simp [hEF]
  ring

/-- Regular interior electron radial wavefunction
$f_+(r) = C_\mu J_{\mu - 1/2}(k_+ r) = C_\mu J_m(k_+ r)$
for mode $m \in \mathbb{N}$ ($\mu = m + 1/2$). -/
def innerElectronWavefn (m : ℕ) (C kplus r : ℝ) : ℝ :=
  C * Real.besselJ (m : ℝ) (kplus * r)

/-- Regular interior hole radial wavefunction
$f_-(r) = C_\mu J_{\mu + 1/2}(k_- r) = C_\mu J_{m+1}(k_- r)$
for mode $m \in \mathbb{N}$ ($\mu = m + 1/2$). -/
def innerHoleWavefn (m : ℕ) (C kminus r : ℝ) : ℝ :=
  C * Real.besselJ ((m : ℝ) + 1) (kminus * r)

/-- Vortex winding forces the hole component $f_-(0) = C_\mu J_{m+1}(0) = 0$ to vanish on the
vortex axis for every CdGM mode $m \in \mathbb{N}$. -/
@[simp]
theorem innerHoleWavefn_zero (m : ℕ) (C kminus : ℝ) :
    innerHoleWavefn m C kminus 0 = 0 := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  simp [innerHoleWavefn, Real.besselJ_zero, hm]

/-- Only the lowest CdGM mode $m = 0$ ($\mu = 1/2$) has a nonvanishing electron amplitude at the
vortex axis: $f_+(0) = C_{1/2} J_0(0) = C_{1/2}$. -/
@[simp]
theorem innerElectronWavefn_zero_zero (C kplus : ℝ) :
    innerElectronWavefn 0 C kplus 0 = C := by
  simp [innerElectronWavefn]

/-- For every excited CdGM mode $m \ge 1$ ($\mu \ge 3/2$), the electron amplitude vanishes on the
vortex axis: $f_+(0) = C_\mu J_m(0) = 0$. -/
theorem innerElectronWavefn_zero_of_pos {m : ℕ} (hm : 1 ≤ m) (C kplus : ℝ) :
    innerElectronWavefn m C kplus 0 = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [innerElectronWavefn, Real.besselJ_zero, hm0]

private lemma deriv_const_mul_besselJ_int_comp (n : ℤ) (C k : ℝ) :
    deriv (fun r : ℝ ↦ C * Real.besselJ n (k * r)) =
      fun r : ℝ ↦ C * k * deriv (Real.besselJ n) (k * r) := by
  ext r
  have hd : HasDerivAt (fun t : ℝ ↦ C * Real.besselJ n (k * t))
      (C * (deriv (Real.besselJ n) (k * r) * k)) r := by
    have hb : HasDerivAt (Real.besselJ n) (deriv (Real.besselJ n) (k * r)) (k * r) :=
      ((Real.contDiff_besselJ_int n).differentiable (by simp)).differentiableAt.hasDerivAt
    have hk : HasDerivAt (fun t : ℝ ↦ k * t) k r := by
      simpa using (hasDerivAt_id r).const_mul k
    exact (hb.comp r hk).const_mul C
  rw [hd.deriv]
  ring

private lemma deriv_deriv_const_mul_besselJ_int_comp (n : ℤ) (C k r : ℝ) :
    deriv (deriv (fun t : ℝ ↦ C * Real.besselJ n (k * t))) r =
      C * k ^ 2 * deriv (deriv (Real.besselJ n)) (k * r) := by
  rw [deriv_const_mul_besselJ_int_comp]
  have hm_cast : (n : ℝ) - 1 = ((n - 1 : ℤ) : ℝ) := by push_cast; ring
  have hp_cast : (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) := by push_cast; ring
  have hfun : deriv (Real.besselJ n) = fun y ↦
      (Real.besselJ ((n - 1 : ℤ) : ℝ) y - Real.besselJ ((n + 1 : ℤ) : ℝ) y) / 2 := by
    ext y
    rw [Real.deriv_besselJ_int_eq_sub_div, hm_cast, hp_cast]
  have hd1 : Differentiable ℝ (deriv (Real.besselJ n)) := by
    rw [hfun]
    exact (((Real.contDiff_besselJ_int (n - 1)).differentiable (by simp)).sub
      ((Real.contDiff_besselJ_int (n + 1)).differentiable (by simp))).div_const 2
  have hd2 : HasDerivAt (fun t : ℝ ↦ C * k * deriv (Real.besselJ n) (k * t))
      (C * k * (deriv (deriv (Real.besselJ n)) (k * r) * k)) r := by
    have hb : HasDerivAt (deriv (Real.besselJ n))
        (deriv (deriv (Real.besselJ n)) (k * r)) (k * r) :=
      hd1.differentiableAt.hasDerivAt
    have hk : HasDerivAt (fun t : ℝ ↦ k * t) k r := by
      simpa using (hasDerivAt_id r).const_mul k
    exact (hb.comp r hk).const_mul (C * k)
  rw [hd2.deriv]
  ring

private lemma scaled_besselJ_int_ode (n : ℤ) (C k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (fun t : ℝ ↦ C * Real.besselJ n (k * t))) r +
      r⁻¹ * deriv (fun t : ℝ ↦ C * Real.besselJ n (k * t)) r +
      (k ^ 2 - (n : ℝ) ^ 2 / r ^ 2) * (C * Real.besselJ n (k * r)) = 0 := by
  rw [deriv_deriv_const_mul_besselJ_int_comp, deriv_const_mul_besselJ_int_comp]
  have hbessel := Real.sq_mul_deriv_deriv_besselJ_int_add n (k * r)
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  apply mul_left_cancel₀ hr2
  have hident :
      r ^ 2 * (C * k ^ 2 * deriv (deriv (Real.besselJ n)) (k * r) +
        r⁻¹ * (C * k * deriv (Real.besselJ n) (k * r)) +
        (k ^ 2 - (n : ℝ) ^ 2 / r ^ 2) * (C * Real.besselJ n (k * r))) =
      C * ((k * r) ^ 2 * deriv (deriv (Real.besselJ n)) (k * r) +
        (k * r) * deriv (Real.besselJ n) (k * r) +
        ((k * r) ^ 2 - (n : ℝ) ^ 2) * Real.besselJ n (k * r)) := by
    field_simp [hr, hr2]
  rw [hident, hbessel, mul_zero, mul_zero]

/-- Inside the step-gap core ($\Delta(r) = 0$), the electron wavefunction
$f_+(r) = C_\mu J_m(k_+ r)$ satisfies the radial Bessel differential equation of order
$\nu_+ = \mu - 1/2 = m$. -/
theorem innerElectronWavefn_bessel_ode (m : ℕ) (C k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (innerElectronWavefn m C k)) r +
      r⁻¹ * deriv (innerElectronWavefn m C k) r +
      (k ^ 2 - (m : ℝ) ^ 2 / r ^ 2) * innerElectronWavefn m C k r = 0 := by
  exact scaled_besselJ_int_ode (m : ℤ) C k hr

/-- Inside the step-gap core ($\Delta(r) = 0$), the hole wavefunction
$f_-(r) = C_\mu J_{m+1}(k_- r)$ satisfies the radial Bessel differential equation of order
$\nu_- = \mu + 1/2 = m + 1$. -/
theorem innerHoleWavefn_bessel_ode (m : ℕ) (C k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (innerHoleWavefn m C k)) r +
      r⁻¹ * deriv (innerHoleWavefn m C k) r +
      (k ^ 2 - ((m : ℝ) + 1) ^ 2 / r ^ 2) * innerHoleWavefn m C k r = 0 := by
  have h := scaled_besselJ_int_ode ((m : ℤ) + 1) C k hr
  push_cast at h
  exact h

/-! ### 2. BKJT Slow-Mode Coordinate and Envelope ODEs -/

/-- Centrifugal classical turning point $r_t = \mu / k_{\mathrm{F}}$ separating the classically
forbidden core ($r < r_t$) from the classically allowed region ($r > r_t$). -/
def turningPoint (μ kF : ℝ) : ℝ :=
  μ / kF

/-- BKJT dimensionless slow-mode coordinate
$x(r) = (\Delta_\infty / E_{\mathrm{F}}) k_{\mathrm{F}} \sqrt{r^2 - r_t^2}$
in the classically allowed region $r \ge r_t$. -/
def bkjtCoord (ΔInf EF kF μ r : ℝ) : ℝ :=
  (ΔInf / EF) * kF * Real.sqrt (r ^ 2 - (turningPoint μ kF) ^ 2)

@[simp]
theorem bkjtCoord_turningPoint (ΔInf EF kF μ : ℝ) :
    bkjtCoord ΔInf EF kF μ (turningPoint μ kF) = 0 := by
  simp [bkjtCoord]

/-- Evaluation of the BKJT slow-mode coordinate at the core edge $r = \xi$:
$x_c = x(\xi) = \sqrt{4/\pi^2 - b^2}$ where $b = \mu \Delta_\infty / E_{\mathrm{F}}$. -/
theorem bkjtCoord_coherenceLength {ΔInf EF kF μ : ℝ}
    (hΔ : 0 < ΔInf) (hEF : 0 < EF) (hkF : 0 < kF) :
    bkjtCoord ΔInf EF kF μ (coherenceLength EF kF ΔInf) =
      Real.sqrt (4 / Real.pi ^ 2 - (μ * ΔInf / EF) ^ 2) := by
  unfold bkjtCoord coherenceLength turningPoint
  have hc : 0 ≤ (ΔInf / EF) * kF := by positivity
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hΔ.ne', hEF.ne', hkF.ne', hpi]
  ring

/-- Vortex-flux centrifugal term $F(x) = b / (x^2 + b^2)$ in the BKJT envelope ODE, where
$b = \mu \Delta_\infty / E_{\mathrm{F}}$. -/
def bkjtFluxTerm (b x : ℝ) : ℝ :=
  b / (x ^ 2 + b ^ 2)

/-- Exact interior BKJT particle-hole mixing angle $\eta(x) = \Lambda x + \arctan(x / b)$ for the
step-gap profile ($\delta(x) = 0$ for $r < \xi$), where $\Lambda = E / \Delta_\infty$. -/
def bkjtInnerEta (Λ b x : ℝ) : ℝ :=
  Λ * x + Real.arctan (x / b)

/-- Inside the step-gap core ($\delta = 0$), $\eta(x) = \Lambda x + \arctan(x / b)$ satisfies the
BKJT phase equation $d\eta / dx = \Lambda + b / (x^2 + b^2)$ for every $b \ne 0$. -/
theorem hasDerivAt_bkjtInnerEta (Λ : ℝ) {b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    HasDerivAt (bkjtInnerEta Λ b) (Λ + bkjtFluxTerm b x) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Λ * t) Λ x := by
    simpa using (hasDerivAt_id x).const_mul Λ
  have hatan : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / b))
      ((1 + (x / b) ^ 2)⁻¹ * (1 / b)) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
  refine (hlin.add hatan).congr_deriv ?_
  unfold bkjtFluxTerm
  have hxb : x ^ 2 + b ^ 2 ≠ 0 := by
    intro h
    have hb2 : b ^ 2 ≤ 0 := by nlinarith [sq_nonneg x]
    exact hb (sq_eq_zero_iff.mp (le_antisymm hb2 (sq_nonneg b)))
  field_simp [hb, hxb]
  ring

/-- In the exterior region ($\delta = 1$), the BKJT amplitude-decay equation
$2\,d\xi_1 / dx = \sin\eta$ implies $|d\xi_1 / dx| \le 1 / 2$. -/
theorem abs_outer_xi1_deriv_le_half {η dξ : ℝ} (h : 2 * dξ = Real.sin η) :
    |dξ| ≤ 1 / 2 := by
  have hd : dξ = Real.sin η / 2 := by linarith
  rw [hd, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one η) (by norm_num)

/-! ### 3. Core-Edge Mixing Angle, Small-$b$ Expansion, and Outer Decay Rate -/

/-- Core-edge mixing angle $\eta_c(b) = b \sqrt{4/\pi^2 - b^2} + \arccos(\pi b / 2)$ obtained by
evaluating the interior BKJT phase at $x_c = \sqrt{4/\pi^2 - b^2}$ with $\Lambda \approx b$. -/
def coreEdgeMixingAngle (b : ℝ) : ℝ :=
  b * Real.sqrt (4 / Real.pi ^ 2 - b ^ 2) + Real.arccos (Real.pi * b / 2)

/-- For $0 < b < 2/\pi$, $\arccos(\pi b / 2) = \arctan(\sqrt{4/\pi^2 - b^2} / b)$, identifying
`coreEdgeMixingAngle b` with `bkjtInnerEta b b (√(4/π² - b²))`. -/
theorem coreEdgeMixingAngle_eq_arctan {b : ℝ} (hb0 : 0 < b) (hb1 : b < 2 / Real.pi) :
    coreEdgeMixingAngle b = bkjtInnerEta b b (Real.sqrt (4 / Real.pi ^ 2 - b ^ 2)) := by
  unfold coreEdgeMixingAngle bkjtInnerEta
  congr 1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbpi : Real.pi * b < 2 := (lt_div_iff₀' hpi).mp hb1
  have hdisc : 0 < 4 / Real.pi ^ 2 - b ^ 2 := by
    rw [sub_pos, div_eq_mul_inv]
    have hsq : b ^ 2 < (2 / Real.pi) ^ 2 := by nlinarith
    linarith [show (2 / Real.pi) ^ 2 = 4 * (Real.pi ^ 2)⁻¹ by ring]
  set xc := Real.sqrt (4 / Real.pi ^ 2 - b ^ 2)
  have hxc_pos : 0 < xc := Real.sqrt_pos.mpr hdisc
  have hxc_sq : xc ^ 2 = 4 / Real.pi ^ 2 - b ^ 2 := Real.sq_sqrt hdisc.le
  set θ := Real.arctan (xc / b)
  have hθ_pos : 0 < θ := Real.arctan_pos.mpr (div_pos hxc_pos hb0)
  have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hcos : Real.cos θ = Real.pi * b / 2 := by
    rw [Real.cos_arctan]
    have h1 : 1 + (xc / b) ^ 2 = (2 / (Real.pi * b)) ^ 2 := by
      rw [div_pow, hxc_sq]
      field_simp [hb0.ne', hpi.ne']
      ring
    rw [h1, Real.sqrt_sq (by positivity)]
    field_simp [hb0.ne', hpi.ne']
  rw [← hcos, Real.arccos_cos hθ_pos.le (by linarith)]

/-- At the zero-angular-momentum limit $b \to 0^+$, the core-edge mixing angle equals
$\eta_c(0) = \pi / 2$. -/
@[simp]
theorem coreEdgeMixingAngle_zero : coreEdgeMixingAngle 0 = Real.pi / 2 := by
  simp [coreEdgeMixingAngle, Real.arccos_zero]

private lemma hasDerivAt_id_mul_of_continuousAt {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun b : ℝ ↦ b * g b) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hev : g =ᶠ[𝓝[≠] 0] fun t : ℝ ↦ t⁻¹ • ((0 + t) * g (0 + t) - 0 * g 0) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add, zero_mul, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ ht]
  exact (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hev

/-- Derivative of $\eta_c(b)$ at $b = 0$: $\eta_c'(0) = -(\pi^2 - 4) / (2\pi)$, establishing the
first-order small-$b$ expansion $\eta_c(b) = \pi/2 - \frac{\pi^2 - 4}{2\pi} b + O(b^2)$. -/
theorem hasDerivAt_coreEdgeMixingAngle_zero :
    HasDerivAt coreEdgeMixingAngle (-((Real.pi ^ 2 - 4) / (2 * Real.pi))) 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hterm1 : HasDerivAt (fun b : ℝ ↦ b * Real.sqrt (4 / Real.pi ^ 2 - b ^ 2))
      (Real.sqrt (4 / Real.pi ^ 2 - (0 : ℝ) ^ 2)) 0 :=
    hasDerivAt_id_mul_of_continuousAt (by fun_prop)
  have harg : HasDerivAt (fun b : ℝ ↦ Real.pi * b / 2) (Real.pi / 2) 0 := by
    have hmul : HasDerivAt (fun b : ℝ ↦ Real.pi * b) Real.pi 0 := by
      simpa using (hasDerivAt_id 0).const_mul Real.pi
    simpa using hmul.div_const 2
  have harccos : HasDerivAt (fun b : ℝ ↦ Real.arccos (Real.pi * b / 2))
      (-(1 / Real.sqrt (1 - (Real.pi * (0 : ℝ) / 2) ^ 2)) * (Real.pi / 2)) 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_arccos (by norm_num) (by norm_num)).comp 0 harg
  refine (hterm1.add harccos).congr_deriv ?_
  have h4pi : Real.sqrt (4 / Real.pi ^ 2) = 2 / Real.pi := by
    rw [show 4 / Real.pi ^ 2 = (2 / Real.pi) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [h0, sub_zero, h4pi, mul_zero, zero_div, h0, sub_zero, Real.sqrt_one, div_one]
  field_simp [hpi.ne']
  ring

/-- Linearized small-$b$ approximation $\eta_c^{\mathrm{lin}}(b) = \pi/2 - b(\pi^2 - 4)/(2\pi)$
to the core-edge mixing angle. -/
def coreEdgeMixingAngleLinear (b : ℝ) : ℝ :=
  Real.pi / 2 - b * (Real.pi ^ 2 - 4) / (2 * Real.pi)

/-- Linearized small-$b$ outer decay coefficient
$\xi_1'(x_c) \approx \frac{1}{2}\cos(b(\pi^2 - 4)/(2\pi))$. -/
def outerDecayCoeffLinear (b : ℝ) : ℝ :=
  1 / 2 * Real.cos (b * (Real.pi ^ 2 - 4) / (2 * Real.pi))

/-- Equivalence $\frac{1}{2}\sin\eta_c^{\mathrm{lin}}(b) = \frac{1}{2}\cos(b(\pi^2 - 4)/(2\pi))$
between the linearized mixing-angle sine and the linearized outer decay coefficient. -/
theorem half_sin_coreEdgeMixingAngleLinear (b : ℝ) :
    1 / 2 * Real.sin (coreEdgeMixingAngleLinear b) = outerDecayCoeffLinear b := by
  unfold coreEdgeMixingAngleLinear outerDecayCoeffLinear
  rw [Real.sin_pi_div_two_sub]

/-- Exterior exponential decay rate $\kappa_\mu = \sin\eta_c / (\pi \xi)$ governing the
bound-state tail $e^{-\kappa_\mu (r - \xi)}$ for $r > \xi$. -/
def outerDecayRate (ηc ξ : ℝ) : ℝ :=
  Real.sin ηc / (Real.pi * ξ)

theorem outerDecayRate_def (ηc ξ : ℝ) :
    outerDecayRate ηc ξ = Real.sin ηc / (Real.pi * ξ) := by
  rfl

/-- Matching identity
$\kappa_\mu = \xi_1'(x_c) (k_{\mathrm{F}} \Delta_\infty / E_{\mathrm{F}}) = \sin\eta_c / (\pi\xi)$
with $\xi_1'(x_c) = \frac{1}{2}\sin\eta_c$ and
$\xi = 2 E_{\mathrm{F}} / (\pi k_{\mathrm{F}} \Delta_\infty)$. -/
theorem outerDecayRate_eq_xi1_deriv {EF kF ΔInf : ℝ} (ηc : ℝ)
    (hEF : EF ≠ 0) (hkF : kF ≠ 0) (hΔ : ΔInf ≠ 0) :
    (1 / 2 * Real.sin ηc) * (kF * ΔInf / EF) =
      outerDecayRate ηc (coherenceLength EF kF ΔInf) := by
  unfold outerDecayRate coherenceLength
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hEF, hkF, hΔ, hpi]

/-- Dimensionless decay-rate product $\kappa_\mu \xi = \sin\eta_c / \pi$. -/
theorem outerDecayRate_mul_coherenceLength {EF kF ΔInf : ℝ} (ηc : ℝ)
    (hEF : EF ≠ 0) (hkF : kF ≠ 0) (hΔ : ΔInf ≠ 0) :
    outerDecayRate ηc (coherenceLength EF kF ΔInf) * coherenceLength EF kF ΔInf =
      Real.sin ηc / Real.pi := by
  unfold outerDecayRate coherenceLength
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hEF, hkF, hΔ, hpi]

/-- At the bottom of the CdGM ladder ($\eta_c = \pi/2$), $\kappa_\mu \xi = 1 / \pi$. -/
theorem outerDecayRate_mul_coherenceLength_zero {EF kF ΔInf : ℝ}
    (hEF : EF ≠ 0) (hkF : kF ≠ 0) (hΔ : ΔInf ≠ 0) :
    outerDecayRate (coreEdgeMixingAngle 0) (coherenceLength EF kF ΔInf) *
      coherenceLength EF kF ΔInf = 1 / Real.pi := by
  rw [outerDecayRate_mul_coherenceLength _ hEF hkF hΔ, coreEdgeMixingAngle_zero,
    Real.sin_pi_div_two]

/-! ### 4. WKB Cycle-Averaged Normalization Integrals -/

/-- WKB cycle-averaged interior spinor density
$\langle |f_+|^2 + |f_-|^2 \rangle_{\mathrm{in}}(r) = 2 / (\pi k_{\mathrm{F}} r)$ in the
classically allowed window $r_t < r < \xi$. -/
def wkbInnerCycleAvg (kF r : ℝ) : ℝ :=
  2 / (Real.pi * kF * r)

/-- WKB cycle-averaged exterior spinor density
$\langle |f_+|^2 + |f_-|^2 \rangle_{\mathrm{out}}(r) =
2 e^{-2\kappa (r - \xi)} / (\pi k_{\mathrm{F}} r)$ beyond the core edge $r > \xi$. -/
def wkbOuterCycleAvg (kF κ ξ r : ℝ) : ℝ :=
  2 * Real.exp (-2 * κ * (r - ξ)) / (Real.pi * kF * r)

theorem wkbOuterCycleAvg_def (kF κ ξ r : ℝ) :
    wkbOuterCycleAvg kF κ ξ r =
      2 * Real.exp (-2 * κ * (r - ξ)) / (Real.pi * kF * r) := by
  rfl

/-- Closed-form WKB interior normalization contribution
$I_{\mathrm{in}} = 2(\xi - r_t) / (\pi k_{\mathrm{F}})$. -/
def wkbInnerNorm (kF rt ξ : ℝ) : ℝ :=
  2 * (ξ - rt) / (Real.pi * kF)

/-- Closed-form WKB exterior normalization contribution
$I_{\mathrm{out}} = 1 / (\pi k_{\mathrm{F}} \kappa)$. -/
def wkbOuterNorm (kF κ : ℝ) : ℝ :=
  1 / (Real.pi * kF * κ)

/-- Evaluation of the WKB interior radial normalization integral
$\int_{r_t}^{\xi} r \cdot \frac{2}{\pi k_{\mathrm{F}} r}\,dr =
\frac{2(\xi - r_t)}{\pi k_{\mathrm{F}}}$ for $0 < r_t \le \xi$. -/
theorem wkbInnerNormIntegral {kF rt ξ : ℝ} (hrt : 0 < rt) (hξ : rt ≤ ξ) :
    ∫ r in rt..ξ, r * wkbInnerCycleAvg kF r = wkbInnerNorm kF rt ξ := by
  have hcongr : ∀ r ∈ Set.uIcc rt ξ, r * wkbInnerCycleAvg kF r = 2 / (Real.pi * kF) := by
    intro r hr
    rw [Set.uIcc_of_le hξ] at hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le hrt hr.1).ne'
    unfold wkbInnerCycleAvg
    field_simp [hr0]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  unfold wkbInnerNorm
  ring

/-- Rewriting $I_{\mathrm{in}}(\mu)$ in terms of the mode fraction $\mu / N$ with
$N = k_{\mathrm{F}} \xi$:
$I_{\mathrm{in}}(\mu) = \frac{2\xi}{\pi k_{\mathrm{F}}} (1 - \mu / (k_{\mathrm{F}} \xi))$. -/
theorem wkbInnerNorm_eq_ladder {kF μ ξ : ℝ} (hkF : kF ≠ 0) (hξ : ξ ≠ 0) :
    wkbInnerNorm kF (turningPoint μ kF) ξ =
      (2 * ξ / (Real.pi * kF)) * (1 - μ / (kF * ξ)) := by
  unfold wkbInnerNorm turningPoint
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hkF, hξ, hpi]

/-- Improper integrability of the WKB exterior radial normalization integrand
$r \mapsto r \cdot \frac{2 e^{-2\kappa (r - \xi)}}{\pi k_{\mathrm{F}} r}$ on $(\xi, \infty)$ for
$\kappa > 0$ and $\xi > 0$. -/
theorem integrableOn_wkbOuterNorm {kF κ ξ : ℝ} (hκ : 0 < κ) (hξ : 0 < ξ) :
    IntegrableOn (fun r : ℝ ↦ r * wkbOuterCycleAvg kF κ ξ r) (Set.Ioi ξ) := by
  have hint : IntegrableOn
      (fun r : ℝ ↦ (2 / (Real.pi * kF) * Real.exp (2 * κ * ξ)) * Real.exp ((-2 * κ) * r))
      (Set.Ioi ξ) :=
    (integrableOn_exp_mul_Ioi (by linarith : -2 * κ < 0) ξ).const_mul _
  refine hint.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  dsimp only
  have hr0 : r ≠ 0 := (lt_trans hξ hr).ne'
  unfold wkbOuterCycleAvg
  have hexp : Real.exp (-2 * κ * (r - ξ)) = Real.exp (2 * κ * ξ) * Real.exp (-2 * κ * r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  field_simp [hr0]

/-- Evaluation of the WKB exterior radial normalization integral
$\int_{\xi}^{\infty} r \cdot \frac{2 e^{-2\kappa (r - \xi)}}{\pi k_{\mathrm{F}} r}\,dr =
\frac{1}{\pi k_{\mathrm{F}} \kappa}$
for $k_{\mathrm{F}} \ne 0$, $\kappa > 0$, and $\xi > 0$. -/
theorem wkbOuterNormIntegral {kF κ ξ : ℝ} (hkF : kF ≠ 0) (hκ : 0 < κ) (hξ : 0 < ξ) :
    ∫ r in Set.Ioi ξ, r * wkbOuterCycleAvg kF κ ξ r = wkbOuterNorm kF κ := by
  have hcongr : Set.EqOn (fun r : ℝ ↦ r * wkbOuterCycleAvg kF κ ξ r)
      (fun r : ℝ ↦ (2 / (Real.pi * kF) * Real.exp (2 * κ * ξ)) * Real.exp ((-2 * κ) * r))
      (Set.Ioi ξ) := by
    intro r hr
    dsimp only
    have hr0 : r ≠ 0 := (lt_trans hξ hr).ne'
    unfold wkbOuterCycleAvg
    have hexp : Real.exp (-2 * κ * (r - ξ)) = Real.exp (2 * κ * ξ) * Real.exp (-2 * κ * r) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    field_simp [hr0]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_exp_mul_Ioi (by linarith : -2 * κ < 0) ξ]
  unfold wkbOuterNorm
  have hexp1 : Real.exp (2 * κ * ξ) * Real.exp (-2 * κ * ξ) = 1 := by
    rw [← Real.exp_add, show 2 * κ * ξ + -2 * κ * ξ = 0 by ring, Real.exp_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    (2 / (Real.pi * kF) * Real.exp (2 * κ * ξ)) * (-Real.exp (-2 * κ * ξ) / (-2 * κ))
      = (Real.exp (2 * κ * ξ) * Real.exp (-2 * κ * ξ)) / (Real.pi * kF * κ) := by
          field_simp [hkF, hκ.ne', hpi]
    _ = 1 / (Real.pi * kF * κ) := by rw [hexp1]

/-- Substituting $\kappa_\mu = \sin\eta_c / (\pi\xi)$ and
$\xi = 2 E_{\mathrm{F}} / (\pi k_{\mathrm{F}} \Delta_\infty)$ yields
$I_{\mathrm{out}}(\mu) = 2 E_{\mathrm{F}} / (\pi k_{\mathrm{F}}^2 \Delta_\infty \sin\eta_c)$. -/
theorem wkbOuterNorm_eq_mixingAngle {EF kF ΔInf ηc : ℝ}
    (hEF : EF ≠ 0) (hkF : kF ≠ 0) (hΔ : ΔInf ≠ 0) (hsin : Real.sin ηc ≠ 0) :
    wkbOuterNorm kF (outerDecayRate ηc (coherenceLength EF kF ΔInf)) =
      2 * EF / (Real.pi * kF ^ 2 * ΔInf * Real.sin ηc) := by
  unfold wkbOuterNorm outerDecayRate coherenceLength
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hEF, hkF, hΔ, hsin, hpi]

end Papers.arxiv_2608_00226
