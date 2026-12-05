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
public import Papers.arxiv_2610_16028.VlasovAmpere

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Scheme VA-II: Scaled-Field Strang Splitting for the Vlasov–Ampère System

This module formalizes Subsection 2.3 and Remark 2.4 of Fan, Crouseilles, and Hu
(`arXiv:2610.16028v1`):
the scaled electric-field reformulation $g = E / r$, the three split
subsystems $\varphi_{\Delta t}^{[1]}$, $\varphi_{\Delta t}^{[2]}$ (including the exact Riccati
ODE solution `(2.27)`–`(2.29)`), and $\varphi_{\Delta t}^{[3]}$ (including the explicit
closed-form midpoint solve `(2.30)`–`(2.32)`), the five-stage symmetric Strang composition
coupled with the Villasenor–Buneman electric field update, exact modified-energy and Gauss-law
conservation (Proposition 2.2),
and the alternative two-subsystem Strang integrator of Remark 2.4.

## Main declarations

- **Scaled $(r, g)$ reformulation**: `hasDerivAt_vaScaledField_equation`.
- **Three split subsystems of VA-II**: `va2Sub1`, `va2ScalingFactor`,
  `hasDerivAt_va2ScalingFactor`, `va2Sub2`, `va2Sub3RMid`, `va2Sub3`,
  `va2Sub3_satisfies_midpoint_equations`, `va2Sub3_preserves_modifiedEnergy`.
- **Full VA-II Strang scheme & Proposition 2.2**: `va2StrangStep`, `va2FieldUpdate`,
  `va2StrangStep_position_increment`, `va2_modifiedEnergy_preserved_step`,
  `va2_modifiedEnergy_preserved`, `va2_gaussLaw_preserved_step`, `va2_gaussLaw_preserved`.
- **Remark 2.4 two-subsystem Strang integrator**: `remark24Sub1`, `remark24Sub2`,
  `remark24StrangStep`, `remark24_modifiedEnergy_preserved_step`,
  `remark24_gaussLaw_preserved_step`.

## Source correspondence

- `main.tex`, Subsection 2.3:
  - Lines 325–346 (`\label{VA_SAV_rg}`, eqs. (2.22)–(2.24)):
    `hasDerivAt_vaScaledField_equation`.
  - Lines 377–390 (`\label{VA-II_sub1}`, eqs. (2.26a)–(2.26b)): `va2Sub1`.
  - Lines 392–423 (`\label{alpha_g}`, eqs. (2.27)–(2.29)):
    `va2ScalingFactor`, `hasDerivAt_va2ScalingFactor`, `va2Sub2`.
  - Lines 424–445 (`\label{sub:233}`, eqs. (2.30)–(2.32)): `va2Sub3RMid`, `va2Sub3`,
    `va2Sub3_satisfies_midpoint_equations`, `va2Sub3_preserves_modifiedEnergy`.
  - Lines 446–486 (`\label{VA_Strang}`, Proposition 2.2):
    `va2StrangStep`, `va2FieldUpdate`, `va2StrangStep_position_increment`,
    `va2_modifiedEnergy_preserved`, `va2_gaussLaw_preserved`.
  - Lines 492–539 (Remark 2.4): `remark24Sub1`, `remark24Sub2`,
    `remark24StrangStep`, `remark24_modifiedEnergy_preserved_step`,
    `remark24_gaussLaw_preserved_step`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace Papers.arxiv_2610_16028

section ScaledReformulationVA

/-- Equivalence of the scaled electric-field ODE (eq. (2.24c)): if
$E_{i+1/2}(t) = r(t) g_{i+1/2}(t)$ with $\dot{E}_{i+1/2} = -J_{i+1/2}$ and
$\dot{r} = -\frac{1}{2}\sum_j g_{j+1/2} J_{j+1/2} \Delta x$, then $r(t) \dot{g}_{i+1/2}(t) =
-J_{i+1/2}(t) + \frac{1}{2} g_{i+1/2}(t) \sum_j g_{j+1/2}(t) J_{j+1/2}(t) \Delta x$. -/
theorem hasDerivAt_vaScaledField_equation {dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (m : ℕ)
    (ω : Fin Np → ℝ) (x v : ℝ → Fin Np → ℝ) (g : ℝ → ZMod Nx → ℝ) (r : ℝ → ℝ)
    (i : ZMod Nx) (t : ℝ)
    (hE : HasDerivAt (fun s ↦ r s * g s i) (-vaCurrentDensity dx m ω (x t) (v t) i) t)
    (hdr : HasDerivAt r
      (-(1 / 2) * ∑ j : ZMod Nx, g t j * vaCurrentDensity dx m ω (x t) (v t) j * dx) t)
    (dg : ℝ) (hdg : HasDerivAt (fun s ↦ g s i) dg t) :
    r t * dg = -vaCurrentDensity dx m ω (x t) (v t) i +
      (1 / 2) * g t i * ∑ j : ZMod Nx, g t j * vaCurrentDensity dx m ω (x t) (v t) j * dx := by
  have hprod := hdr.mul hdg
  have heq := hE.unique hprod
  linarith

end ScaledReformulationVA

section VA2Subsystems

/-- First subsystem $\varphi_{\tau}^{[1]}$ of Scheme VA-II (`\label{VA-II_sub1}`, eq. (2.26)):
advances particle positions $x^+_p = x^-_p + \tau v^-_p$ and scaled field $g^+_{i+1/2} =
g^-_{i+1/2} - \frac{\tau}{r^-} \bar{J}_{i+1/2}$, keeping $v$ and $r$ fixed. -/
def va2Sub1 (τ dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω : Fin Np → ℝ)
    (x v : Fin Np → ℝ) (r : ℝ) (g : ZMod Nx → ℝ) :
    (Fin Np → ℝ) × (Fin Np → ℝ) × ℝ × (ZMod Nx → ℝ) :=
  let xPlus : Fin Np → ℝ := fun p ↦ x p + τ * v p
  let gPlus : ZMod Nx → ℝ := fun i ↦ g i - (τ / r) * vbCurrent τ dx m ω x xPlus i
  (xPlus, v, r, gPlus)

/-- Exact scalar amplification factor $\alpha(t) = \left(1 - \frac{t}{2 r^-} \sum_{j} g_{j+1/2}^-
J_{j+1/2}^- \Delta x\right)^{-1}$ solving the Riccati ODE `(2.27)` in $\varphi_{\tau}^{[2]}$. -/
def va2ScalingFactor (t dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω x v : Fin Np → ℝ) (r : ℝ)
    (g : ZMod Nx → ℝ) : ℝ :=
  (1 - (t / (2 * r)) * ∑ j : ZMod Nx, g j * vaCurrentDensity dx m ω x v j * dx)⁻¹

/-- Derivative verification for eq. (2.27): $\alpha(0) = 1$ and $\dot{\alpha}(t) =
\frac{\sum_j g_{j+1/2}^- J_{j+1/2}^- \Delta x}{2 r^-} \alpha(t)^2$ whenever the denominator
is nonzero. -/
theorem hasDerivAt_va2ScalingFactor (dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω x v : Fin Np → ℝ)
    (r : ℝ) (g : ZMod Nx → ℝ) (t : ℝ)
    (hdenom : 1 - (t / (2 * r)) * ∑ j : ZMod Nx, g j * vaCurrentDensity dx m ω x v j * dx ≠ 0) :
    va2ScalingFactor 0 dx m ω x v r g = 1 ∧
    HasDerivAt (fun s ↦ va2ScalingFactor s dx m ω x v r g)
      (((∑ j : ZMod Nx, g j * vaCurrentDensity dx m ω x v j * dx) / (2 * r)) *
        va2ScalingFactor t dx m ω x v r g ^ 2) t := by
  refine ⟨by simp [va2ScalingFactor], ?_⟩
  set S : ℝ := ∑ j : ZMod Nx, g j * vaCurrentDensity dx m ω x v j * dx
  have hlin : HasDerivAt (fun s ↦ 1 - (s / (2 * r)) * S) (-(S / (2 * r))) t := by
    have hd : HasDerivAt (fun s ↦ 1 - s * (S / (2 * r))) (0 - 1 * (S / (2 * r))) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).mul_const (S / (2 * r)))
    convert hd using 1 <;> [ext s; skip] <;> ring
  have hinv : HasDerivAt (fun s ↦ va2ScalingFactor s dx m ω x v r g)
      (-(-(S / (2 * r))) / (1 - (t / (2 * r)) * S) ^ 2) t := hlin.inv hdenom
  convert hinv using 1
  dsimp only [va2ScalingFactor, S]
  rw [inv_pow]
  ring

/-- Second subsystem $\varphi_{\tau}^{[2]}$ of Scheme VA-II (`\label{VA_scaling_update}`,
eq. (2.29)): rescales $g^+_{i+1/2} = \alpha(\tau) g^-_{i+1/2}$ while keeping $x, v, r$ fixed. -/
def va2Sub2 (τ dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω : Fin Np → ℝ)
    (x v : Fin Np → ℝ) (r : ℝ) (g : ZMod Nx → ℝ) :
    (Fin Np → ℝ) × (Fin Np → ℝ) × ℝ × (ZMod Nx → ℝ) :=
  let α : ℝ := va2ScalingFactor τ dx m ω x v r g
  (x, v, r, fun i ↦ α * g i)

/-- Explicit midpoint SAV formula (eq. (2.32)) for the third subsystem $\varphi_{\tau}^{[3]}$:
$r^{\mathrm{mid}} = \frac{r^- - \frac{\tau}{4}\sum_p \omega_p g_p^- v_p^-}{1 + \frac{\tau^2}{8}
\sum_p \omega_p (g_p^-)^2}$. -/
def va2Sub3RMid (τ dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω x v : Fin Np → ℝ) (r : ℝ)
    (g : ZMod Nx → ℝ) : ℝ :=
  (r - (τ / 4) * ∑ p : Fin Np, ω p * vaParticleField dx m g (x p) * v p) /
    (1 + (τ ^ 2 / 8) * ∑ p : Fin Np, ω p * vaParticleField dx m g (x p) ^ 2)

/-- Third subsystem $\varphi_{\tau}^{[3]}$ of Scheme VA-II (`\label{sub:233}`, eqs. (2.30)–(2.32)):
advances velocities $v^+_p = v^-_p + \tau r^{\mathrm{mid}} g^-_p$ and scalar auxiliary variable
$r^+ = 2 r^{\mathrm{mid}} - r^-$, keeping $x$ and $g$ fixed. -/
def va2Sub3 (τ dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω : Fin Np → ℝ)
    (x v : Fin Np → ℝ) (r : ℝ) (g : ZMod Nx → ℝ) :
    (Fin Np → ℝ) × (Fin Np → ℝ) × ℝ × (ZMod Nx → ℝ) :=
  let rMid : ℝ := va2Sub3RMid τ dx m ω x v r g
  let vPlus : Fin Np → ℝ := fun p ↦ v p + τ * rMid * vaParticleField dx m g (x p)
  let rPlus : ℝ := 2 * rMid - r
  (x, vPlus, rPlus, g)

/-- Equivalence theorem for $\varphi_{\tau}^{[3]}$ (eqs. (2.30)–(2.32)): whenever `dx ≠ 0` and
$1 + \frac{\tau^2}{8} \sum_p \omega_p (g_p^-)^2 \ne 0$, the explicit update `va2Sub3` satisfies
the implicit midpoint system (2.30a)–(2.30b) identically. -/
theorem va2Sub3_satisfies_midpoint_equations {τ dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx]
    (m : ℕ) (ω x v : Fin Np → ℝ) (r : ℝ) (g : ZMod Nx → ℝ)
    (hdenom : 1 + (τ ^ 2 / 8) * ∑ p : Fin Np, ω p * vaParticleField dx m g (x p) ^ 2 ≠ 0) :
    let res := va2Sub3 τ dx m ω x v r g
    let vPlus := res.2.1
    let rPlus := res.2.2.1
    let rMid := (r + rPlus) / 2
    let vMid : Fin Np → ℝ := fun p ↦ (v p + vPlus p) / 2
    (∀ p : Fin Np, vPlus p - v p = τ * rMid * vaParticleField dx m g (x p)) ∧
    rPlus - r = -(τ / 2) * ∑ i : ZMod Nx, g i * vaCurrentDensity dx m ω x vMid i * dx ∧
    rPlus - r = -(τ / 2) * ∑ p : Fin Np, ω p * vMid p * vaParticleField dx m g (x p) := by
  dsimp only [va2Sub3]
  set rMid₀ : ℝ := va2Sub3RMid τ dx m ω x v r g
  have hrMid : (r + (2 * rMid₀ - r)) / 2 = rMid₀ := by ring
  rw [hrMid]
  refine ⟨fun _ ↦ by ring, ?_, ?_⟩
  · have hadj := sum_particleField_eq_sum_currentDensity hdx m ω x
      (fun p ↦ (v p + (v p + τ * rMid₀ * vaParticleField dx m g (x p))) / 2) g
    rw [← hadj]
    have hsum_expand :
        (∑ p : Fin Np, ω p *
          ((v p + (v p + τ * rMid₀ * vaParticleField dx m g (x p))) / 2) *
          vaParticleField dx m g (x p)) =
        (∑ p : Fin Np, ω p * vaParticleField dx m g (x p) * v p) +
          (τ / 2) * rMid₀ * ∑ p : Fin Np, ω p * vaParticleField dx m g (x p) ^ 2 := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsum_expand]
    have hdef : rMid₀ * (1 + (τ ^ 2 / 8) * ∑ p : Fin Np, ω p * vaParticleField dx m g (x p) ^ 2) =
        r - (τ / 4) * ∑ p : Fin Np, ω p * vaParticleField dx m g (x p) * v p := by
      dsimp only [rMid₀, va2Sub3RMid]
      exact div_mul_cancel₀ _ hdenom
    linarith
  · have hsum_expand :
        (∑ p : Fin Np, ω p *
          ((v p + (v p + τ * rMid₀ * vaParticleField dx m g (x p))) / 2) *
          vaParticleField dx m g (x p)) =
        (∑ p : Fin Np, ω p * vaParticleField dx m g (x p) * v p) +
          (τ / 2) * rMid₀ * ∑ p : Fin Np, ω p * vaParticleField dx m g (x p) ^ 2 := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsum_expand]
    have hdef : rMid₀ * (1 + (τ ^ 2 / 8) * ∑ p : Fin Np, ω p * vaParticleField dx m g (x p) ^ 2) =
        r - (τ / 4) * ∑ p : Fin Np, ω p * vaParticleField dx m g (x p) * v p := by
      dsimp only [rMid₀, va2Sub3RMid]
      exact div_mul_cancel₀ _ hdenom
    linarith

/-- Subsystem $\varphi_{\tau}^{[3]}$ preserves the total modified energy $\tilde{\mathcal{E}}_T =
\frac{1}{2}\sum_p \omega_p v_p^2 + r^2 - C_0$ (eqs. (2.35)–(2.36)). -/
theorem va2Sub3_preserves_modifiedEnergy {τ dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx] (m : ℕ)
    (ω x v : Fin Np → ℝ) (r : ℝ) (g : ZMod Nx → ℝ) (C0 : ℝ)
    (hdenom : 1 + (τ ^ 2 / 8) * ∑ p : Fin Np, ω p * vaParticleField dx m g (x p) ^ 2 ≠ 0) :
    let res := va2Sub3 τ dx m ω x v r g
    vaModifiedEnergy ω res.2.1 res.2.2.1 C0 = vaModifiedEnergy ω v r C0 := by
  obtain ⟨hv, _, hr⟩ := va2Sub3_satisfies_midpoint_equations hdx m ω x v r g hdenom
  dsimp only at hv hr
  set vPlus := (va2Sub3 τ dx m ω x v r g).2.1
  set rPlus := (va2Sub3 τ dx m ω x v r g).2.2.1
  set rMid := (r + rPlus) / 2
  set vMid : Fin Np → ℝ := fun p ↦ (v p + vPlus p) / 2
  have hkin : vaKineticEnergy ω vPlus - vaKineticEnergy ω v =
      τ * rMid * ∑ p : Fin Np, ω p * vMid p * vaParticleField dx m g (x p) := by
    simp only [vaKineticEnergy_apply, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hvp := hv p
    have hsq : vPlus p ^ 2 - v p ^ 2 = 2 * vMid p * (vPlus p - v p) := by
      dsimp only [vMid]; ring
    rw [hsq, hvp]; ring
  have hsav : rPlus ^ 2 - r ^ 2 =
      -(τ * rMid * ∑ p : Fin Np, ω p * vMid p * vaParticleField dx m g (x p)) := by
    have hsq : rPlus ^ 2 - r ^ 2 = 2 * rMid * (rPlus - r) := by dsimp only [rMid]; ring
    rw [hsq, hr]; ring
  simp only [vaModifiedEnergy_apply]; linarith

end VA2Subsystems

section SchemeVA2

/-- Five-stage symmetric Strang composition (`\label{VA_Strang}`, eq. (2.33)) for Scheme VA-II:
$U^{n+1} = \varphi_{\Delta t/2}^{[1]} \circ \varphi_{\Delta t/2}^{[2]}
\circ \varphi_{\Delta t}^{[3]} \circ \varphi_{\Delta t/2}^{[2]}
\circ \varphi_{\Delta t/2}^{[1]}(U^n)$. -/
def va2StrangStep (dt dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω : Fin Np → ℝ)
    (x v : Fin Np → ℝ) (r : ℝ) (g : ZMod Nx → ℝ) :
    (Fin Np → ℝ) × (Fin Np → ℝ) × ℝ × (ZMod Nx → ℝ) :=
  let s1 := va2Sub1 (dt / 2) dx m ω x v r g
  let s2 := va2Sub2 (dt / 2) dx m ω s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
  let s3 := va2Sub3 dt dx m ω s2.1 s2.2.1 s2.2.2.1 s2.2.2.2
  let s4 := va2Sub2 (dt / 2) dx m ω s3.1 s3.2.1 s3.2.2.1 s3.2.2.2
  va2Sub1 (dt / 2) dx m ω s4.1 s4.2.1 s4.2.2.1 s4.2.2.2

/-- Auxiliary electric-field update (`\label{VA-II_current}`, eq. (2.34)) advancing $E$ alongside
Scheme VA-II via the Villasenor–Buneman current $\bar{J}_{i+1/2}$. -/
def va2FieldUpdate (dt dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω xPrev xNext : Fin Np → ℝ)
    (EPrev : ZMod Nx → ℝ) : ZMod Nx → ℝ :=
  fun i ↦ EPrev i - dt * vbCurrent dt dx m ω xPrev xNext i

/-- Across the five stages of `va2StrangStep`, the total particle displacement is
$x^{n+1}_p - x^n_p = \Delta t \frac{v^n_p + v^{n+1}_p}{2}$. -/
theorem va2StrangStep_position_increment (dt dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ)
    (ω : Fin Np → ℝ) (x v : Fin Np → ℝ) (r : ℝ) (g : ZMod Nx → ℝ) (p : Fin Np) :
    let res := va2StrangStep dt dx m ω x v r g
    res.1 p - x p = dt * ((v p + res.2.1 p) / 2) := by
  dsimp only [va2StrangStep, va2Sub1, va2Sub2, va2Sub3]
  ring

/-- Single-step modified energy conservation for Scheme VA-II (Proposition 2.2, item 1). -/
theorem va2_modifiedEnergy_preserved_step {dt dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx]
    (m : ℕ) (ω x v : Fin Np → ℝ) (r : ℝ) (g : ZMod Nx → ℝ) (C0 : ℝ)
    (hdenom :
      let s1 := va2Sub1 (dt / 2) dx m ω x v r g
      let s2 := va2Sub2 (dt / 2) dx m ω s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
      1 + (dt ^ 2 / 8) * ∑ p : Fin Np, ω p * vaParticleField dx m s2.2.2.2 (s2.1 p) ^ 2 ≠ 0) :
    let res := va2StrangStep dt dx m ω x v r g
    vaModifiedEnergy ω res.2.1 res.2.2.1 C0 = vaModifiedEnergy ω v r C0 := by
  dsimp only [va2StrangStep]
  set s1 := va2Sub1 (dt / 2) dx m ω x v r g
  set s2 := va2Sub2 (dt / 2) dx m ω s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
  have h12 : vaModifiedEnergy ω s2.2.1 s2.2.2.1 C0 = vaModifiedEnergy ω v r C0 := by
    simp only [s2, s1, va2Sub2, va2Sub1]
  have h3 := va2Sub3_preserves_modifiedEnergy (τ := dt) hdx m ω s2.1 s2.2.1 s2.2.2.1 s2.2.2.2 C0
    hdenom
  set s3 := va2Sub3 dt dx m ω s2.1 s2.2.1 s2.2.2.1 s2.2.2.2
  have h45 :
      vaModifiedEnergy ω
        (va2Sub1 (dt / 2) dx m ω
          (va2Sub2 (dt / 2) dx m ω s3.1 s3.2.1 s3.2.2.1 s3.2.2.2).1
          (va2Sub2 (dt / 2) dx m ω s3.1 s3.2.1 s3.2.2.1 s3.2.2.2).2.1
          (va2Sub2 (dt / 2) dx m ω s3.1 s3.2.1 s3.2.2.1 s3.2.2.2).2.2.1
          (va2Sub2 (dt / 2) dx m ω s3.1 s3.2.1 s3.2.2.1 s3.2.2.2).2.2.2).2.1
        (va2Sub1 (dt / 2) dx m ω
          (va2Sub2 (dt / 2) dx m ω s3.1 s3.2.1 s3.2.2.1 s3.2.2.2).1
          (va2Sub2 (dt / 2) dx m ω s3.1 s3.2.1 s3.2.2.1 s3.2.2.2).2.1
          (va2Sub2 (dt / 2) dx m ω s3.1 s3.2.1 s3.2.2.1 s3.2.2.2).2.2.1
          (va2Sub2 (dt / 2) dx m ω s3.1 s3.2.1 s3.2.2.1 s3.2.2.2).2.2.2).2.2.1 C0 =
      vaModifiedEnergy ω s3.2.1 s3.2.2.1 C0 := by
    simp only [va2Sub2, va2Sub1]
  exact h45.trans (h3.trans h12)

/-- Multi-step modified energy conservation for Scheme VA-II across all $n \in \mathbb{N}$
(Proposition 2.2, item 1). -/
theorem va2_modifiedEnergy_preserved {dt dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx] (m : ℕ)
    (ω : Fin Np → ℝ) (x v : ℕ → Fin Np → ℝ) (r : ℕ → ℝ) (g : ℕ → ZMod Nx → ℝ) (C0 : ℝ)
    (hsteps : ∀ n : ℕ,
      (x (n + 1), v (n + 1), r (n + 1), g (n + 1)) =
        va2StrangStep dt dx m ω (x n) (v n) (r n) (g n))
    (hdenoms : ∀ n : ℕ,
      let s1 := va2Sub1 (dt / 2) dx m ω (x n) (v n) (r n) (g n)
      let s2 := va2Sub2 (dt / 2) dx m ω s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
      1 + (dt ^ 2 / 8) * ∑ p : Fin Np, ω p * vaParticleField dx m s2.2.2.2 (s2.1 p) ^ 2 ≠ 0)
    (n : ℕ) :
    vaModifiedEnergy ω (v n) (r n) C0 = vaModifiedEnergy ω (v 0) (r 0) C0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hstep := va2_modifiedEnergy_preserved_step hdx m ω (x k) (v k) (r k) (g k) C0 (hdenoms k)
    have hk := hsteps k
    have hv : v (k + 1) = (va2StrangStep dt dx m ω (x k) (v k) (r k) (g k)).2.1 := by
      rw [← hk]
    have hr : r (k + 1) = (va2StrangStep dt dx m ω (x k) (v k) (r k) (g k)).2.2.1 := by
      rw [← hk]
    rw [hv, hr]
    exact hstep.trans ih

/-- Single-step discrete Gauss-law preservation for Scheme VA-II (Proposition 2.2, item 2). -/
theorem va2_gaussLaw_preserved_step {dt dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (hdt : dt ≠ 0)
    (hdx : 0 < dx) {m : ℕ} (hm : 1 ≤ m) (ω xPrev xNext : Fin Np → ℝ) (EPrev : ZMod Nx → ℝ)
    (hgauss : SatisfiesDiscreteGaussLaw dx EPrev (vaChargeDensity dx m ω xPrev)) :
    SatisfiesDiscreteGaussLaw dx (va2FieldUpdate dt dx m ω xPrev xNext EPrev)
      (vaChargeDensity dx m ω xNext) := by
  intro i
  have hcont := vaChargeDensity_sub_eq_vbCurrent_diff hdt hdx hm ω xPrev xNext i
  have hgi := hgauss i
  have hdx_ne : dx ≠ 0 := hdx.ne'
  simp only [va2FieldUpdate]
  have hmul : dx * (vaChargeDensity dx m ω xNext i - vaChargeDensity dx m ω xPrev i) =
      -dt * (vbCurrent dt dx m ω xPrev xNext i - vbCurrent dt dx m ω xPrev xNext (i - 1)) := by
    rw [hcont]; field_simp
  linarith

/-- Multi-step discrete Gauss-law preservation for Scheme VA-II across all $n \in \mathbb{N}$
(Proposition 2.2, item 2). -/
theorem va2_gaussLaw_preserved {dt dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (hdt : dt ≠ 0) (hdx : 0 < dx)
    {m : ℕ} (hm : 1 ≤ m) (ω : Fin Np → ℝ) (x : ℕ → Fin Np → ℝ) (E : ℕ → ZMod Nx → ℝ)
    (hE : ∀ n : ℕ, E (n + 1) = va2FieldUpdate dt dx m ω (x n) (x (n + 1)) (E n))
    (hgauss0 : SatisfiesDiscreteGaussLaw dx (E 0) (vaChargeDensity dx m ω (x 0))) (n : ℕ) :
    SatisfiesDiscreteGaussLaw dx (E n) (vaChargeDensity dx m ω (x n)) := by
  induction n with
  | zero => exact hgauss0
  | succ k ih =>
    rw [hE k]
    exact va2_gaussLaw_preserved_step hdt hdx hm ω (x k) (x (k + 1)) (E k) ih

end SchemeVA2

section Remark24Splitting

/-- First subflow $\varphi_{\tau}^{[1]}$ of the alternative two-subsystem Strang integrator in
Remark 2.4 (`\label{va0_1}`, lines 505–522): advances particle positions
$x^+_p = x^-_p + \tau v^-_p$ and electric field $E^+_{i+1/2} = E^-_{i+1/2} -
\tau \bar{J}_{i+1/2}$, keeping $v$ and $r$ fixed. -/
def remark24Sub1 (τ dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω : Fin Np → ℝ)
    (x v : Fin Np → ℝ) (E : ZMod Nx → ℝ) (r : ℝ) :
    (Fin Np → ℝ) × (Fin Np → ℝ) × (ZMod Nx → ℝ) × ℝ :=
  let xPlus : Fin Np → ℝ := fun p ↦ x p + τ * v p
  let EPlus : ZMod Nx → ℝ := fun i ↦ E i - τ * vbCurrent τ dx m ω x xPlus i
  (xPlus, v, EPlus, r)

/-- Second subflow $\varphi_{\tau}^{[2]}$ of Remark 2.4 (`\label{va0_2}`, lines 529–536):
uses any first-order midpoint approximation $g^\star_{i+1/2}$ of $g(t^{n+1/2})$ in the midpoint
velocity and SAV update (`va2Sub3`), preserving $\tilde{\mathcal{E}}_T$. -/
def remark24Sub2 (τ dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω : Fin Np → ℝ)
    (gStar : ZMod Nx → ℝ) (x v : Fin Np → ℝ) (E : ZMod Nx → ℝ) (r : ℝ) :
    (Fin Np → ℝ) × (Fin Np → ℝ) × (ZMod Nx → ℝ) × ℝ :=
  let s := va2Sub3 τ dx m ω x v r gStar
  (s.1, s.2.1, E, s.2.2.1)

/-- Two-subsystem Strang composition $\varphi_{\Delta t/2}^{[1]} \circ \varphi_{\Delta t}^{[2]}
\circ \varphi_{\Delta t/2}^{[1]}$ of Remark 2.4 (line 517). -/
def remark24StrangStep (dt dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω : Fin Np → ℝ)
    (gStar : ZMod Nx → ℝ) (x v : Fin Np → ℝ) (E : ZMod Nx → ℝ) (r : ℝ) :
    (Fin Np → ℝ) × (Fin Np → ℝ) × (ZMod Nx → ℝ) × ℝ :=
  let s1 := remark24Sub1 (dt / 2) dx m ω x v E r
  let s2 := remark24Sub2 dt dx m ω gStar s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
  remark24Sub1 (dt / 2) dx m ω s2.1 s2.2.1 s2.2.2.1 s2.2.2.2

/-- Remark 2.4 modified energy conservation: $\varphi_{\Delta t/2}^{[1]} \circ
\varphi_{\Delta t}^{[2]} \circ \varphi_{\Delta t/2}^{[1]}$ preserves $\tilde{\mathcal{E}}_T$. -/
theorem remark24_modifiedEnergy_preserved_step {dt dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx]
    (m : ℕ) (ω : Fin Np → ℝ) (gStar : ZMod Nx → ℝ) (x v : Fin Np → ℝ) (E : ZMod Nx → ℝ)
    (r C0 : ℝ)
    (hdenom :
      let s1 := remark24Sub1 (dt / 2) dx m ω x v E r
      1 + (dt ^ 2 / 8) * ∑ p : Fin Np, ω p * vaParticleField dx m gStar (s1.1 p) ^ 2 ≠ 0) :
    let res := remark24StrangStep dt dx m ω gStar x v E r
    vaModifiedEnergy ω res.2.1 res.2.2.2 C0 = vaModifiedEnergy ω v r C0 := by
  dsimp only [remark24StrangStep]
  set s1 := remark24Sub1 (dt / 2) dx m ω x v E r
  have h1 : vaModifiedEnergy ω s1.2.1 s1.2.2.2 C0 = vaModifiedEnergy ω v r C0 := by
    simp only [s1, remark24Sub1]
  have h2 := va2Sub3_preserves_modifiedEnergy (τ := dt) hdx m ω s1.1 s1.2.1 s1.2.2.2 gStar C0
    hdenom
  set s2 := remark24Sub2 dt dx m ω gStar s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
  have h3 :
      vaModifiedEnergy ω (remark24Sub1 (dt / 2) dx m ω s2.1 s2.2.1 s2.2.2.1 s2.2.2.2).2.1
        (remark24Sub1 (dt / 2) dx m ω s2.1 s2.2.1 s2.2.2.1 s2.2.2.2).2.2.2 C0 =
      vaModifiedEnergy ω s2.2.1 s2.2.2.2 C0 := by
    simp only [remark24Sub1]
  exact h3.trans (h2.trans h1)

/-- Remark 2.4 discrete Gauss-law preservation: both half-steps $\varphi_{\Delta t/2}^{[1]}$
propagate the discrete Gauss law exactly. -/
theorem remark24_gaussLaw_preserved_step {dt dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (hdt : dt ≠ 0)
    (hdx : 0 < dx) {m : ℕ} (hm : 1 ≤ m) (ω : Fin Np → ℝ) (gStar : ZMod Nx → ℝ)
    (x v : Fin Np → ℝ) (E : ZMod Nx → ℝ) (r : ℝ)
    (hgauss : SatisfiesDiscreteGaussLaw dx E (vaChargeDensity dx m ω x)) :
    let res := remark24StrangStep dt dx m ω gStar x v E r
    SatisfiesDiscreteGaussLaw dx res.2.2.1 (vaChargeDensity dx m ω res.1) := by
  have hdt2 : dt / 2 ≠ 0 := div_ne_zero hdt (by norm_num)
  have hdx_ne : dx ≠ 0 := hdx.ne'
  dsimp only [remark24StrangStep, remark24Sub1, remark24Sub2, va2Sub3]
  set x1 : Fin Np → ℝ := fun p ↦ x p + dt / 2 * v p
  set E1 : ZMod Nx → ℝ := fun i ↦ E i - dt / 2 * vbCurrent (dt / 2) dx m ω x x1 i
  have hg1 : SatisfiesDiscreteGaussLaw dx E1 (vaChargeDensity dx m ω x1) := by
    intro i
    have hcont := vaChargeDensity_sub_eq_vbCurrent_diff hdt2 hdx hm ω x x1 i
    have hgi := hgauss i
    have hmul : dx * (vaChargeDensity dx m ω x1 i - vaChargeDensity dx m ω x i) =
        -(dt / 2) *
          (vbCurrent (dt / 2) dx m ω x x1 i - vbCurrent (dt / 2) dx m ω x x1 (i - 1)) := by
      rw [hcont]; field_simp
    dsimp only [E1]; linarith
  set v2 : Fin Np → ℝ := fun p ↦
    v p + dt * va2Sub3RMid dt dx m ω x1 v r gStar * vaParticleField dx m gStar (x1 p)
  set x2 : Fin Np → ℝ := fun p ↦ x1 p + dt / 2 * v2 p
  intro i
  have hcont2 := vaChargeDensity_sub_eq_vbCurrent_diff hdt2 hdx hm ω x1 x2 i
  have hgi1 := hg1 i
  have hmul2 : dx * (vaChargeDensity dx m ω x2 i - vaChargeDensity dx m ω x1 i) =
      -(dt / 2) *
        (vbCurrent (dt / 2) dx m ω x1 x2 i - vbCurrent (dt / 2) dx m ω x1 x2 (i - 1)) := by
    rw [hcont2]; field_simp
  dsimp only [E1] at hgi1
  linarith

end Remark24Splitting

end Papers.arxiv_2610_16028
