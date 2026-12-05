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
public import Papers.arxiv_2610_16028.VlasovMaxwell

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scheme VM-II and 3D3V SAV–Yee Extension for the Vlasov–Maxwell System

This module formalizes Subsection 3.3 (`\label{subsec:VM-II}`, eqs. (3.11)–(3.26), Proposition 3.2)
and Remark 3.3 (eqs. (3.27)–(3.32)) of Fan, Crouseilles, and Hu (`arXiv:2610.16028v1`):

- **Scaled-field reformulation & four subsystems of Scheme VM-II**: the $(r_x, r_y, g_x, g_y)$
  formulation (`eqs. (3.11)–(3.12)`), the four split subflows
  $\varphi_{\tau}^{[1]}, \varphi_{\tau}^{[2]}, \varphi_{\tau}^{[3]}, \varphi_{\tau}^{[4]}$
  (`eqs. (3.13)–(3.22)`), the periodic tridiagonal solve for $G_y^+ = r_y^+ g_y^+$ (`eq. (3.20)`),
  the quadratic SAV update (`eq. (3.21)`), and the Cayley magnetic velocity rotation (`eq. (3.22)`).
- **Seven-stage Strang composition & Proposition 3.2**: exact conservation of the discrete modified
  energy $\tilde{\mathcal{E}}_T^n$ and the discrete Gauss law $E_{x,i+1/2}^n - E_{x,i-1/2}^n =
  \Delta x(\rho_i^n - 1)$ for all $n \in \mathbb{N}$.
- **Remark 3.3 (3D3V SAV–Yee extension)**: discrete Yee-lattice identity
  $\nabla_h \cdot (\nabla_h \times \boldsymbol{B}_h) = 0$ (`eq. (3.31)`), 3D Yee curl
  summation-by-parts, Esirkepov discrete Gauss-law propagation (`eqs. (3.29)–(3.31)`), and
  semi-discrete 3D3V modified energy conservation (`eqs. (3.27)–(3.28)`).

## Main declarations

- **Scaled-field equations & subsystems**: `hasDerivAt_vmScaledFieldX_equation`,
  `hasDerivAt_vmScaledFieldY_equation`, `hasDerivAt_vmGyProduct_equation`, `vm2Sub1`,
  `vm2ScalingFactorX`, `vm2ScalingFactorY`, `vm2Sub2`, `vm2Sub3RxMid`, `vm2Sub3RyMid`, `vm2Sub3`,
  `vm2Sub3_satisfies_midpoint_equations`, `vm2Sub3_preserves_modifiedEnergy`.
- **Subsystem $\varphi_{\tau}^{[4]}$ & Proposition 3.2**: `vm2Sub4TridiagRHS`,
  `vm2Sub4_field_iff_tridiagonal`, `vm2Sub4_quadratic_sav_identity`, `vm2Sub4_cayley_spec`,
  `vm2Sub4`, `vm2Sub4_preserves_modifiedEnergy`, `vm2StrangStep`, `vm2FieldUpdateEx`,
  `vm2FieldUpdateEy`, `vm2_modifiedEnergy_preserved_step`, `vm2_modifiedEnergy_preserved`,
  `vm2_gaussLaw_preserved_step`, `vm2_gaussLaw_preserved`.
- **Remark 3.3 (3D3V SAV–Yee)**: `yee3DCurlX`, `yee3DCurlY`, `yee3DCurlZ`, `yee3DDiv`,
  `yee3D_div_curl_zero`, `yee3D_curl_sbp`, `esirkepov3D_gaussLaw_step`, `vm3DModifiedEnergy`,
  `hasDerivAt_vm3DSemiDiscreteEnergy`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2610_16028

open scoped BigOperators

section ScaledReformulationVM

/-- Scaled longitudinal field ODE `(3.11d)`: if $E_{x,i+1/2}(t) = r_x(t) g_{x,i+1/2}(t)$
with $\dot{E}_{x,i+1/2} = -J_{x,i+1/2}$ and $\dot{r}_x = -\frac{1}{2}\sum_j g_{x,j+1/2}
J_{x,j+1/2}\Delta x$, then $r_x(t)\dot{g}_{x,i+1/2}(t) = -J_{x,i+1/2}(t) +
\frac{1}{2}g_{x,i+1/2}(t)\sum_j g_{x,j+1/2}(t)J_{x,j+1/2}(t)\Delta x$. -/
theorem hasDerivAt_vmScaledFieldX_equation {dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (m : ℕ)
    (ω : Fin Np → ℝ) (x vx : ℝ → Fin Np → ℝ) (gx : ℝ → ZMod Nx → ℝ) (rx : ℝ → ℝ)
    (i : ZMod Nx) (t : ℝ)
    (hEx : HasDerivAt (fun s ↦ rx s * gx s i) (-vmCurrentX dx m ω (x t) (vx t) i) t)
    (hdrx : HasDerivAt rx
      (-(1 / 2) * ∑ j : ZMod Nx, gx t j * vmCurrentX dx m ω (x t) (vx t) j * dx) t)
    (dgx : ℝ) (hdgx : HasDerivAt (fun s ↦ gx s i) dgx t) :
    rx t * dgx = -vmCurrentX dx m ω (x t) (vx t) i +
      (1 / 2) * gx t i * ∑ j : ZMod Nx, gx t j * vmCurrentX dx m ω (x t) (vx t) j * dx := by
  have hprod := hdrx.mul hdgx
  have heq := hEx.unique hprod
  linarith

/-- Scaled transverse field ODE `(3.11e)`: if $E_{y,i}(t) = r_y(t) g_{y,i}(t)$ with
$\dot{E}_{y,i} = -J_{y,i} - \frac{B_{i+1/2}-B_{i-1/2}}{\Delta x}$ and
$\dot{r}_y = -\frac{1}{2}\sum_j g_{y,j} J_{y,j}\Delta x -
\frac{1}{2}\sum_j g_{y,j}(B_{j+1/2}-B_{j-1/2})$, then $r_y(t)\dot{g}_{y,i}(t)$
satisfies `(3.11e)`. -/
theorem hasDerivAt_vmScaledFieldY_equation {dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (m : ℕ)
    (ω : Fin Np → ℝ) (x vy : ℝ → Fin Np → ℝ) (gy B : ℝ → ZMod Nx → ℝ) (ry : ℝ → ℝ)
    (i : ZMod Nx) (t : ℝ)
    (hEy : HasDerivAt (fun s ↦ ry s * gy s i)
      (-vmCurrentY dx m ω (x t) (vy t) i - (B t i - B t (i - 1)) / dx) t)
    (hdry : HasDerivAt ry
      (-(1 / 2) * ∑ j : ZMod Nx, gy t j * vmCurrentY dx m ω (x t) (vy t) j * dx -
        (1 / 2) * ∑ j : ZMod Nx, gy t j * (B t j - B t (j - 1))) t)
    (dgy : ℝ) (hdgy : HasDerivAt (fun s ↦ gy s i) dgy t) :
    ry t * dgy = -vmCurrentY dx m ω (x t) (vy t) i - (B t i - B t (i - 1)) / dx +
      (1 / 2) * gy t i * (∑ j : ZMod Nx, gy t j * vmCurrentY dx m ω (x t) (vy t) j * dx) +
      (1 / 2) * gy t i * (∑ j : ZMod Nx, gy t j * (B t j - B t (j - 1))) := by
  have hprod := hdry.mul hdgy
  have heq := hEy.unique hprod
  linarith

/-- Product derivative identity `(3.18)` in $\varphi_{\Delta t}^{[4]}$: adding the $\dot{r}_y$
and $r_y \dot{g}_{y,i}$ equations in `(3.13d)` yields
$\frac{d}{dt}(r_y(t) g_{y,i}(t)) = -\frac{B_{i+1/2}(t) - B_{i-1/2}(t)}{\Delta x}$. -/
theorem hasDerivAt_vmGyProduct_equation {dx : ℝ} {Nx : ℕ} [NeZero Nx]
    (gy B : ℝ → ZMod Nx → ℝ) (ry : ℝ → ℝ) (i : ZMod Nx) (t : ℝ)
    (dry dgy : ℝ) (hdry : HasDerivAt ry dry t) (hdgy : HasDerivAt (fun s ↦ gy s i) dgy t)
    (hry_eq : dry = -(1 / 2) * ∑ j : ZMod Nx, gy t j * (B t j - B t (j - 1)))
    (hgy_eq : ry t * dgy = -(B t i - B t (i - 1)) / dx +
      (1 / 2) * gy t i * ∑ j : ZMod Nx, gy t j * (B t j - B t (j - 1))) :
    HasDerivAt (fun s ↦ ry s * gy s i) (-(B t i - B t (i - 1)) / dx) t := by
  have hprod := hdry.mul hdgy
  convert hprod using 1
  rw [hry_eq]
  linarith

end ScaledReformulationVM

section VM2Subsystems

/-- First subsystem $\varphi_{\tau}^{[1]}$ of Scheme VM-II (`eqs. (3.14)–(3.15)`):
advances $x^+_p = x^-_p + \tau v^-_{x,p}$, $g^+_{x,i+1/2} = g^-_{x,i+1/2} -
\frac{\tau}{r_x^-} \bar{J}_{x,i+1/2}$, and $g^+_{y,i} = g^-_{y,i} -
\frac{\tau}{r_y^-} J^{\mathrm{mid}}_{y,i}$, keeping $v_x, v_y, B, r_x, r_y$ fixed. -/
def vm2Sub1 (τ dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω : Fin Np → ℝ)
    (x vx vy : Fin Np → ℝ) (B : ZMod Nx → ℝ) (rx ry : ℝ) (gx gy : ZMod Nx → ℝ) :
    (Fin Np → ℝ) × (Fin Np → ℝ) × (Fin Np → ℝ) ×
      (ZMod Nx → ℝ) × ℝ × ℝ × (ZMod Nx → ℝ) × (ZMod Nx → ℝ) :=
  let xPlus : Fin Np → ℝ := fun p ↦ x p + τ * vx p
  let xMid : Fin Np → ℝ := fun p ↦ (x p + xPlus p) / 2
  let gxPlus : ZMod Nx → ℝ := fun i ↦ gx i - (τ / rx) * vbCurrent τ dx m ω x xPlus i
  let gyPlus : ZMod Nx → ℝ := fun i ↦ gy i - (τ / ry) * vmCurrentY dx m ω xMid vy i
  (xPlus, vx, vy, B, rx, ry, gxPlus, gyPlus)

/-- Exact amplification factor for $g_x$ in $\varphi_{\tau}^{[2]}$ (`eq. (3.16a)`). -/
def vm2ScalingFactorX (τ dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω x vx : Fin Np → ℝ)
    (rx : ℝ) (gx : ZMod Nx → ℝ) : ℝ :=
  (1 - (τ / (2 * rx)) * ∑ j : ZMod Nx, gx j * vmCurrentX dx m ω x vx j * dx)⁻¹

/-- Exact amplification factor for $g_y$ in $\varphi_{\tau}^{[2]}$ (`eq. (3.16b)`). -/
def vm2ScalingFactorY (τ dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω x vy : Fin Np → ℝ)
    (ry : ℝ) (gy : ZMod Nx → ℝ) : ℝ :=
  (1 - (τ / (2 * ry)) * ∑ j : ZMod Nx, gy j * vmCurrentY dx m ω x vy j * dx)⁻¹

/-- Second subsystem $\varphi_{\tau}^{[2]}$ of Scheme VM-II (`eq. (3.16)`):
rescales $g_x$ and $g_y$ while keeping $x, v_x, v_y, B, r_x, r_y$ fixed. -/
def vm2Sub2 (τ dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω : Fin Np → ℝ)
    (x vx vy : Fin Np → ℝ) (B : ZMod Nx → ℝ) (rx ry : ℝ) (gx gy : ZMod Nx → ℝ) :
    (Fin Np → ℝ) × (Fin Np → ℝ) × (Fin Np → ℝ) ×
      (ZMod Nx → ℝ) × ℝ × ℝ × (ZMod Nx → ℝ) × (ZMod Nx → ℝ) :=
  let αx := vm2ScalingFactorX τ dx m ω x vx rx gx
  let αy := vm2ScalingFactorY τ dx m ω x vy ry gy
  (x, vx, vy, B, rx, ry, fun i ↦ αx * gx i, fun i ↦ αy * gy i)

/-- Explicit midpoint SAV $r_x^{\mathrm{mid}}$ in $\varphi_{\tau}^{[3]}$ (`eq. (3.17e)`). -/
def vm2Sub3RxMid (τ dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω x vx : Fin Np → ℝ) (rx : ℝ)
    (gx : ZMod Nx → ℝ) : ℝ :=
  (rx - (τ / 4) * ∑ p : Fin Np, ω p * vmParticleEx dx m gx (x p) * vx p) /
    (1 + (τ ^ 2 / 8) * ∑ p : Fin Np, ω p * vmParticleEx dx m gx (x p) ^ 2)

/-- Explicit midpoint SAV $r_y^{\mathrm{mid}}$ in $\varphi_{\tau}^{[3]}$ (`eq. (3.17f)`). -/
def vm2Sub3RyMid (τ dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω x vy : Fin Np → ℝ) (ry : ℝ)
    (gy : ZMod Nx → ℝ) : ℝ :=
  (ry - (τ / 4) * ∑ p : Fin Np, ω p * vmParticleEy dx m gy (x p) * vy p) /
    (1 + (τ ^ 2 / 8) * ∑ p : Fin Np, ω p * vmParticleEy dx m gy (x p) ^ 2)

/-- Third subsystem $\varphi_{\tau}^{[3]}$ of Scheme VM-II (`eqs. (3.17a)–(3.17f)`):
advances $v_x, v_y, r_x, r_y$ using $r_x^{\mathrm{mid}}, r_y^{\mathrm{mid}}$, keeping
$x, B, g_x, g_y$ fixed. -/
def vm2Sub3 (τ dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω : Fin Np → ℝ)
    (x vx vy : Fin Np → ℝ) (B : ZMod Nx → ℝ) (rx ry : ℝ) (gx gy : ZMod Nx → ℝ) :
    (Fin Np → ℝ) × (Fin Np → ℝ) × (Fin Np → ℝ) ×
      (ZMod Nx → ℝ) × ℝ × ℝ × (ZMod Nx → ℝ) × (ZMod Nx → ℝ) :=
  let rxMid := vm2Sub3RxMid τ dx m ω x vx rx gx
  let ryMid := vm2Sub3RyMid τ dx m ω x vy ry gy
  let vxPlus : Fin Np → ℝ := fun p ↦ vx p + τ * rxMid * vmParticleEx dx m gx (x p)
  let vyPlus : Fin Np → ℝ := fun p ↦ vy p + τ * ryMid * vmParticleEy dx m gy (x p)
  let rxPlus : ℝ := rx - (τ / 2) * ∑ p : Fin Np, ω p * vmParticleEx dx m gx (x p) *
    ((vx p + vxPlus p) / 2)
  let ryPlus : ℝ := ry - (τ / 2) * ∑ p : Fin Np, ω p * vmParticleEy dx m gy (x p) *
    ((vy p + vyPlus p) / 2)
  (x, vxPlus, vyPlus, B, rxPlus, ryPlus, gx, gy)

/-- Verification that `vm2Sub3` satisfies the coupled midpoint equations `(3.17a)`–`(3.17d)`. -/
theorem vm2Sub3_satisfies_midpoint_equations (τ dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ)
    (ω : Fin Np → ℝ) (x vx vy : Fin Np → ℝ) (B : ZMod Nx → ℝ) (rx ry : ℝ) (gx gy : ZMod Nx → ℝ)
    (hdenX : 1 + (τ ^ 2 / 8) * ∑ p : Fin Np, ω p * vmParticleEx dx m gx (x p) ^ 2 ≠ 0)
    (hdenY : 1 + (τ ^ 2 / 8) * ∑ p : Fin Np, ω p * vmParticleEy dx m gy (x p) ^ 2 ≠ 0) :
    let res := vm2Sub3 τ dx m ω x vx vy B rx ry gx gy
    let vxPlus := res.2.1; let vyPlus := res.2.2.1
    let rxPlus := res.2.2.2.2.1; let ryPlus := res.2.2.2.2.2.1
    let rxMid := (rx + rxPlus) / 2; let ryMid := (ry + ryPlus) / 2
    (∀ p : Fin Np, vxPlus p - vx p = τ * rxMid * vmParticleEx dx m gx (x p)) ∧
    (∀ p : Fin Np, vyPlus p - vy p = τ * ryMid * vmParticleEy dx m gy (x p)) ∧
    (rxPlus - rx = -(τ / 2) * ∑ p : Fin Np, ω p * vmParticleEx dx m gx (x p) *
      ((vx p + vxPlus p) / 2)) ∧
    (ryPlus - ry = -(τ / 2) * ∑ p : Fin Np, ω p * vmParticleEy dx m gy (x p) *
      ((vy p + vyPlus p) / 2)) := by
  have hX :
      let vxPlus := fun p ↦ vx p + τ * vm2Sub3RxMid τ dx m ω x vx rx gx * vmParticleEx dx m gx (x p)
      let rxPlus := rx - (τ / 2) * ∑ p : Fin Np, ω p * vmParticleEx dx m gx (x p) *
        ((vx p + vxPlus p) / 2)
      (rx + rxPlus) / 2 = vm2Sub3RxMid τ dx m ω x vx rx gx := by
    dsimp only [vm2Sub3RxMid]
    set S1 : ℝ := ∑ p : Fin Np, ω p * vmParticleEx dx m gx (x p) * vx p
    set S2 : ℝ := ∑ p : Fin Np, ω p * vmParticleEx dx m gx (x p) ^ 2
    have hden8 : 8 + τ ^ 2 * S2 ≠ 0 := by
      intro h0; apply hdenX; linear_combination (1 / 8 : ℝ) * h0
    set rM : ℝ := (rx - (τ / 4) * S1) / (1 + (τ ^ 2 / 8) * S2)
    have hsum : (∑ p : Fin Np, ω p * vmParticleEx dx m gx (x p) *
        ((vx p + (vx p + τ * rM * vmParticleEx dx m gx (x p))) / 2)) =
        S1 + (τ / 2) * rM * S2 := by
      dsimp only [S1, S2]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsum]
    dsimp only [rM]
    field_simp
    ring
  have hY :
      let vyPlus := fun p ↦ vy p + τ * vm2Sub3RyMid τ dx m ω x vy ry gy * vmParticleEy dx m gy (x p)
      let ryPlus := ry - (τ / 2) * ∑ p : Fin Np, ω p * vmParticleEy dx m gy (x p) *
        ((vy p + vyPlus p) / 2)
      (ry + ryPlus) / 2 = vm2Sub3RyMid τ dx m ω x vy ry gy := by
    dsimp only [vm2Sub3RyMid]
    set S1 : ℝ := ∑ p : Fin Np, ω p * vmParticleEy dx m gy (x p) * vy p
    set S2 : ℝ := ∑ p : Fin Np, ω p * vmParticleEy dx m gy (x p) ^ 2
    have hden8 : 8 + τ ^ 2 * S2 ≠ 0 := by
      intro h0; apply hdenY; linear_combination (1 / 8 : ℝ) * h0
    set rM : ℝ := (ry - (τ / 4) * S1) / (1 + (τ ^ 2 / 8) * S2)
    have hsum : (∑ p : Fin Np, ω p * vmParticleEy dx m gy (x p) *
        ((vy p + (vy p + τ * rM * vmParticleEy dx m gy (x p))) / 2)) =
        S1 + (τ / 2) * rM * S2 := by
      dsimp only [S1, S2]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsum]
    dsimp only [rM]
    field_simp
    ring
  dsimp only [vm2Sub3] at hX hY ⊢
  refine ⟨fun p ↦ by rw [hX]; ring, fun p ↦ by rw [hY]; ring, ?_, ?_⟩
  · simp only [sub_eq_add_neg]; ring
  · simp only [sub_eq_add_neg]; ring

/-- Subsystem $\varphi_{\tau}^{[3]}$ preserves `vmModifiedEnergy` exactly (`eq. (3.25)`). -/
theorem vm2Sub3_preserves_modifiedEnergy (τ dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ)
    (ω : Fin Np → ℝ) (x vx vy : Fin Np → ℝ) (B : ZMod Nx → ℝ) (rx ry : ℝ) (gx gy : ZMod Nx → ℝ)
    (C0 : ℝ)
    (hdenX : 1 + (τ ^ 2 / 8) * ∑ p : Fin Np, ω p * vmParticleEx dx m gx (x p) ^ 2 ≠ 0)
    (hdenY : 1 + (τ ^ 2 / 8) * ∑ p : Fin Np, ω p * vmParticleEy dx m gy (x p) ^ 2 ≠ 0) :
    let res := vm2Sub3 τ dx m ω x vx vy B rx ry gx gy
    vmModifiedEnergy dx ω res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.2.2.2.2.2.1 C0 =
      vmModifiedEnergy dx ω vx vy B rx ry C0 := by
  have hm := vm2Sub3_satisfies_midpoint_equations τ dx m ω x vx vy B rx ry gx gy hdenX hdenY
  rcases hm with ⟨hvx, hvy, hrx, hry⟩
  dsimp only [vm2Sub3] at hvx hvy hrx hry ⊢
  set vxPlus : Fin Np → ℝ := fun p ↦ vx p + τ * vm2Sub3RxMid τ dx m ω x vx rx gx *
    vmParticleEx dx m gx (x p)
  set vyPlus : Fin Np → ℝ := fun p ↦ vy p + τ * vm2Sub3RyMid τ dx m ω x vy ry gy *
    vmParticleEy dx m gy (x p)
  set rxPlus : ℝ := rx - (τ / 2) * ∑ p : Fin Np, ω p * vmParticleEx dx m gx (x p) *
    ((vx p + vxPlus p) / 2)
  set ryPlus : ℝ := ry - (τ / 2) * ∑ p : Fin Np, ω p * vmParticleEy dx m gy (x p) *
    ((vy p + vyPlus p) / 2)
  have hkin : vmKineticEnergy ω vxPlus vyPlus - vmKineticEnergy ω vx vy =
      τ * ((rx + rxPlus) / 2) *
          (∑ p : Fin Np, ω p * vmParticleEx dx m gx (x p) * ((vx p + vxPlus p) / 2)) +
        τ * ((ry + ryPlus) / 2) *
          (∑ p : Fin Np, ω p * vmParticleEy dx m gy (x p) * ((vy p + vyPlus p) / 2)) := by
    rw [vmKineticEnergy_def, vmKineticEnergy_def]
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hterm : ∀ p : Fin Np,
        (1 / 2 : ℝ) * (ω p * (vxPlus p ^ 2 + vyPlus p ^ 2) - ω p * (vx p ^ 2 + vy p ^ 2)) =
        τ * ((rx + rxPlus) / 2) * (ω p * vmParticleEx dx m gx (x p) * ((vx p + vxPlus p) / 2)) +
          τ * ((ry + ryPlus) / 2) *
            (ω p * vmParticleEy dx m gy (x p) * ((vy p + vyPlus p) / 2)) := by
      intro p
      have hsqx : vxPlus p ^ 2 - vx p ^ 2 =
          2 * ((vx p + vxPlus p) / 2) * (vxPlus p - vx p) := by ring
      have hsqy : vyPlus p ^ 2 - vy p ^ 2 =
          2 * ((vy p + vyPlus p) / 2) * (vyPlus p - vy p) := by ring
      calc
        _ = (1 / 2 : ℝ) * ω p * ((vxPlus p ^ 2 - vx p ^ 2) + (vyPlus p ^ 2 - vy p ^ 2)) := by ring
        _ = (1 / 2 : ℝ) * ω p * (2 * ((vx p + vxPlus p) / 2) * (vxPlus p - vx p) +
            2 * ((vy p + vyPlus p) / 2) * (vyPlus p - vy p)) := by rw [hsqx, hsqy]
        _ = (1 / 2 : ℝ) * ω p * (2 * ((vx p + vxPlus p) / 2) *
              (τ * ((rx + rxPlus) / 2) * vmParticleEx dx m gx (x p)) +
            2 * ((vy p + vyPlus p) / 2) *
              (τ * ((ry + ryPlus) / 2) * vmParticleEy dx m gy (x p))) := by rw [hvx p, hvy p]
        _ = _ := by ring
    rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  have hrx2 : rxPlus ^ 2 - rx ^ 2 =
      -τ * ((rx + rxPlus) / 2) *
        (∑ p : Fin Np, ω p * vmParticleEx dx m gx (x p) * ((vx p + vxPlus p) / 2)) := by
    have hsq : rxPlus ^ 2 - rx ^ 2 = 2 * ((rx + rxPlus) / 2) * (rxPlus - rx) := by ring
    rw [hsq, hrx]; ring
  have hry2 : ryPlus ^ 2 - ry ^ 2 =
      -τ * ((ry + ryPlus) / 2) *
        (∑ p : Fin Np, ω p * vmParticleEy dx m gy (x p) * ((vy p + vyPlus p) / 2)) := by
    have hsq : ryPlus ^ 2 - ry ^ 2 = 2 * ((ry + ryPlus) / 2) * (ryPlus - ry) := by ring
    rw [hsq, hry]; ring
  rw [vmModifiedEnergy_def, vmModifiedEnergy_def]
  linarith

/-- Right-hand side of the periodic tridiagonal linear system `(3.20)` for $G_y^+ = r_y^+ g_y^+$
in $\varphi_{\tau}^{[4]}$, with $k = \frac{\tau^2}{4\Delta x^2}$. -/
def vm2Sub4TridiagRHS (τ dx : ℝ) {Nx : ℕ} (GyMinus BMinus : ZMod Nx → ℝ) (i : ZMod Nx) : ℝ :=
  let k := τ ^ 2 / (4 * dx ^ 2)
  k * GyMinus (i - 1) + (1 - 2 * k) * GyMinus i + k * GyMinus (i + 1) -
    (τ / dx) * (BMinus i - BMinus (i - 1))

/-- Equivalence of the coupled midpoint equations `(3.19c)` and `(3.19e)` for $(G_y^+, B^+)$ in
$\varphi_{\tau}^{[4]}$ with the periodic tridiagonal system `(3.20)` (`vm2TridiagOp`). -/
theorem vm2Sub4_field_iff_tridiagonal {τ dx : ℝ} (hdx : dx ≠ 0) {Nx : ℕ}
    (GyMinus GyPlus BMinus BPlus : ZMod Nx → ℝ) :
    ((∀ i : ZMod Nx, BPlus i - BMinus i =
        -(τ / dx) * ((GyMinus (i + 1) + GyPlus (i + 1)) / 2 - (GyMinus i + GyPlus i) / 2)) ∧
      (∀ i : ZMod Nx, GyPlus i - GyMinus i =
        -(τ / dx) * ((BMinus i + BPlus i) / 2 - (BMinus (i - 1) + BPlus (i - 1)) / 2))) ↔
    ((∀ i : ZMod Nx, vm1TridiagOp (τ ^ 2 / (4 * dx ^ 2)) GyPlus i =
        vm2Sub4TridiagRHS τ dx GyMinus BMinus i) ∧
      (∀ i : ZMod Nx, BPlus i =
        BMinus i -
          (τ / dx) * ((GyMinus (i + 1) + GyPlus (i + 1)) / 2 - (GyMinus i + GyPlus i) / 2))) := by
  have h := vm1_field_iff_tridiagonal (dt := τ) hdx GyMinus GyPlus BMinus BPlus (fun _ ↦ 0)
  have hlhs :
      ((∀ i : ZMod Nx, BPlus i - BMinus i =
          -(τ / dx) * ((GyMinus (i + 1) + GyPlus (i + 1)) / 2 - (GyMinus i + GyPlus i) / 2)) ∧
        (∀ i : ZMod Nx, GyPlus i - GyMinus i =
          -(τ / dx) * ((BMinus i + BPlus i) / 2 - (BMinus (i - 1) + BPlus (i - 1)) / 2))) ↔
      ((∀ i : ZMod Nx, GyPlus i - GyMinus i =
          -τ * 0 - ((BMinus i + BPlus i) / 2 - (BMinus (i - 1) + BPlus (i - 1)) / 2) / dx * τ) ∧
        (∀ i : ZMod Nx, BPlus i - BMinus i =
          -τ * (((GyMinus (i + 1) + GyPlus (i + 1)) / 2 - (GyMinus i + GyPlus i) / 2) / dx))) := by
    rw [and_comm]
    refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun i ↦ ?_) <;>
      · constructor <;> intro heq <;> linear_combination heq
  have hrhs :
      ((∀ i : ZMod Nx, vm1TridiagOp (τ ^ 2 / (4 * dx ^ 2)) GyPlus i =
          vm2Sub4TridiagRHS τ dx GyMinus BMinus i) ∧
        (∀ i : ZMod Nx, BPlus i =
          BMinus i -
            (τ / dx) * ((GyMinus (i + 1) + GyPlus (i + 1)) / 2 - (GyMinus i + GyPlus i) / 2))) ↔
      ((∀ i : ZMod Nx, vm1TridiagOp (τ ^ 2 / (4 * dx ^ 2)) GyPlus i =
          vm1TridiagRHS τ dx GyMinus BMinus (fun _ ↦ 0) i) ∧
        (∀ i : ZMod Nx, BPlus i =
          BMinus i -
            τ * (((GyMinus (i + 1) + GyPlus (i + 1)) / 2 - (GyMinus i + GyPlus i) / 2) / dx))) := by
    refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun i ↦ ?_)
    · rw [vm2Sub4TridiagRHS, vm1TridiagRHS_apply]; simp only [mul_zero, sub_zero]
    · constructor <;> intro heq <;> linear_combination heq
  exact hlhs.trans (h.trans hrhs.symm)

/-- Quadratic SAV identity `(3.21)` in $\varphi_{\tau}^{[4]}$: when `(3.19c)` and `(3.19e)` hold
with $\Delta x \ne 0$,
$-\tau \sum_i G_{y,i}^{\mathrm{mid}}(B_{i+1/2}^{\mathrm{mid}} - B_{i-1/2}^{\mathrm{mid}}) =
\frac{1}{2}\sum_i \left[(G_{y,i}^+)^2 - (G_{y,i}^-)^2\right]\Delta x$. -/
theorem vm2Sub4_quadratic_sav_identity {τ dx : ℝ} (hdx : dx ≠ 0) {Nx : ℕ} [NeZero Nx]
    (GyMinus GyPlus BMinus BPlus : ZMod Nx → ℝ)
    (_hB : ∀ i : ZMod Nx, BPlus i - BMinus i =
      -(τ / dx) * ((GyMinus (i + 1) + GyPlus (i + 1)) / 2 - (GyMinus i + GyPlus i) / 2))
    (hG : ∀ i : ZMod Nx, GyPlus i - GyMinus i =
      -(τ / dx) * ((BMinus i + BPlus i) / 2 - (BMinus (i - 1) + BPlus (i - 1)) / 2)) :
    -τ * (∑ i : ZMod Nx, ((GyMinus i + GyPlus i) / 2) *
      ((BMinus i + BPlus i) / 2 - (BMinus (i - 1) + BPlus (i - 1)) / 2)) =
      (1 / 2 : ℝ) * ∑ i : ZMod Nx, (GyPlus i ^ 2 - GyMinus i ^ 2) * dx := by
  have hG_i : ∀ i : ZMod Nx,
      -τ * (((GyMinus i + GyPlus i) / 2) *
        ((BMinus i + BPlus i) / 2 - (BMinus (i - 1) + BPlus (i - 1)) / 2)) =
      (1 / 2 : ℝ) * ((GyPlus i ^ 2 - GyMinus i ^ 2) * dx) := by
    intro i
    have hi := hG i
    have hmul : dx * (GyPlus i - GyMinus i) =
        -τ * ((BMinus i + BPlus i) / 2 - (BMinus (i - 1) + BPlus (i - 1)) / 2) := by
      rw [hi]; field_simp
    calc
      -τ * (((GyMinus i + GyPlus i) / 2) *
          ((BMinus i + BPlus i) / 2 - (BMinus (i - 1) + BPlus (i - 1)) / 2)) =
        ((GyMinus i + GyPlus i) / 2) *
          (-τ * ((BMinus i + BPlus i) / 2 - (BMinus (i - 1) + BPlus (i - 1)) / 2)) := by ring
      _ = ((GyMinus i + GyPlus i) / 2) * (dx * (GyPlus i - GyMinus i)) := by rw [hmul]
      _ = (1 / 2 : ℝ) * ((GyPlus i ^ 2 - GyMinus i ^ 2) * dx) := by ring
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hG_i i

/-- Cayley rotation formulas `(3.22)` in $\varphi_{\tau}^{[4]}$: with
$\beta = \frac{\tau}{2} B^{\mathrm{mid}}$, $(v_x^+, v_y^+)$ solves `(3.19a)`–`(3.19b)` and
preserves $v_x^2 + v_y^2$ pointwise. -/
theorem vm2Sub4_cayley_spec (τ vxMinus vyMinus BMid : ℝ) :
    let β := (τ / 2) * BMid
    let vxPlus := ((1 - β ^ 2) / (1 + β ^ 2)) * vxMinus + ((2 * β) / (1 + β ^ 2)) * vyMinus
    let vyPlus := -((2 * β) / (1 + β ^ 2)) * vxMinus + ((1 - β ^ 2) / (1 + β ^ 2)) * vyMinus
    vxPlus - vxMinus = τ * BMid * ((vyMinus + vyPlus) / 2) ∧
    vyPlus - vyMinus = -τ * BMid * ((vxMinus + vxPlus) / 2) ∧
    vxPlus ^ 2 + vyPlus ^ 2 = vxMinus ^ 2 + vyMinus ^ 2 := by
  dsimp only
  set β := (τ / 2) * BMid
  have hden : 1 + β ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> · field_simp; ring

/-- Fourth subsystem $\varphi_{\tau}^{[4]}$ of Scheme VM-II (`eqs. (3.19)–(3.22)`), given the
periodic tridiagonal solution `GyPlus` of `(3.20)` and signed SAV update `ryPlus` satisfying
$(r_y^+)^2 - (r_y^-)^2 = \frac{1}{2}\sum_i ((G_{y,i}^+)^2 - (G_{y,i}^-)^2)\Delta x$. -/
def vm2Sub4 (τ dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ)
    (x vx vy : Fin Np → ℝ) (B : ZMod Nx → ℝ) (rx ry : ℝ) (gx gy : ZMod Nx → ℝ)
    (GyPlus : ZMod Nx → ℝ) (ryPlus : ℝ) :
    (Fin Np → ℝ) × (Fin Np → ℝ) × (Fin Np → ℝ) ×
      (ZMod Nx → ℝ) × ℝ × ℝ × (ZMod Nx → ℝ) × (ZMod Nx → ℝ) :=
  let GyMinus : ZMod Nx → ℝ := fun i ↦ ry * gy i
  let BPlus : ZMod Nx → ℝ := fun i ↦
    B i - (τ / dx) * ((GyMinus (i + 1) + GyPlus (i + 1)) / 2 - (GyMinus i + GyPlus i) / 2)
  let BMid : ZMod Nx → ℝ := fun i ↦ (B i + BPlus i) / 2
  let vxPlus : Fin Np → ℝ := fun p ↦
    let β := (τ / 2) * vmParticleB dx m BMid (x p);
    ((1 - β ^ 2) / (1 + β ^ 2)) * vx p + ((2 * β) / (1 + β ^ 2)) * vy p
  let vyPlus : Fin Np → ℝ := fun p ↦
    let β := (τ / 2) * vmParticleB dx m BMid (x p);
    -((2 * β) / (1 + β ^ 2)) * vx p + ((1 - β ^ 2) / (1 + β ^ 2)) * vy p
  let gyPlus : ZMod Nx → ℝ := fun i ↦ GyPlus i / ryPlus
  (x, vxPlus, vyPlus, BPlus, rx, ryPlus, gx, gyPlus)

/-- Subsystem $\varphi_{\tau}^{[4]}$ preserves `vmModifiedEnergy` exactly
(`eqs. (3.26a)–(3.26b)`). -/
theorem vm2Sub4_preserves_modifiedEnergy {τ dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx]
    (m : ℕ) (ω x vx vy : Fin Np → ℝ) (B : ZMod Nx → ℝ) (rx ry : ℝ) (gx gy : ZMod Nx → ℝ)
    (GyPlus : ZMod Nx → ℝ) (ryPlus C0 : ℝ)
    (hTri : ∀ i : ZMod Nx, vm1TridiagOp (τ ^ 2 / (4 * dx ^ 2)) GyPlus i =
      vm2Sub4TridiagRHS τ dx (fun j ↦ ry * gy j) B i)
    (hry2 : ryPlus ^ 2 - ry ^ 2 =
      (1 / 2 : ℝ) * ∑ i : ZMod Nx, (GyPlus i ^ 2 - (ry * gy i) ^ 2) * dx) :
    let res := vm2Sub4 τ dx m x vx vy B rx ry gx gy GyPlus ryPlus
    vmModifiedEnergy dx ω res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.2.2.2.2.2.1 C0 =
      vmModifiedEnergy dx ω vx vy B rx ry C0 := by
  dsimp only [vm2Sub4]
  set GyMinus : ZMod Nx → ℝ := fun i ↦ ry * gy i
  set BPlus : ZMod Nx → ℝ := fun i ↦
    B i - (τ / dx) * ((GyMinus (i + 1) + GyPlus (i + 1)) / 2 - (GyMinus i + GyPlus i) / 2)
  set BMid : ZMod Nx → ℝ := fun i ↦ (B i + BPlus i) / 2
  set GyMid : ZMod Nx → ℝ := fun i ↦ (GyMinus i + GyPlus i) / 2
  have hfield := (vm2Sub4_field_iff_tridiagonal hdx GyMinus GyPlus B BPlus).mpr
    ⟨hTri, fun _ ↦ rfl⟩
  have hkin :
      vmKineticEnergy ω
        (fun p ↦
          let β := (τ / 2) * vmParticleB dx m BMid (x p);
          ((1 - β ^ 2) / (1 + β ^ 2)) * vx p + ((2 * β) / (1 + β ^ 2)) * vy p)
        (fun p ↦
          let β := (τ / 2) * vmParticleB dx m BMid (x p);
          -((2 * β) / (1 + β ^ 2)) * vx p + ((1 - β ^ 2) / (1 + β ^ 2)) * vy p) =
      vmKineticEnergy ω vx vy := by
    rw [vmKineticEnergy_def, vmKineticEnergy_def]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hc := (vm2Sub4_cayley_spec τ (vx p) (vy p) (vmParticleB dx m BMid (x p))).2.2
    rw [hc]
  have hquad := vm2Sub4_quadratic_sav_identity hdx GyMinus GyPlus B BPlus hfield.1 hfield.2
  have hmag : vmMagneticEnergy dx BPlus - vmMagneticEnergy dx B =
      τ * ∑ i : ZMod Nx, GyMid i * (BMid i - BMid (i - 1)) := by
    rw [vmMagneticEnergy_def, vmMagneticEnergy_def]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : ZMod Nx, BPlus i ^ 2 * dx - B i ^ 2 * dx =
        2 * dx * (BMid i * (BPlus i - B i)) := fun i ↦ by dsimp only [BMid]; ring
    have hB_eq : ∀ i : ZMod Nx,
        2 * dx * (BMid i * (BPlus i - B i)) =
          (-2 * τ) * (BMid i * (GyMid (i + 1) - GyMid i)) := by
      intro i
      dsimp only [BPlus, GyMid]
      field_simp
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_congr rfl fun i _ ↦ hB_eq i,
      ← Finset.mul_sum, sum_yee_curl_sbp BMid GyMid]
    ring
  rw [vmModifiedEnergy_def, vmModifiedEnergy_def]
  dsimp only [GyMid, BMid] at hmag
  linarith

/-- Combined half-step prefix $\varphi_{\tau}^{[2]} \circ \varphi_{\tau}^{[1]}$ updating
$(x, g_x, g_y)$ while leaving $(v_x, v_y, B, r_x, r_y)$ invariant. -/
def vm2Sub12 (τ dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω : Fin Np → ℝ)
    (x vx vy : Fin Np → ℝ) (rx ry : ℝ) (gx gy : ZMod Nx → ℝ) :
    (Fin Np → ℝ) × (ZMod Nx → ℝ) × (ZMod Nx → ℝ) :=
  let x1 : Fin Np → ℝ := fun p ↦ x p + τ * vx p
  let gx1 : ZMod Nx → ℝ := fun i ↦ gx i - (τ / rx) * vbCurrent τ dx m ω x x1 i
  let gy1 : ZMod Nx → ℝ := fun i ↦
    gy i - (τ / ry) * vmCurrentY dx m ω (fun p ↦ (x p + x1 p) / 2) vy i
  let αx := vm2ScalingFactorX τ dx m ω x1 vx rx gx1
  let αy := vm2ScalingFactorY τ dx m ω x1 vy ry gy1
  (x1, fun i ↦ αx * gx1 i, fun i ↦ αy * gy1 i)

/-- Combined half-step suffix $\varphi_{\tau}^{[1]} \circ \varphi_{\tau}^{[2]}$ applying
$\varphi_{\tau}^{[2]}$ first and then $\varphi_{\tau}^{[1]}$, updating $(x, g_x, g_y)$ while
leaving $(v_x, v_y, B, r_x, r_y)$ invariant. -/
def vm2Sub21 (τ dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω : Fin Np → ℝ)
    (x vx vy : Fin Np → ℝ) (rx ry : ℝ) (gx gy : ZMod Nx → ℝ) :
    (Fin Np → ℝ) × (ZMod Nx → ℝ) × (ZMod Nx → ℝ) :=
  let αx := vm2ScalingFactorX τ dx m ω x vx rx gx
  let αy := vm2ScalingFactorY τ dx m ω x vy ry gy
  let gx2 : ZMod Nx → ℝ := fun i ↦ αx * gx i
  let gy2 : ZMod Nx → ℝ := fun i ↦ αy * gy i
  let x1 : Fin Np → ℝ := fun p ↦ x p + τ * vx p
  let gx1 : ZMod Nx → ℝ := fun i ↦ gx2 i - (τ / rx) * vbCurrent τ dx m ω x x1 i
  let gy1 : ZMod Nx → ℝ := fun i ↦
    gy2 i - (τ / ry) * vmCurrentY dx m ω (fun p ↦ (x p + x1 p) / 2) vy i
  (x1, gx1, gy1)

/-- Seven-stage symmetric Strang composition (`eq. (3.23)`) for Scheme VM-II:
$U^{n+1} = \varphi_{\Delta t/2}^{[1]} \circ \varphi_{\Delta t/2}^{[2]}
\circ \varphi_{\Delta t/2}^{[3]} \circ \varphi_{\Delta t}^{[4]}
\circ \varphi_{\Delta t/2}^{[3]} \circ \varphi_{\Delta t/2}^{[2]}
\circ \varphi_{\Delta t/2}^{[1]}(U^n)$. -/
def vm2StrangStep (dt dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω : Fin Np → ℝ)
    (x vx vy : Fin Np → ℝ) (B : ZMod Nx → ℝ) (rx ry : ℝ) (gx gy : ZMod Nx → ℝ)
    (Gy4Plus : ZMod Nx → ℝ) (ry4Plus : ℝ) :
    (Fin Np → ℝ) × (Fin Np → ℝ) × (Fin Np → ℝ) ×
      (ZMod Nx → ℝ) × ℝ × ℝ × (ZMod Nx → ℝ) × (ZMod Nx → ℝ) :=
  let p12 := vm2Sub12 (dt / 2) dx m ω x vx vy rx ry gx gy
  let s3 := vm2Sub3 (dt / 2) dx m ω p12.1 vx vy B rx ry p12.2.1 p12.2.2
  let s4 := vm2Sub4 dt dx m s3.1 s3.2.1 s3.2.2.1 s3.2.2.2.1
    s3.2.2.2.2.1 s3.2.2.2.2.2.1 s3.2.2.2.2.2.2.1 s3.2.2.2.2.2.2.2 Gy4Plus ry4Plus
  let s5 := vm2Sub3 (dt / 2) dx m ω s4.1 s4.2.1 s4.2.2.1 s4.2.2.2.1
    s4.2.2.2.2.1 s4.2.2.2.2.2.1 s4.2.2.2.2.2.2.1 s4.2.2.2.2.2.2.2
  let p67 := vm2Sub21 (dt / 2) dx m ω s5.1 s5.2.1 s5.2.2.1
    s5.2.2.2.2.1 s5.2.2.2.2.2.1 s5.2.2.2.2.2.2.1 s5.2.2.2.2.2.2.2
  (p67.1, s5.2.1, s5.2.2.1, s5.2.2.2.1, s5.2.2.2.2.1, s5.2.2.2.2.2.1, p67.2.1, p67.2.2)

/-- Auxiliary longitudinal electric-field update `(3.24a)` advancing $E_x$ alongside Scheme VM-II
via the Villasenor–Buneman current $\bar{J}_{x,i+1/2}^{n+1/2}$. -/
def vm2FieldUpdateEx (dt dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω xPrev xNext : Fin Np → ℝ)
    (ExPrev : ZMod Nx → ℝ) : ZMod Nx → ℝ :=
  fun i ↦ ExPrev i - dt * vbCurrent dt dx m ω xPrev xNext i

/-- Auxiliary transverse electric-field update `(3.24b)` advancing $E_y$ alongside Scheme VM-II. -/
def vm2FieldUpdateEy (dt dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω xPrev xNext vyPrev vyNext : Fin Np → ℝ)
    (EyPrev BPrev BNext : ZMod Nx → ℝ) : ZMod Nx → ℝ :=
  let xMid : Fin Np → ℝ := fun p ↦ (xPrev p + xNext p) / 2
  let vyMid : Fin Np → ℝ := fun p ↦ (vyPrev p + vyNext p) / 2
  let BMid : ZMod Nx → ℝ := fun i ↦ (BPrev i + BNext i) / 2
  fun i ↦ EyPrev i - dt * vmCurrentY dx m ω xMid vyMid i - ((BMid i - BMid (i - 1)) / dx) * dt

/-- **Proposition 3.2 (Modified energy conservation, single step)**: across all 7 stages of
`vm2StrangStep`, the total modified energy $\tilde{\mathcal{E}}_T^{n+1} = \tilde{\mathcal{E}}_T^n$
is preserved identically. -/
theorem vm2_modifiedEnergy_preserved_step {dt dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx]
    (m : ℕ) (ω x vx vy : Fin Np → ℝ) (B : ZMod Nx → ℝ) (rx ry : ℝ) (gx gy : ZMod Nx → ℝ)
    (Gy4Plus : ZMod Nx → ℝ) (ry4Plus C0 : ℝ)
    (hden3X :
      let p12 := vm2Sub12 (dt / 2) dx m ω x vx vy rx ry gx gy
      1 + ((dt / 2) ^ 2 / 8) * ∑ p : Fin Np, ω p * vmParticleEx dx m p12.2.1 (p12.1 p) ^ 2 ≠ 0)
    (hden3Y :
      let p12 := vm2Sub12 (dt / 2) dx m ω x vx vy rx ry gx gy
      1 + ((dt / 2) ^ 2 / 8) * ∑ p : Fin Np, ω p * vmParticleEy dx m p12.2.2 (p12.1 p) ^ 2 ≠ 0)
    (hTri4 :
      let p12 := vm2Sub12 (dt / 2) dx m ω x vx vy rx ry gx gy
      let s3 := vm2Sub3 (dt / 2) dx m ω p12.1 vx vy B rx ry p12.2.1 p12.2.2
      ∀ i : ZMod Nx, vm1TridiagOp (dt ^ 2 / (4 * dx ^ 2)) Gy4Plus i =
        vm2Sub4TridiagRHS dt dx (fun j ↦ s3.2.2.2.2.2.1 * s3.2.2.2.2.2.2.2 j) s3.2.2.2.1 i)
    (hry4 :
      let p12 := vm2Sub12 (dt / 2) dx m ω x vx vy rx ry gx gy
      let s3 := vm2Sub3 (dt / 2) dx m ω p12.1 vx vy B rx ry p12.2.1 p12.2.2
      ry4Plus ^ 2 - s3.2.2.2.2.2.1 ^ 2 =
        (1 / 2 : ℝ) * ∑ i : ZMod Nx,
          (Gy4Plus i ^ 2 - (s3.2.2.2.2.2.1 * s3.2.2.2.2.2.2.2 i) ^ 2) * dx)
    (hden5X :
      let p12 := vm2Sub12 (dt / 2) dx m ω x vx vy rx ry gx gy
      let s3 := vm2Sub3 (dt / 2) dx m ω p12.1 vx vy B rx ry p12.2.1 p12.2.2
      let s4 := vm2Sub4 dt dx m s3.1 s3.2.1 s3.2.2.1 s3.2.2.2.1
        s3.2.2.2.2.1 s3.2.2.2.2.2.1 s3.2.2.2.2.2.2.1 s3.2.2.2.2.2.2.2 Gy4Plus ry4Plus
      1 + ((dt / 2) ^ 2 / 8) *
        ∑ p : Fin Np, ω p * vmParticleEx dx m s4.2.2.2.2.2.2.1 (s4.1 p) ^ 2 ≠ 0)
    (hden5Y :
      let p12 := vm2Sub12 (dt / 2) dx m ω x vx vy rx ry gx gy
      let s3 := vm2Sub3 (dt / 2) dx m ω p12.1 vx vy B rx ry p12.2.1 p12.2.2
      let s4 := vm2Sub4 dt dx m s3.1 s3.2.1 s3.2.2.1 s3.2.2.2.1
        s3.2.2.2.2.1 s3.2.2.2.2.2.1 s3.2.2.2.2.2.2.1 s3.2.2.2.2.2.2.2 Gy4Plus ry4Plus
      1 + ((dt / 2) ^ 2 / 8) *
        ∑ p : Fin Np, ω p * vmParticleEy dx m s4.2.2.2.2.2.2.2 (s4.1 p) ^ 2 ≠ 0) :
    let res := vm2StrangStep dt dx m ω x vx vy B rx ry gx gy Gy4Plus ry4Plus
    vmModifiedEnergy dx ω res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.2.2.2.2.2.1 C0 =
      vmModifiedEnergy dx ω vx vy B rx ry C0 := by
  dsimp only [vm2StrangStep]
  set p12 := vm2Sub12 (dt / 2) dx m ω x vx vy rx ry gx gy
  have h3 := vm2Sub3_preserves_modifiedEnergy (dt / 2) dx m ω p12.1 vx vy B rx ry p12.2.1 p12.2.2
    C0 hden3X hden3Y
  set s3 := vm2Sub3 (dt / 2) dx m ω p12.1 vx vy B rx ry p12.2.1 p12.2.2
  have h4 := vm2Sub4_preserves_modifiedEnergy hdx m ω s3.1 s3.2.1 s3.2.2.1 s3.2.2.2.1
    s3.2.2.2.2.1 s3.2.2.2.2.2.1 s3.2.2.2.2.2.2.1 s3.2.2.2.2.2.2.2 Gy4Plus ry4Plus C0 hTri4 hry4
  set s4 := vm2Sub4 dt dx m s3.1 s3.2.1 s3.2.2.1 s3.2.2.2.1
    s3.2.2.2.2.1 s3.2.2.2.2.2.1 s3.2.2.2.2.2.2.1 s3.2.2.2.2.2.2.2 Gy4Plus ry4Plus
  have h5 := vm2Sub3_preserves_modifiedEnergy (dt / 2) dx m ω s4.1 s4.2.1 s4.2.2.1 s4.2.2.2.1
    s4.2.2.2.2.1 s4.2.2.2.2.2.1 s4.2.2.2.2.2.2.1 s4.2.2.2.2.2.2.2 C0 hden5X hden5Y
  exact h5.trans (h4.trans h3)

/-- **Proposition 3.2 (Modified energy conservation over $n$ steps)**:
$\tilde{\mathcal{E}}_T^n = \tilde{\mathcal{E}}_T^0$ for all $n \in \mathbb{N}$. -/
theorem vm2_modifiedEnergy_preserved {dt dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx] (m : ℕ)
    (ω : Fin Np → ℝ) (x vx vy : ℕ → Fin Np → ℝ) (B : ℕ → ZMod Nx → ℝ)
    (rx ry : ℕ → ℝ) (gx gy : ℕ → ZMod Nx → ℝ) (Gy4Plus : ℕ → ZMod Nx → ℝ) (ry4Plus : ℕ → ℝ)
    (C0 : ℝ)
    (hsteps : ∀ n : ℕ,
      (x (n + 1), vx (n + 1), vy (n + 1), B (n + 1), rx (n + 1), ry (n + 1),
        gx (n + 1), gy (n + 1)) =
        vm2StrangStep dt dx m ω (x n) (vx n) (vy n) (B n) (rx n) (ry n) (gx n) (gy n)
          (Gy4Plus n) (ry4Plus n))
    (hinv : ∀ n : ℕ,
      let p12 := vm2Sub12 (dt / 2) dx m ω (x n) (vx n) (vy n) (rx n) (ry n) (gx n) (gy n)
      let s3 := vm2Sub3 (dt / 2) dx m ω p12.1 (vx n) (vy n) (B n) (rx n) (ry n) p12.2.1 p12.2.2
      let s4 := vm2Sub4 dt dx m s3.1 s3.2.1 s3.2.2.1 s3.2.2.2.1
        s3.2.2.2.2.1 s3.2.2.2.2.2.1 s3.2.2.2.2.2.2.1 s3.2.2.2.2.2.2.2 (Gy4Plus n) (ry4Plus n)
      (1 + ((dt / 2) ^ 2 / 8) * ∑ p : Fin Np, ω p * vmParticleEx dx m p12.2.1 (p12.1 p) ^ 2 ≠ 0) ∧
      (1 + ((dt / 2) ^ 2 / 8) * ∑ p : Fin Np, ω p * vmParticleEy dx m p12.2.2 (p12.1 p) ^ 2 ≠ 0) ∧
      (∀ i : ZMod Nx, vm1TridiagOp (dt ^ 2 / (4 * dx ^ 2)) (Gy4Plus n) i =
        vm2Sub4TridiagRHS dt dx (fun j ↦ s3.2.2.2.2.2.1 * s3.2.2.2.2.2.2.2 j) s3.2.2.2.1 i) ∧
      (ry4Plus n ^ 2 - s3.2.2.2.2.2.1 ^ 2 =
        (1 / 2 : ℝ) * ∑ i : ZMod Nx,
          (Gy4Plus n i ^ 2 - (s3.2.2.2.2.2.1 * s3.2.2.2.2.2.2.2 i) ^ 2) * dx) ∧
      (1 + ((dt / 2) ^ 2 / 8) *
        ∑ p : Fin Np, ω p * vmParticleEx dx m s4.2.2.2.2.2.2.1 (s4.1 p) ^ 2 ≠ 0) ∧
      (1 + ((dt / 2) ^ 2 / 8) *
        ∑ p : Fin Np, ω p * vmParticleEy dx m s4.2.2.2.2.2.2.2 (s4.1 p) ^ 2 ≠ 0))
    (n : ℕ) :
    vmModifiedEnergy dx ω (vx n) (vy n) (B n) (rx n) (ry n) C0 =
      vmModifiedEnergy dx ω (vx 0) (vy 0) (B 0) (rx 0) (ry 0) C0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rcases hinv k with ⟨h1, h2, h3, h4, h5, h6⟩
    have hstep := vm2_modifiedEnergy_preserved_step hdx m ω (x k) (vx k) (vy k) (B k)
      (rx k) (ry k) (gx k) (gy k) (Gy4Plus k) (ry4Plus k) C0 h1 h2 h3 h4 h5 h6
    have hk := hsteps k
    have hvx : vx (k + 1) = (vm2StrangStep dt dx m ω (x k) (vx k) (vy k) (B k)
        (rx k) (ry k) (gx k) (gy k) (Gy4Plus k) (ry4Plus k)).2.1 := by rw [← hk]
    have hvy : vy (k + 1) = (vm2StrangStep dt dx m ω (x k) (vx k) (vy k) (B k)
        (rx k) (ry k) (gx k) (gy k) (Gy4Plus k) (ry4Plus k)).2.2.1 := by rw [← hk]
    have hB : B (k + 1) = (vm2StrangStep dt dx m ω (x k) (vx k) (vy k) (B k)
        (rx k) (ry k) (gx k) (gy k) (Gy4Plus k) (ry4Plus k)).2.2.2.1 := by rw [← hk]
    have hrx : rx (k + 1) = (vm2StrangStep dt dx m ω (x k) (vx k) (vy k) (B k)
        (rx k) (ry k) (gx k) (gy k) (Gy4Plus k) (ry4Plus k)).2.2.2.2.1 := by rw [← hk]
    have hry : ry (k + 1) = (vm2StrangStep dt dx m ω (x k) (vx k) (vy k) (B k)
        (rx k) (ry k) (gx k) (gy k) (Gy4Plus k) (ry4Plus k)).2.2.2.2.2.1 := by rw [← hk]
    rw [hvx, hvy, hB, hrx, hry]
    exact hstep.trans ih

/-- **Proposition 3.2 (Discrete Gauss-law preservation, single step)**: when `Ex^{n+1}` is updated
by `vm2FieldUpdateEx`, the discrete Gauss law propagates from step `n` to `n+1`. -/
theorem vm2_gaussLaw_preserved_step {dt dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (hdt : dt ≠ 0)
    (hdx : 0 < dx) {m : ℕ} (hm : 1 ≤ m) (ω xPrev xNext : Fin Np → ℝ) (ExPrev : ZMod Nx → ℝ)
    (hgauss : SatisfiesDiscreteGaussLaw dx ExPrev (vaChargeDensity dx m ω xPrev)) :
    SatisfiesDiscreteGaussLaw dx (vm2FieldUpdateEx dt dx m ω xPrev xNext ExPrev)
      (vaChargeDensity dx m ω xNext) := by
  intro i
  have hcont := vaChargeDensity_sub_eq_vbCurrent_diff hdt hdx hm ω xPrev xNext i
  have hgi := hgauss i
  have hdx_ne : dx ≠ 0 := hdx.ne'
  simp only [vm2FieldUpdateEx]
  have hmul : dx * (vaChargeDensity dx m ω xNext i - vaChargeDensity dx m ω xPrev i) =
      -dt * (vbCurrent dt dx m ω xPrev xNext i - vbCurrent dt dx m ω xPrev xNext (i - 1)) := by
    rw [hcont]; field_simp
  linarith

/-- **Proposition 3.2 (Discrete Gauss-law preservation over $n$ steps)**:
$E_{x,i+1/2}^n - E_{x,i-1/2}^n = \Delta x(\rho_i^n - 1)$ for all $n \in \mathbb{N}$. -/
theorem vm2_gaussLaw_preserved {dt dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (hdt : dt ≠ 0) (hdx : 0 < dx)
    {m : ℕ} (hm : 1 ≤ m) (ω : Fin Np → ℝ) (x : ℕ → Fin Np → ℝ) (Ex : ℕ → ZMod Nx → ℝ)
    (hEx : ∀ n : ℕ, Ex (n + 1) = vm2FieldUpdateEx dt dx m ω (x n) (x (n + 1)) (Ex n))
    (hgauss0 : SatisfiesDiscreteGaussLaw dx (Ex 0) (vaChargeDensity dx m ω (x 0))) (n : ℕ) :
    SatisfiesDiscreteGaussLaw dx (Ex n) (vaChargeDensity dx m ω (x n)) := by
  induction n with
  | zero => exact hgauss0
  | succ k ih =>
    rw [hEx k]
    exact vm2_gaussLaw_preserved_step hdt hdx hm ω (x k) (x (k + 1)) (Ex k) ih

end VM2Subsystems

section Remark33Yee3D

/-- $x$-component of the discrete Yee-lattice curl $(\nabla_h \times \boldsymbol{B}_h)_x$
at cell index $(i, j, k) \in \mathbb{Z}_{N_x} \times \mathbb{Z}_{N_y} \times \mathbb{Z}_{N_z}$
(`Remark 3.3`, eqs. `(3.27)`–`(3.31)`). -/
def yee3DCurlX (dy dz : ℝ) {Nx Ny Nz : ℕ} (By Bz : ZMod Nx × ZMod Ny × ZMod Nz → ℝ)
    (c : ZMod Nx × ZMod Ny × ZMod Nz) : ℝ :=
  (Bz (c.1, c.2.1, c.2.2) - Bz (c.1, c.2.1 - 1, c.2.2)) / dy -
    (By (c.1, c.2.1, c.2.2) - By (c.1, c.2.1, c.2.2 - 1)) / dz

/-- $y$-component of the discrete Yee-lattice curl $(\nabla_h \times \boldsymbol{B}_h)_y$. -/
def yee3DCurlY (dx dz : ℝ) {Nx Ny Nz : ℕ} (Bx Bz : ZMod Nx × ZMod Ny × ZMod Nz → ℝ)
    (c : ZMod Nx × ZMod Ny × ZMod Nz) : ℝ :=
  (Bx (c.1, c.2.1, c.2.2) - Bx (c.1, c.2.1, c.2.2 - 1)) / dz -
    (Bz (c.1, c.2.1, c.2.2) - Bz (c.1 - 1, c.2.1, c.2.2)) / dx

/-- $z$-component of the discrete Yee-lattice curl $(\nabla_h \times \boldsymbol{B}_h)_z$. -/
def yee3DCurlZ (dx dy : ℝ) {Nx Ny Nz : ℕ} (Bx By : ZMod Nx × ZMod Ny × ZMod Nz → ℝ)
    (c : ZMod Nx × ZMod Ny × ZMod Nz) : ℝ :=
  (By (c.1, c.2.1, c.2.2) - By (c.1 - 1, c.2.1, c.2.2)) / dx -
    (Bx (c.1, c.2.1, c.2.2) - Bx (c.1, c.2.1 - 1, c.2.2)) / dy

/-- Discrete Yee-lattice divergence $\nabla_h \cdot \boldsymbol{F}_h =
D_x F_x + D_y F_y + D_z F_z$ (`eq. (3.29)`). -/
def yee3DDiv (dx dy dz : ℝ) {Nx Ny Nz : ℕ}
    (Fx Fy Fz : ZMod Nx × ZMod Ny × ZMod Nz → ℝ) (c : ZMod Nx × ZMod Ny × ZMod Nz) : ℝ :=
  (Fx c - Fx (c.1 - 1, c.2.1, c.2.2)) / dx +
    (Fy c - Fy (c.1, c.2.1 - 1, c.2.2)) / dy +
    (Fz c - Fz (c.1, c.2.1, c.2.2 - 1)) / dz

/-- **Remark 3.3 discrete vector-calculus identity (`eq. (3.31)`)**: on a 3D periodic Yee
lattice, $\nabla_h \cdot (\nabla_h \times \boldsymbol{B}_h) = 0$ identically at every cell. -/
theorem yee3D_div_curl_zero (dx dy dz : ℝ) {Nx Ny Nz : ℕ}
    (Bx By Bz : ZMod Nx × ZMod Ny × ZMod Nz → ℝ) (c : ZMod Nx × ZMod Ny × ZMod Nz) :
    yee3DDiv dx dy dz (yee3DCurlX dy dz By Bz) (yee3DCurlY dx dz Bx Bz)
      (yee3DCurlZ dx dy Bx By) c = 0 := by
  rcases c with ⟨i, j, k⟩
  dsimp only [yee3DDiv, yee3DCurlX, yee3DCurlY, yee3DCurlZ]
  ring

/-- **Remark 3.3 Esirkepov discrete Gauss-law propagation (`eqs. (3.29)–(3.31)`)**: on a 3D
periodic Yee lattice, if $\rho^{n+1} - \rho^n = W_x + W_y + W_z$ with directional Esirkepov
currents satisfying $D_\alpha \overline{J}_\alpha^{n+1/2} = -W_\alpha / \Delta t$ and
$\boldsymbol{E}_h^{n+1} = \boldsymbol{E}_h^n + \Delta t (\nabla_h \times \boldsymbol{B}_h^{n+1/2}
- \overline{\boldsymbol{J}}_h^{n+1/2})$, then $\nabla_h \cdot \boldsymbol{E}_h^n = \rho^n - 1$
propagates to $\nabla_h \cdot \boldsymbol{E}_h^{n+1} = \rho^{n+1} - 1$. -/
theorem esirkepov3D_gaussLaw_step {dt dx dy dz : ℝ} (hdt : dt ≠ 0) {Nx Ny Nz : ℕ}
    (Ex0 Ey0 Ez0 Ex1 Ey1 Ez1 Jx Jy Jz BxMid ByMid BzMid : ZMod Nx × ZMod Ny × ZMod Nz → ℝ)
    (rho0 rho1 Wx Wy Wz : ZMod Nx × ZMod Ny × ZMod Nz → ℝ)
    (hE1 :
      (∀ c, Ex1 c = Ex0 c + dt * (yee3DCurlX dy dz ByMid BzMid c - Jx c)) ∧
      (∀ c, Ey1 c = Ey0 c + dt * (yee3DCurlY dx dz BxMid BzMid c - Jy c)) ∧
      (∀ c, Ez1 c = Ez0 c + dt * (yee3DCurlZ dx dy BxMid ByMid c - Jz c)))
    (hesirkepov : ∀ c, rho1 c - rho0 c = Wx c + Wy c + Wz c)
    (hdivJ : ∀ c,
      (Jx c - Jx (c.1 - 1, c.2.1, c.2.2)) / dx = -Wx c / dt ∧
      (Jy c - Jy (c.1, c.2.1 - 1, c.2.2)) / dy = -Wy c / dt ∧
      (Jz c - Jz (c.1, c.2.1, c.2.2 - 1)) / dz = -Wz c / dt)
    (hgauss0 : ∀ c, yee3DDiv dx dy dz Ex0 Ey0 Ez0 c = rho0 c - 1)
    (c : ZMod Nx × ZMod Ny × ZMod Nz) :
    yee3DDiv dx dy dz Ex1 Ey1 Ez1 c = rho1 c - 1 := by
  rcases hE1 with ⟨hEx, hEy, hEz⟩
  rcases hdivJ c with ⟨hJx, hJy, hJz⟩
  have hcurl0 := yee3D_div_curl_zero dx dy dz BxMid ByMid BzMid c
  have hg0 := hgauss0 c
  have he := hesirkepov c
  have hdiv1 : yee3DDiv dx dy dz Ex1 Ey1 Ez1 c =
      yee3DDiv dx dy dz Ex0 Ey0 Ez0 c +
        dt * yee3DDiv dx dy dz (yee3DCurlX dy dz ByMid BzMid)
          (yee3DCurlY dx dz BxMid BzMid) (yee3DCurlZ dx dy BxMid ByMid) c -
        dt * yee3DDiv dx dy dz Jx Jy Jz c := by
    dsimp only [yee3DDiv]
    rw [hEx, hEx, hEy, hEy, hEz, hEz]
    ring
  rw [hdiv1, hcurl0, hg0]
  have hdtJ : dt * yee3DDiv dx dy dz Jx Jy Jz c = -(Wx c + Wy c + Wz c) := by
    dsimp only [yee3DDiv]
    rw [hJx, hJy, hJz]
    field_simp
    ring
  linarith

/-- Total modified energy of the 3D3V SAV Vlasov–Maxwell system (`Remark 3.3`, eq. `(3.28)`):
$\widetilde{\mathcal{E}}_T = \frac{1}{2}\sum_{p=1}^{N_p} \omega_p (v_{x,p}^2 + v_{y,p}^2 +
v_{z,p}^2) + r_x^2 + r_y^2 + r_z^2 - 3C_0 + \frac{1}{2}\sum_{i,j,k} (B_{x,i,j,k}^2 + B_{y,i,j,k}^2
+ B_{z,i,j,k}^2)\Delta V$. -/
def vm3DModifiedEnergy (dV : ℝ) {Nx Ny Nz Np : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    (ω vx vy vz : Fin Np → ℝ)
    (Bx By Bz : ZMod Nx × ZMod Ny × ZMod Nz → ℝ) (rx ry rz C0 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ p : Fin Np, ω p * (vx p ^ 2 + vy p ^ 2 + vz p ^ 2)) +
    rx ^ 2 + ry ^ 2 + rz ^ 2 - 3 * C0 +
    (1 / 2 : ℝ) * ∑ c : ZMod Nx × ZMod Ny × ZMod Nz, (Bx c ^ 2 + By c ^ 2 + Bz c ^ 2) * dV

/-- Semi-discrete 3D3V SAV-VM modified energy conservation (`Remark 3.3`, eqs. `(3.27)`–`(3.28)`):
when the Lorentz force power $\sum_p \omega_p \boldsymbol{v}_p \cdot (\boldsymbol{E}_p +
\boldsymbol{v}_p \times \boldsymbol{B}_p)$ equals $\sum_c \boldsymbol{E}_c \cdot \boldsymbol{J}_c
\Delta V$ and Faraday's law balances the curl terms in $\dot{r}_x, \dot{r}_y, \dot{r}_z$,
$\frac{d}{dt}\widetilde{\mathcal{E}}_T(t) = 0$. -/
theorem hasDerivAt_vm3DSemiDiscreteEnergy (dV : ℝ) {Nx Ny Nz Np : ℕ}
    [NeZero Nx] [NeZero Ny] [NeZero Nz]
    (ω : Fin Np → ℝ) (vx vy vz : ℝ → Fin Np → ℝ)
    (Ex Ey Ez Jx Jy Jz Bx By Bz curlEx curlEy curlEz curlBx curlBy curlBz :
      ℝ → ZMod Nx × ZMod Ny × ZMod Nz → ℝ)
    (rx ry rz : ℝ → ℝ) (C0 t : ℝ)
    (hrx : rx t ≠ 0) (hry : ry t ≠ 0) (hrz : rz t ≠ 0)
    (dvx dvy dvz : Fin Np → ℝ)
    (hvx : ∀ p : Fin Np, HasDerivAt (fun s ↦ vx s p) (dvx p) t)
    (hvy : ∀ p : Fin Np, HasDerivAt (fun s ↦ vy s p) (dvy p) t)
    (hvz : ∀ p : Fin Np, HasDerivAt (fun s ↦ vz s p) (dvz p) t)
    (hpower : (∑ p : Fin Np, ω p * (vx t p * dvx p + vy t p * dvy p + vz t p * dvz p)) =
      ∑ c : ZMod Nx × ZMod Ny × ZMod Nz,
        (Ex t c * Jx t c + Ey t c * Jy t c + Ez t c * Jz t c) * dV)
    (hBx : ∀ c, HasDerivAt (fun s ↦ Bx s c) (-curlEx t c) t)
    (hBy : ∀ c, HasDerivAt (fun s ↦ By s c) (-curlEy t c) t)
    (hBz : ∀ c, HasDerivAt (fun s ↦ Bz s c) (-curlEz t c) t)
    (hsbp : (∑ c : ZMod Nx × ZMod Ny × ZMod Nz,
        (Bx t c * curlEx t c + By t c * curlEy t c + Bz t c * curlEz t c) * dV) =
      ∑ c : ZMod Nx × ZMod Ny × ZMod Nz,
        (Ex t c * curlBx t c + Ey t c * curlBy t c + Ez t c * curlBz t c) * dV)
    (hdrx : HasDerivAt rx ((1 / (2 * rx t)) *
      ∑ c : ZMod Nx × ZMod Ny × ZMod Nz, Ex t c * (curlBx t c - Jx t c) * dV) t)
    (hdry : HasDerivAt ry ((1 / (2 * ry t)) *
      ∑ c : ZMod Nx × ZMod Ny × ZMod Nz, Ey t c * (curlBy t c - Jy t c) * dV) t)
    (hdrz : HasDerivAt rz ((1 / (2 * rz t)) *
      ∑ c : ZMod Nx × ZMod Ny × ZMod Nz, Ez t c * (curlBz t c - Jz t c) * dV) t) :
    HasDerivAt
      (fun s ↦ vm3DModifiedEnergy dV ω (vx s) (vy s) (vz s) (Bx s) (By s) (Bz s)
        (rx s) (ry s) (rz s) C0) 0 t := by
  have hkin := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin Np))) fun p _ ↦
    ((((hvx p).pow 2).fun_add ((hvy p).pow 2)).fun_add ((hvz p).pow 2)).const_mul (ω p)).const_mul
      (1 / 2 : ℝ)
  have hmag := (HasDerivAt.fun_sum
    (u := (Finset.univ : Finset (ZMod Nx × ZMod Ny × ZMod Nz))) fun c _ ↦
      ((((hBx c).pow 2).fun_add ((hBy c).pow 2)).fun_add ((hBz c).pow 2)).mul_const dV).const_mul
        (1 / 2 : ℝ)
  have htot := (((((hkin.fun_add (hdrx.pow 2)).fun_add (hdry.pow 2)).fun_add (hdrz.pow 2)).sub_const
    (3 * C0)).fun_add hmag)
  have hp1 : ∀ u : ℝ, u ^ (2 - 1) = u := fun u ↦ pow_one u
  have hkin_simp : (1 / 2 : ℝ) * (∑ p : Fin Np, ω p *
      (((2 : ℕ) : ℝ) * vx t p ^ (2 - 1) * dvx p +
        ((2 : ℕ) : ℝ) * vy t p ^ (2 - 1) * dvy p +
        ((2 : ℕ) : ℝ) * vz t p ^ (2 - 1) * dvz p)) =
      ∑ c : ZMod Nx × ZMod Ny × ZMod Nz,
        (Ex t c * Jx t c + Ey t c * Jy t c + Ez t c * Jz t c) * dV := by
    simp_rw [hp1, Nat.cast_ofNat]
    have h1 : (1 / 2 : ℝ) * (∑ p : Fin Np, ω p *
        (2 * vx t p * dvx p + 2 * vy t p * dvy p + 2 * vz t p * dvz p)) =
        ∑ p : Fin Np, ω p * (vx t p * dvx p + vy t p * dvy p + vz t p * dvz p) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [h1, hpower]
  have hmag_simp : (1 / 2 : ℝ) * (∑ c : ZMod Nx × ZMod Ny × ZMod Nz,
      (((2 : ℕ) : ℝ) * Bx t c ^ (2 - 1) * (-curlEx t c) +
        ((2 : ℕ) : ℝ) * By t c ^ (2 - 1) * (-curlEy t c) +
        ((2 : ℕ) : ℝ) * Bz t c ^ (2 - 1) * (-curlEz t c)) * dV) =
      -(∑ c : ZMod Nx × ZMod Ny × ZMod Nz,
        (Ex t c * curlBx t c + Ey t c * curlBy t c + Ez t c * curlBz t c) * dV) := by
    simp_rw [hp1, Nat.cast_ofNat]
    have h1 : (1 / 2 : ℝ) * (∑ c : ZMod Nx × ZMod Ny × ZMod Nz,
        (2 * Bx t c * (-curlEx t c) + 2 * By t c * (-curlEy t c) +
          2 * Bz t c * (-curlEz t c)) * dV) =
        -(∑ c : ZMod Nx × ZMod Ny × ZMod Nz,
          (Bx t c * curlEx t c + By t c * curlEy t c + Bz t c * curlEz t c) * dV) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [h1, hsbp]
  have hzero :
      (1 / 2 : ℝ) * (∑ p : Fin Np, ω p *
        (((2 : ℕ) : ℝ) * vx t p ^ (2 - 1) * dvx p +
          ((2 : ℕ) : ℝ) * vy t p ^ (2 - 1) * dvy p +
          ((2 : ℕ) : ℝ) * vz t p ^ (2 - 1) * dvz p)) +
      ((2 : ℕ) : ℝ) * rx t ^ (2 - 1) * ((1 / (2 * rx t)) *
        ∑ c : ZMod Nx × ZMod Ny × ZMod Nz, Ex t c * (curlBx t c - Jx t c) * dV) +
      ((2 : ℕ) : ℝ) * ry t ^ (2 - 1) * ((1 / (2 * ry t)) *
        ∑ c : ZMod Nx × ZMod Ny × ZMod Nz, Ey t c * (curlBy t c - Jy t c) * dV) +
      ((2 : ℕ) : ℝ) * rz t ^ (2 - 1) * ((1 / (2 * rz t)) *
        ∑ c : ZMod Nx × ZMod Ny × ZMod Nz, Ez t c * (curlBz t c - Jz t c) * dV) +
      (1 / 2 : ℝ) * (∑ c : ZMod Nx × ZMod Ny × ZMod Nz,
        (((2 : ℕ) : ℝ) * Bx t c ^ (2 - 1) * (-curlEx t c) +
          ((2 : ℕ) : ℝ) * By t c ^ (2 - 1) * (-curlEy t c) +
          ((2 : ℕ) : ℝ) * Bz t c ^ (2 - 1) * (-curlEz t c)) * dV) = 0 := by
    rw [hkin_simp, hmag_simp]
    simp_rw [hp1, Nat.cast_ofNat]
    have hrx_s : 2 * rx t * ((1 / (2 * rx t)) *
        ∑ c : ZMod Nx × ZMod Ny × ZMod Nz, Ex t c * (curlBx t c - Jx t c) * dV) =
        ∑ c : ZMod Nx × ZMod Ny × ZMod Nz, Ex t c * (curlBx t c - Jx t c) * dV := by
      field_simp; exact Finset.sum_congr rfl fun c _ ↦ by ring
    have hry_s : 2 * ry t * ((1 / (2 * ry t)) *
        ∑ c : ZMod Nx × ZMod Ny × ZMod Nz, Ey t c * (curlBy t c - Jy t c) * dV) =
        ∑ c : ZMod Nx × ZMod Ny × ZMod Nz, Ey t c * (curlBy t c - Jy t c) * dV := by
      field_simp; exact Finset.sum_congr rfl fun c _ ↦ by ring
    have hrz_s : 2 * rz t * ((1 / (2 * rz t)) *
        ∑ c : ZMod Nx × ZMod Ny × ZMod Nz, Ez t c * (curlBz t c - Jz t c) * dV) =
        ∑ c : ZMod Nx × ZMod Ny × ZMod Nz, Ez t c * (curlBz t c - Jz t c) * dV := by
      field_simp; exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hrx_s, hry_s, hrz_s, ← sub_eq_add_neg,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun c _ ↦ by ring
  simpa only [vm3DModifiedEnergy, Pi.pow_apply] using hzero ▸ htot

end Remark33Yee3D

end Papers.arxiv_2610_16028
