module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Kounchev, H. Render, G. Simeonov, Ts.
   Tsachev, "Fast algorithms for interpolation with clamped $L$-splines of order four",
   arXiv:2605.20283, https://arxiv.org/abs/2605.20283. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2605_20283.Operators

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic Kernels, Cardinal Panel Basis, Coupling Coefficients, and Endpoint Derivatives

Analytic kernel and panel basis theory for fourth-order $L_\xi^2$-splines from Sections 2--3 of
Kounchev--Render--Simeonov--Tsachev (arXiv:2605.20283):

1. **Hyperbolic fundamental kernels**: `phiXi` ($\Phi_\xi$) and `psiXi` ($\psi_\xi$), oddness,
   $C^\infty$ smoothness, derivatives, and ODE identities $L_\xi \Phi_\xi = \psi_\xi$,
   $L_\xi \psi_\xi = 0$, $L_\xi^2 \Phi_\xi = L_\xi^2 \psi_\xi = 0$.
2. **Cardinal panel basis and local panel spline**: `basisA2`, `basisB2`, `basisA1`, `basisB1`,
   and `panelSpline`, with endpoint interpolation values, $C^\infty$ smoothness, and
   $L_\xi / L_\xi^2$ identities.
3. **Coupling functions $\rho$ and $\sigma$ and endpoint slopes**: `rhoFun`, `sigmaFun`, strict
   positivity, the comparison $\sigma(\xi, s) < \frac{1}{2} \rho(\xi, s)$ for $\xi, s > 0$, and
   explicit endpoint first derivatives of `basisA2`, `basisB2`, `basisA1`, `basisB1`, and
   `panelSpline`.

## Main declarations

* `phiXi`, `psiXi`, `basisA2`, `basisB2`, `basisA1`, `basisB1`, `panelSpline`
* `rhoFun`, `sigmaFun`, `phiXi_div_psiXi_sq`, `sigmaFun_pos`, `rhoFun_pos`,
  `sigmaFun_lt_half_rhoFun`
* `deriv_basisA2_left`, `deriv_basisA2_right`, `deriv_basisB2_left`, `deriv_basisB2_right`,
  `deriv_basisA1_left`, `deriv_basisB1_left`, `deriv_basisA1_right`, `deriv_basisB1_right`,
  `deriv_panelSpline_apply`, `deriv_panelSpline_left`, `deriv_panelSpline_right`

## Source correspondence

* `CLAMPLED__SPLINES__v_17__OK___ARXIV__CORRECT.tex`:
  - Section 2 (`Proppsij`, `eqdefAB`, `eqA1`, `eqB1`, `eqDefrho2`, `eqDefsig`): $\Phi_\xi$,
    $\psi_\xi$, $A_j^{[2]}, B_j^{[2]}, A_j^{[1]}, B_j^{[1]}$, $\psi_j$, $\rho$, and $\sigma$.
  - Section 3: endpoint first derivatives of $A_j^{[1]}, B_j^{[1]}, A_j^{[2]}, B_j^{[2]}$ and
    the inequality $0 < \sigma(x) < \frac{1}{2}\rho(x)$ for $x > 0$.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2605_20283

/-! ### 1. Hyperbolic Kernels and Local Panel Basis Functions -/

section KernelsAndBasis

private lemma iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]

/-- Fourth-order fundamental kernel `Φ_ξ(s) = (ξ s cosh(ξ s) - sinh(ξ s)) / (2 ξ³)`. -/
noncomputable def phiXi (xi s : ℝ) : ℝ :=
  (xi * s * Real.cosh (xi * s) - Real.sinh (xi * s)) / (2 * xi ^ 3)

/-- Definitional unfolding of `phiXi`. -/
theorem phiXi_def (xi s : ℝ) :
    phiXi xi s = (xi * s * Real.cosh (xi * s) - Real.sinh (xi * s)) / (2 * xi ^ 3) := by rfl

/-- Second-order hyperbolic sine kernel `ψ_ξ(s) = sinh(ξ s) / ξ`. -/
noncomputable def psiXi (xi s : ℝ) : ℝ := Real.sinh (xi * s) / xi

/-- Definitional unfolding of `psiXi`. -/
theorem psiXi_def (xi s : ℝ) : psiXi xi s = Real.sinh (xi * s) / xi := by rfl

/-- Oddness of `phiXi`. -/
@[simp] theorem phiXi_neg (xi s : ℝ) : phiXi xi (-s) = -phiXi xi s := by
  simp only [phiXi, mul_neg, Real.cosh_neg, Real.sinh_neg]; ring

/-- Oddness of `psiXi`. -/
@[simp] theorem psiXi_neg (xi s : ℝ) : psiXi xi (-s) = -psiXi xi s := by
  simp only [psiXi, mul_neg, Real.sinh_neg]; ring

/-- Vanishing of `phiXi` at zero. -/
@[simp] theorem phiXi_zero (xi : ℝ) : phiXi xi 0 = 0 := by simp [phiXi]

/-- Vanishing of `psiXi` at zero. -/
@[simp] theorem psiXi_zero (xi : ℝ) : psiXi xi 0 = 0 := by simp [psiXi]

/-- `psiXi xi s` is nonzero when `xi ≠ 0` and `s ≠ 0`. -/
theorem psiXi_ne_zero {xi s : ℝ} (hxi : xi ≠ 0) (hs : s ≠ 0) : psiXi xi s ≠ 0 := by
  rw [psiXi_def]
  exact div_ne_zero (Real.sinh_ne_zero.mpr (mul_ne_zero hxi hs)) hxi

/-- Smoothness (`C^∞`) of `phiXi xi`. -/
@[fun_prop] theorem contDiff_phiXi (xi : ℝ) : ContDiff ℝ ∞ (phiXi xi) := by
  change ContDiff ℝ ∞ fun s ↦ (xi * s * Real.cosh (xi * s) - Real.sinh (xi * s)) / (2 * xi ^ 3)
  fun_prop

/-- Smoothness (`C^∞`) of `psiXi xi`. -/
@[fun_prop] theorem contDiff_psiXi (xi : ℝ) : ContDiff ℝ ∞ (psiXi xi) := by
  change ContDiff ℝ ∞ fun s ↦ Real.sinh (xi * s) / xi; fun_prop

/-- Explicit first derivative of `phiXi xi`. -/
theorem hasDerivAt_phiXi (xi s : ℝ) :
    HasDerivAt (phiXi xi) (s * Real.sinh (xi * s) / (2 * xi)) s := by
  by_cases hxi : xi = 0
  · subst hxi; rw [show phiXi 0 = fun _ ↦ 0 from funext fun u ↦ by simp [phiXi]]
    simpa using hasDerivAt_const s (0 : ℝ)
  · have hmul : HasDerivAt (fun u : ℝ ↦ xi * u) xi s := by
      simpa using (hasDerivAt_id s).const_mul xi
    change HasDerivAt (fun u ↦ (xi * u * Real.cosh (xi * u) - Real.sinh (xi * u)) / (2 * xi ^ 3))
      _ s
    convert ((hmul.mul hmul.cosh).sub hmul.sinh).div_const (2 * xi ^ 3) using 1
    field_simp [hxi]; ring

/-- Explicit first derivative of `psiXi xi` for `xi ≠ 0`. -/
theorem hasDerivAt_psiXi {xi : ℝ} (hxi : xi ≠ 0) (s : ℝ) :
    HasDerivAt (psiXi xi) (Real.cosh (xi * s)) s := by
  have hmul : HasDerivAt (fun u : ℝ ↦ xi * u) xi s := by
    simpa using (hasDerivAt_id s).const_mul xi
  change HasDerivAt (fun u ↦ Real.sinh (xi * u) / xi) (Real.cosh (xi * s)) s
  convert hmul.sinh.div_const xi using 1; field_simp [hxi]

/-- Derivative of `phiXi xi` at `0` is `0`. -/
@[simp] theorem deriv_phiXi_zero (xi : ℝ) : deriv (phiXi xi) 0 = 0 := by
  simpa using (hasDerivAt_phiXi xi 0).deriv

/-- Derivative of `psiXi xi` at `0` is `1` for `xi ≠ 0`. -/
@[simp] theorem deriv_psiXi_zero {xi : ℝ} (hxi : xi ≠ 0) : deriv (psiXi xi) 0 = 1 := by
  simpa using (hasDerivAt_psiXi hxi 0).deriv

/-- Second derivative of `phiXi xi`. -/
theorem iteratedDeriv_two_phiXi (xi s : ℝ) :
    iteratedDeriv 2 (phiXi xi) s = xi ^ 2 * phiXi xi s + psiXi xi s := by
  have hmul : HasDerivAt (fun u : ℝ ↦ xi * u) xi s := by
    simpa using (hasDerivAt_id s).const_mul xi
  have hd1 : HasDerivAt (fun u : ℝ ↦ u * Real.sinh (xi * u) / (2 * xi))
      ((1 * Real.sinh (xi * s) + s * (Real.cosh (xi * s) * xi)) / (2 * xi)) s := by
    simpa using (((hasDerivAt_id s).mul hmul.sinh).div_const (2 * xi))
  rw [iteratedDeriv_two_eq_deriv_deriv,
    show deriv (phiXi xi) = fun u ↦ u * Real.sinh (xi * u) / (2 * xi) from
      funext fun u ↦ (hasDerivAt_phiXi xi u).deriv, hd1.deriv]
  by_cases hxi : xi = 0
  · subst hxi; simp [phiXi, psiXi]
  · simp only [phiXi, psiXi]; field_simp [hxi]; ring

/-- Second derivative of `psiXi xi`. -/
theorem iteratedDeriv_two_psiXi (xi s : ℝ) :
    iteratedDeriv 2 (psiXi xi) s = xi ^ 2 * psiXi xi s := by
  by_cases hxi : xi = 0
  · subst hxi; rw [show psiXi 0 = fun _ ↦ 0 from funext fun u ↦ by simp [psiXi]]; simp
  · have hmul : HasDerivAt (fun u : ℝ ↦ xi * u) xi s := by
      simpa using (hasDerivAt_id s).const_mul xi
    rw [iteratedDeriv_two_eq_deriv_deriv,
      show deriv (psiXi xi) = fun u ↦ Real.cosh (xi * u) from
        funext fun u ↦ (hasDerivAt_psiXi hxi u).deriv, hmul.cosh.deriv]
    simp only [psiXi]; field_simp [hxi]

/-- `L_ξ Φ_ξ = ψ_ξ`. -/
@[simp] theorem diffOpL_phiXi (xi s : ℝ) : diffOpL xi (phiXi xi) s = psiXi xi s := by
  rw [diffOpL_def, iteratedDeriv_two_phiXi]; ring

/-- `L_ξ ψ_ξ = 0`. -/
@[simp] theorem diffOpL_psiXi (xi s : ℝ) : diffOpL xi (psiXi xi) s = 0 := by
  rw [diffOpL_def, iteratedDeriv_two_psiXi]; ring

/-- `L_ξ² Φ_ξ = 0`. -/
@[simp] theorem diffOpL2_phiXi (xi s : ℝ) : diffOpL2 xi (phiXi xi) s = 0 := by
  rw [diffOpL2_def, show diffOpL xi (phiXi xi) = psiXi xi from funext (diffOpL_phiXi xi),
    diffOpL_psiXi]

/-- `L_ξ² ψ_ξ = 0`. -/
@[simp] theorem diffOpL2_psiXi (xi s : ℝ) : diffOpL2 xi (psiXi xi) s = 0 := by
  rw [diffOpL2_def, show diffOpL xi (psiXi xi) = fun _ ↦ 0 from funext (diffOpL_psiXi xi),
    diffOpL_def]; simp

/-- Cardinal basis function `A^{[2]}(s) = sinh(ξ (s - b)) / sinh(ξ (a - b))`. -/
noncomputable def basisA2 (xi a b s : ℝ) : ℝ :=
  Real.sinh (xi * (s - b)) / Real.sinh (xi * (a - b))

/-- Definitional unfolding of `basisA2`. -/
theorem basisA2_def (xi a b s : ℝ) :
    basisA2 xi a b s = Real.sinh (xi * (s - b)) / Real.sinh (xi * (a - b)) := by rfl

/-- Cardinal basis function `B^{[2]}(s) = sinh(ξ (s - a)) / sinh(ξ (b - a))`. -/
noncomputable def basisB2 (xi a b s : ℝ) : ℝ :=
  Real.sinh (xi * (s - a)) / Real.sinh (xi * (b - a))

/-- Definitional unfolding of `basisB2`. -/
theorem basisB2_def (xi a b s : ℝ) :
    basisB2 xi a b s = Real.sinh (xi * (s - a)) / Real.sinh (xi * (b - a)) := by rfl

/-- Cardinal basis function `A^{[1]}` on `[a, b]`. -/
noncomputable def basisA1 (xi a b s : ℝ) : ℝ :=
  phiXi xi (s - b) / psiXi xi (a - b) - basisA2 xi a b s * (phiXi xi (a - b) / psiXi xi (a - b))

/-- Definitional unfolding of `basisA1`. -/
theorem basisA1_def (xi a b s : ℝ) : basisA1 xi a b s = phiXi xi (s - b) / psiXi xi (a - b) -
    basisA2 xi a b s * (phiXi xi (a - b) / psiXi xi (a - b)) := by rfl

/-- Cardinal basis function `B^{[1]}` on `[a, b]`. -/
noncomputable def basisB1 (xi a b s : ℝ) : ℝ :=
  phiXi xi (s - a) / psiXi xi (b - a) - (phiXi xi (b - a) / psiXi xi (b - a)) * basisB2 xi a b s

/-- Definitional unfolding of `basisB1`. -/
theorem basisB1_def (xi a b s : ℝ) : basisB1 xi a b s = phiXi xi (s - a) / psiXi xi (b - a) -
    (phiXi xi (b - a) / psiXi xi (b - a)) * basisB2 xi a b s := by rfl

/-- Local four-parameter panel spline on `[a, b]`. -/
noncomputable def panelSpline (xi a b ga gb ya yb s : ℝ) : ℝ :=
  ga * basisA1 xi a b s + gb * basisB1 xi a b s + ya * basisA2 xi a b s + yb * basisB2 xi a b s

/-- Definitional unfolding of `panelSpline`. -/
theorem panelSpline_def (xi a b ga gb ya yb s : ℝ) : panelSpline xi a b ga gb ya yb s =
    ga * basisA1 xi a b s + gb * basisB1 xi a b s +
      ya * basisA2 xi a b s + yb * basisB2 xi a b s := by rfl

/-- Smoothness (`C^∞`) of `basisA2 xi a b`. -/
@[fun_prop] theorem contDiff_basisA2 (xi a b : ℝ) : ContDiff ℝ ∞ (basisA2 xi a b) := by
  change ContDiff ℝ ∞ fun s ↦ Real.sinh (xi * (s - b)) / Real.sinh (xi * (a - b)); fun_prop

/-- Smoothness (`C^∞`) of `basisB2 xi a b`. -/
@[fun_prop] theorem contDiff_basisB2 (xi a b : ℝ) : ContDiff ℝ ∞ (basisB2 xi a b) := by
  change ContDiff ℝ ∞ fun s ↦ Real.sinh (xi * (s - a)) / Real.sinh (xi * (b - a)); fun_prop

/-- Smoothness (`C^∞`) of `basisA1 xi a b`. -/
@[fun_prop] theorem contDiff_basisA1 (xi a b : ℝ) : ContDiff ℝ ∞ (basisA1 xi a b) := by
  change ContDiff ℝ ∞ fun s ↦ phiXi xi (s - b) / psiXi xi (a - b) -
    basisA2 xi a b s * (phiXi xi (a - b) / psiXi xi (a - b))
  fun_prop

/-- Smoothness (`C^∞`) of `basisB1 xi a b`. -/
@[fun_prop] theorem contDiff_basisB1 (xi a b : ℝ) : ContDiff ℝ ∞ (basisB1 xi a b) := by
  change ContDiff ℝ ∞ fun s ↦ phiXi xi (s - a) / psiXi xi (b - a) -
    (phiXi xi (b - a) / psiXi xi (b - a)) * basisB2 xi a b s
  fun_prop

/-- Smoothness (`C^∞`) of `panelSpline xi a b ga gb ya yb`. -/
@[fun_prop] theorem contDiff_panelSpline (xi a b ga gb ya yb : ℝ) :
    ContDiff ℝ ∞ (panelSpline xi a b ga gb ya yb) := by
  change ContDiff ℝ ∞ fun s ↦ ga * basisA1 xi a b s + gb * basisB1 xi a b s +
    ya * basisA2 xi a b s + yb * basisB2 xi a b s
  fun_prop

/-- Left endpoint value `basisA2 xi a b a = 1`. -/
@[simp] theorem basisA2_left {xi a b : ℝ} (hxi : xi ≠ 0) (hab : a ≠ b) : basisA2 xi a b a = 1 := by
  rw [basisA2_def]
  exact div_self (Real.sinh_ne_zero.mpr (mul_ne_zero hxi (sub_ne_zero.mpr hab)))

/-- Right endpoint value `basisA2 xi a b b = 0`. -/
@[simp] theorem basisA2_right (xi a b : ℝ) : basisA2 xi a b b = 0 := by simp [basisA2_def]

/-- Left endpoint value `basisB2 xi a b a = 0`. -/
@[simp] theorem basisB2_left (xi a b : ℝ) : basisB2 xi a b a = 0 := by simp [basisB2_def]

/-- Right endpoint value `basisB2 xi a b b = 1`. -/
@[simp] theorem basisB2_right {xi a b : ℝ} (hxi : xi ≠ 0) (hab : a ≠ b) : basisB2 xi a b b = 1 := by
  rw [basisB2_def]
  exact div_self (Real.sinh_ne_zero.mpr (mul_ne_zero hxi (sub_ne_zero.mpr hab.symm)))

/-- Left endpoint value `basisA1 xi a b a = 0`. -/
@[simp] theorem basisA1_left {xi a b : ℝ} (hxi : xi ≠ 0) (hab : a ≠ b) : basisA1 xi a b a = 0 := by
  simp [basisA1_def, basisA2_left hxi hab]

/-- Right endpoint value `basisA1 xi a b b = 0`. -/
@[simp] theorem basisA1_right (xi a b : ℝ) : basisA1 xi a b b = 0 := by simp [basisA1_def]

/-- Left endpoint value `basisB1 xi a b a = 0`. -/
@[simp] theorem basisB1_left (xi a b : ℝ) : basisB1 xi a b a = 0 := by simp [basisB1_def]

/-- Right endpoint value `basisB1 xi a b b = 0`. -/
@[simp] theorem basisB1_right {xi a b : ℝ} (hxi : xi ≠ 0) (hab : a ≠ b) : basisB1 xi a b b = 0 := by
  simp [basisB1_def, basisB2_right hxi hab]

/-- Left endpoint value `panelSpline xi a b ga gb ya yb a = ya`. -/
@[simp] theorem panelSpline_left {xi a b : ℝ} (hxi : xi ≠ 0) (hab : a ≠ b) (ga gb ya yb : ℝ) :
    panelSpline xi a b ga gb ya yb a = ya := by
  simp [panelSpline_def, basisA1_left hxi hab, basisA2_left hxi hab]

/-- Right endpoint value `panelSpline xi a b ga gb ya yb b = yb`. -/
@[simp] theorem panelSpline_right {xi a b : ℝ} (hxi : xi ≠ 0) (hab : a ≠ b) (ga gb ya yb : ℝ) :
    panelSpline xi a b ga gb ya yb b = yb := by
  simp [panelSpline_def, basisB1_right hxi hab, basisB2_right hxi hab]

private lemma contDiffAt_two_lin2 (c1 c2 : ℝ) {f1 f2 : ℝ → ℝ}
    (hf1 : ContDiff ℝ ∞ f1) (hf2 : ContDiff ℝ ∞ f2) (s : ℝ) :
    ContDiffAt ℝ 2 (fun u ↦ c1 * f1 u + c2 * f2 u) s :=
  (contDiffAt_const.mul (hf1.contDiffAt.of_le (by decide))).add
    (contDiffAt_const.mul (hf2.contDiffAt.of_le (by decide)))

/-- `L_ξ basisA2 = 0`. -/
@[simp] theorem diffOpL_basisA2 (xi a b s : ℝ) : diffOpL xi (basisA2 xi a b) s = 0 := by
  by_cases hxi : xi = 0
  · subst hxi; rw [show basisA2 0 a b = fun _ ↦ 0 from funext fun u ↦ by simp [basisA2]]
    simp [diffOpL_def]
  · rw [show basisA2 xi a b = fun u ↦ (xi / Real.sinh (xi * (a - b))) * psiXi xi (u - b) from
      funext fun u ↦ by simp only [basisA2, psiXi]; field_simp [hxi],
      diffOpL_const_mul, diffOpL_comp_sub_const, diffOpL_psiXi, mul_zero]

/-- `L_ξ basisB2 = 0`. -/
@[simp] theorem diffOpL_basisB2 (xi a b s : ℝ) : diffOpL xi (basisB2 xi a b) s = 0 := by
  by_cases hxi : xi = 0
  · subst hxi; rw [show basisB2 0 a b = fun _ ↦ 0 from funext fun u ↦ by simp [basisB2]]
    simp [diffOpL_def]
  · rw [show basisB2 xi a b = fun u ↦ (xi / Real.sinh (xi * (b - a))) * psiXi xi (u - a) from
      funext fun u ↦ by simp only [basisB2, psiXi]; field_simp [hxi],
      diffOpL_const_mul, diffOpL_comp_sub_const, diffOpL_psiXi, mul_zero]

/-- `L_ξ basisA1 = basisA2`. -/
@[simp] theorem diffOpL_basisA1 (xi a b s : ℝ) :
    diffOpL xi (basisA1 xi a b) s = basisA2 xi a b s := by
  have hfn : basisA1 xi a b = fun u ↦ (psiXi xi (a - b))⁻¹ * phiXi xi (u - b) +
      (-(phiXi xi (a - b) / psiXi xi (a - b))) * basisA2 xi a b u := by
    ext u; simp only [basisA1]; ring
  have hf1 : ContDiff ℝ ∞ fun u ↦ phiXi xi (u - b) :=
    (contDiff_phiXi xi).comp (contDiff_id.sub contDiff_const)
  rw [hfn, diffOpL_lin2 xi _ _ hf1 (contDiff_basisA2 xi a b) s, diffOpL_basisA2, mul_zero,
    add_zero, diffOpL_comp_sub_const, diffOpL_phiXi]
  by_cases hxi : xi = 0
  · subst hxi; simp [psiXi, basisA2]
  · simp only [psiXi, basisA2]; field_simp [hxi]

/-- `L_ξ basisB1 = basisB2`. -/
@[simp] theorem diffOpL_basisB1 (xi a b s : ℝ) :
    diffOpL xi (basisB1 xi a b) s = basisB2 xi a b s := by
  have hfn : basisB1 xi a b = fun u ↦ (psiXi xi (b - a))⁻¹ * phiXi xi (u - a) +
      (-(phiXi xi (b - a) / psiXi xi (b - a))) * basisB2 xi a b u := by
    ext u; simp only [basisB1]; ring
  have hf1 : ContDiff ℝ ∞ fun u ↦ phiXi xi (u - a) :=
    (contDiff_phiXi xi).comp (contDiff_id.sub contDiff_const)
  rw [hfn, diffOpL_lin2 xi _ _ hf1 (contDiff_basisB2 xi a b) s, diffOpL_basisB2, mul_zero,
    add_zero, diffOpL_comp_sub_const, diffOpL_phiXi]
  by_cases hxi : xi = 0
  · subst hxi; simp [psiXi, basisB2]
  · simp only [psiXi, basisB2]; field_simp [hxi]

/-- Explicit `L_ξ` action on `panelSpline`. -/
theorem diffOpL_panelSpline (xi a b ga gb ya yb s : ℝ) :
    diffOpL xi (panelSpline xi a b ga gb ya yb) s =
      ga * basisA2 xi a b s + gb * basisB2 xi a b s := by
  have hfn : panelSpline xi a b ga gb ya yb =
      (fun u ↦ ga * basisA1 xi a b u + gb * basisB1 xi a b u) +
        (fun u ↦ ya * basisA2 xi a b u + yb * basisB2 xi a b u) := by
    ext u; simp [panelSpline_def]; ring
  rw [hfn, diffOpL_add (contDiffAt_two_lin2 ga gb (contDiff_basisA1 xi a b)
    (contDiff_basisB1 xi a b) s) (contDiffAt_two_lin2 ya yb (contDiff_basisA2 xi a b)
    (contDiff_basisB2 xi a b) s),
    diffOpL_lin2 xi ga gb (contDiff_basisA1 xi a b) (contDiff_basisB1 xi a b) s,
    diffOpL_lin2 xi ya yb (contDiff_basisA2 xi a b) (contDiff_basisB2 xi a b) s]
  simp

/-- Left endpoint `L_ξ`-value of `panelSpline`. -/
@[simp] theorem diffOpL_panelSpline_left {xi a b : ℝ} (hxi : xi ≠ 0) (hab : a ≠ b)
    (ga gb ya yb : ℝ) : diffOpL xi (panelSpline xi a b ga gb ya yb) a = ga := by
  rw [diffOpL_panelSpline, basisA2_left hxi hab, basisB2_left, mul_one, mul_zero, add_zero]

/-- Right endpoint `L_ξ`-value of `panelSpline`. -/
@[simp] theorem diffOpL_panelSpline_right {xi a b : ℝ} (hxi : xi ≠ 0) (hab : a ≠ b)
    (ga gb ya yb : ℝ) : diffOpL xi (panelSpline xi a b ga gb ya yb) b = gb := by
  rw [diffOpL_panelSpline, basisA2_right, basisB2_right hxi hab, mul_zero, mul_one, zero_add]

/-- Every `panelSpline` is annihilated everywhere by `L_ξ²`. -/
@[simp] theorem diffOpL2_panelSpline (xi a b ga gb ya yb s : ℝ) :
    diffOpL2 xi (panelSpline xi a b ga gb ya yb) s = 0 := by
  rw [diffOpL2_def, show diffOpL xi (panelSpline xi a b ga gb ya yb) =
      fun u ↦ ga * basisA2 xi a b u + gb * basisB2 xi a b u from
    funext (diffOpL_panelSpline xi a b ga gb ya yb),
    diffOpL_lin2 xi ga gb (contDiff_basisA2 xi a b) (contDiff_basisB2 xi a b) s]
  simp

end KernelsAndBasis

/-! ### 2. Coupling Coefficients $\rho$, $\sigma$, Inequalities, and Endpoint Derivatives -/

section RhoSigmaAndDerivatives

/-- Diagonal coupling coefficient `ρ(ξ, s) = (sinh(2 ξ s) - 2 s ξ) / (4 ξ sinh²(ξ s))`. -/
noncomputable def rhoFun (xi s : ℝ) : ℝ :=
  (Real.sinh (2 * xi * s) - 2 * s * xi) / (4 * xi * Real.sinh (xi * s) ^ 2)

/-- Definitional unfolding of `rhoFun`. -/
theorem rhoFun_def (xi s : ℝ) : rhoFun xi s =
    (Real.sinh (2 * xi * s) - 2 * s * xi) / (4 * xi * Real.sinh (xi * s) ^ 2) := by rfl

/-- Off-diagonal coupling coefficient
`σ(ξ, s) = (ξ s cosh(ξ s) - sinh(ξ s)) / (2 ξ sinh²(ξ s))`. -/
noncomputable def sigmaFun (xi s : ℝ) : ℝ :=
  (xi * s * Real.cosh (xi * s) - Real.sinh (xi * s)) / (2 * xi * Real.sinh (xi * s) ^ 2)

/-- Definitional unfolding of `sigmaFun`. -/
theorem sigmaFun_def (xi s : ℝ) : sigmaFun xi s =
    (xi * s * Real.cosh (xi * s) - Real.sinh (xi * s)) / (2 * xi * Real.sinh (xi * s) ^ 2) := by
  rfl

/-- Oddness of `sigmaFun` in the step `s`. -/
@[simp] theorem sigmaFun_neg (xi s : ℝ) : sigmaFun xi (-s) = -sigmaFun xi s := by
  simp only [sigmaFun, mul_neg, Real.cosh_neg, Real.sinh_neg, neg_sq]; ring

/-- Oddness of `rhoFun` in the step `s`. -/
@[simp] theorem rhoFun_neg (xi s : ℝ) : rhoFun xi (-s) = -rhoFun xi s := by
  simp only [rhoFun, mul_neg, Real.sinh_neg, neg_sq]; ring

/-- Kernel quotient representation `Φ_ξ(s) / ψ_ξ(s)² = σ(ξ, s)` for `ξ ≠ 0`. -/
theorem phiXi_div_psiXi_sq {xi : ℝ} (hxi : xi ≠ 0) (s : ℝ) :
    phiXi xi s / psiXi xi s ^ 2 = sigmaFun xi s := by
  by_cases hs : s = 0
  · subst hs; simp [phiXi, psiXi, sigmaFun]
  · simp only [phiXi, psiXi, sigmaFun]
    have hsinh := Real.sinh_ne_zero.mpr (mul_ne_zero hxi hs); field_simp [hxi, hsinh]

private lemma u_cosh_sub_sinh_pos {u : ℝ} (hu : 0 < u) : 0 < u * Real.cosh u - Real.sinh u := by
  let g : ℝ → ℝ := fun x ↦ x * Real.cosh x - Real.sinh x
  have hg_mono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn fun x hx ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hdf : HasDerivAt g (x * Real.sinh x) x := by
      have hp := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
      rw [show (1 * Real.cosh x + id x * Real.sinh x - Real.cosh x : ℝ) = x * Real.sinh x by
        simp] at hp
      exact hp
    rw [hdf.deriv]
    exact mul_pos hx (Real.sinh_pos_iff.mpr hx)
  simpa [g] using hg_mono (Set.mem_Ici.mpr le_rfl) hu.le hu

/-- Strict positivity of `σ(ξ, s)` for `0 < ξ` and `0 < s`. -/
theorem sigmaFun_pos {xi s : ℝ} (hxi : 0 < xi) (hs : 0 < s) : 0 < sigmaFun xi s := by
  rw [sigmaFun_def]
  exact div_pos (u_cosh_sub_sinh_pos (mul_pos hxi hs))
    (mul_pos (mul_pos two_pos hxi) (sq_pos_of_pos (Real.sinh_pos_iff.mpr (mul_pos hxi hs))))

private lemma sinh_two_mul_aux_pos {u : ℝ} (hu : 0 < u) :
    0 < Real.sinh (2 * u) - 2 * u - 4 * u * Real.cosh u + 4 * Real.sinh u := by
  let f : ℝ → ℝ := fun x ↦ Real.sinh (2 * x) - 2 * x - 4 * x * Real.cosh x + 4 * Real.sinh x
  have hf_mono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop : Continuous f).continuousOn
      fun x hx ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    have h4 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by simpa using (hasDerivAt_id x).const_mul 4
    have hdf : HasDerivAt f (4 * Real.sinh x * (Real.sinh x - x)) x := by
      change HasDerivAt (fun t ↦ Real.sinh (2 * t) - 2 * t - 4 * t * Real.cosh t + 4 * Real.sinh t)
        _ x
      convert ((hlin.sinh.sub hlin).sub (h4.mul (Real.hasDerivAt_cosh x))).add
        ((Real.hasDerivAt_sinh x).const_mul 4) using 1
      have hc2 := Real.cosh_two_mul x; have hc1 := Real.cosh_sq x; linarith
    rw [hdf.deriv]
    exact mul_pos (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hx))
      (sub_pos.mpr (Real.self_lt_sinh_iff.mpr hx))
  simpa [f] using hf_mono (Set.mem_Ici.mpr le_rfl) hu.le hu

/-- Strict comparison `σ(ξ, s) < (1 / 2) ρ(ξ, s)` for `0 < ξ` and `0 < s`. -/
theorem sigmaFun_lt_half_rhoFun {xi s : ℝ} (hxi : 0 < xi) (hs : 0 < s) :
    sigmaFun xi s < (1 / 2) * rhoFun xi s := by
  have hu := mul_pos hxi hs
  have hden : 0 < 8 * xi * Real.sinh (xi * s) ^ 2 :=
    mul_pos (mul_pos (by norm_num) hxi) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hu))
  have hdiff : (1 / 2) * rhoFun xi s - sigmaFun xi s =
      (Real.sinh (2 * (xi * s)) - 2 * (xi * s) - 4 * (xi * s) * Real.cosh (xi * s) +
        4 * Real.sinh (xi * s)) / (8 * xi * Real.sinh (xi * s) ^ 2) := by
    simp only [rhoFun, sigmaFun]
    have hsinh := (Real.sinh_pos_iff.mpr hu).ne'; field_simp [hxi.ne', hsinh]; ring
  linarith [div_pos (sinh_two_mul_aux_pos hu) hden]

/-- Strict positivity of `ρ(ξ, s)` for `0 < ξ` and `0 < s`. -/
theorem rhoFun_pos {xi s : ℝ} (hxi : 0 < xi) (hs : 0 < s) : 0 < rhoFun xi s := by
  linarith [sigmaFun_pos hxi hs, sigmaFun_lt_half_rhoFun hxi hs]

private lemma hasDerivAt_basisA2 (xi a b s : ℝ) : HasDerivAt (basisA2 xi a b)
    (xi * Real.cosh (xi * (s - b)) / Real.sinh (xi * (a - b))) s := by
  have hmul : HasDerivAt (fun u : ℝ ↦ xi * (u - b)) xi s := by
    simpa using ((hasDerivAt_id s).sub_const b).const_mul xi
  change HasDerivAt (fun u ↦ Real.sinh (xi * (u - b)) / Real.sinh (xi * (a - b))) _ s
  convert hmul.sinh.div_const (Real.sinh (xi * (a - b))) using 1; ring

private lemma hasDerivAt_basisB2 (xi a b s : ℝ) : HasDerivAt (basisB2 xi a b)
    (xi * Real.cosh (xi * (s - a)) / Real.sinh (xi * (b - a))) s := by
  have hmul : HasDerivAt (fun u : ℝ ↦ xi * (u - a)) xi s := by
    simpa using ((hasDerivAt_id s).sub_const a).const_mul xi
  change HasDerivAt (fun u ↦ Real.sinh (xi * (u - a)) / Real.sinh (xi * (b - a))) _ s
  convert hmul.sinh.div_const (Real.sinh (xi * (b - a))) using 1; ring

private lemma hasDerivAt_basisA1 (xi a b s : ℝ) : HasDerivAt (basisA1 xi a b)
    (((s - b) * Real.sinh (xi * (s - b)) / (2 * xi)) / psiXi xi (a - b) -
      (xi * Real.cosh (xi * (s - b)) / Real.sinh (xi * (a - b))) *
        (phiXi xi (a - b) / psiXi xi (a - b))) s :=
  (by simpa using ((hasDerivAt_phiXi xi (s - b)).comp s
    ((hasDerivAt_id s).sub_const b)).div_const _ :
    HasDerivAt (fun u ↦ phiXi xi (u - b) / psiXi xi (a - b)) _ s).sub
    ((hasDerivAt_basisA2 xi a b s).mul_const (phiXi xi (a - b) / psiXi xi (a - b)))

private lemma hasDerivAt_basisB1 (xi a b s : ℝ) : HasDerivAt (basisB1 xi a b)
    (((s - a) * Real.sinh (xi * (s - a)) / (2 * xi)) / psiXi xi (b - a) -
      (phiXi xi (b - a) / psiXi xi (b - a)) *
        (xi * Real.cosh (xi * (s - a)) / Real.sinh (xi * (b - a)))) s :=
  (by simpa using ((hasDerivAt_phiXi xi (s - a)).comp s
    ((hasDerivAt_id s).sub_const a)).div_const _ :
    HasDerivAt (fun u ↦ phiXi xi (u - a) / psiXi xi (b - a)) _ s).sub
    ((hasDerivAt_basisB2 xi a b s).const_mul (phiXi xi (b - a) / psiXi xi (b - a)))

/-- Left endpoint derivative `(A^{[2]})'(a) = -ξ coth(ξ (b - a))`. -/
theorem deriv_basisA2_left (xi a b : ℝ) :
    deriv (basisA2 xi a b) a = -xi * Real.cosh (xi * (b - a)) / Real.sinh (xi * (b - a)) := by
  rw [(hasDerivAt_basisA2 xi a b a).deriv,
    show xi * (a - b) = -(xi * (b - a)) from by ring, Real.cosh_neg, Real.sinh_neg]; ring

/-- Right endpoint derivative `(A^{[2]})'(b) = -ξ / sinh(ξ (b - a))`. -/
theorem deriv_basisA2_right (xi a b : ℝ) :
    deriv (basisA2 xi a b) b = -xi / Real.sinh (xi * (b - a)) := by
  rw [(hasDerivAt_basisA2 xi a b b).deriv]
  simp only [sub_self, mul_zero, Real.cosh_zero, mul_one,
    show xi * (a - b) = -(xi * (b - a)) from by ring, Real.sinh_neg]; ring

/-- Left endpoint derivative `(B^{[2]})'(a) = ξ / sinh(ξ (b - a))`. -/
theorem deriv_basisB2_left (xi a b : ℝ) :
    deriv (basisB2 xi a b) a = xi / Real.sinh (xi * (b - a)) := by
  rw [(hasDerivAt_basisB2 xi a b a).deriv]; simp

/-- Right endpoint derivative `(B^{[2]})'(b) = ξ coth(ξ (b - a))`. -/
theorem deriv_basisB2_right (xi a b : ℝ) :
    deriv (basisB2 xi a b) b = xi * Real.cosh (xi * (b - a)) / Real.sinh (xi * (b - a)) :=
  (hasDerivAt_basisB2 xi a b b).deriv

/-- Left endpoint derivative `(A^{[1]})'(a) = -ρ(ξ, b - a)`. -/
theorem deriv_basisA1_left {xi : ℝ} (hxi : xi ≠ 0) (a b : ℝ) :
    deriv (basisA1 xi a b) a = -rhoFun xi (b - a) := by
  rw [(hasDerivAt_basisA1 xi a b a).deriv]
  by_cases hab : a = b
  · subst hab; simp [psiXi, rhoFun]
  · have hsinh := Real.sinh_ne_zero.mpr (mul_ne_zero hxi (sub_ne_zero.mpr (Ne.symm hab)))
    simp only [phiXi, psiXi, rhoFun, show xi * (a - b) = -(xi * (b - a)) from by ring,
      Real.cosh_neg, Real.sinh_neg, show 2 * xi * (b - a) = 2 * (xi * (b - a)) from by ring,
      Real.sinh_two_mul]
    field_simp [hxi, hsinh]; ring_nf; simp only [Real.cosh_sq]; ring

/-- Left endpoint derivative `(B^{[1]})'(a) = -σ(ξ, b - a)`. -/
theorem deriv_basisB1_left {xi : ℝ} (hxi : xi ≠ 0) (a b : ℝ) :
    deriv (basisB1 xi a b) a = -sigmaFun xi (b - a) := by
  rw [(hasDerivAt_basisB1 xi a b a).deriv]
  simp only [sub_self, zero_mul, zero_div, zero_sub, mul_zero, Real.cosh_zero, mul_one]
  rw [show phiXi xi (b - a) / psiXi xi (b - a) * (xi / Real.sinh (xi * (b - a))) =
    phiXi xi (b - a) / psiXi xi (b - a) ^ 2 by simp only [psiXi]; field_simp [hxi],
    phiXi_div_psiXi_sq hxi]

/-- Right endpoint derivative `(A^{[1]})'(b) = σ(ξ, b - a)`. -/
theorem deriv_basisA1_right {xi : ℝ} (hxi : xi ≠ 0) (a b : ℝ) :
    deriv (basisA1 xi a b) b = sigmaFun xi (b - a) := by
  rw [(hasDerivAt_basisA1 xi a b b).deriv]
  simp only [sub_self, zero_mul, zero_div, zero_sub, mul_zero, Real.cosh_zero, mul_one]
  rw [show -(xi / Real.sinh (xi * (a - b)) * (phiXi xi (a - b) / psiXi xi (a - b))) =
      -(phiXi xi (a - b) / psiXi xi (a - b) ^ 2) by simp only [psiXi]; field_simp [hxi],
    phiXi_div_psiXi_sq hxi, ← sigmaFun_neg, neg_sub]

/-- Right endpoint derivative `(B^{[1]})'(b) = ρ(ξ, b - a)`. -/
theorem deriv_basisB1_right {xi : ℝ} (hxi : xi ≠ 0) (a b : ℝ) :
    deriv (basisB1 xi a b) b = rhoFun xi (b - a) := by
  rw [(hasDerivAt_basisB1 xi a b b).deriv]
  by_cases hab : a = b
  · subst hab; simp [psiXi, rhoFun]
  · have hsinh := Real.sinh_ne_zero.mpr (mul_ne_zero hxi (sub_ne_zero.mpr (Ne.symm hab)))
    simp only [phiXi, psiXi, rhoFun, show 2 * xi * (b - a) = 2 * (xi * (b - a)) from by ring,
      Real.sinh_two_mul]
    field_simp [hxi, hsinh]; ring_nf; simp only [Real.cosh_sq]; ring

/-- Pointwise derivative expansion of `panelSpline`. -/
theorem deriv_panelSpline_apply (xi a b ga gb ya yb s : ℝ) :
    deriv (panelSpline xi a b ga gb ya yb) s =
      ga * deriv (basisA1 xi a b) s + gb * deriv (basisB1 xi a b) s +
        ya * deriv (basisA2 xi a b) s + yb * deriv (basisB2 xi a b) s := by
  change deriv (fun u ↦ ga * basisA1 xi a b u + gb * basisB1 xi a b u +
    ya * basisA2 xi a b u + yb * basisB2 xi a b u) s = _
  exact ((((((contDiff_basisA1 xi a b).differentiable (by simp) s).hasDerivAt.const_mul ga).add
    (((contDiff_basisB1 xi a b).differentiable (by simp) s).hasDerivAt.const_mul gb)).add
    (((contDiff_basisA2 xi a b).differentiable (by simp) s).hasDerivAt.const_mul ya)).add
    (((contDiff_basisB2 xi a b).differentiable (by simp) s).hasDerivAt.const_mul yb)).deriv

/-- Left endpoint first derivative of `panelSpline`. -/
theorem deriv_panelSpline_left {xi : ℝ} (hxi : xi ≠ 0) (a b ga gb ya yb : ℝ) :
    deriv (panelSpline xi a b ga gb ya yb) a =
      -rhoFun xi (b - a) * ga - sigmaFun xi (b - a) * gb -
        (xi * Real.cosh (xi * (b - a)) / Real.sinh (xi * (b - a))) * ya +
        (xi / Real.sinh (xi * (b - a))) * yb := by
  rw [deriv_panelSpline_apply, deriv_basisA1_left hxi a b, deriv_basisB1_left hxi a b,
    deriv_basisA2_left xi a b, deriv_basisB2_left xi a b]; ring

/-- Right endpoint first derivative of `panelSpline`. -/
theorem deriv_panelSpline_right {xi : ℝ} (hxi : xi ≠ 0) (a b ga gb ya yb : ℝ) :
    deriv (panelSpline xi a b ga gb ya yb) b =
      sigmaFun xi (b - a) * ga + rhoFun xi (b - a) * gb -
        (xi / Real.sinh (xi * (b - a))) * ya +
        (xi * Real.cosh (xi * (b - a)) / Real.sinh (xi * (b - a))) * yb := by
  rw [deriv_panelSpline_apply, deriv_basisA1_right hxi a b, deriv_basisB1_right hxi a b,
    deriv_basisA2_right xi a b, deriv_basisB2_right xi a b]; ring

end RhoSigmaAndDerivatives

end Papers.arxiv_2605_20283
