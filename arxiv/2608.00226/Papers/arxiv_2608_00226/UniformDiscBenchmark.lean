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

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Papers.arxiv_2608_00226.ScreenedPoisson

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform-Disc Screened Poisson Benchmark and Boundary-Layer Error Analysis

Exact piecewise modified-Bessel solution to the two-dimensional radially symmetric screened
Poisson equation $(\nabla_{\mathrm{rad}}^2 - k_{\mathrm{TF}}^2)\phi = -S_0 \Theta(a - r)$ for a
uniform disc source of radius $a > 0$, $C^1$ matching at the rim $r = a$ via the Wronskian
$I_0(z) K_1(z) + I_1(z) K_0(z) = 1 / z$, and rigorous boundary-layer error analysis of the
smooth replacement approximation $\nabla^2 \to 0$.

## Main declarations

* `uniformDiscPotentialIn`, `uniformDiscPotentialOut`: exact interior ($r < a$) and exterior
  ($r > a$) screened potentials built from $I_0$ and $K_0$.
* `uniformDiscPotentialIn_pde`, `uniformDiscPotentialOut_pde`: verification that
  `uniformDiscPotentialIn` solves
  $(\nabla_{\mathrm{rad}}^2 - k_{\mathrm{TF}}^2)\phi_{\mathrm{in}} = -S_0$ on $(0, \infty)$ and
  `uniformDiscPotentialOut` solves
  $(\nabla_{\mathrm{rad}}^2 - k_{\mathrm{TF}}^2)\phi_{\mathrm{out}} = 0$ on $(0, \infty)$, reusing
  `radialLaplacian` from `ScreenedPoisson.lean`.
* `uniformDiscPotential_match_val`, `uniformDiscPotential_match_deriv`: $C^1$ continuity of
  value and radial derivative across the rim $r = a$.
* `uniformDiscPotentialIn_ratio`, `uniformDiscPotentialIn_ratio_zero`: exact relative error
  formula $\phi_{\mathrm{in}}(r) / (S_0 / k_{\mathrm{TF}}^2) = 1 - z K_1(z) I_0(k_{\mathrm{TF}} r)$
  and center evaluation $1 - z K_1(z)$ where $z = k_{\mathrm{TF}} a$.
* `uniformDisc_boundaryLayer_bound`: quantitative finite-$z$ exponential suppression bound.
* `tendsto_uniformDisc_boundaryLayer_atTop`, `tendsto_uniformDisc_rim_ratio_atTop`: exact
  strong-screening boundary-layer limit
  $\lim_{z \to \infty} z K_1(z) I_0(z - \delta) = \frac{1}{2} e^{-\delta}$ (and $1/2$ at the rim
  $\delta = 0$), matching `\label{eq:sm_layer}` and Fig. S1(a).
* `tendsto_uniformDiscPotentialIn_ratio_nhdsGT_zero`: complete breakdown
  $\lim_{z \to 0^+} (1 - z K_1(z) I_0(z \rho)) = 0$ in the weak-screening regime
  $k_{\mathrm{TF}} a \ll 1$.

## Source correspondence

* `vortex_density_arxiv.tex` (`arXiv:2608.00226v1`):
  - `\label{eq:sm_disc}`: `uniformDiscPotentialIn`, `uniformDiscPotentialOut`,
    `uniformDiscPotentialIn_pde`, `uniformDiscPotentialOut_pde`,
    `uniformDiscPotential_match_val`, `uniformDiscPotential_match_deriv`.
  - `\label{eq:sm_disc_trick}`, `\label{eq:sm_disc_ratio}`: `uniformDiscReplacementPotential`,
    `uniformDiscPotentialIn_ratio`, `uniformDiscPotentialIn_ratio_zero`.
  - `\label{eq:sm_layer}`: `uniformDisc_boundaryLayer_bound`,
    `tendsto_uniformDisc_boundaryLayer_atTop`, `tendsto_uniformDisc_rim_ratio_atTop`,
    `tendsto_uniformDiscPotentialIn_ratio_nhdsGT_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2608_00226

/-- Exact interior screened potential $\phi_{\mathrm{in}}(r)$ for a uniform disc source
$S_0 \Theta(a - r)$ of radius $a > 0$ with Thomas–Fermi wavevector $k_{\mathrm{TF}} > 0$. -/
def uniformDiscPotentialIn (S0 a kTF r : ℝ) : ℝ :=
  S0 / kTF ^ 2 - (S0 * a * besselK 1 (kTF * a) / kTF) * besselI 0 (kTF * r)

@[simp]
theorem uniformDiscPotentialIn_apply (S0 a kTF r : ℝ) :
    uniformDiscPotentialIn S0 a kTF r =
      S0 / kTF ^ 2 - (S0 * a * besselK 1 (kTF * a) / kTF) * besselI 0 (kTF * r) := by
  rfl

/-- Exact exterior screened potential $\phi_{\mathrm{out}}(r)$ for a uniform disc source
$S_0 \Theta(a - r)$ of radius $a > 0$ with Thomas–Fermi wavevector $k_{\mathrm{TF}} > 0$. -/
def uniformDiscPotentialOut (S0 a kTF r : ℝ) : ℝ :=
  (S0 * a * besselI 1 (kTF * a) / kTF) * besselK 0 (kTF * r)

@[simp]
theorem uniformDiscPotentialOut_apply (S0 a kTF r : ℝ) :
    uniformDiscPotentialOut S0 a kTF r =
      (S0 * a * besselI 1 (kTF * a) / kTF) * besselK 0 (kTF * r) := by
  rfl

/-- Smooth replacement approximation
$\phi_{\mathrm{trick}}(r) = (S_0 / k_{\mathrm{TF}}^2)\Theta(a - r)$ obtained by dropping
$\nabla^2$ in the screened Poisson equation. -/
def uniformDiscReplacementPotential (S0 a kTF r : ℝ) : ℝ :=
  if r < a then S0 / kTF ^ 2 else 0

@[simp]
theorem uniformDiscReplacementPotential_apply (S0 a kTF r : ℝ) :
    uniformDiscReplacementPotential S0 a kTF r = if r < a then S0 / kTF ^ 2 else 0 := by
  rfl

private lemma hasDerivAt_besselI_zero_mul (kTF r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ besselI 0 (kTF * s)) (kTF * besselI 1 (kTF * r)) r := by
  have h0 : HasDerivAt (besselI 0) (besselI 1 (kTF * r)) (kTF * r) := by
    have h := hasDerivAt_besselI_int (0 : ℤ) (kTF * r)
    rw [Int.cast_zero, zero_sub, zero_add] at h
    have hneg : besselI (-1 : ℝ) (kTF * r) = besselI (1 : ℝ) (kTF * r) := by
      simpa using besselI_neg_int (1 : ℤ) (kTF * r)
    rw [hneg] at h
    refine h.congr_deriv ?_
    ring
  have hlin : HasDerivAt (fun s : ℝ ↦ kTF * s) kTF r := by
    simpa using (hasDerivAt_id r).const_mul kTF
  simpa [Function.comp_def, mul_comm] using h0.comp r hlin

private lemma deriv_besselI_zero_mul (kTF r : ℝ) :
    deriv (fun s : ℝ ↦ besselI 0 (kTF * s)) r = kTF * besselI 1 (kTF * r) :=
  (hasDerivAt_besselI_zero_mul kTF r).deriv

private lemma hasDerivAt_besselI_one_mul (kTF r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ besselI 1 (kTF * s))
      (kTF * ((besselI 0 (kTF * r) + besselI 2 (kTF * r)) / 2)) r := by
  have h1 : HasDerivAt (besselI 1)
      ((besselI 0 (kTF * r) + besselI 2 (kTF * r)) / 2) (kTF * r) := by
    have h := hasDerivAt_besselI_int (1 : ℤ) (kTF * r)
    norm_num at h
    exact h
  have hlin : HasDerivAt (fun s : ℝ ↦ kTF * s) kTF r := by
    simpa using (hasDerivAt_id r).const_mul kTF
  simpa [Function.comp_def, mul_comm] using h1.comp r hlin

private lemma deriv_deriv_besselI_zero_mul (kTF r : ℝ) :
    deriv (deriv (fun s : ℝ ↦ besselI 0 (kTF * s))) r =
      kTF ^ 2 * ((besselI 0 (kTF * r) + besselI 2 (kTF * r)) / 2) := by
  have hfun : deriv (fun s : ℝ ↦ besselI 0 (kTF * s)) =
      fun s : ℝ ↦ kTF * besselI 1 (kTF * s) :=
    funext (deriv_besselI_zero_mul kTF)
  rw [hfun, deriv_const_mul _ (hasDerivAt_besselI_one_mul kTF r).differentiableAt,
    (hasDerivAt_besselI_one_mul kTF r).deriv]
  ring

private lemma radial_helmholtz_besselI_zero {kTF r : ℝ} (hkTF : kTF ≠ 0) (hr : r ≠ 0) :
    radialLaplacian (fun s : ℝ ↦ besselI 0 (kTF * s)) r -
      kTF ^ 2 * besselI 0 (kTF * r) = 0 := by
  have hkr : kTF * r ≠ 0 := mul_ne_zero hkTF hr
  have hrec := two_mul_self_mul_besselI 1 (kTF * r)
  norm_num at hrec
  rw [radialLaplacian_apply, deriv_deriv_besselI_zero_mul, deriv_besselI_zero_mul]
  have hmul : (kTF * r) * (besselI 0 (kTF * r) - besselI 2 (kTF * r)) =
      2 * besselI 1 (kTF * r) := hrec.symm
  field_simp [hkTF, hr, hkr]
  linear_combination -kTF * hmul

private lemma hasDerivAt_besselK_zero_mul {kTF r : ℝ} (hkTF : 0 < kTF) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ besselK 0 (kTF * s)) (-kTF * besselK 1 (kTF * r)) r := by
  have hkr : 0 < kTF * r := mul_pos hkTF hr
  have h0 : HasDerivAt (besselK 0) (-besselK 1 (kTF * r)) (kTF * r) := by
    have h := hasDerivAt_besselK 0 hkr
    rw [zero_sub, zero_add, besselK_neg_left 1] at h
    refine h.congr_deriv ?_
    ring
  have hlin : HasDerivAt (fun s : ℝ ↦ kTF * s) kTF r := by
    simpa using (hasDerivAt_id r).const_mul kTF
  refine (h0.comp r hlin).congr_deriv ?_
  ring

private lemma deriv_besselK_zero_mul {kTF r : ℝ} (hkTF : 0 < kTF) (hr : 0 < r) :
    deriv (fun s : ℝ ↦ besselK 0 (kTF * s)) r = -kTF * besselK 1 (kTF * r) :=
  (hasDerivAt_besselK_zero_mul hkTF hr).deriv

private lemma hasDerivAt_besselK_one_mul {kTF r : ℝ} (hkTF : 0 < kTF) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ besselK 1 (kTF * s))
      (-kTF * ((besselK 0 (kTF * r) + besselK 2 (kTF * r)) / 2)) r := by
  have hkr : 0 < kTF * r := mul_pos hkTF hr
  have h1 : HasDerivAt (besselK 1)
      (-((besselK 0 (kTF * r) + besselK 2 (kTF * r)) / 2)) (kTF * r) := by
    have h := hasDerivAt_besselK 1 hkr
    norm_num at h
    refine h.congr_deriv ?_
    ring
  have hlin : HasDerivAt (fun s : ℝ ↦ kTF * s) kTF r := by
    simpa using (hasDerivAt_id r).const_mul kTF
  refine (h1.comp r hlin).congr_deriv ?_
  ring

private lemma deriv_deriv_besselK_zero_mul {kTF r : ℝ} (hkTF : 0 < kTF) (hr : 0 < r) :
    deriv (deriv (fun s : ℝ ↦ besselK 0 (kTF * s))) r =
      kTF ^ 2 * ((besselK 0 (kTF * r) + besselK 2 (kTF * r)) / 2) := by
  have hev : deriv (fun s : ℝ ↦ besselK 0 (kTF * s)) =ᶠ[𝓝 r]
      fun s : ℝ ↦ -kTF * besselK 1 (kTF * s) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact deriv_besselK_zero_mul hkTF hs
  rw [Filter.EventuallyEq.deriv_eq hev,
    deriv_const_mul _ (hasDerivAt_besselK_one_mul hkTF hr).differentiableAt,
    (hasDerivAt_besselK_one_mul hkTF hr).deriv]
  ring

private lemma radial_helmholtz_besselK_zero {kTF r : ℝ} (hkTF : 0 < kTF) (hr : 0 < r) :
    radialLaplacian (fun s : ℝ ↦ besselK 0 (kTF * s)) r -
      kTF ^ 2 * besselK 0 (kTF * r) = 0 := by
  have hkr : 0 < kTF * r := mul_pos hkTF hr
  have hrec := besselK_add_one_sub_besselK_sub_one 1 hkr
  norm_num at hrec
  rw [radialLaplacian_apply, deriv_deriv_besselK_zero_mul hkTF hr, deriv_besselK_zero_mul hkTF hr]
  have hmul : (kTF * r) * (besselK 2 (kTF * r) - besselK 0 (kTF * r)) =
      2 * besselK 1 (kTF * r) := by
    rw [hrec]
    field_simp [hkr.ne']
  field_simp [hkTF.ne', hr.ne', hkr.ne']
  linear_combination kTF * hmul

/-- Inside the disc (`r ≠ 0`), `uniformDiscPotentialIn` solves the screened Poisson equation
`(\nabla_{\mathrm{rad}}^2 - k_{\mathrm{TF}}^2)\phi_{\mathrm{in}}(r) = -S_0`. -/
theorem uniformDiscPotentialIn_pde (S0 a : ℝ) {kTF r : ℝ} (hkTF : kTF ≠ 0) (hr : r ≠ 0) :
    radialLaplacian (uniformDiscPotentialIn S0 a kTF) r -
      kTF ^ 2 * uniformDiscPotentialIn S0 a kTF r = -S0 := by
  set c := S0 * a * besselK 1 (kTF * a) / kTF
  have hd1_fn : deriv (uniformDiscPotentialIn S0 a kTF) =
      fun s : ℝ ↦ -c * deriv (fun t : ℝ ↦ besselI 0 (kTF * t)) s := by
    ext s
    have h1 := ((hasDerivAt_besselI_zero_mul kTF s).const_mul c).neg.const_add (S0 / kTF ^ 2)
    have h1' : HasDerivAt (uniformDiscPotentialIn S0 a kTF)
        (-(c * (kTF * besselI 1 (kTF * s)))) s := by
      convert h1 using 1
      ext x; simp [uniformDiscPotentialIn, c, sub_eq_add_neg]
    rw [h1'.deriv, deriv_besselI_zero_mul]
    ring
  have hd2_at : deriv (deriv (uniformDiscPotentialIn S0 a kTF)) r =
      -c * deriv (deriv (fun t : ℝ ↦ besselI 0 (kTF * t))) r := by
    have hfun : deriv (fun t : ℝ ↦ besselI 0 (kTF * t)) =
        fun t : ℝ ↦ kTF * besselI 1 (kTF * t) :=
      funext (deriv_besselI_zero_mul kTF)
    rw [hd1_fn, deriv_const_mul _ (by
      rw [hfun]; exact ((hasDerivAt_besselI_one_mul kTF r).differentiableAt).const_mul kTF)]
  have hhelm := radial_helmholtz_besselI_zero hkTF hr
  rw [radialLaplacian_apply] at hhelm ⊢
  rw [hd2_at, hd1_fn]
  dsimp only [uniformDiscPotentialIn]
  have hlin : -c * (deriv (deriv (fun t : ℝ ↦ besselI 0 (kTF * t))) r +
      r⁻¹ * deriv (fun t : ℝ ↦ besselI 0 (kTF * t)) r -
      kTF ^ 2 * besselI 0 (kTF * r)) = 0 := by
    rw [hhelm, mul_zero]
  have hconst : -(kTF ^ 2 * (S0 / kTF ^ 2)) = -S0 := by
    field_simp [hkTF]
  linear_combination hlin + hconst

/-- Outside the disc (`r > 0`), `uniformDiscPotentialOut` solves the homogeneous screened
Poisson equation `(\nabla_{\mathrm{rad}}^2 - k_{\mathrm{TF}}^2)\phi_{\mathrm{out}}(r) = 0`. -/
theorem uniformDiscPotentialOut_pde (S0 a : ℝ) {kTF r : ℝ} (hkTF : 0 < kTF) (hr : 0 < r) :
    radialLaplacian (uniformDiscPotentialOut S0 a kTF) r -
      kTF ^ 2 * uniformDiscPotentialOut S0 a kTF r = 0 := by
  set c := S0 * a * besselI 1 (kTF * a) / kTF
  have hd1_ev : deriv (uniformDiscPotentialOut S0 a kTF) =ᶠ[𝓝 r]
      fun s : ℝ ↦ c * deriv (fun t : ℝ ↦ besselK 0 (kTF * t)) s := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    have h1 := (hasDerivAt_besselK_zero_mul hkTF hs).const_mul c
    have hfun : (fun t : ℝ ↦ c * besselK 0 (kTF * t)) =
        uniformDiscPotentialOut S0 a kTF := rfl
    rw [hfun] at h1
    rw [h1.deriv, deriv_besselK_zero_mul hkTF hs]
  have hd1_at : deriv (uniformDiscPotentialOut S0 a kTF) r =
      c * deriv (fun t : ℝ ↦ besselK 0 (kTF * t)) r := hd1_ev.self_of_nhds
  have hd2_at : deriv (deriv (uniformDiscPotentialOut S0 a kTF)) r =
      c * deriv (deriv (fun t : ℝ ↦ besselK 0 (kTF * t))) r := by
    have hev : deriv (fun t : ℝ ↦ besselK 0 (kTF * t)) =ᶠ[𝓝 r]
        fun t : ℝ ↦ -kTF * besselK 1 (kTF * t) := by
      filter_upwards [eventually_gt_nhds hr] with t ht
      exact deriv_besselK_zero_mul hkTF ht
    have hdiff2 : DifferentiableAt ℝ (deriv (fun t : ℝ ↦ besselK 0 (kTF * t))) r :=
      ((hasDerivAt_besselK_one_mul hkTF hr).differentiableAt.const_mul (-kTF)).congr_of_eventuallyEq
        hev
    rw [hd1_ev.deriv_eq, deriv_const_mul _ hdiff2]
  have hhelm := radial_helmholtz_besselK_zero hkTF hr
  rw [radialLaplacian_apply] at hhelm ⊢
  rw [hd2_at, hd1_at]
  dsimp only [uniformDiscPotentialOut]
  linear_combination c * hhelm

/-- Value continuity across the rim `r = a`: `\phi_{\mathrm{in}}(a) = \phi_{\mathrm{out}}(a)`,
proved from the modified-Bessel Wronskian `I_0(z) K_1(z) + I_1(z) K_0(z) = 1 / z`. -/
theorem uniformDiscPotential_match_val (S0 : ℝ) {a kTF : ℝ} (ha : 0 < a) (hkTF : 0 < kTF) :
    uniformDiscPotentialIn S0 a kTF a = uniformDiscPotentialOut S0 a kTF a := by
  have hz : 0 < kTF * a := mul_pos hkTF ha
  have hw := besselI_mul_besselK_add_one_add 0 hz
  norm_num at hw
  dsimp only [uniformDiscPotentialIn, uniformDiscPotentialOut]
  have h1 : kTF * a * (besselI 0 (kTF * a) * besselK 1 (kTF * a) +
      besselI 1 (kTF * a) * besselK 0 (kTF * a)) = 1 := by
    rw [hw]
    field_simp [hz.ne']
  field_simp [hkTF.ne', ha.ne']
  linear_combination -S0 * h1

/-- Radial derivative continuity across the rim `r = a`:
`\phi_{\mathrm{in}}'(a) = \phi_{\mathrm{out}}'(a)
  = -S_0 a I_1(k_{\mathrm{TF}} a) K_1(k_{\mathrm{TF}} a)`. -/
theorem uniformDiscPotential_match_deriv (S0 : ℝ) {a kTF : ℝ} (ha : 0 < a) (hkTF : 0 < kTF) :
    deriv (uniformDiscPotentialIn S0 a kTF) a =
      deriv (uniformDiscPotentialOut S0 a kTF) a := by
  have hdIn : HasDerivAt (uniformDiscPotentialIn S0 a kTF)
      (-(S0 * a * besselK 1 (kTF * a) / kTF * (kTF * besselI 1 (kTF * a)))) a := by
    have h := ((hasDerivAt_besselI_zero_mul kTF a).const_mul
      (S0 * a * besselK 1 (kTF * a) / kTF)).neg.const_add (S0 / kTF ^ 2)
    convert h using 1
    ext x; simp [uniformDiscPotentialIn, sub_eq_add_neg]
  have hdOut : HasDerivAt (uniformDiscPotentialOut S0 a kTF)
      ((S0 * a * besselI 1 (kTF * a) / kTF) * (-kTF * besselK 1 (kTF * a))) a :=
    (hasDerivAt_besselK_zero_mul hkTF ha).const_mul (S0 * a * besselI 1 (kTF * a) / kTF)
  rw [hdIn.deriv, hdOut.deriv]
  ring

/-- Exact normalized interior potential ratio:
`\phi_{\mathrm{in}}(r) / (S_0 / k_{\mathrm{TF}}^2) = 1 - z K_1(z) I_0(k_{\mathrm{TF}} r)` with
`z = k_{\mathrm{TF}} a`. -/
theorem uniformDiscPotentialIn_ratio (S0 a kTF : ℝ) (hS0 : S0 ≠ 0) (hkTF : kTF ≠ 0) (r : ℝ) :
    uniformDiscPotentialIn S0 a kTF r / (S0 / kTF ^ 2) =
      1 - (kTF * a) * besselK 1 (kTF * a) * besselI 0 (kTF * r) := by
  dsimp only [uniformDiscPotentialIn]
  field_simp [hS0, hkTF]

/-- Center evaluation of the normalized interior potential ratio:
`\phi_{\mathrm{in}}(0) / (S_0 / k_{\mathrm{TF}}^2) = 1 - z K_1(z)`. -/
theorem uniformDiscPotentialIn_ratio_zero (S0 a kTF : ℝ) (hS0 : S0 ≠ 0) (hkTF : kTF ≠ 0) :
    uniformDiscPotentialIn S0 a kTF 0 / (S0 / kTF ^ 2) =
      1 - (kTF * a) * besselK 1 (kTF * a) := by
  rw [uniformDiscPotentialIn_ratio S0 a kTF hS0 hkTF 0, mul_zero, besselI_zero]
  norm_num

private lemma besselI_zero_le_exp {x : ℝ} (hx : 0 ≤ x) : besselI 0 x ≤ exp x := by
  have hI : HasSum (fun j : ℕ ↦ (x / 2) ^ (2 * j) / ((j.factorial * j.factorial : ℕ) : ℝ))
      (besselI 0 x) := by
    simpa using hasSum_besselI_natCast 0 x
  refine le_of_tendsto' hI fun s ↦ ?_
  calc
    ∑ j ∈ s, (x / 2) ^ (2 * j) / ((j.factorial * j.factorial : ℕ) : ℝ)
      ≤ ∑ j ∈ s, x ^ (2 * j) / ((2 * j).factorial : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hchoose : (2 * j).choose j ≤ 2 ^ (2 * j) := Nat.choose_le_two_pow (2 * j) j
        have hmul := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
        rw [show 2 * j - j = j by omega] at hmul
        have hnat : (2 * j).factorial ≤ 2 ^ (2 * j) * (j.factorial * j.factorial) := by
          calc
            (2 * j).factorial = (2 * j).choose j * j.factorial * j.factorial := hmul.symm
            _ ≤ 2 ^ (2 * j) * j.factorial * j.factorial := by gcongr
            _ = 2 ^ (2 * j) * (j.factorial * j.factorial) := by ring
        have hreal : ((2 * j).factorial : ℝ) ≤
            (2 : ℝ) ^ (2 * j) * ((j.factorial * j.factorial : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          x ^ (2 * j) * ((2 * j).factorial : ℝ)
            ≤ x ^ (2 * j) * ((2 : ℝ) ^ (2 * j) * ((j.factorial * j.factorial : ℕ) : ℝ)) := by
              gcongr
          _ = x ^ (2 * j) * ((2 : ℝ) ^ (2 * j) * ((j.factorial * j.factorial : ℕ) : ℝ)) := rfl
    _ ≤ ∑ m ∈ Finset.range (2 * (s.sup id + 1)), x ^ m / (m.factorial : ℝ) := by
        have hsub : s.image (fun j ↦ 2 * j) ⊆ Finset.range (2 * (s.sup id + 1)) := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
          rw [Finset.mem_range]
          have hle : j ≤ s.sup id := Finset.le_sup (f := id) hj
          omega
        have himg : ∑ m ∈ s.image (fun j ↦ 2 * j), x ^ m / (m.factorial : ℝ) =
            ∑ j ∈ s, x ^ (2 * j) / ((2 * j).factorial : ℝ) :=
          Finset.sum_image fun _ _ _ _ h ↦ Nat.mul_left_cancel two_pos h
        rw [← himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ by positivity
    _ ≤ exp x := sum_le_exp_of_nonneg hx _

/-- Exponential boundary-layer confinement: for `z = k_{\mathrm{TF}} a > 0`
and `0 \le r`, the relative error `z K_1(z) I_0(k_{\mathrm{TF}} r)` between the exact solution and
the replacement approximation is strictly positive and bounded by
`\sqrt{2 \pi z}\, \exp(1 / (2 z)) \exp(-k_{\mathrm{TF}}(a - r))`. -/
theorem uniformDisc_boundaryLayer_bound {a kTF r : ℝ}
    (ha : 0 < a) (hkTF : 0 < kTF) (hr : 0 ≤ r) :
    0 < (kTF * a) * besselK 1 (kTF * a) * besselI 0 (kTF * r) ∧
      (kTF * a) * besselK 1 (kTF * a) * besselI 0 (kTF * r) ≤
        sqrt (2 * π * (kTF * a)) * exp (1 / (2 * (kTF * a))) * exp (-kTF * (a - r)) := by
  have hz : 0 < kTF * a := mul_pos hkTF ha
  have hkr : 0 ≤ kTF * r := mul_nonneg hkTF.le hr
  have hKpos : 0 < besselK 1 (kTF * a) := besselK_pos 1 hz
  have hIpos : 0 < besselI 0 (kTF * r) := besselI_zero_left_pos (kTF * r)
  refine ⟨by positivity, ?_⟩
  have hK := besselK_le_sqrt_two_mul_pi_div_mul_exp 1 hz
  have hI := besselI_zero_le_exp hkr
  have hstep1 : (kTF * a) * besselK 1 (kTF * a) * besselI 0 (kTF * r) ≤
      (kTF * a) * (sqrt (2 * π / (kTF * a)) * exp (-(kTF * a) + 1 ^ 2 / (2 * (kTF * a)))) *
        exp (kTF * r) := by
    gcongr
  refine hstep1.trans_eq ?_
  have hsqrt : (kTF * a) * sqrt (2 * π / (kTF * a)) = sqrt (2 * π * (kTF * a)) := by
    rw [div_eq_mul_inv, sqrt_mul (by positivity), sqrt_inv]
    have hsq : sqrt (kTF * a) * sqrt (kTF * a) = kTF * a := mul_self_sqrt hz.le
    calc
      (kTF * a) * (sqrt (2 * π) * (sqrt (kTF * a))⁻¹)
        = sqrt (2 * π) * ((sqrt (kTF * a) * sqrt (kTF * a)) * (sqrt (kTF * a))⁻¹) := by
          rw [hsq]; ring
      _ = sqrt (2 * π) * sqrt (kTF * a) := by
          rw [mul_assoc, mul_inv_cancel₀ (sqrt_ne_zero'.mpr hz), mul_one]
      _ = sqrt (2 * π * (kTF * a)) := (sqrt_mul (by positivity) _).symm
  calc
    (kTF * a) * (sqrt (2 * π / (kTF * a)) * exp (-(kTF * a) + 1 ^ 2 / (2 * (kTF * a)))) *
        exp (kTF * r)
      = ((kTF * a) * sqrt (2 * π / (kTF * a))) *
          (exp (-(kTF * a) + 1 ^ 2 / (2 * (kTF * a))) * exp (kTF * r)) := by ring
    _ = sqrt (2 * π * (kTF * a)) *
          exp (-(kTF * a) + 1 ^ 2 / (2 * (kTF * a)) + kTF * r) := by
        rw [hsqrt, ← exp_add]
    _ = sqrt (2 * π * (kTF * a)) * exp (1 / (2 * (kTF * a))) * exp (-kTF * (a - r)) := by
        symm
        rw [mul_assoc, ← exp_add]
        congr 2
        ring

/-- Exact strong-screening boundary-layer limit: for any fixed
dimensionless depth `\delta \in \mathbb{R}` inside the rim (`z - \delta = k_{\mathrm{TF}} r`),
`\lim_{z \to \infty} z K_1(z) I_0(z - \delta) = \frac{1}{2} e^{-\delta}`. -/
theorem tendsto_uniformDisc_boundaryLayer_atTop (δ : ℝ) :
    Tendsto (fun z : ℝ ↦ z * besselK 1 z * besselI 0 (z - δ))
      atTop (𝓝 ((1 / 2 : ℝ) * exp (-δ))) := by
  have hK := tendsto_sqrt_mul_exp_mul_besselK 1
  have hI_shift :
      Tendsto (fun z : ℝ ↦ sqrt (2 * π * (z - δ)) * exp (-(z - δ)) * besselI 0 (z - δ))
        atTop (𝓝 1) :=
    (tendsto_sqrt_mul_exp_neg_mul_besselI 0).comp
      (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + δ, fun z hz ↦ by linarith⟩)
  have hratio : Tendsto (fun z : ℝ ↦ sqrt (z / (z - δ))) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun z : ℝ ↦ 1 - δ / z) atTop (𝓝 1) := by
      have hid : Tendsto (fun z : ℝ ↦ z) atTop atTop := tendsto_id
      simpa using
        (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := δ)).div_atTop hid)
    have hinv : Tendsto (fun z : ℝ ↦ (1 - δ / z)⁻¹) atTop (𝓝 1) := by
      simpa using hdiv.inv₀ one_ne_zero
    have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hinv
    rw [Real.sqrt_one] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 δ)] with z hz
    have hz0 : 0 < z := lt_of_le_of_lt (le_max_left _ _) hz
    have hzδ : δ < z := lt_of_le_of_lt (le_max_right _ _) hz
    have hpos : 0 < z - δ := sub_pos.mpr hzδ
    dsimp only [Function.comp_apply]
    congr 1
    field_simp [hz0.ne', hpos.ne']
  have hprod :
      Tendsto (fun z : ℝ ↦
          ((sqrt (2 * z / π) * exp z * besselK 1 z) *
            (sqrt (2 * π * (z - δ)) * exp (-(z - δ)) * besselI 0 (z - δ)) *
            sqrt (z / (z - δ))) * ((1 / 2 : ℝ) * exp (-δ)))
        atTop (𝓝 ((1 * 1 * 1) * ((1 / 2 : ℝ) * exp (-δ)))) :=
    ((hK.mul hI_shift).mul hratio).mul_const ((1 / 2 : ℝ) * exp (-δ))
  rw [one_mul, one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 δ)] with z hz
  have hz0 : 0 < z := lt_of_le_of_lt (le_max_left _ _) hz
  have hzδ : δ < z := lt_of_le_of_lt (le_max_right _ _) hz
  have hzd : 0 < z - δ := sub_pos.mpr hzδ
  have hpi : 0 < π := Real.pi_pos
  have hexp : exp z * exp (-(z - δ)) * exp (-δ) = 1 := by
    rw [← exp_add, ← exp_add]
    have harg : z + -(z - δ) + -δ = 0 := by ring
    rw [harg, exp_zero]
  have hsq : sqrt (2 * z / π) * sqrt (2 * π * (z - δ)) * sqrt (z / (z - δ)) = 2 * z := by
    rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
    have hrad : (2 * z / π) * (2 * π * (z - δ)) * (z / (z - δ)) = (2 * z) ^ 2 := by
      field_simp [hpi.ne', hzd.ne']
    rw [hrad, sqrt_sq (by positivity)]
  calc
    (sqrt (2 * z / π) * exp z * besselK 1 z) *
          (sqrt (2 * π * (z - δ)) * exp (-(z - δ)) * besselI 0 (z - δ)) *
          sqrt (z / (z - δ)) * ((1 / 2 : ℝ) * exp (-δ))
      = (1 / 2 : ℝ) * (sqrt (2 * z / π) * sqrt (2 * π * (z - δ)) * sqrt (z / (z - δ))) *
          (exp z * exp (-(z - δ)) * exp (-δ)) * besselK 1 z * besselI 0 (z - δ) := by ring
    _ = (1 / 2 : ℝ) * (2 * z) * 1 * besselK 1 z * besselI 0 (z - δ) := by rw [hsq, hexp]
    _ = z * besselK 1 z * besselI 0 (z - δ) := by ring

/-- Exact rim half-value limit (Fig. S1(a)): in the strong-screening limit
`z = k_{\mathrm{TF}} a → ∞`, the normalized rim potential
`\phi_{\mathrm{in}}(a) / (S_0 / k_{\mathrm{TF}}^2) = 1 - z K_1(z) I_0(z)` converges to `1 / 2`
(equivalently `z K_1(z) I_0(z) → 1 / 2`). -/
theorem tendsto_uniformDisc_rim_ratio_atTop :
    Tendsto (fun z : ℝ ↦ 1 - z * besselK 1 z * besselI 0 z) atTop (𝓝 (1 / 2 : ℝ)) := by
  have h := tendsto_uniformDisc_boundaryLayer_atTop 0
  simp only [sub_zero, neg_zero, exp_zero, mul_one] at h
  have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub h
  norm_num at h1
  exact h1

/-- Complete breakdown in the weak-screening regime `z = k_{\mathrm{TF}} a \to 0^+`:
for any fixed scaled radius `\rho \in \mathbb{R}`,
`\lim_{z \to 0^+} (1 - z K_1(z) I_0(z \rho)) = 0`. -/
theorem tendsto_uniformDiscPotentialIn_ratio_nhdsGT_zero (ρ : ℝ) :
    Tendsto (fun z : ℝ ↦ 1 - z * besselK 1 z * besselI 0 (z * ρ)) (𝓝[>] 0) (𝓝 0) := by
  have hK : Tendsto (fun z : ℝ ↦ z * besselK 1 z) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_rpow_mul_besselK_nhdsGT_zero (ν := 1) zero_lt_one
  have hI : Tendsto (fun z : ℝ ↦ besselI 0 (z * ρ)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun z : ℝ ↦ besselI ((0 : ℕ) : ℝ) (z * ρ)) :=
      (continuous_besselI_natCast 0).comp (continuous_id.mul continuous_const)
    have hcw := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [besselI_zero] using hcw
  have hsub : Tendsto (fun z : ℝ ↦ (1 : ℝ) - z * besselK 1 z * besselI 0 (z * ρ))
      (𝓝[>] 0) (𝓝 ((1 : ℝ) - 1 * 1)) :=
    tendsto_const_nhds.sub (hK.mul hI)
  simpa using hsub

end Papers.arxiv_2608_00226
