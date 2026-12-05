module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang, "Liquid
   Random Feature Methods for Time-Dependent Partial Differential Equations", arXiv:2606.15571
   (v1), https://arxiv.org/abs/2606.15571v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_15571/README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.PartitionOfUnity
public import Papers.arxiv_2606_15571.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Closed-Form Derivatives and Smooth Partition of Unity (`arXiv:2606.15571v1`)

This module formalizes the scalar frozen liquid ODE characterization, analytic spatial and temporal
derivatives, canonical Euclidean gradient and Laplacian Leibniz rules, smooth compact-support
tensor-product partition of unity (PoU), patch-support exterior vanishing, and the bridge to
`AdmissibleLRFMSetting` for *Liquid Random Feature Methods for Time-Dependent Partial Differential
Equations* (`arXiv:2606.15571v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_15571.hasDerivAt_liquidFeature_time`,
  `Papers.arxiv_2606_15571.eq_liquidFeature_of_ode`,
  `Papers.arxiv_2606_15571.liquidFeature_eq_steadyState`
- `Papers.arxiv_2606_15571.partialX_liquidFeature`,
  `Papers.arxiv_2606_15571.partialXX_liquidFeature`,
  `Papers.arxiv_2606_15571.gradient_ofLp_eq_partialX`,
  `Papers.arxiv_2606_15571.laplacian_eq_sum_partialXX`
- `Papers.arxiv_2606_15571.gradient_localTrialFun`,
  `Papers.arxiv_2606_15571.laplacian_localTrialFun`,
  `Papers.arxiv_2606_15571.hasDerivAt_localTrialFun_time`
- `Papers.arxiv_2606_15571.pouBump1D`, `Papers.arxiv_2606_15571.rawPatchBump`,
  `Papers.arxiv_2606_15571.pouWeight`, `Papers.arxiv_2606_15571.pouContMap`,
  `Papers.arxiv_2606_15571.pouPartitionOfUnity`
- `Papers.arxiv_2606_15571.localTrialFun_derivs_zero_outside_closedPatchBox`,
  `Papers.arxiv_2606_15571.admissibleSettingOfSmoothPoU`

## Source correspondence

- `sections/01_introduction.tex`, `sections/03_method.tex`: `liquidFeature_zero_time`,
  `hasDerivAt_liquidFeature_time`, `eq_liquidFeature_of_ode`, `liquidFeature_eq_steadyState`,
  `liquidFeature_eq_of_rate_zero`, `tendsto_liquidFeature_atTop`, `liquidRate_mem_Icc`,
  `abs_liquidRate_le`, `expFactor_le_of_mem_Icc`, `expFactor_le_of_tau_mem_Icc`.
- `sections/03_method.tex`:
  `partialX_ridgeG_localCoord`, `partialX_ridgeH0_localCoord`, `partialXX_ridgeG_localCoord`,
  `partialXX_ridgeH0_localCoord`, `partialX_liquidRate`, `partialXX_liquidRate`,
  `partialX_liquidFeature`, `partialX_liquidFeature_localCoord`, `partialXX_liquidFeature`,
  `partialXX_liquidFeature_localCoord`, `gradient_ofLp_eq_partialX`, `laplacian_eq_sum_partialXX`,
  `partialX_localTrialFun`, `gradient_localTrialFun`, `laplacian_localTrialFun`,
  `hasDerivAt_localTrialFun_time`.
- `sections/03_method.tex`, `sections/04_theory.tex`: `pouBump1D`, `openPatchBox`,
  `closedPatchBox`, `rawPatchBump`,
  `CoversStrictly`, `pouWeight`, `pouContMap`, `pouPartitionOfUnity`,
  `localTrialFun_derivs_zero_outside_closedPatchBox`, `admissibleSettingOfSmoothPoU`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_15571

open Laplacian
open scoped BigOperators RealInnerProductSpace Topology ContDiff Gradient

variable {d : ℕ}

/-! ### 1. Scalar Frozen Liquid ODE IVP, Steady-State Form, and Window Bounds -/

section ODE

variable (θ : LiquidParam d) (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (x : EuclideanSpace ℝ (Fin d))

/-- Initial trace condition $\phi_\theta(\mathbf{x}, 0) = h^0_\theta(\mathbf{x})$. -/
@[simp, grind =] theorem liquidFeature_zero_time : liquidFeature θ ζ x 0 = ridgeH0 θ ζ x := by
  simp [liquidFeature_def, expFactor_def]

/-- $\phi_\theta(\mathbf{x}, t)$ solves $\partial_t \phi_\theta = -\alpha_\theta \phi_\theta +
g_\theta A$ for all real rates. -/
theorem hasDerivAt_liquidFeature_time (t : ℝ) : HasDerivAt (liquidFeature θ ζ x)
    (-liquidRate θ ζ x * liquidFeature θ ζ x t + ridgeG θ ζ x * θ.amp) t := by
  have hE : HasDerivAt (expFactor θ ζ x) (-liquidRate θ ζ x * expFactor θ ζ x t) t := by
    convert (show HasDerivAt (fun τ : ℝ ↦ -liquidRate θ ζ x * τ) (-liquidRate θ ζ x) t by
      simpa using (hasDerivAt_id t).const_mul (-liquidRate θ ζ x)).exp using 1
    · ext τ; exact expFactor_def θ ζ x τ
    · rw [expFactor_def]; ring
  convert (hE.const_mul (ridgeH0 θ ζ x)).add
    ((hasDerivAt_eta0_time (liquidRate θ ζ x) t).const_mul (ridgeG θ ζ x * θ.amp)) using 1
  · ext τ; exact liquidFeature_def θ ζ x τ
  · rw [liquidFeature_def, expFactor_def]
    linear_combination -(ridgeG θ ζ x * θ.amp) * mul_eta0 (liquidRate θ ζ x) t

/-- Uniqueness of the scalar frozen liquid ODE initial-value problem. -/
theorem eq_liquidFeature_of_ode {φ : ℝ → ℝ}
    (hode : ∀ t, HasDerivAt φ (-liquidRate θ ζ x * φ t + ridgeG θ ζ x * θ.amp) t)
    (h0 : φ 0 = ridgeH0 θ ζ x) : φ = liquidFeature θ ζ x := by
  let α := liquidRate θ ζ x
  let w : ℝ → ℝ := fun t ↦ Real.exp (α * t) * (φ t - liquidFeature θ ζ x t)
  have hw : ∀ t, HasDerivAt w 0 t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (α * s)) (Real.exp (α * t) * α) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul α).exp
    convert hexp.mul ((hode t).sub (hasDerivAt_liquidFeature_time θ ζ x t)) using 1
    simp only [α, Pi.sub_apply]; ring
  have hconst : ∀ t, w t = w 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hw s).differentiableAt) (fun s ↦ (hw s).deriv) t 0
  funext t; have hwt : w t = 0 := by simp [hconst t, w, h0]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hwt).resolve_left (Real.exp_pos (α * t)).ne')

/-- Steady-state form $\phi_\theta = s_\theta + (h^0_\theta - s_\theta) E_\theta$ when
$\alpha_\theta(\mathbf{x}) \neq 0$. -/
theorem liquidFeature_eq_steadyState (hα : liquidRate θ ζ x ≠ 0) (t : ℝ) : liquidFeature θ ζ x t =
    steadyResponse θ ζ x + (ridgeH0 θ ζ x - steadyResponse θ ζ x) * expFactor θ ζ x t := by
  rw [liquidFeature_def, steadyResponse_def, expFactor_def, eta0_of_ne_zero hα]; field_simp [hα]
  ring

/-- Removable limit $\phi_\theta = h^0_\theta + g_\theta A t$ at $\alpha_\theta = 0$. -/
theorem liquidFeature_eq_of_rate_zero (hα : liquidRate θ ζ x = 0) (t : ℝ) :
    liquidFeature θ ζ x t = ridgeH0 θ ζ x + ridgeG θ ζ x * θ.amp * t := by
  rw [liquidFeature_def, expFactor_def, hα]; simp

/-- Asymptotic convergence $\phi_\theta(\mathbf{x}, t) \to s_\theta(\mathbf{x})$ when
$\alpha_\theta(\mathbf{x}) > 0$. -/
theorem tendsto_liquidFeature_atTop (hα : 0 < liquidRate θ ζ x) :
    Filter.Tendsto (liquidFeature θ ζ x) Filter.atTop (nhds (steadyResponse θ ζ x)) := by
  rw [funext (liquidFeature_eq_steadyState θ ζ x hα.ne')]
  have hlin := Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hα) Filter.tendsto_id
  have hexp : Filter.Tendsto (expFactor θ ζ x) Filter.atTop (nhds 0) := by
    rw [funext (expFactor_def θ ζ x)]; exact Real.tendsto_exp_atBot.comp hlin
  simpa using tendsto_const_nhds.add (hexp.const_mul (ridgeH0 θ ζ x - steadyResponse θ ζ x))

/-- Pointwise strict unit bound $|g_\theta(\mathbf{x})| < 1$. -/
theorem abs_ridgeG_lt_one : |ridgeG θ ζ x| < 1 := by rw [ridgeG_def]; exact Real.abs_tanh_lt_one _

/-- Pointwise unit bound $|g_\theta(\mathbf{x})| \le 1$. -/
theorem abs_ridgeG_le_one : |ridgeG θ ζ x| ≤ 1 := (abs_ridgeG_lt_one θ ζ x).le

/-- Finite-window bound $|E_\theta(\mathbf{x}, t)| \le \exp(|\alpha_\theta| T_{\mathrm{win}})$ on
$[0, T_{\mathrm{win}}]$. -/
theorem expFactor_le_of_mem_Icc {Twin t : ℝ} (ht : t ∈ Set.Icc 0 Twin) :
    |expFactor θ ζ x t| ≤ Real.exp (|liquidRate θ ζ x| * Twin) := by
  rw [expFactor_def, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc -liquidRate θ ζ x * t ≤ |(-liquidRate θ ζ x) * t| := le_abs_self _
    _ = |liquidRate θ ζ x| * t := by rw [abs_mul, abs_neg, abs_of_nonneg ht.1]
    _ ≤ |liquidRate θ ζ x| * Twin := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)

end ODE

section WindowBounds

variable {θ : LiquidParam d} {tauMin tauMax : ℝ} (hmin : 0 < tauMin)
  (htau : θ.tau ∈ Set.Icc tauMin tauMax)
  (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))

include hmin htau in
/-- Uniform interval bound $\alpha_\theta \in [\tau_{\max}^{-1} - 1, \tau_{\min}^{-1} + 1]$. -/
theorem liquidRate_mem_Icc : liquidRate θ ζ x ∈ Set.Icc (tauMax⁻¹ - 1) (tauMin⁻¹ + 1) := by
  have hg := abs_le.mp (abs_ridgeG_le_one θ ζ x); rw [liquidRate_def]
  exact ⟨by linarith [inv_anti₀ (hmin.trans_le htau.1) htau.2],
    by linarith [inv_anti₀ hmin htau.1]⟩
include hmin htau in
/-- Uniform absolute rate bound $|\alpha_\theta(\mathbf{x})| \le \tau_{\min}^{-1} + 1$. -/
theorem abs_liquidRate_le : |liquidRate θ ζ x| ≤ tauMin⁻¹ + 1 := by
  have hmem := liquidRate_mem_Icc hmin htau ζ x
  have hmax : 0 ≤ tauMax⁻¹ := inv_nonneg.mpr ((hmin.trans_le htau.1).trans_le htau.2).le
  exact abs_le.mpr ⟨by linarith [hmem.1, inv_nonneg.mpr hmin.le], hmem.2⟩
include hmin htau in
/-- Uniform finite-window bound $|E_\theta(\mathbf{x}, t)| \le \exp((\tau_{\min}^{-1} + 1)
T_{\mathrm{win}})$. -/
theorem expFactor_le_of_tau_mem_Icc {Twin t : ℝ} (ht : t ∈ Set.Icc 0 Twin) :
    |expFactor θ ζ x t| ≤ Real.exp ((tauMin⁻¹ + 1) * Twin) :=
  (expFactor_le_of_mem_Icc θ ζ x ht).trans <| Real.exp_le_exp.mpr <|
    mul_le_mul_of_nonneg_right (abs_liquidRate_le hmin htau ζ x) (ht.1.trans ht.2)
end WindowBounds

/-! ### 2. Closed-Form Spatial Derivatives and Canonical Euclidean Gradient/Laplacian Rules -/

/-- One-dimensional coordinate line slice $s \mapsto f(\mathbf{x} + s \mathbf{e}_j)$. -/
noncomputable def coordSlice (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) (s : ℝ) : ℝ := f (x + s • EuclideanSpace.single j 1)
@[simp, grind =] lemma coordSlice_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ) :
    coordSlice f x j s = f (x + s • EuclideanSpace.single j 1) := rfl
@[grind =] lemma coordSlice_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : coordSlice f x j 0 = f x := by simp
/-- First spatial coordinate partial derivative $\partial_{x_j} f(\mathbf{x})$. -/
noncomputable def partialX (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := deriv (coordSlice f x j) 0
lemma partialX_def (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : partialX j f x = deriv (coordSlice f x j) 0 := rfl
/-- Second spatial coordinate partial derivative $\partial_{x_j}^2 f(\mathbf{x})$. -/
noncomputable def partialXX (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := iteratedDeriv 2 (coordSlice f x j) 0
lemma partialXX_def (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialXX j f x = iteratedDeriv 2 (coordSlice f x j) 0 := rfl
private lemma partialXX_eq_deriv_deriv (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : partialXX j f x = deriv (deriv (coordSlice f x j)) 0 := by
  rw [partialXX, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
private lemma hasDerivAt_coord_line (x v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ x + u • v) v s := by
  simpa using ((hasDerivAt_id s).smul_const v).const_add x

/-- Coordinate components of the canonical Euclidean `gradient` (`∇ f x`) agree with `partialX`. -/
theorem gradient_ofLp_eq_partialX {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (j : Fin d) :
    (∇ f x).ofLp j = partialX j f x := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e) := by simpa using hf.hasFDerivAt
  have hslice : HasDerivAt (coordSlice f x j) (fderiv ℝ f x e) 0 :=
    hf0.comp_hasDerivAt 0 (hasDerivAt_coord_line x e 0)
  rw [partialX, hslice.deriv, ← inner_gradient_left, PiLp.inner_apply]; simp [e]

/-- For any $C^2$ scalar field on `EuclideanSpace ℝ (Fin d)`, the canonical `Laplacian.laplacian`
(`Δ f x`) equals the trace $\sum_{j=1}^d \partial_{x_j}^2 f(\mathbf{x})$ of the diagonal second
partial derivatives `partialXX`. -/
theorem laplacian_eq_sum_partialXX {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = ∑ j : Fin d, partialXX j f x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hdf]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ j
  have he : e = EuclideanSpace.single j 1 := EuclideanSpace.basisFun_apply (Fin d) ℝ j
  have hline_cont : Continuous (fun s : ℝ ↦ x + s • e) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (x + s • e) := by
    have hnhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
      hf.eventually_differentiableAt (by norm_num)
    have h0 : x + (0 : ℝ) • e = x := by simp
    exact (hline_cont.continuousAt.tendsto.mono_right (by rw [h0])).eventually hnhds
  have hev_deriv : deriv (coordSlice f x j) =ᶠ[𝓝 0] fun s ↦ fderiv ℝ f (x + s • e) e := by
    filter_upwards [hev_diff] with s hs
    have hcs : coordSlice f x j = fun u ↦ f (x + u • e) := by ext u; simp [coordSlice, he]
    rw [hcs]
    exact (hs.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_coord_line x e s)).deriv
  have hd2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • e) e)
      (fderiv ℝ (fun y ↦ fderiv ℝ f y e) x e) 0 := by
    have hclm : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y e) x :=
      hdf.clm_apply (differentiableAt_const e)
    have hclm0 : HasFDerivAt (fun y ↦ fderiv ℝ f y e)
        (fderiv ℝ (fun y ↦ fderiv ℝ f y e) x) (x + (0 : ℝ) • e) := by
      simpa using hclm.hasFDerivAt
    exact hclm0.comp_hasDerivAt 0 (hasDerivAt_coord_line x e 0)
  rw [partialXX_eq_deriv_deriv, hev_deriv.deriv_eq, hd2.deriv]

private lemma coordSlice_tanh_localCoord (Pk : PatchGeom d) (v x : EuclideanSpace ℝ (Fin d))
    (b : ℝ) (j : Fin d) : coordSlice (fun y ↦ Real.tanh (⟪v, Pk.localCoord y⟫ + b)) x j =
      fun s ↦ Real.tanh ((⟪v, Pk.localCoord x⟫ + b) + (v.ofLp j / Pk.scale j) * s) := by
  ext s; simp only [coordSlice]; congr 1
  simp only [PiLp.inner_apply, PatchGeom.localCoord_ofLp, PiLp.add_apply, PiLp.smul_apply,
    PiLp.ofLp_single, Pi.single_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have hsplit : ∀ i : Fin d,
      (x.ofLp i + s * (if i = j then (1 : ℝ) else 0) - Pk.center.ofLp i) / Pk.scale i * v.ofLp i =
        (x.ofLp i - Pk.center.ofLp i) / Pk.scale i * v.ofLp i +
          if i = j then (v.ofLp j / Pk.scale j) * s else 0 := fun i ↦ by
    split_ifs with h
    · subst h; rw [show x.ofLp i + s * 1 - Pk.center.ofLp i =
        (x.ofLp i - Pk.center.ofLp i) + s by ring, add_div]; ring
    · simp
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]; ring

private lemma contDiff_ridge_slice (Pk : PatchGeom d) (v x : EuclideanSpace ℝ (Fin d))
    (b : ℝ) (j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (coordSlice (fun y ↦ Real.tanh (⟪v, Pk.localCoord y⟫ + b)) x j) := by
  rw [coordSlice_tanh_localCoord]
  exact Real.contDiff_tanh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

private lemma hasDerivAt_tanh_affine (a c s : ℝ) :
    HasDerivAt (fun u ↦ Real.tanh (a + c * u)) ((1 - Real.tanh (a + c * s) ^ 2) * c) s := by
  have ht : HasDerivAt Real.tanh (1 - Real.tanh (a + c * s) ^ 2) (a + c * s) := by
    rw [Real.one_sub_tanh_sq]; exact Real.hasDerivAt_tanh _
  simpa [Function.comp_def] using ht.comp s (((hasDerivAt_id s).const_mul c).const_add a)

private lemma partialX_tanh_localCoord (Pk : PatchGeom d) (v : EuclideanSpace ℝ (Fin d))
    (b : ℝ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialX j (fun y ↦ Real.tanh (⟪v, Pk.localCoord y⟫ + b)) x =
      (1 - Real.tanh (⟪v, Pk.localCoord x⟫ + b) ^ 2) * v.ofLp j / Pk.scale j := by
  rw [partialX, coordSlice_tanh_localCoord, (hasDerivAt_tanh_affine _ _ 0).deriv]; simp [mul_div]

private lemma partialXX_tanh_localCoord (Pk : PatchGeom d) (v : EuclideanSpace ℝ (Fin d))
    (b : ℝ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialXX j (fun y ↦ Real.tanh (⟪v, Pk.localCoord y⟫ + b)) x = -2 *
      Real.tanh (⟪v, Pk.localCoord x⟫ + b) * (1 - Real.tanh (⟪v, Pk.localCoord x⟫ + b) ^ 2) *
      (v.ofLp j / Pk.scale j) ^ 2 := by
  let a := ⟪v, Pk.localCoord x⟫ + b; let c := v.ofLp j / Pk.scale j
  have h1 := hasDerivAt_tanh_affine a c
  have h2 : HasDerivAt (fun s ↦ (1 - Real.tanh (a + c * s) ^ 2) * c) _ 0 :=
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((h1 0).pow 2)).mul_const c)
  rw [partialXX_eq_deriv_deriv, coordSlice_tanh_localCoord,
    show deriv (fun u ↦ Real.tanh (a + c * u)) = fun s ↦ (1 - Real.tanh (a + c * s) ^ 2) * c from
      funext fun s ↦ (h1 s).deriv, h2.deriv]; simp only [a, c, mul_zero, add_zero]; ring

section SpatialDeriv

variable (ψk : EuclideanSpace ℝ (Fin d) → ℝ) (Pk : PatchGeom d) (θ : LiquidParam d)
  (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (j : Fin d)
  (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)

/-- Patch coordinate first partial derivative $g_j = (1 - g^2) w_j / r_{k,j}$ of `ridgeG`. -/
theorem partialX_ridgeG_localCoord : partialX j (ridgeG θ Pk.localCoord) x =
    (1 - ridgeG θ Pk.localCoord x ^ 2) * θ.w.ofLp j / Pk.scale j := by
  simpa only [← funext (ridgeG_def θ Pk.localCoord), ← ridgeG_def] using
    partialX_tanh_localCoord Pk θ.w θ.b j x

/-- Patch coordinate first partial derivative $h_j = (1 - h^2) w^0_j / r_{k,j}$ of `ridgeH0`. -/
theorem partialX_ridgeH0_localCoord : partialX j (ridgeH0 θ Pk.localCoord) x =
    (1 - ridgeH0 θ Pk.localCoord x ^ 2) * θ.w0.ofLp j / Pk.scale j := by
  simpa only [← funext (ridgeH0_def θ Pk.localCoord), ← ridgeH0_def] using
    partialX_tanh_localCoord Pk θ.w0 θ.b0 j x

/-- Patch coordinate second partial derivative $g_{jj}$ of `ridgeG`. -/
theorem partialXX_ridgeG_localCoord : partialXX j (ridgeG θ Pk.localCoord) x = -2 *
    ridgeG θ Pk.localCoord x * (1 - ridgeG θ Pk.localCoord x ^ 2) *
    (θ.w.ofLp j / Pk.scale j) ^ 2 := by
  simpa only [← funext (ridgeG_def θ Pk.localCoord), ← ridgeG_def] using
    partialXX_tanh_localCoord Pk θ.w θ.b j x

/-- Patch coordinate second partial derivative $h_{jj}$ of `ridgeH0`. -/
theorem partialXX_ridgeH0_localCoord : partialXX j (ridgeH0 θ Pk.localCoord) x = -2 *
    ridgeH0 θ Pk.localCoord x * (1 - ridgeH0 θ Pk.localCoord x ^ 2) *
    (θ.w0.ofLp j / Pk.scale j) ^ 2 := by
  simpa only [← funext (ridgeH0_def θ Pk.localCoord), ← ridgeH0_def] using
    partialXX_tanh_localCoord Pk θ.w0 θ.b0 j x

/-- First spatial derivative identity $\alpha_j = g_j$ for any coordinate chart $\zeta$. -/
theorem partialX_liquidRate : partialX j (liquidRate θ ζ) x = partialX j (ridgeG θ ζ) x := by
  rw [partialX, partialX, show coordSlice (liquidRate θ ζ) x j =
    fun s ↦ θ.tau⁻¹ + coordSlice (ridgeG θ ζ) x j s from funext fun _ ↦ liquidRate_def θ ζ _,
    deriv_const_add]

/-- Second spatial derivative identity $\alpha_{jj} = g_{jj}$ for any coordinate chart $\zeta$. -/
theorem partialXX_liquidRate : partialXX j (liquidRate θ ζ) x = partialXX j (ridgeG θ ζ) x := by
  have hd : deriv (coordSlice (liquidRate θ ζ) x j) = deriv (coordSlice (ridgeG θ ζ) x j) := by
    rw [show coordSlice (liquidRate θ ζ) x j = fun s ↦ θ.tau⁻¹ + coordSlice (ridgeG θ ζ) x j s
      from funext fun _ ↦ liquidRate_def θ ζ _]; ext s; exact deriv_const_add _
  rw [partialXX_eq_deriv_deriv, partialXX_eq_deriv_deriv, hd]

private lemma hasDerivAt_liquidFeature_slice (s : ℝ) {g' h' : ℝ}
    (hg : HasDerivAt (coordSlice (ridgeG θ ζ) x j) g' s)
    (hh : HasDerivAt (coordSlice (ridgeH0 θ ζ) x j) h' s) :
    HasDerivAt (coordSlice (fun y ↦ liquidFeature θ ζ y t) x j)
      (h' * coordSlice (fun y ↦ expFactor θ ζ y t) x j s -
        coordSlice (ridgeH0 θ ζ) x j s * g' * t * coordSlice (fun y ↦ expFactor θ ζ y t) x j s +
        θ.amp * (g' * eta0 (coordSlice (liquidRate θ ζ) x j s) t + coordSlice (ridgeG θ ζ) x j s *
          g' * etaDeriv 1 (coordSlice (liquidRate θ ζ) x j s) t)) s := by
  have hα : HasDerivAt (coordSlice (liquidRate θ ζ) x j) g' s := by
    rw [show coordSlice (liquidRate θ ζ) x j = fun u ↦ θ.tau⁻¹ + coordSlice (ridgeG θ ζ) x j u
      from funext fun _ ↦ liquidRate_def θ ζ _]; exact hg.const_add θ.tau⁻¹
  have hE : HasDerivAt (coordSlice (fun y ↦ expFactor θ ζ y t) x j)
      (-g' * t * coordSlice (fun y ↦ expFactor θ ζ y t) x j s) s := by
    convert (hα.neg.mul_const t).exp using 1; · ext u; simp [coordSlice, expFactor_def]
    · simp only [coordSlice, expFactor_def, Pi.neg_apply]; ring
  convert (hh.mul hE).add ((hg.mul_const θ.amp).mul
    ((hasDerivAt_eta0_alpha (coordSlice (liquidRate θ ζ) x j s) t).comp s hα)) using 1
  · ext u; simp [coordSlice, liquidFeature_def]
  · simp only [Function.comp_apply]; ring

/-- Closed-form first spatial partial derivative $\partial_{x_j} \phi_\theta$. -/
theorem partialX_liquidFeature (hg : DifferentiableAt ℝ (coordSlice (ridgeG θ ζ) x j) 0)
    (hh : DifferentiableAt ℝ (coordSlice (ridgeH0 θ ζ) x j) 0) :
    partialX j (fun y ↦ liquidFeature θ ζ y t) x =
      partialX j (ridgeH0 θ ζ) x * expFactor θ ζ x t -
        ridgeH0 θ ζ x * partialX j (liquidRate θ ζ) x * t * expFactor θ ζ x t +
        θ.amp * (partialX j (ridgeG θ ζ) x * eta0 (liquidRate θ ζ x) t +
          ridgeG θ ζ x * partialX j (liquidRate θ ζ) x * etaDeriv 1 (liquidRate θ ζ x) t) := by
  rw [partialX, partialX_liquidRate]
  simpa [partialX] using
    (hasDerivAt_liquidFeature_slice θ ζ j x t 0 hg.hasDerivAt hh.hasDerivAt).deriv

/-- Unconditional first spatial partial derivative of `liquidFeature` on `Pk.localCoord`. -/
theorem partialX_liquidFeature_localCoord : partialX j (fun y ↦ liquidFeature θ Pk.localCoord y t)
    x = partialX j (ridgeH0 θ Pk.localCoord) x * expFactor θ Pk.localCoord x t -
      ridgeH0 θ Pk.localCoord x * partialX j (liquidRate θ Pk.localCoord) x * t *
        expFactor θ Pk.localCoord x t + θ.amp * (partialX j (ridgeG θ Pk.localCoord) x *
        eta0 (liquidRate θ Pk.localCoord x) t + ridgeG θ Pk.localCoord x *
        partialX j (liquidRate θ Pk.localCoord) x *
          etaDeriv 1 (liquidRate θ Pk.localCoord x) t) :=
  partialX_liquidFeature θ Pk.localCoord j x t
    (by rw [funext (ridgeG_def θ Pk.localCoord)]
        exact (contDiff_ridge_slice Pk θ.w x θ.b j).contDiffAt.differentiableAt (by simp))
    (by rw [funext (ridgeH0_def θ Pk.localCoord)]
        exact (contDiff_ridge_slice Pk θ.w0 x θ.b0 j).contDiffAt.differentiableAt (by simp))

/-- Closed-form second spatial partial derivative $\partial_{x_j}^2 \phi_\theta$. -/
theorem partialXX_liquidFeature (hg : ContDiffAt ℝ 2 (coordSlice (ridgeG θ ζ) x j) 0)
    (hh : ContDiffAt ℝ 2 (coordSlice (ridgeH0 θ ζ) x j) 0) :
    partialXX j (fun y ↦ liquidFeature θ ζ y t) x =
      partialXX j (ridgeH0 θ ζ) x * expFactor θ ζ x t -
        2 * partialX j (ridgeH0 θ ζ) x * partialX j (liquidRate θ ζ) x * t * expFactor θ ζ x t +
        ridgeH0 θ ζ x * (partialX j (liquidRate θ ζ) x ^ 2 * t ^ 2 -
          partialXX j (liquidRate θ ζ) x * t) * expFactor θ ζ x t +
        θ.amp * (partialXX j (ridgeG θ ζ) x * eta0 (liquidRate θ ζ x) t +
          2 * partialX j (ridgeG θ ζ) x * partialX j (liquidRate θ ζ) x *
            etaDeriv 1 (liquidRate θ ζ x) t + ridgeG θ ζ x * (partialXX j (liquidRate θ ζ) x *
            etaDeriv 1 (liquidRate θ ζ x) t + partialX j (liquidRate θ ζ) x ^ 2 *
            etaDeriv 2 (liquidRate θ ζ x) t)) := by
  rw [partialXX_eq_deriv_deriv, partialX_liquidRate, partialXX_liquidRate]
  let G := coordSlice (ridgeG θ ζ) x j; let H := coordSlice (ridgeH0 θ ζ) x j
  let α := coordSlice (liquidRate θ ζ) x j; let E := coordSlice (fun y ↦ expFactor θ ζ y t) x j
  have hg0 := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hh0 := (hh.differentiableAt (by norm_num)).hasDerivAt
  have hg1 := hg.differentiableAt_deriv_two.hasDerivAt
  have hh1 := hh.differentiableAt_deriv_two.hasDerivAt
  have hα0 : HasDerivAt α (deriv G 0) 0 := (show α = fun s ↦ θ.tau⁻¹ + G s from
    funext fun _ ↦ liquidRate_def θ ζ _) ▸ hg0.const_add θ.tau⁻¹
  have hE0 : HasDerivAt E (-deriv G 0 * t * E 0) 0 := by
    convert (hα0.neg.mul_const t).exp using 1; · ext s; simp [E, α, coordSlice, expFactor_def]
    · simp only [E, α, coordSlice, expFactor_def, Pi.neg_apply]; ring
  have hRHS := ((hh1.mul hE0).sub (((hh0.mul hg1).mul_const t).mul hE0)).add
    (((hg1.mul ((hasDerivAt_eta0_alpha (α 0) t).comp 0 hα0)).add
      ((hg0.mul hg1).mul ((hasDerivAt_etaDeriv_alpha 1 (α 0) t).comp 0 hα0))).const_mul θ.amp)
  have hev : deriv (coordSlice (fun y ↦ liquidFeature θ ζ y t) x j) =ᶠ[𝓝 0]
      (deriv H * E - (fun s ↦ (H * deriv G) s * t) * E) + fun s ↦ θ.amp *
        ((deriv G * ((fun a ↦ eta0 a t) ∘ α)) + G * deriv G * ((fun a ↦ etaDeriv 1 a t) ∘ α)) s :=
    by filter_upwards [hg.eventually_differentiableAt (by norm_num),
      hh.eventually_differentiableAt (by norm_num)] with s hgs hhs
       exact (hasDerivAt_liquidFeature_slice θ ζ j x t s hgs.hasDerivAt hhs.hasDerivAt).deriv
  rw [hev.deriv_eq, hRHS.deriv]
  simp only [G, α, E, Pi.mul_apply, Function.comp_apply, coordSlice_zero, partialX,
    partialXX_eq_deriv_deriv]; ring

/-- Unconditional second spatial partial derivative of `liquidFeature` on `Pk.localCoord`. -/
theorem partialXX_liquidFeature_localCoord :
    partialXX j (fun y ↦ liquidFeature θ Pk.localCoord y t) x =
      partialXX j (ridgeH0 θ Pk.localCoord) x * expFactor θ Pk.localCoord x t -
        2 * partialX j (ridgeH0 θ Pk.localCoord) x * partialX j (liquidRate θ Pk.localCoord) x *
          t * expFactor θ Pk.localCoord x t + ridgeH0 θ Pk.localCoord x *
          (partialX j (liquidRate θ Pk.localCoord) x ^ 2 * t ^ 2 -
            partialXX j (liquidRate θ Pk.localCoord) x * t) * expFactor θ Pk.localCoord x t +
        θ.amp * (partialXX j (ridgeG θ Pk.localCoord) x * eta0 (liquidRate θ Pk.localCoord x) t +
          2 * partialX j (ridgeG θ Pk.localCoord) x * partialX j (liquidRate θ Pk.localCoord) x *
            etaDeriv 1 (liquidRate θ Pk.localCoord x) t + ridgeG θ Pk.localCoord x *
              (partialXX j (liquidRate θ Pk.localCoord) x *
                etaDeriv 1 (liquidRate θ Pk.localCoord x) t +
              partialX j (liquidRate θ Pk.localCoord) x ^ 2 *
                etaDeriv 2 (liquidRate θ Pk.localCoord x) t)) :=
  partialXX_liquidFeature θ Pk.localCoord j x t
    (by rw [funext (ridgeG_def θ Pk.localCoord)]
        exact (contDiff_ridge_slice Pk θ.w x θ.b j).contDiffAt.of_le (by simp))
    (by rw [funext (ridgeH0_def θ Pk.localCoord)]
        exact (contDiff_ridge_slice Pk θ.w0 x θ.b0 j).contDiffAt.of_le (by simp))

private lemma contDiff_etaDeriv_alpha (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun a ↦ etaDeriv m a t) := by
  refine contDiff_infty.mpr fun k ↦ ?_
  induction k generalizing m with
  | zero => exact contDiff_zero.mpr ((continuous_etaDeriv m).comp (.prodMk continuous_id
      continuous_const))
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun a ↦ (hasDerivAt_etaDeriv_alpha m a t).differentiableAt, by simp,
      by rw [funext fun a ↦ (hasDerivAt_etaDeriv_alpha m a t).deriv]; exact ih (m + 1)⟩

private lemma contDiff_localCoord_map : ContDiff ℝ (⊤ : ℕ∞) Pk.localCoord := by
  rw [funext Pk.localCoord_def]
  let hcle : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  refine hcle.symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i) :=
    ((ContinuousLinearMap.proj (R := ℝ) i).comp hcle.toContinuousLinearMap).contDiff
  exact (hproj.sub contDiff_const).div_const (Pk.scale i)

/-- Spatial $C^\infty$ smoothness of `y ↦ liquidFeature θ Pk.localCoord y t` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_liquidFeature_localCoord :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ liquidFeature θ Pk.localCoord y t) := by
  have hcoord := contDiff_localCoord_map Pk
  have hg : ContDiff ℝ (⊤ : ℕ∞) (ridgeG θ Pk.localCoord) := by
    rw [funext (ridgeG_def θ Pk.localCoord)]
    exact Real.contDiff_tanh.comp ((ContDiff.inner ℝ contDiff_const hcoord).add contDiff_const)
  have hh : ContDiff ℝ (⊤ : ℕ∞) (ridgeH0 θ Pk.localCoord) := by
    rw [funext (ridgeH0_def θ Pk.localCoord)]
    exact Real.contDiff_tanh.comp ((ContDiff.inner ℝ contDiff_const hcoord).add contDiff_const)
  have hα : ContDiff ℝ (⊤ : ℕ∞) (liquidRate θ Pk.localCoord) := by
    rw [funext (liquidRate_def θ Pk.localCoord)]; exact contDiff_const.add hg
  have hE : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ expFactor θ Pk.localCoord y t) := by
    rw [funext fun y ↦ expFactor_def θ Pk.localCoord y t]
    exact Real.contDiff_exp.comp (hα.neg.mul contDiff_const)
  have heta : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ eta0 (liquidRate θ Pk.localCoord y) t) := by
    simpa [Function.comp_def] using (contDiff_etaDeriv_alpha t 0).comp hα
  rw [funext fun y ↦ liquidFeature_def θ Pk.localCoord y t]
  exact (hh.mul hE).add ((hg.mul contDiff_const).mul heta)

private lemma contDiff_liquidFeature_localCoord_slice :
    ContDiff ℝ (⊤ : ℕ∞) (coordSlice (fun y ↦ liquidFeature θ Pk.localCoord y t) x j) := by
  refine (contDiff_liquidFeature_localCoord Pk θ t).comp ?_
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

/-- First-order coordinate partial Leibniz rule for `localTrialFun ψk Pk θ`. -/
theorem partialX_localTrialFun (hψ : DifferentiableAt ℝ (coordSlice ψk x j) 0) :
    partialX j (fun y ↦ localTrialFun ψk Pk θ y t) x = partialX j ψk x *
      liquidFeature θ Pk.localCoord x t + ψk x * partialX j
        (fun y ↦ liquidFeature θ Pk.localCoord y t) x := by
  have hφ : DifferentiableAt ℝ (coordSlice (fun y ↦ liquidFeature θ Pk.localCoord y t) x j) 0 :=
    (contDiff_liquidFeature_localCoord_slice Pk θ j x t).contDiffAt.differentiableAt (by simp)
  rw [partialX, show coordSlice (fun y ↦ localTrialFun ψk Pk θ y t) x j =
    coordSlice ψk x j * coordSlice (fun y ↦ liquidFeature θ Pk.localCoord y t) x j from
    funext fun _ ↦ localTrialFun_def ψk Pk θ _ t, (hψ.hasDerivAt.mul hφ.hasDerivAt).deriv]
  simp [partialX]

/-- Canonical Euclidean `gradient` Leibniz rule
$\nabla_{\mathbf{x}}(\psi_k \phi_{i,k}) = \phi_{i,k} \nabla_{\mathbf{x}} \psi_k +
\psi_k \nabla_{\mathbf{x}} \phi_{i,k}$ for `localTrialFun`. -/
theorem gradient_localTrialFun (hψ : DifferentiableAt ℝ ψk x) :
    ∇ (fun y ↦ localTrialFun ψk Pk θ y t) x =
      liquidFeature θ Pk.localCoord x t • ∇ ψk x +
        ψk x • ∇ (fun y ↦ liquidFeature θ Pk.localCoord y t) x := by
  have hφ : DifferentiableAt ℝ (fun y ↦ liquidFeature θ Pk.localCoord y t) x :=
    (contDiff_liquidFeature_localCoord Pk θ t).contDiffAt.differentiableAt (by simp)
  have hmul : DifferentiableAt ℝ (fun y ↦ localTrialFun ψk Pk θ y t) x := by
    rw [funext fun y ↦ localTrialFun_def ψk Pk θ y t]; exact hψ.mul hφ
  ext i
  have hψ_slice : DifferentiableAt ℝ (coordSlice ψk x i) 0 := by
    have hψ0 : HasFDerivAt ψk (fderiv ℝ ψk x)
        (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
      simpa using hψ.hasFDerivAt
    exact (hψ0.comp_hasDerivAt 0
      (hasDerivAt_coord_line x (EuclideanSpace.single i 1) 0)).differentiableAt
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradient_ofLp_eq_partialX hmul i,
    gradient_ofLp_eq_partialX hψ i, gradient_ofLp_eq_partialX hφ i,
    partialX_localTrialFun ψk Pk θ i x t hψ_slice]
  ring

/-- Canonical Euclidean `Laplacian` Leibniz rule
$\Delta_{\mathbf{x}}(\psi_k \phi_{i,k}) = (\Delta_{\mathbf{x}} \psi_k) \phi_{i,k} +
2 \langle \nabla_{\mathbf{x}} \psi_k, \nabla_{\mathbf{x}} \phi_{i,k} \rangle +
\psi_k \Delta_{\mathbf{x}} \phi_{i,k}$ for `localTrialFun`. -/
theorem laplacian_localTrialFun (hψ : ContDiffAt ℝ 2 ψk x) :
    Δ (fun y ↦ localTrialFun ψk Pk θ y t) x =
      Δ ψk x * liquidFeature θ Pk.localCoord x t +
        2 * ⟪∇ ψk x, ∇ (fun y ↦ liquidFeature θ Pk.localCoord y t) x⟫ +
        ψk x * Δ (fun y ↦ liquidFeature θ Pk.localCoord y t) x := by
  have hφ : ContDiffAt ℝ 2 (fun y ↦ liquidFeature θ Pk.localCoord y t) x :=
    (contDiff_liquidFeature_localCoord Pk θ t).contDiffAt.of_le (by simp)
  rw [funext fun y ↦ localTrialFun_def ψk Pk θ y t, hψ.laplacian_fun_mul hφ]
  ring

/-- Temporal differentiation commutes with multiplication by the spatial PoU weight $\psi_k$. -/
theorem hasDerivAt_localTrialFun_time : HasDerivAt (localTrialFun ψk Pk θ x)
    (ψk x * (-liquidRate θ Pk.localCoord x * liquidFeature θ Pk.localCoord x t +
      ridgeG θ Pk.localCoord x * θ.amp)) t := by
  rw [funext (localTrialFun_def ψk Pk θ x)]
  exact (hasDerivAt_liquidFeature_time θ Pk.localCoord x t).const_mul (ψk x)

end SpatialDeriv

/-! ### 3. Smooth Compact-Support Partition of Unity and Admissible Setting Bridge -/

/-- One-dimensional $C^\infty$ compact-support bump $b(r) = \exp(-1 / (1 - r^2))$ on $(-1, 1)$. -/
noncomputable def pouBump1D (r : ℝ) : ℝ := expNegInvGlue (1 - r ^ 2)

/-- Explicit exponential formula $b(r) = \exp(-1 / (1 - r^2))$ inside $(-1, 1)$. -/
theorem pouBump1D_of_abs_lt_one {r : ℝ} (hr : |r| < 1) :
    pouBump1D r = Real.exp (-1 / (1 - r ^ 2)) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hr
  simp only [pouBump1D, expNegInvGlue, not_le.mpr (show 0 < 1 - r ^ 2 by nlinarith), ↓reduceIte]
  congr 1; ring

/-- `pouBump1D` vanishes identically outside $(-1, 1)$. -/
theorem pouBump1D_of_one_le_abs {r : ℝ} (hr : 1 ≤ |r|) : pouBump1D r = 0 := by
  rcases le_abs.mp hr with h | h <;> exact expNegInvGlue.zero_of_nonpos (by nlinarith)

/-- Nonnegativity of `pouBump1D`. -/
theorem pouBump1D_nonneg (r : ℝ) : 0 ≤ pouBump1D r := expNegInvGlue.nonneg (1 - r ^ 2)

/-- Strict positivity characterization `0 < pouBump1D r ↔ |r| < 1`. -/
theorem pouBump1D_pos_iff {r : ℝ} : 0 < pouBump1D r ↔ |r| < 1 :=
  ⟨fun h ↦ by by_contra hge; exact h.ne' (pouBump1D_of_one_le_abs (not_lt.mp hge)),
    fun hr ↦ by obtain ⟨_, _⟩ := abs_lt.mp hr; exact expNegInvGlue.pos_of_pos (by nlinarith)⟩

/-- Global $C^\infty$ smoothness of `pouBump1D` across $|r| = 1$. -/
theorem contDiff_pouBump1D : ContDiff ℝ (⊤ : ℕ∞) pouBump1D :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

/-- Open tensor-product patch box $\Omega_k = \{\mathbf{x} : \forall j, |z_{k,j}| < 1\}$. -/
def openPatchBox (Pk : PatchGeom d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, |(Pk.localCoord x).ofLp j| < 1}

@[simp, grind =] lemma mem_openPatchBox_iff {Pk : PatchGeom d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openPatchBox Pk ↔ ∀ j : Fin d, |(Pk.localCoord x).ofLp j| < 1 := Iff.rfl

/-- Closed tensor-product patch box $\{\mathbf{x} : \forall j, |z_{k,j}| \le 1\}$. -/
def closedPatchBox (Pk : PatchGeom d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, |(Pk.localCoord x).ofLp j| ≤ 1}

@[simp, grind =] lemma mem_closedPatchBox_iff {Pk : PatchGeom d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedPatchBox Pk ↔ ∀ j : Fin d, |(Pk.localCoord x).ofLp j| ≤ 1 := Iff.rfl

private lemma openPatchBox_subset_closedPatchBox (Pk : PatchGeom d) :
    openPatchBox Pk ⊆ closedPatchBox Pk := fun _ hx j ↦ (hx j).le

private lemma isClosed_closedPatchBox (Pk : PatchGeom d) : IsClosed (closedPatchBox Pk) := by
  rw [show closedPatchBox Pk = ⋂ j : Fin d, {x | |(Pk.localCoord x).ofLp j| ≤ 1} by ext; simp]
  exact isClosed_iInter fun j ↦ isClosed_le (continuous_abs.comp (((continuous_apply j).comp
    (PiLp.continuous_ofLp 2 _)).comp Pk.continuous_localCoord)) continuous_const

/-- Unnormalized tensor-product patch bump $\tilde{\psi}_k(\mathbf{x}) = \prod_j b(z_{k,j})$. -/
noncomputable def rawPatchBump (Pk : PatchGeom d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, pouBump1D ((Pk.localCoord x).ofLp j)

/-- Global $C^\infty$ smoothness of `rawPatchBump Pk`. -/
theorem contDiff_rawPatchBump (Pk : PatchGeom d) : ContDiff ℝ (⊤ : ℕ∞) (rawPatchBump Pk) := by
  refine contDiff_prod fun j _ ↦ contDiff_pouBump1D.comp ?_
  have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp j) :=
    ((ContinuousLinearMap.proj (R := ℝ) j).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap).contDiff
  simpa only [PatchGeom.localCoord_ofLp] using (hproj.sub contDiff_const).div_const (Pk.scale j)

/-- Nonnegativity of `rawPatchBump Pk`. -/
theorem rawPatchBump_nonneg (Pk : PatchGeom d) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rawPatchBump Pk x := Finset.prod_nonneg fun _ _ ↦ pouBump1D_nonneg _

/-- Strict positivity characterization `0 < rawPatchBump Pk x ↔ x ∈ openPatchBox Pk`. -/
theorem rawPatchBump_pos_iff {Pk : PatchGeom d} {x : EuclideanSpace ℝ (Fin d)} :
    0 < rawPatchBump Pk x ↔ x ∈ openPatchBox Pk := by
  rw [rawPatchBump, mem_openPatchBox_iff]
  exact ⟨fun h j ↦ pouBump1D_pos_iff.mp (lt_of_le_of_ne (pouBump1D_nonneg _)
    ((Finset.prod_ne_zero_iff.mp h.ne') j (Finset.mem_univ j)).symm),
    fun hx ↦ Finset.prod_pos fun j _ ↦ pouBump1D_pos_iff.mpr (hx j)⟩

/-- Exact support identity $\mathrm{supp}\,\tilde{\psi}_k = \Omega_k$. -/
theorem support_rawPatchBump (Pk : PatchGeom d) :
    Function.support (rawPatchBump Pk) = openPatchBox Pk := by
  ext x; rw [Function.mem_support, ← rawPatchBump_pos_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne (rawPatchBump_nonneg Pk x) h.symm, ne_of_gt⟩

/-- Topological support containment $\mathrm{tsupp}\,\tilde{\psi}_k \subseteq
\mathrm{closedPatchBox}(P_k)$. -/
theorem tsupport_rawPatchBump_subset (Pk : PatchGeom d) :
    tsupport (rawPatchBump Pk) ⊆ closedPatchBox Pk := by
  rw [tsupport, support_rawPatchBump]
  exact closure_minimal (openPatchBox_subset_closedPatchBox Pk) (isClosed_closedPatchBox Pk)

/-- Compactness of `closedPatchBox Pk` whenever `Pk` has nonsingular diagonal scales. -/
theorem isCompact_closedPatchBox {Pk : PatchGeom d} (hPk : Pk.IsNonsingular) :
    IsCompact (closedPatchBox Pk) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      (Real.sqrt (∑ j : Fin d, (|Pk.center.ofLp j| + |Pk.scale j|) ^ 2))).of_isClosed_subset
    (isClosed_closedPatchBox Pk) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x)]
  refine Real.sqrt_le_sqrt (EuclideanSpace.norm_sq_eq x ▸ Finset.sum_le_sum fun j _ ↦ ?_)
  have hj : |x.ofLp j - Pk.center.ofLp j| / |Pk.scale j| ≤ 1 := by
    simpa only [PatchGeom.localCoord_ofLp, abs_div] using hx j
  rw [Real.norm_eq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  linarith [(div_le_one₀ (abs_pos.mpr (hPk j))).mp hj,
    abs_sub_abs_le_abs_sub (x.ofLp j) (Pk.center.ofLp j)]

/-- Strict patch-cover condition: every point of $S$ lies inside some `openPatchBox (P k)`. -/
def CoversStrictly {K : ℕ} (P : Fin K → PatchGeom d)
    (S : Set (EuclideanSpace ℝ (Fin d))) : Prop := ∀ x ∈ S, ∃ k : Fin K, x ∈ openPatchBox (P k)

/-- Normalized PoU weight $\psi_k = \tilde{\psi}_k / \sum_\ell \tilde{\psi}_\ell$. -/
noncomputable def pouWeight {K : ℕ} (P : Fin K → PatchGeom d) (k : Fin K)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := rawPatchBump (P k) x / ∑ l : Fin K, rawPatchBump (P l) x

section PoU
variable {K : ℕ} (P : Fin K → PatchGeom d) (Ω : Set (EuclideanSpace ℝ (Fin d)))

/-- Strict positivity of the PoU denominator $\sum_\ell \tilde{\psi}_\ell(\mathbf{x})$ on $S$. -/
theorem sum_rawPatchBump_pos {P : Fin K → PatchGeom d} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hcov : CoversStrictly P S) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) :
    0 < ∑ l : Fin K, rawPatchBump (P l) x :=
  let ⟨l, hl⟩ := hcov x hx
  Finset.sum_pos' (fun m _ ↦ rawPatchBump_nonneg (P m) x)
    ⟨l, Finset.mem_univ l, rawPatchBump_pos_iff.mpr hl⟩

/-- Pointwise nonnegativity of `pouWeight P k`. -/
theorem pouWeight_nonneg (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ pouWeight P k x :=
  div_nonneg (rawPatchBump_nonneg (P k) x)
    (Finset.sum_nonneg fun l _ ↦ rawPatchBump_nonneg (P l) x)
/-- Partition-of-unity normalization $\sum_{k=1}^K \psi_k(\mathbf{x}) = 1$ on $S$. -/
theorem sum_pouWeight_eq_one {P : Fin K → PatchGeom d} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hcov : CoversStrictly P S) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) :
    ∑ l : Fin K, pouWeight P l x = 1 := by
  simp only [pouWeight, ← Finset.sum_div]; exact div_self (sum_rawPatchBump_pos hcov hx).ne'
/-- `pouWeight P k` vanishes outside its open patch box `openPatchBox (P k)`. -/
theorem pouWeight_eq_zero_of_notMem_openPatchBox (k : Fin K) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ openPatchBox (P k)) : pouWeight P k x = 0 := by
  have hzero : rawPatchBump (P k) x = 0 := by
    by_contra hne; exact hx (support_rawPatchBump (P k) ▸ hne)
  simp [pouWeight, hzero]

/-- Outside the closed patch box `closedPatchBox (P k)`, the localized trial function
`localTrialFun (pouWeight P k) (P k) θ` and its temporal derivative, spatial gradient `∇`, and
spatial Laplacian `Δ` vanish identically (patch-index block sparsity). -/
theorem localTrialFun_derivs_zero_outside_closedPatchBox (k : Fin K) (θ : LiquidParam d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ closedPatchBox (P k)) (t : ℝ) :
    localTrialFun (pouWeight P k) (P k) θ x t = 0 ∧
      deriv (localTrialFun (pouWeight P k) (P k) θ x) t = 0 ∧
      ∇ (fun y ↦ localTrialFun (pouWeight P k) (P k) θ y t) x = 0 ∧
      Δ (fun y ↦ localTrialFun (pouWeight P k) (P k) θ y t) x = 0 := by
  have hzero_pt : ∀ y ∉ closedPatchBox (P k), ∀ s : ℝ,
      localTrialFun (pouWeight P k) (P k) θ y s = 0 := fun y hy s ↦ by
    rw [localTrialFun_def, pouWeight_eq_zero_of_notMem_openPatchBox P k
      (fun ho ↦ hy (openPatchBox_subset_closedPatchBox (P k) ho)), zero_mul]
  have hev : (fun y ↦ localTrialFun (pouWeight P k) (P k) θ y t) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isClosed_closedPatchBox (P k)).isOpen_compl.mem_nhds hx] with y hy
    exact hzero_pt y hy t
  refine ⟨hzero_pt x hx t, ?_, ?_, ?_⟩
  · rw [funext fun s ↦ hzero_pt x hx s]; exact deriv_const t 0
  · rw [hev.gradient_eq, gradient_fun_const]
  · rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds,
      InnerProductSpace.laplacian_const]; rfl

/-- Smoothness ($C^\infty$) of `pouWeight P k` on $\bigcup_\ell \Omega_\ell$. -/
theorem contDiffOn_pouWeight (k : Fin K) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pouWeight P k) (⋃ l : Fin K, openPatchBox (P l)) := by
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑ l : Fin K, rawPatchBump (P l) x) := by
    simpa only [Finset.sum_apply] using
      ContDiff.sum fun l (_ : l ∈ Finset.univ) ↦ contDiff_rawPatchBump (P l)
  exact (contDiff_rawPatchBump (P k)).contDiffOn.div hden.contDiffOn fun x hx ↦
    let ⟨l, hl⟩ := Set.mem_iUnion.mp hx
    (Finset.sum_pos' (fun m _ ↦ rawPatchBump_nonneg (P m) x)
      ⟨l, Finset.mem_univ l, rawPatchBump_pos_iff.mpr hl⟩).ne'

/-- Continuous restriction of the $k$-th normalized PoU weight to $\overline{\Omega}$. -/
noncomputable def pouContMap (hcov : CoversStrictly P (closure Ω)) (k : Fin K) :
    C(closure Ω, ℝ) :=
  ⟨fun x ↦ pouWeight P k x.1, continuousOn_iff_continuous_domRestrict.mp
    ((contDiffOn_pouWeight P k).mono fun x hx ↦ Set.mem_iUnion.mpr (hcov x hx)).continuousOn⟩
@[simp, grind =] lemma pouContMap_apply (hcov : CoversStrictly P (closure Ω)) (k : Fin K)
    (x : closure Ω) : pouContMap P Ω hcov k x = pouWeight P k x.1 := rfl
/-- Canonical `PartitionOfUnity (Fin K) (closure Ω)` induced by a strict patch cover `P`. -/
noncomputable def pouPartitionOfUnity (hcov : CoversStrictly P (closure Ω)) :
    PartitionOfUnity (Fin K) (closure Ω) where
  toFun := pouContMap P Ω hcov
  locallyFinite' := locallyFinite_of_finite _
  nonneg' l x := pouWeight_nonneg P l x.1
  sum_eq_one' x _ := by rw [finsum_eq_sum_of_fintype]; exact sum_pouWeight_eq_one hcov x.2
  sum_le_one' x := by rw [finsum_eq_sum_of_fintype]; exact (sum_pouWeight_eq_one hcov x.2).le
@[simp, grind =] lemma pouPartitionOfUnity_apply (hcov : CoversStrictly P (closure Ω)) (k : Fin K)
    (x : closure Ω) : pouPartitionOfUnity P Ω hcov k x = pouWeight P k x.1 := rfl

/-- Compactness of each patch topological support `tsupport (pouContMap P Ω hcov k)` on
$\overline{\Omega}$ whenever `(P k).IsNonsingular`. -/
theorem isCompact_tsupport_pouContMap (hcov : CoversStrictly P (closure Ω)) (k : Fin K)
    (hPk : (P k).IsNonsingular) : IsCompact (tsupport (pouContMap P Ω hcov k)) := by
  have hsub : tsupport (pouContMap P Ω hcov k) ⊆
      (Subtype.val : closure Ω → EuclideanSpace ℝ (Fin d)) ⁻¹' closedPatchBox (P k) := by
    refine closure_minimal (fun x hx ↦ ?_)
      ((isClosed_closedPatchBox (P k)).preimage continuous_subtype_val)
    by_contra hnot
    exact hx (pouWeight_eq_zero_of_notMem_openPatchBox P k
      (fun ho ↦ hnot (openPatchBox_subset_closedPatchBox (P k) ho)))
  have hpre : IsCompact
      ((Subtype.val : closure Ω → EuclideanSpace ℝ (Fin d)) ⁻¹' closedPatchBox (P k)) :=
    isClosed_closure.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedPatchBox hPk)
  exact hpre.of_isClosed_subset (isClosed_tsupport _) hsub

/-- Canonical bridge packaging the smooth `expNegInvGlue` tensor-product partition of unity
`pouContMap P Ω hcov` and admissible parameter sets into `AdmissibleLRFMSetting`. -/
noncomputable def admissibleSettingOfSmoothPoU (hcov : CoversStrictly P (closure Ω))
    (hP : ∀ k : Fin K, (P k).IsNonsingular)
    (zGlob : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {tauMin tauMax : ℝ} (amp0 : ℝ) (hmin : 0 < tauMin) (hlt : tauMin < tauMax)
    (Θloc : Fin K → Set (LiquidParam d)) (Θglob : Set (LiquidParam d))
    (hslice_loc : ∀ k, separableSlice d tauMin tauMax amp0 ⊆ closure (Θloc k))
    (hslice_glob : separableSlice d tauMin tauMax amp0 ⊆ closure Θglob) :
    AdmissibleLRFMSetting d K Ω where
  pou := pouContMap P Ω hcov
  pou_nonneg k x := pouWeight_nonneg P k x.1
  pou_sum_one x := sum_pouWeight_eq_one hcov x.2
  isCompact_tsupport k := isCompact_tsupport_pouContMap P Ω hcov k (hP k)
  patch := P
  patch_nonsingular := hP
  zGlob := zGlob
  tauMin := tauMin
  tauMax := tauMax
  amp0 := amp0
  tauMin_pos := hmin
  tauMin_lt_tauMax := hlt
  thetaLoc := Θloc
  thetaGlob := Θglob
  slice_subset_closure_loc := hslice_loc
  slice_subset_closure_glob := hslice_glob

end PoU

end Papers.arxiv_2606_15571
