module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shauvik Biswas, "Can wormholes have
   vanishing Love numbers?", arXiv:2605.03025 (v2), https://arxiv.org/abs/2605.03025v2, DOI:
   https://doi.org/10.1103/z8hm-fvx3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import Papers.arxiv_2605_03025.DadhichWormhole
public import Papers.arxiv_2605_03025.FluidMasterEquations
public import Papers.arxiv_2605_03025.NearThroatAsymptotics
public import Papers.arxiv_2605_03025.PerturbativeLove
public import Papers.arxiv_2605_03025.SpacetimeGeometry
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_03025.WormholeCurvature
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Damour–Solodukhin Wormhole Metric, Perturbative Master Equation, and Exact `O(δ²)` Analysis

Formalizes Section 6 (`\label{sec-6}`, `main.tex:335–365`) of Shauvik Biswas, *"Can wormholes
have vanishing Love numbers?"*, `arXiv:2605.03025v2`:

- Damour–Solodukhin metric (`\label{DS-wormhole}`, `main.tex:337–340`): Lorentzian `(3, 1)`
  signature, traversability/asymptotic-flatness `IsWormholeSpacetime` for `δ² > 0`, and
  horizon-formation obstructions at `δ² = 0`.
- Exact anisotropic fluid stress-energy (`\label{DS-EM}`, `main.tex:342–345`), Einstein tensor
  identity, covariant conservation `∇_μ T^μ_r = 0`, `O(δ⁴)` remainder bounds relative to
  `dsPrApprox` and `dsPtApprox`, NEC/WEC violations, and joint non-vacuity witness at
  `M₂ = 1, δ² = 1/2`.
- Linearized Case 2 static master equation (`masterFluidLHS2`) bridge yielding the true `O(δ²)`
  source `sourceSD` (`-A M₂ / (1 - 2M₂/r)` on `h00Mode A M₂`), comparison with the paper's
  equation `O[h₀₁] = A M₂` (`h01DSPaper`, `h0TotalDSPaper`), and exact unapproximated variation
  of parameters (`exactSolutionDS`) showing throat blow-up and an un-cancellable `(ln x)/x²` tail.

## Source correspondence

`main.tex` (`arXiv:2605.03025v2`), Section 6 (`\label{sec-6}`,
`main.tex:335–365`),
`\label{h0-down-total-ds}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_03025

open Asymptotics Bundle CovariantDerivative Filter MeasureTheory Module Set TopologicalSpace
open TauCeti.Manifold
open scoped ContDiff Manifold Topology

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

/-! ### 1. Damour–Solodukhin Metric and Geometry (`\label{DS-wormhole}`, `main.tex:337–340`) -/

/-- Rescaled mass parameter `M₁ = M₂ / (1 + δ²)` of the Damour–Solodukhin wormhole
(`main.tex:340`). -/
def dsM1 (M2 d2 : ℝ) : ℝ := M2 / (1 + d2)

theorem dsM1_def (M2 d2 : ℝ) : dsM1 M2 d2 = M2 / (1 + d2) := by rfl

/-- Temporal metric function `f(r) = 1 - 2 M₁ / r` of the Damour–Solodukhin wormhole
(`\label{DS-wormhole}`, `main.tex:337–340`). -/
def dsF (M2 d2 r : ℝ) : ℝ := 1 - 2 * dsM1 M2 d2 / r

theorem dsF_def (M2 d2 r : ℝ) : dsF M2 d2 r = 1 - 2 * dsM1 M2 d2 / r := by rfl

/-- Redshift function `Φ(r) = (1 / 2) log (1 - 2 M₁ / r)` of the Damour–Solodukhin wormhole. -/
def dsPhi (M2 d2 r : ℝ) : ℝ := (1 / 2) * Real.log (dsF M2 d2 r)

theorem dsPhi_def (M2 d2 r : ℝ) : dsPhi M2 d2 r = (1 / 2) * Real.log (dsF M2 d2 r) := by rfl

theorem dsF_pos {M2 d2 r : ℝ} (hM2 : 0 < M2) (hd2 : 0 ≤ d2) (hr : 2 * M2 < r) :
    0 < dsF M2 d2 r := by
  have hm1_le : dsM1 M2 d2 ≤ M2 := by rw [dsM1_def, div_le_iff₀ (by linarith)]; nlinarith
  rw [dsF_def, sub_pos, div_lt_one (by linarith)]; linarith

theorem dsF_pos_of_pos_d2 {M2 d2 r : ℝ} (hM2 : 0 < M2) (hd2 : 0 < d2) (hr : 2 * M2 ≤ r) :
    0 < dsF M2 d2 r := by
  have hm1_lt : dsM1 M2 d2 < M2 := by rw [dsM1_def, div_lt_iff₀ (by linarith)]; nlinarith
  rw [dsF_def, sub_pos, div_lt_one (by linarith)]; linarith

theorem exp_two_mul_dsPhi {M2 d2 r : ℝ} (hf : 0 < dsF M2 d2 r) :
    Real.exp (2 * dsPhi M2 d2 r) = dsF M2 d2 r := by
  rw [dsPhi_def, show 2 * ((1 / 2) * Real.log (dsF M2 d2 r)) = Real.log (dsF M2 d2 r) by ring,
    Real.exp_log hf]

lemma contDiffAt_dsF {M2 d2 r : ℝ} (hr : r ≠ 0) : ContDiffAt ℝ ∞ (dsF M2 d2) r := by
  rw [show dsF M2 d2 = fun t ↦ 1 - 2 * dsM1 M2 d2 / t from funext (dsF_def M2 d2)]
  exact contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hr)

lemma isRegularMetricDomain_ds (M2 d2 : ℝ) (hM2 : 0 < M2) (hd2 : 0 ≤ d2) :
    IsRegularMetricDomain (dsF M2 d2) (dadhichG M2) (dadhichExterior M2) := by
  rw [isRegularMetricDomain_iff]; intro x hx; rw [mem_dadhichExterior_iff] at hx
  exact ⟨by linarith [hx.1], (Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2).ne',
    (dsF_pos hM2 hd2 hx.1).ne', (dadhichG_pos hM2 hx.1).ne'⟩

/-- Smooth Lorentzian `(3, 1)` metric of the Damour–Solodukhin wormhole on `dadhichExterior M2`
(`\label{DS-wormhole}`, `main.tex:337–340`). -/
def dsMetric (M2 d2 : ℝ) (hM2 : 0 < M2) (hd2 : 0 ≤ d2) :
    ContMDiffNondegenerateMetric (I := I4) (M := dadhichExterior M2) :=
  wormholeMetric (dadhichExterior M2) (dsF M2 d2) (dadhichG M2)
    (fun _ hx ↦ contDiffAt_dsF (by linarith [(mem_dadhichExterior_iff.mp hx).1]))
    (fun _ hx ↦ contDiffAt_dadhichG hM2 ((mem_dadhichExterior_iff.mp hx).1))
    (isRegularMetricDomain_ds M2 d2 hM2 hd2)

private lemma dsMetric_eq (M2 d2 : ℝ) (hM2 : 0 < M2) (hd2 : 0 ≤ d2) :
    dsMetric M2 d2 hM2 hd2 =
      wormholeMetric (dadhichExterior M2) (dsF M2 d2) (dadhichG M2)
        (fun _ hx ↦ contDiffAt_dsF (by linarith [(mem_dadhichExterior_iff.mp hx).1]))
        (fun _ hx ↦ contDiffAt_dadhichG hM2 ((mem_dadhichExterior_iff.mp hx).1))
        (isRegularMetricDomain_ds M2 d2 hM2 hd2) := rfl

/-- `dsMetric` is Lorentzian of signature `(3, 1)`. -/
theorem isLorentzianMetric_dsMetric (M2 d2 : ℝ) (hM2 : 0 < M2) (hd2 : 0 ≤ d2) :
    IsLorentzianMetric 3 (dsMetric M2 d2 hM2 hd2) := by
  rw [dsMetric_eq]
  refine isLorentzianMetric_wormholeMetric _ _ _ _ _ _ fun x hx ↦
    ⟨dsF_pos hM2 hd2 (mem_dadhichExterior_iff.mp hx).1,
     dadhichG_pos hM2 (mem_dadhichExterior_iff.mp hx).1⟩

/-- For `M₂ > 0` and `δ² > 0`, the Damour–Solodukhin geometry satisfies every traversability,
no-horizon, throat, and asymptotic-flatness axiom of `IsWormholeSpacetime`. -/
theorem isWormholeSpacetime_ds {M2 d2 : ℝ} (hM2 : 0 < M2) (hd2 : 0 < d2) :
    IsWormholeSpacetime (2 * M2) (dsF M2 d2) (dsPhi M2 d2) (fun _ ↦ 2 * M2) where
  throat_pos := by linarith
  redshift_eq r hr := (exp_two_mul_dsPhi (dsF_pos_of_pos_d2 hM2 hd2 hr)).symm
  no_horizon r hr := (dsF_pos_of_pos_d2 hM2 hd2 hr).ne'
  continuous_redshift := by
    rw [show dsPhi M2 d2 = fun r ↦ (1 / 2) * Real.log (dsF M2 d2 r) from funext (dsPhi_def M2 d2)]
    intro r hr
    have hc_f : ContinuousAt (dsF M2 d2) r := by
      rw [show dsF M2 d2 = fun t ↦ 1 - 2 * dsM1 M2 d2 / t from funext (dsF_def M2 d2)]
      fun_prop (disch := exact (by linarith [mem_Ici.mp hr] : r ≠ 0))
    exact (continuousAt_const.mul (hc_f.log (dsF_pos_of_pos_d2 hM2 hd2
      (mem_Ici.mp hr)).ne')).continuousWithinAt
  throat_eq := rfl
  shape_bound r hr := (div_le_one (by linarith)).mpr hr
  asymp_redshift := by
    have hsub : Tendsto (dsF M2 d2) atTop (𝓝 (1 - 0)) := by
      rw [show dsF M2 d2 = fun t ↦ 1 - 2 * dsM1 M2 d2 / t from funext (dsF_def M2 d2)]
      exact tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at hsub
    rw [show dsPhi M2 d2 = fun r ↦ (1 / 2) * Real.log (dsF M2 d2 r) from funext (dsPhi_def M2 d2),
      show (0 : ℝ) = (1 / 2) * Real.log 1 by simp]
    exact tendsto_const_nhds.mul ((Real.continuousAt_log one_ne_zero).tendsto.comp hsub)
  asymp_shape := tendsto_const_nhds.div_atTop tendsto_id

/-- In the Schwarzschild limit `δ² = 0`, `dsF M₂ 0 (2M₂) = 0`, violating `no_horizon`. -/
theorem not_isWormholeSpacetime_ds_zero {M2 : ℝ} (hM2 : 0 < M2) (Φ : ℝ → ℝ) :
    ¬ IsWormholeSpacetime (2 * M2) (dsF M2 0) Φ (fun _ ↦ 2 * M2) := fun hw ↦
  hw.no_horizon (2 * M2) le_rfl (by
    rw [dsF_def, dsM1_def, add_zero, div_one, div_self (mul_ne_zero two_ne_zero hM2.ne'), sub_self])

/-- In the Schwarzschild limit `δ² = 0`, `dsPhi M₂ 0` is discontinuous at `r = 2M₂`. -/
theorem not_continuousOn_dsPhi_zero {M2 : ℝ} (hM2 : 0 < M2) :
    ¬ ContinuousOn (dsPhi M2 0) (Set.Ici (2 * M2)) := by
  intro hcont
  have h2M : 2 * M2 ≠ 0 := mul_ne_zero two_ne_zero hM2.ne'
  have hval : dsPhi M2 0 (2 * M2) = 0 := by
    rw [dsPhi_def, dsF_def, dsM1_def, add_zero, div_one, div_self h2M, sub_self, Real.log_zero,
      mul_zero]
  have hlim : Tendsto (dsPhi M2 0) (𝓝[>] (2 * M2)) (𝓝 0) := by
    simpa [hval] using (hcont (2 * M2) self_mem_Ici).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hf_eq : dsF M2 0 = fun r ↦ 1 - 2 * M2 / r := by
    ext r; rw [dsF_def, dsM1_def, add_zero, div_one]
  have hf_gt : Tendsto (dsF M2 0) (𝓝[>] (2 * M2)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      rw [hf_eq, ← sub_self (1 : ℝ)]
      exact tendsto_const_nhds.sub (by
        rw [← div_self h2M]; exact (continuousAt_const.div continuousAt_id h2M).continuousWithinAt),
      eventually_of_mem self_mem_nhdsWithin fun r hr ↦ by
        rw [mem_Ioi, hf_eq, sub_pos, div_lt_one (by linarith [mem_Ioi.mp hr])]; exact hr⟩
  have hbot : Tendsto (dsPhi M2 0) (𝓝[>] (2 * M2)) atBot := by
    rw [show dsPhi M2 0 = fun r ↦ (1 / 2) * Real.log (dsF M2 0 r) from funext (dsPhi_def M2 0)]
    exact Filter.Tendsto.const_mul_atBot (by norm_num) (Real.tendsto_log_nhdsGT_zero.comp hf_gt)
  have : (𝓝[>] (2 * M2)).NeBot := nhdsGT_neBot (2 * M2)
  exact not_tendsto_nhds_of_tendsto_atBot hbot 0 hlim

/-- In the Schwarzschild limit `δ² = 0`, no `f` pairs with `dsPhi M₂ 0` in `IsWormholeSpacetime`. -/
theorem not_isWormholeSpacetime_dsPhi_zero {M2 : ℝ} (hM2 : 0 < M2) (f : ℝ → ℝ) :
    ¬ IsWormholeSpacetime (2 * M2) f (dsPhi M2 0) (fun _ ↦ 2 * M2) :=
  fun hw ↦ not_continuousOn_dsPhi_zero hM2 hw.continuous_redshift

/-! ### 2. Exact & Perturbative Fluid Stress-Energy (`\label{DS-EM}`, `main.tex:342–345`) -/

/-- Exact radial pressure `p_r(r)` sourcing the Damour–Solodukhin wormhole (`\label{DS-EM}`,
`main.tex:343`). -/
def dsPr (M2 d2 r : ℝ) : ℝ :=
  -(d2 * M2) / (4 * Real.pi * r ^ 2 * (-2 * M2 + d2 * r + r))

theorem dsPr_def (M2 d2 r : ℝ) :
    dsPr M2 d2 r = -(d2 * M2) / (4 * Real.pi * r ^ 2 * (-2 * M2 + d2 * r + r)) := by rfl

/-- Exact tangential pressure `p_t(r)` sourcing the Damour–Solodukhin wormhole (`\label{DS-EM}`,
`main.tex:344`). -/
def dsPtExact (M2 d2 r : ℝ) : ℝ :=
  d2 * M2 * ((1 + d2) * r - M2) / (8 * Real.pi * r ^ 2 * ((1 + d2) * r - 2 * M2) ^ 2)

theorem dsPtExact_def (M2 d2 r : ℝ) :
    dsPtExact M2 d2 r =
      d2 * M2 * ((1 + d2) * r - M2) / (8 * Real.pi * r ^ 2 * ((1 + d2) * r - 2 * M2) ^ 2) :=
  by rfl

/-- Leading `O(δ²)` radial pressure approximation in `\label{DS-EM}` (`main.tex:343`). -/
def dsPrApprox (M2 d2 r : ℝ) : ℝ :=
  -(d2 * M2) / (4 * Real.pi * r ^ 2 * (r - 2 * M2))

theorem dsPrApprox_def (M2 d2 r : ℝ) :
    dsPrApprox M2 d2 r = -(d2 * M2) / (4 * Real.pi * r ^ 2 * (r - 2 * M2)) := by rfl

/-- Leading `O(δ²)` tangential pressure approximation in `\label{DS-EM}` (`main.tex:344`). -/
def dsPtApprox (M2 d2 r : ℝ) : ℝ :=
  d2 * M2 * (r - M2) / (8 * Real.pi * r ^ 2 * (r - 2 * M2) ^ 2)

theorem dsPtApprox_def (M2 d2 r : ℝ) :
    dsPtApprox M2 d2 r = d2 * M2 * (r - M2) / (8 * Real.pi * r ^ 2 * (r - 2 * M2) ^ 2) := by rfl

private lemma dsF_derivs {M2 d2 r : ℝ} (hr0 : r ≠ 0) :
    deriv (dsF M2 d2) r = 2 * dsM1 M2 d2 / r ^ 2 ∧
      deriv (deriv (dsF M2 d2)) r = -(4 * dsM1 M2 d2) / r ^ 3 := by
  have hd1 : ∀ t : ℝ, t ≠ 0 → HasDerivAt (dsF M2 d2) (2 * dsM1 M2 d2 / t ^ 2) t := fun t ht ↦ by
    have hfun : dsF M2 d2 = fun z ↦ 1 - 2 * dsM1 M2 d2 / z := funext (dsF_def M2 d2)
    rw [hfun]
    refine ((hasDerivAt_const t (1 : ℝ)).fun_sub
      ((hasDerivAt_const t (2 * dsM1 M2 d2)).fun_div (hasDerivAt_id' t) ht)).congr_deriv ?_
    ring
  refine ⟨(hd1 r hr0).deriv, ?_⟩
  have hev : deriv (dsF M2 d2) =ᶠ[𝓝 r] fun t ↦ 2 * dsM1 M2 d2 / t ^ 2 :=
    (eventually_ne_nhds hr0).mono fun t ht ↦ (hd1 t ht).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * dsM1 M2 d2 / t ^ 2) (-(4 * dsM1 M2 d2) / r ^ 3) r := by
    refine ((hasDerivAt_const r (2 * dsM1 M2 d2)).fun_div (hasDerivAt_pow 2 r)
      (pow_ne_zero 2 hr0)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hr0]; ring
  rw [hev.deriv_eq, hd2.deriv]

private lemma hasDerivAt_dadhichG_ds {M r : ℝ} (hr0 : r ≠ 0) :
    HasDerivAt (dadhichG M) (2 * M / r ^ 2) r := by
  have hfun : dadhichG M = fun t : ℝ ↦ 1 - 2 * M / t := funext (dadhichG_def M)
  rw [hfun]
  refine ((hasDerivAt_const r (1 : ℝ)).fun_sub
    ((hasDerivAt_const r (2 * M)).fun_div (hasDerivAt_id' r) hr0)).congr_deriv ?_
  ring

/-- Einstein tensor of `dsMetric` equals `8π T^μ_ν` for `ρ = 0`, `p_r = dsPr`, and
`p_t = dsPtExact` (`\label{DS-EM}`, `main.tex:342–345`). -/
theorem einsteinOp_dsMetric (M2 d2 : ℝ) (hM2 : 0 < M2) (hd2 : 0 ≤ d2)
    (x : dadhichExterior M2) :
    einsteinOp (dsMetric M2 d2 hM2 hd2) x =
      (8 * Real.pi) • anisotropicFluidOp (dadhichExterior M2) (dsF M2 d2) (dadhichG M2)
        (fun _ ↦ 0) (dsPr M2 d2) (dsPtExact M2 d2)
        (fun _ hz ↦ contDiffAt_dsF (by linarith [(mem_dadhichExterior_iff.mp hz).1]))
        (fun _ hz ↦ contDiffAt_dadhichG hM2 ((mem_dadhichExterior_iff.mp hz).1))
        (isRegularMetricDomain_ds M2 d2 hM2 hd2) x := by
  let e := trivializationAt E4 (TangentSpace I4 : dadhichExterior M2 → Type _) x
  let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
  apply B.ext; intro i; apply B.repr.injective; ext k
  simp only [LinearMap.smul_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hr := (mem_dadhichExterior_iff.mp x.2).1
  have hr0 : 0 < x.1 1 := by linarith
  have hd_pos : 0 < (1 + d2) * x.1 1 - 2 * M2 := by nlinarith
  have h1d2 : 1 + d2 ≠ 0 := by linarith
  have hD_eq : -2 * M2 + d2 * x.1 1 + x.1 1 = (1 + d2) * x.1 1 - 2 * M2 := by ring
  have hf_eq : dsF M2 d2 (x.1 1) = ((1 + d2) * x.1 1 - 2 * M2) / ((1 + d2) * x.1 1) := by
    rw [dsF_def, dsM1_def]; field_simp [hr0.ne', h1d2]
  obtain ⟨hf1, hf2⟩ := dsF_derivs (M2 := M2) (d2 := d2) hr0.ne'
  have hg1 : deriv (dadhichG M2) (x.1 1) = 2 * M2 / (x.1 1) ^ 2 :=
    (hasDerivAt_dadhichG_ds hr0.ne').deriv
  rw [dsMetric_eq, anisotropicFluidOp_repr]
  by_cases hik : k = i
  · subst hik
    have h22 : B.repr (einsteinOp (wormholeMetric (dadhichExterior M2) (dsF M2 d2) (dadhichG M2)
        (fun _ hz ↦ contDiffAt_dsF (by linarith [(mem_dadhichExterior_iff.mp hz).1]))
        (fun _ hz ↦ contDiffAt_dadhichG hM2 ((mem_dadhichExterior_iff.mp hz).1))
        (isRegularMetricDomain_ds M2 d2 hM2 hd2)) x (B 2)) 2 =
        8 * Real.pi * dsPtExact M2 d2 (x.1 1) := by
      rw [einsteinOp_thetatheta, hf1, hf2, hg1, hf_eq, dsM1_def, dadhichG_def, dsPtExact_def]
      generalize hD_def : (1 + d2) * x.1 1 - 2 * M2 = D at hd_pos ⊢
      field_simp [hr0.ne', hd_pos.ne', h1d2, Real.pi_ne_zero]; rw [← hD_def]; ring
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · rw [einsteinOp_tt, hg1, dadhichG_def, Matrix.diagonal_apply_eq]
      rw [show (![-(0 : ℝ), dsPr M2 d2 (x.1 1), dsPtExact M2 d2 (x.1 1),
        dsPtExact M2 d2 (x.1 1)] : Fin 4 → ℝ) 0 = 0 by simp]
      field_simp [hr0.ne']; ring
    · rw [einsteinOp_rr, hf1, hf_eq, dsM1_def, dadhichG_def, Matrix.diagonal_apply_eq]
      rw [show (![-(0 : ℝ), dsPr M2 d2 (x.1 1), dsPtExact M2 d2 (x.1 1),
        dsPtExact M2 d2 (x.1 1)] : Fin 4 → ℝ) 1 = dsPr M2 d2 (x.1 1) from rfl, dsPr_def, hD_eq]
      generalize hD_def : (1 + d2) * x.1 1 - 2 * M2 = D at hd_pos ⊢
      field_simp [hr0.ne', hd_pos.ne', h1d2, Real.pi_ne_zero]; rw [← hD_def]; ring
    · rw [Matrix.diagonal_apply_eq]
      exact h22.trans (by rfl)
    · rw [Matrix.diagonal_apply_eq, einsteinOp_phiphi_eq_thetatheta]
      exact h22.trans (by rfl)
  · rw [einsteinOp_offDiag _ _ _ _ _ _ x hik, Matrix.diagonal_apply_ne _ (Ne.symm hik), mul_zero]

private lemma contDiffAt_dsPr {M2 d2 r : ℝ} (hM2 : 0 < M2) (hd2 : 0 ≤ d2) (hr : 2 * M2 < r) :
    ContDiffAt ℝ ∞ (dsPr M2 d2) r := by
  have hr0 : 0 < r := by linarith
  have hden : 4 * Real.pi * r ^ 2 * (-2 * M2 + d2 * r + r) ≠ 0 := by
    have h1 : 0 < -2 * M2 + d2 * r + r := by nlinarith
    positivity [Real.pi_pos]
  have hfn : dsPr M2 d2 = fun t ↦ -(d2 * M2) / (4 * Real.pi * t ^ 2 * (-2 * M2 + d2 * t + t)) :=
    funext (dsPr_def M2 d2)
  rw [hfn]
  exact contDiffAt_const.div ((contDiffAt_const.mul (contDiffAt_id.pow 2)).mul
    ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add contDiffAt_id)) hden

private lemma contDiffAt_dsPtExact {M2 d2 r : ℝ} (hM2 : 0 < M2) (hd2 : 0 ≤ d2) (hr : 2 * M2 < r) :
    ContDiffAt ℝ ∞ (dsPtExact M2 d2) r := by
  have hr0 : 0 < r := by linarith
  have hden : 8 * Real.pi * r ^ 2 * ((1 + d2) * r - 2 * M2) ^ 2 ≠ 0 := by
    have h1 : 0 < (1 + d2) * r - 2 * M2 := by nlinarith
    positivity [Real.pi_pos]
  have hfn : dsPtExact M2 d2 = fun t ↦
      d2 * M2 * ((1 + d2) * t - M2) / (8 * Real.pi * t ^ 2 * ((1 + d2) * t - 2 * M2) ^ 2) :=
    funext (dsPtExact_def M2 d2)
  rw [hfn]
  exact (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)).div
    ((contDiffAt_const.mul (contDiffAt_id.pow 2)).mul
      (((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).pow 2)) hden

/-- Covariant conservation `∇_μ T^μ_r = 0` holds identically for the Damour–Solodukhin metric
and its exact anisotropic fluid `(0, dsPr, dsPtExact)`. -/
theorem divBilin_ds_anisotropicFluid (M2 d2 : ℝ) (hM2 : 0 < M2) (hd2 : 0 ≤ d2)
    (x : dadhichExterior M2) :
    let e := trivializationAt E4 (TangentSpace I4 : dadhichExterior M2 → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    (dsMetric M2 d2 hM2 hd2).divBilin (dsMetric M2 d2 hM2 hd2).leviCivitaConnection
      (anisotropicFluidTensor (dadhichExterior M2) (dsF M2 d2) (dadhichG M2)
        (fun _ ↦ 0) (dsPr M2 d2) (dsPtExact M2 d2)) x (B 1) = 0 := by
  intro e B
  rw [dsMetric_eq, divBilin_anisotropicFluidTensor (dadhichExterior M2) (dsF M2 d2)
    (dadhichG M2) (fun _ ↦ 0) (dsPr M2 d2) (dsPtExact M2 d2)
    (fun _ hz ↦ contDiffAt_dsF (by linarith [(mem_dadhichExterior_iff.mp hz).1]))
    (fun _ hz ↦ contDiffAt_dadhichG hM2 ((mem_dadhichExterior_iff.mp hz).1))
    (fun _ _ ↦ contDiffAt_const)
    (fun _ hz ↦ contDiffAt_dsPr hM2 hd2 ((mem_dadhichExterior_iff.mp hz).1))
    (fun _ hz ↦ contDiffAt_dsPtExact hM2 hd2 ((mem_dadhichExterior_iff.mp hz).1))
    (isRegularMetricDomain_ds M2 d2 hM2 hd2) x]
  have hr := (mem_dadhichExterior_iff.mp x.2).1
  have hr0 : 0 < x.1 1 := by linarith
  have h1d2 : 1 + d2 ≠ 0 := by linarith
  have hd_pos : 0 < (1 + d2) * x.1 1 - 2 * M2 := by nlinarith
  have hd_ne : -2 * M2 + d2 * x.1 1 + x.1 1 ≠ 0 := by linarith
  have hD_eq : -2 * M2 + d2 * x.1 1 + x.1 1 = (1 + d2) * x.1 1 - 2 * M2 := by ring
  have hf_eq : dsF M2 d2 (x.1 1) = ((1 + d2) * x.1 1 - 2 * M2) / ((1 + d2) * x.1 1) := by
    rw [dsF_def, dsM1_def]; field_simp [hr0.ne', h1d2]
  obtain ⟨hf1, -⟩ := dsF_derivs (M2 := M2) (d2 := d2) hr0.ne'
  have hpr1 : deriv (dsPr M2 d2) (x.1 1) =
      d2 * M2 * (3 * (1 + d2) * x.1 1 - 4 * M2) /
        (4 * Real.pi * (x.1 1) ^ 3 * (-2 * M2 + d2 * x.1 1 + x.1 1) ^ 2) := by
    have hden_d : HasDerivAt (fun t : ℝ ↦ 4 * Real.pi * t ^ 2 * (-2 * M2 + d2 * t + t))
        (4 * Real.pi * (2 * x.1 1 * (-2 * M2 + d2 * x.1 1 + x.1 1) + (x.1 1) ^ 2 * (d2 + 1)))
        (x.1 1) := by
      refine (((hasDerivAt_pow 2 (x.1 1)).const_mul (4 * Real.pi)).fun_mul
        (((hasDerivAt_const (x.1 1) (-2 * M2)).fun_add
          ((hasDerivAt_id' (x.1 1)).const_mul d2)).fun_add
          (hasDerivAt_id' (x.1 1)))).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have hden_ne : 4 * Real.pi * (x.1 1) ^ 2 * (-2 * M2 + d2 * x.1 1 + x.1 1) ≠ 0 := by
      positivity [Real.pi_pos]
    have hq := (hasDerivAt_const (x.1 1) (-(d2 * M2))).fun_div hden_d hden_ne
    rw [show dsPr M2 d2 = fun t ↦ -(d2 * M2) / (4 * Real.pi * t ^ 2 * (-2 * M2 + d2 * t + t)) from
      funext (dsPr_def M2 d2), hq.deriv]
    field_simp [hr0.ne', hd_ne, Real.pi_ne_zero]; ring
  dsimp only
  rw [hpr1, hf1, hf_eq, dsM1_def, dsPr_def, dsPtExact_def, hD_eq]
  generalize hD_def : (1 + d2) * x.1 1 - 2 * M2 = D at hd_pos ⊢
  field_simp [hr0.ne', hd_pos.ne', h1d2, Real.pi_ne_zero]; rw [← hD_def]; ring

private lemma isBigO_sq_of_continuousAt {f g : ℝ → ℝ} (hg : ContinuousAt g 0)
    (heq : ∀ᶠ d2 in 𝓝 (0 : ℝ), f d2 = d2 ^ 2 * g d2) :
    f =O[𝓝 0] (fun d2 ↦ d2 ^ 2) := by
  refine IsBigO.of_bound (|g 0| + 1) ?_
  have hbd : ∀ᶠ d2 in 𝓝 (0 : ℝ), |g d2| ≤ |g 0| + 1 :=
    (hg.abs.eventually (gt_mem_nhds (by linarith [abs_nonneg (g 0)]))).mono fun _ h ↦ h.le
  filter_upwards [hbd, heq] with d2 hgd hfd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hfd, abs_mul, abs_pow, sq_abs, mul_comm (d2 ^ 2)]
  exact mul_le_mul_of_nonneg_right hgd (sq_nonneg d2)

/-- The radial pressure error `dsPr - dsPrApprox` is `O(δ⁴)` (`=O[𝓝 0] (fun d2 ↦ d2 ^ 2)`)
at any fixed `r > 2 * M₂ > 0` (`\label{DS-EM}`, `main.tex:343`). -/
theorem dsPr_sub_dsPrApprox_isBigO (M2 r : ℝ) (hM2 : 0 < M2) (hr : 2 * M2 < r) :
    (fun d2 ↦ dsPr M2 d2 r - dsPrApprox M2 d2 r) =O[𝓝 0] (fun d2 ↦ d2 ^ 2) := by
  have hr0 : 0 < r := by linarith
  have hrm : 0 < r - 2 * M2 := by linarith
  let g : ℝ → ℝ := fun d2 ↦
    M2 * r / (4 * Real.pi * r ^ 2 * (-2 * M2 + d2 * r + r) * (r - 2 * M2))
  have hg_cont : ContinuousAt g 0 := by
    have hden0 : 4 * Real.pi * r ^ 2 * (-2 * M2 + 0 * r + r) * (r - 2 * M2) ≠ 0 := by
      rw [zero_mul, add_zero]
      have : 0 < -2 * M2 + r := by linarith
      positivity [Real.pi_pos]
    dsimp [g]; fun_prop (disch := exact hden0)
  have hnz : ∀ᶠ d2 in 𝓝 (0 : ℝ), -2 * M2 + d2 * r + r ≠ 0 :=
    (show ContinuousAt (fun d2 : ℝ ↦ -2 * M2 + d2 * r + r) 0 by fun_prop).eventually_ne
      (by linarith)
  refine isBigO_sq_of_continuousAt hg_cont (hnz.mono fun d2 hne ↦ ?_)
  rw [dsPr_def, dsPrApprox_def]; dsimp only [g]
  generalize hD_def : -2 * M2 + d2 * r + r = D at hne ⊢
  generalize hR_def : r - 2 * M2 = R at hrm ⊢
  field_simp [hr0.ne', hrm.ne', hne, Real.pi_ne_zero]; rw [← hD_def, ← hR_def]; ring

/-- The tangential pressure approximation error `dsPtExact - dsPtApprox` is `O(δ⁴)`
(`=O[𝓝 0] (fun d2 ↦ d2 ^ 2)`) at any fixed `r > 2 * M₂ > 0` (`\label{DS-EM}`, `main.tex:344`). -/
theorem dsPtExact_sub_dsPtApprox_isBigO (M2 r : ℝ) (hM2 : 0 < M2) (hr : 2 * M2 < r) :
    (fun d2 ↦ dsPtExact M2 d2 r - dsPtApprox M2 d2 r) =O[𝓝 0] (fun d2 ↦ d2 ^ 2) := by
  have hr0 : 0 < r := by linarith
  have hrm : 0 < r - 2 * M2 := by linarith
  let g : ℝ → ℝ := fun d2 ↦
    -(M2 * r * (r * (r - 2 * M2) + d2 * r * (r - M2))) /
      (8 * Real.pi * r ^ 2 * ((1 + d2) * r - 2 * M2) ^ 2 * (r - 2 * M2) ^ 2)
  have hg_cont : ContinuousAt g 0 := by
    have hden0 : 8 * Real.pi * r ^ 2 * ((1 + 0) * r - 2 * M2) ^ 2 * (r - 2 * M2) ^ 2 ≠ 0 := by
      rw [add_zero, one_mul]; positivity [Real.pi_pos]
    dsimp [g]; fun_prop (disch := exact hden0)
  have hnz : ∀ᶠ d2 in 𝓝 (0 : ℝ), (1 + d2) * r - 2 * M2 ≠ 0 :=
    (show ContinuousAt (fun d2 : ℝ ↦ (1 + d2) * r - 2 * M2) 0 by fun_prop).eventually_ne
      (by linarith)
  refine isBigO_sq_of_continuousAt hg_cont (hnz.mono fun d2 hne ↦ ?_)
  rw [dsPtExact_def, dsPtApprox_def]; dsimp only [g]
  generalize hD_def : (1 + d2) * r - 2 * M2 = D at hne ⊢
  generalize hR_def : r - 2 * M2 = R at hrm ⊢
  field_simp [hr0.ne', hrm.ne', hne, Real.pi_ne_zero]; rw [← hD_def, ← hR_def]; ring

private lemma dsMetric_radial_eval (M2 d2 : ℝ) (hM2 : 0 < M2) (hd2 : 0 ≤ d2)
    (x : dadhichExterior M2) (a b : ℝ) :
    let e := trivializationAt E4 (TangentSpace I4 : dadhichExterior M2 → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    dsMetric M2 d2 hM2 hd2 x (a • B 0 + b • B 1) (a • B 0 + b • B 1) =
      -(dsF M2 d2 (x.1 1)) * a ^ 2 + (dadhichG M2 (x.1 1))⁻¹ * b ^ 2 := by
  intro e B
  have hB0 : tangentSpaceOpenEquiv (I := I4) x (B 0) = e4Basis 0 :=
    tangentSpaceOpenEquiv_basisAt_e4Basis (dadhichExterior M2) x 0
  have hB1 : tangentSpaceOpenEquiv (I := I4) x (B 1) = e4Basis 1 :=
    tangentSpaceOpenEquiv_basisAt_e4Basis (dadhichExterior M2) x 1
  simp only [dsMetric_eq, map_add, ContinuousLinearMap.map_smul, add_apply, smul_apply, smul_eq_mul,
    wormholeMetric_apply, hB0, hB1, wormholeBilin_apply, e4Basis_apply, Fin.isValue, ↓reduceIte,
    Fin.reduceEq, mul_zero, mul_one, add_zero, zero_add]
  ring

private lemma dsFluid_radial_neg (M2 d2 : ℝ) (hM2 : 0 < M2) (hd2 : 0 < d2)
    (x : dadhichExterior M2) (a : ℝ) :
    let e := trivializationAt E4 (TangentSpace I4 : dadhichExterior M2 → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    let r := (x : E4) 1
    let w := a • B 0 + Real.sqrt (dadhichG M2 r) • B 1
    anisotropicFluidTensor (dadhichExterior M2) (dsF M2 d2) (dadhichG M2)
      (fun _ ↦ 0) (dsPr M2 d2) (dsPtExact M2 d2) x w w < 0 := by
  intro e B r w
  have hr := (mem_dadhichExterior_iff.mp x.2).1
  have hr0 : 0 < r := by linarith
  have hg_p : 0 < dadhichG M2 r := dadhichG_pos hM2 hr
  have hB0 : tangentSpaceOpenEquiv (I := I4) x (B 0) = e4Basis 0 :=
    tangentSpaceOpenEquiv_basisAt_e4Basis (dadhichExterior M2) x 0
  have hB1 : tangentSpaceOpenEquiv (I := I4) x (B 1) = e4Basis 1 :=
    tangentSpaceOpenEquiv_basisAt_e4Basis (dadhichExterior M2) x 1
  have hev : anisotropicFluidTensor (dadhichExterior M2) (dsF M2 d2) (dadhichG M2)
      (fun _ ↦ 0) (dsPr M2 d2) (dsPtExact M2 d2) x w w =
      dsPr M2 d2 r / dadhichG M2 r * Real.sqrt (dadhichG M2 r) ^ 2 := by
    dsimp [w]
    simp only [anisotropicFluidTensor_apply, map_add, ContinuousLinearMap.map_smul, add_apply,
      smul_apply, smul_eq_mul, hB0, hB1, anisotropicFluidBilin_apply, e4Basis_apply, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, mul_zero, mul_one, add_zero, zero_add]
    ring
  rw [hev, Real.sq_sqrt hg_p.le, div_mul_cancel₀ _ hg_p.ne', dsPr_def]
  have hden : 0 < 4 * Real.pi * r ^ 2 * (-2 * M2 + d2 * r + r) := by
    have : 0 < -2 * M2 + d2 * r + r := by nlinarith
    positivity [Real.pi_pos]
  exact div_neg_of_neg_of_pos (by nlinarith) hden

/-- NEC violation for the Damour–Solodukhin wormhole (`M₂ > 0, δ² > 0`). -/
theorem nec_violation_ds (M2 d2 : ℝ) (hM2 : 0 < M2) (hd2 : 0 < d2)
    (x : dadhichExterior M2) :
    ∃ k : TangentSpace I4 x,
      IsLightlikeVector (dsMetric M2 d2 hM2 hd2.le) x k ∧
        anisotropicFluidTensor (dadhichExterior M2) (dsF M2 d2) (dadhichG M2)
          (fun _ ↦ 0) (dsPr M2 d2) (dsPtExact M2 d2) x k k < 0 := by
  let B := (trivializationAt E4 (TangentSpace I4 : dadhichExterior M2 → Type _) x).basisAt e4Basis
    (mem_baseSet_trivializationAt E4 _ x)
  set r := (x : E4) 1
  have hr := (mem_dadhichExterior_iff.mp x.2).1
  have hf_p : 0 < dsF M2 d2 r := dsF_pos hM2 hd2.le hr
  have hg_p : 0 < dadhichG M2 r := dadhichG_pos hM2 hr
  let k : TangentSpace I4 x := (Real.sqrt (dsF M2 d2 r))⁻¹ • B 0 + Real.sqrt (dadhichG M2 r) • B 1
  refine ⟨k, ?_, dsFluid_radial_neg M2 d2 hM2 hd2 x (Real.sqrt (dsF M2 d2 r))⁻¹⟩
  rw [isLightlikeVector_iff]
  refine ⟨?_, fun hk_zero ↦ ?_⟩
  · rw [dsMetric_radial_eval, inv_pow, Real.sq_sqrt hf_p.le, Real.sq_sqrt hg_p.le]
    dsimp only [r] at hf_p hg_p ⊢; field_simp [hf_p.ne', hg_p.ne']; ring
  · have h1 := congrArg (fun v ↦ B.repr v 1) hk_zero
    simp only [k, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, Basis.repr_self, Finsupp.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
      smul_eq_mul, mul_zero, mul_one, zero_add, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    exact (Real.sqrt_pos.mpr hg_p).ne' h1

/-- WEC violation for the Damour–Solodukhin wormhole (`M₂ > 0, δ² > 0`). -/
theorem wec_violation_ds (M2 d2 : ℝ) (hM2 : 0 < M2) (hd2 : 0 < d2)
    (x : dadhichExterior M2) :
    ∃ v : TangentSpace I4 x,
      IsTimelikeVector (dsMetric M2 d2 hM2 hd2.le) x v ∧
        anisotropicFluidTensor (dadhichExterior M2) (dsF M2 d2) (dadhichG M2)
          (fun _ ↦ 0) (dsPr M2 d2) (dsPtExact M2 d2) x v v < 0 := by
  let B := (trivializationAt E4 (TangentSpace I4 : dadhichExterior M2 → Type _) x).basisAt e4Basis
    (mem_baseSet_trivializationAt E4 _ x)
  set r := (x : E4) 1
  have hr := (mem_dadhichExterior_iff.mp x.2).1
  have hf_p : 0 < dsF M2 d2 r := dsF_pos hM2 hd2.le hr
  have hg_p : 0 < dadhichG M2 r := dadhichG_pos hM2 hr
  let v : TangentSpace I4 x :=
    (2 * (Real.sqrt (dsF M2 d2 r))⁻¹) • B 0 + Real.sqrt (dadhichG M2 r) • B 1
  refine ⟨v, ?_, dsFluid_radial_neg M2 d2 hM2 hd2 x (2 * (Real.sqrt (dsF M2 d2 r))⁻¹)⟩
  rw [isTimelikeVector_iff, dsMetric_radial_eval]
  have hcalc : -(dsF M2 d2 (x.1 1)) * (2 * (Real.sqrt (dsF M2 d2 (x.1 1)))⁻¹) ^ 2 +
      (dadhichG M2 (x.1 1))⁻¹ * Real.sqrt (dadhichG M2 (x.1 1)) ^ 2 = -3 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hf_p.le, Real.sq_sqrt hg_p.le]
    dsimp only [r] at hf_p hg_p ⊢; field_simp [hf_p.ne', hg_p.ne']; ring
  rw [hcalc]; norm_num

/-- Joint non-vacuity witness at `M₂ = 1, δ² = 1/2`, `x = (0, 4, π/2, 0)`. -/
theorem ds_nonvacuity_witness :
    ∃ (x : dadhichExterior 1),
      let G := dsMetric 1 (1 / 2) one_pos (by norm_num)
      IsLorentzianMetric 3 G ∧
        IsWormholeSpacetime 2 (dsF 1 (1 / 2)) (dsPhi 1 (1 / 2)) (fun _ ↦ 2) ∧
        (einsteinOp G x =
          (8 * Real.pi) • anisotropicFluidOp (dadhichExterior 1) (dsF 1 (1 / 2)) (dadhichG 1)
            (fun _ ↦ 0) (dsPr 1 (1 / 2)) (dsPtExact 1 (1 / 2))
            (fun _ hz ↦ contDiffAt_dsF (by linarith [(mem_dadhichExterior_iff.mp hz).1]))
            (fun _ hz ↦ contDiffAt_dadhichG one_pos ((mem_dadhichExterior_iff.mp hz).1))
            (isRegularMetricDomain_ds 1 (1 / 2) one_pos (by norm_num)) x) ∧
        (let e := trivializationAt E4 (TangentSpace I4 : dadhichExterior 1 → Type _) x
         let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
         G.divBilin G.leviCivitaConnection
           (anisotropicFluidTensor (dadhichExterior 1) (dsF 1 (1 / 2)) (dadhichG 1)
             (fun _ ↦ 0) (dsPr 1 (1 / 2)) (dsPtExact 1 (1 / 2))) x (B 1) = 0) ∧
        (∃ k : TangentSpace I4 x, IsLightlikeVector G x k ∧
          anisotropicFluidTensor (dadhichExterior 1) (dsF 1 (1 / 2)) (dadhichG 1)
            (fun _ ↦ 0) (dsPr 1 (1 / 2)) (dsPtExact 1 (1 / 2)) x k k < 0) ∧
        (∃ w : TangentSpace I4 x, IsTimelikeVector G x w ∧
          anisotropicFluidTensor (dadhichExterior 1) (dsF 1 (1 / 2)) (dadhichG 1)
            (fun _ ↦ 0) (dsPr 1 (1 / 2)) (dsPtExact 1 (1 / 2)) x w w < 0) := by
  have hx : mkPt 0 4 (Real.pi / 2) 0 ∈ dadhichExterior 1 := by
    rw [mem_dadhichExterior_iff, mkPt_apply_one, mkPt_apply_two]
    exact ⟨by norm_num, Real.pi_div_two_pos, half_lt_self Real.pi_pos⟩
  let x : dadhichExterior 1 := ⟨mkPt 0 4 (Real.pi / 2) 0, hx⟩
  refine ⟨x, isLorentzianMetric_dsMetric 1 (1 / 2) one_pos (by norm_num), ?_,
    einsteinOp_dsMetric 1 (1 / 2) one_pos (by norm_num) x,
    divBilin_ds_anisotropicFluid 1 (1 / 2) one_pos (by norm_num) x,
    nec_violation_ds 1 (1 / 2) one_pos (by norm_num) x,
    wec_violation_ds 1 (1 / 2) one_pos (by norm_num) x⟩
  simpa using isWormholeSpacetime_ds (M2 := 1) (d2 := 1 / 2) one_pos (by norm_num)

/-! ### 3. Linearization of `masterFluidLHS2` and Einstein–Fluid Bridge (`main.tex:346–353`) -/

/-- True `O(δ²)` inhomogeneous source `S_D[r]` obtained by linearizing `masterFluidLHS2` on the
Damour–Solodukhin background: `S_D[r] = M₂ / (r² (r - 2M₂)) * (2 h₀(r) - r h₀'(r))`. -/
def sourceSD (M2 : ℝ) (h0 h0' : ℝ → ℝ) (r : ℝ) : ℝ :=
  M2 / (r ^ 2 * (r - 2 * M2)) * (2 * h0 r - r * h0' r)

theorem sourceSD_def (M2 : ℝ) (h0 h0' : ℝ → ℝ) (r : ℝ) :
    sourceSD M2 h0 h0' r = M2 / (r ^ 2 * (r - 2 * M2)) * (2 * h0 r - r * h0' r) := by rfl

/-- At `δ² = 0`, `masterFluidLHS2` on the Damour–Solodukhin background reduces to `diffOpOApply`
(`\label{DS-master-down}`, `main.tex:348`). -/
theorem masterFluidLHS2_ds_at_zero (M2 : ℝ) (l : ℕ) (h00 h00' h00'' h01 h01' h01'' : ℝ → ℝ)
    (r : ℝ) :
    masterFluidLHS2 (dadhichG M2) (fun _ ↦ 0) (dsPr M2 0) l
        (fun s ↦ h00 s + 0 * h01 s) (fun s ↦ h00' s + 0 * h01' s)
        (fun s ↦ h00'' s + 0 * h01'' s) r =
      diffOpOApply M2 l h00 h00'' r := by
  simp only [masterFluidLHS2_def, dadhichG_def, dsPr_def, diffOpOApply_def, zero_mul, add_zero,
    mul_zero, zero_div, sub_zero, neg_zero, mul_sub, mul_one, sub_div, add_div]
  ring

/-- First-order `δ²`-derivative of `masterFluidLHS2` at `δ² = 0` on `r > 2 * M₂ > 0`, yielding
`O[h₀₁] - sourceSD M₂ h₀₀ h₀₀'` (`\label{DS-master-down}`, `main.tex:346–350`). -/
theorem hasDerivAt_masterFluidLHS2_ds_zero (M2 : ℝ) (l : ℕ)
    (h00 h00' h00'' h01 h01' h01'' : ℝ → ℝ) (r : ℝ) (hM2 : 0 < M2) (hr : 2 * M2 < r) :
    HasDerivAt (fun d2 ↦ masterFluidLHS2 (dadhichG M2) (fun _ ↦ 0) (dsPr M2 d2) l
        (fun s ↦ h00 s + d2 * h01 s) (fun s ↦ h00' s + d2 * h01' s)
        (fun s ↦ h00'' s + d2 * h01'' s) r)
      (diffOpOApply M2 l h01 h01'' r - sourceSD M2 h00 h00' r) 0 := by
  have hr0 : 0 < r := by linarith
  have hrm : r - 2 * M2 ≠ 0 := by linarith
  have hden : HasDerivAt (fun d2 : ℝ ↦ -2 * M2 + d2 * r + r) r 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const r).const_add (-2 * M2)).add_const r
  have hden0 : -2 * M2 + (0 : ℝ) * r + r ≠ 0 := by linarith
  have hq : HasDerivAt (fun d2 : ℝ ↦ d2 / (-2 * M2 + d2 * r + r)) (1 / (r - 2 * M2)) 0 := by
    refine ((hasDerivAt_id' (0 : ℝ)).fun_div hden hden0).congr_deriv ?_
    have hsq : (-2 * M2 + (0 : ℝ) * r + r) ^ 2 = (r - 2 * M2) ^ 2 := by ring
    rw [hsq]; field_simp [hrm]; ring
  have hfl : HasDerivAt (fun d2 : ℝ ↦
      M2 / r ^ 2 * (r * (h00' r + d2 * h01' r) - 2 * (h00 r + d2 * h01 r)))
      (M2 / r ^ 2 * (r * h01' r - 2 * h01 r)) 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const (h01' r)).const_add (h00' r)
    have h2 := ((hasDerivAt_id' (0 : ℝ)).mul_const (h01 r)).const_add (h00 r)
    convert ((h1.const_mul r).fun_sub (h2.const_mul 2)).const_mul (M2 / r ^ 2) using 1
    simp [mul_comm]
  have hlin : HasDerivAt (fun d2 : ℝ ↦
      diffOpOApply M2 l h00 h00'' r + d2 * diffOpOApply M2 l h01 h01'' r)
      (diffOpOApply M2 l h01 h01'' r) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (diffOpOApply M2 l h01 h01'' r)).const_add
      (diffOpOApply M2 l h00 h00'' r)
  refine ((hlin.fun_add (hq.fun_mul hfl)).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun d2 ↦ ?_)
  · rw [sourceSD_def]; simp only [zero_div, zero_mul, add_zero]; field_simp [hr0.ne', hrm]; ring
  · simp only [masterFluidLHS2_def, dadhichG_def, dsPr_def, diffOpOApply_def]
    field_simp [hr0.ne', Real.pi_ne_zero]; ring

/-- If `masterFluidLHS2` vanishes at `δ² = 0` to `O(δ²)`, then `O[h₀₀] = 0` and
`O[h₀₁] = sourceSD M₂ h₀₀ h₀₀'` (`\label{DS-master-down}`, `main.tex:346–350`). -/
theorem order_one_eq_sourceSD_of_masterFluidLHS2 (M2 : ℝ) (l : ℕ)
    (h00 h00' h00'' h01 h01' h01'' : ℝ → ℝ) (r : ℝ) (hM2 : 0 < M2) (hr : 2 * M2 < r)
    (hval : masterFluidLHS2 (dadhichG M2) (fun _ ↦ 0) (dsPr M2 0) l
      (fun s ↦ h00 s + 0 * h01 s) (fun s ↦ h00' s + 0 * h01' s)
      (fun s ↦ h00'' s + 0 * h01'' s) r = 0)
    (hder : HasDerivAt (fun d2 ↦ masterFluidLHS2 (dadhichG M2) (fun _ ↦ 0) (dsPr M2 d2) l
      (fun s ↦ h00 s + d2 * h01 s) (fun s ↦ h00' s + d2 * h01' s)
      (fun s ↦ h00'' s + d2 * h01'' s) r) 0 0) :
    diffOpOApply M2 l h00 h00'' r = 0 ∧
      diffOpOApply M2 l h01 h01'' r = sourceSD M2 h00 h00' r :=
  ⟨masterFluidLHS2_ds_at_zero M2 l h00 h00' h00'' h01 h01' h01'' r ▸ hval,
   sub_eq_zero.mp
     ((hasDerivAt_masterFluidLHS2_ds_zero M2 l h00 h00' h00'' h01 h01' h01'' r hM2 hr).unique
       hder)⟩

/-- End-to-end static axial bridge for the Damour–Solodukhin wormhole (`Sec. 6`,
`main.tex:337–353`). -/
theorem ds_static_master_bridge (M2 d2 : ℝ) (hM2 : 0 < M2) (hd2 : 0 ≤ d2)
    (V : Opens E4) (hV : V ≤ dadhichExterior M2) (l : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (h0 : ℝ → ℝ) (hh0 : ∀ z ∈ V, ContDiffAt ℝ ∞ h0 (z 1))
    (hnd : ∀ z ∈ V, ∀ η, |η| ≤ δ / 2 →
      -(dsF M2 d2 (z 1) * (z 1) ^ 4 * Real.sin (z 2) ^ 2 / dadhichG M2 (z 1)) +
        η ^ 2 * (z 1) ^ 2 * (-(staticAxialMode l h0 z ^ 2 / dadhichG M2 (z 1))) ≠ 0)
    (x : V) (hS : axialAngularFactor l (x.1 2) ≠ 0) :
    let hfV : ∀ z ∈ V, ContDiffAt ℝ ∞ (dsF M2 d2) (z 1) :=
      fun z hz ↦ contDiffAt_dsF (by linarith [(mem_dadhichExterior_iff.mp (hV hz)).1])
    let hgV : ∀ z ∈ V, ContDiffAt ℝ ∞ (dadhichG M2) (z 1) :=
      fun z hz ↦ contDiffAt_dadhichG hM2 ((mem_dadhichExterior_iff.mp (hV hz)).1)
    let hregV : IsRegularMetricDomain (dsF M2 d2) (dadhichG M2) V := by
      rw [isRegularMetricDomain_iff]
      intro z hz
      exact (isRegularMetricDomain_iff _ _ _).mp (isRegularMetricDomain_ds M2 d2 hM2 hd2) z (hV hz)
    let hnd' : ∀ z ∈ V, ∀ η, |η| ≤ δ / 2 →
        -(dsF M2 d2 (z 1) * (z 1) ^ 4 * Real.sin (z 2) ^ 2 / dadhichG M2 (z 1)) +
          η ^ 2 * (z 1) ^ 2 * (dsF M2 d2 (z 1) * (0 : ℝ) ^ 2 -
            staticAxialMode l h0 z ^ 2 / dadhichG M2 (z 1)) ≠ 0 := by
      simpa using hnd
    let fam := axialMetricFamily V (dsF M2 d2) (dadhichG M2) (staticAxialMode l h0)
      (fun _ ↦ 0) δ hδ hfV hgV (fun z hz ↦ contDiffAt_staticAxialMode (hh0 z hz))
      (fun _ _ ↦ contDiffAt_const) hregV hnd'
    let B := (trivializationAt E4 (TangentSpace I4 : V → Type _) x).basisAt e4Basis
      (mem_baseSet_trivializationAt E4 _ x)
    (HasDerivAt (fun ε ↦ einsteinTensor (fam.metric ε) x (B 0) (B 3) -
        8 * Real.pi * fluidTensorFamilyCase2 V (dsF M2 d2) (dadhichG M2)
          (fun _ ↦ 0) (dsPr M2 d2) (dsPtExact M2 d2)
          (staticAxialMode l h0) (fun _ ↦ 0) δ ε x (B 0) (B 3)) 0 0 →
      masterFluidLHS2 (dadhichG M2) (fun _ ↦ 0) (dsPr M2 d2) l h0
        (deriv h0) (deriv (deriv h0)) (x.1 1) = 0) ∧
    (∀ h00 h00' h00'' h01 h01' h01'' : ℝ → ℝ,
      masterFluidLHS2 (dadhichG M2) (fun _ ↦ 0) (dsPr M2 0) l
        (fun s ↦ h00 s + 0 * h01 s) (fun s ↦ h00' s + 0 * h01' s)
        (fun s ↦ h00'' s + 0 * h01'' s) (x.1 1) = 0 →
      HasDerivAt (fun s ↦ masterFluidLHS2 (dadhichG M2) (fun _ ↦ 0) (dsPr M2 s) l
        (fun u ↦ h00 u + s * h01 u) (fun u ↦ h00' u + s * h01' u)
        (fun u ↦ h00'' u + s * h01'' u) (x.1 1)) 0 0 →
      diffOpOApply M2 l h00 h00'' (x.1 1) = 0 ∧
        diffOpOApply M2 l h01 h01'' (x.1 1) = sourceSD M2 h00 h00' (x.1 1)) := by
  intro hfV hgV hregV hnd' fam B
  have hx_ext := mem_dadhichExterior_iff.mp (hV x.2)
  have hG_ext := einsteinOp_dsMetric M2 d2 hM2 hd2 ⟨x.1, hV x.2⟩
  have h_coeff (k : Fin 4) :
      B.repr (einsteinOp (wormholeMetric V (dsF M2 d2) (dadhichG M2) hfV hgV hregV) x (B k)) k =
        (8 * Real.pi) * (![-(0 : ℝ), dsPr M2 d2 (x.1 1), dsPtExact M2 d2 (x.1 1),
          dsPtExact M2 d2 (x.1 1)] k) := by
    have hcomp := congrArg (fun op ↦
        ((trivializationAt E4 (TangentSpace I4 : dadhichExterior M2 → Type _)
            ⟨x.1, hV x.2⟩).basisAt e4Basis
          (mem_baseSet_trivializationAt E4 _ ⟨x.1, hV x.2⟩)).repr
          (op (((trivializationAt E4 (TangentSpace I4 : dadhichExterior M2 → Type _)
              ⟨x.1, hV x.2⟩).basisAt e4Basis
            (mem_baseSet_trivializationAt E4 _ ⟨x.1, hV x.2⟩)) k)) k) hG_ext
    simp only [LinearMap.smul_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      at hcomp
    rw [dsMetric_eq, anisotropicFluidOp_repr] at hcomp
    simp only [Matrix.diagonal_apply_eq] at hcomp
    dsimp only [B]
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · rw [einsteinOp_tt] at hcomp ⊢; simpa using hcomp
    · rw [einsteinOp_rr] at hcomp ⊢; simpa using hcomp
    · rw [einsteinOp_thetatheta] at hcomp ⊢; simpa using hcomp
    · rw [einsteinOp_phiphi_eq_thetatheta, einsteinOp_thetatheta] at hcomp ⊢; simpa using hcomp
  refine ⟨fun heq ↦ masterFluidLHS2_eq_zero_of_linearized_einstein_03 V (dsF M2 d2) (dadhichG M2)
      (fun _ ↦ 0) (dsPr M2 d2) (dsPtExact M2 d2) h0 l δ hδ hfV hgV hh0 hregV hnd x hS
      (by simpa using h_coeff 0) (by simpa using h_coeff 1) (by simpa using h_coeff 2) heq,
    fun h00 h00' h00'' h01 h01' h01'' hval hder ↦
      order_one_eq_sourceSD_of_masterFluidLHS2 M2 l h00 h00' h00'' h01 h01' h01'' (x.1 1)
        hM2 hx_ext.1 hval hder⟩

/-- Evaluation of the exact `O(δ²)` Damour–Solodukhin source `sourceSD` on the `l = 2` background
mode `h00Mode A M₂` (`r > 2 M₂ > 0`): `sourceSD = -A * M₂ / (1 - 2 * M₂ / r)`. -/
theorem sourceSD_h00Mode (A M2 : ℝ) {r : ℝ} (hM2 : 0 < M2) (hr : 2 * M2 < r) :
    sourceSD M2 (h00Mode A M2) (deriv (h00Mode A M2)) r = -A * M2 / (1 - 2 * M2 / r) := by
  have hr0 : r ≠ 0 := by linarith
  have hrm : r - 2 * M2 ≠ 0 := by linarith
  rw [sourceSD_def, h00Mode_eq_poly, (hasDerivAt_h00Mode A M2 r).deriv]
  field_simp [hr0, hrm]; ring

/-- Discrepancy with `main.tex:352`: for `A ≠ 0` and `r > 2 M₂ > 0`, the exact `O(δ²)` source
`sourceSD` on `h00Mode A M₂` is strictly distinct from the paper's constant source `A * M₂`. -/
theorem sourceSD_ne_paper (A M2 r : ℝ) (hA : A ≠ 0) (hM2 : 0 < M2) (hr : 2 * M2 < r) :
    sourceSD M2 (h00Mode A M2) (deriv (h00Mode A M2)) r ≠ A * M2 := by
  rw [sourceSD_h00Mode A M2 hM2 hr]
  have hg : 0 < 1 - 2 * M2 / r := by rw [sub_pos, div_lt_one (by linarith)]; exact hr
  intro heq
  have hmul : -A * M2 = A * M2 * (1 - 2 * M2 / r) := (div_eq_iff hg.ne').mp heq
  exact mul_ne_zero hA hM2.ne' ((mul_eq_zero.mp (by linarith :
    A * M2 * (2 - 2 * M2 / r) = 0)).resolve_right (by linarith))

/-! ### 4. Paper's Equation `O[h₀₁] = A M₂` (`main.tex:352–364`) -/

/-- Closed-form `O(δ²)` perturbation `h₀₁` stated in `main.tex:355–359` for `O[h₀₁] = A M₂`. -/
def h01DSPaper (A M2 q1 q2 r : ℝ) : ℝ :=
  -(A * r ^ 3 / 8) + q1 * r ^ 2 * (r - 2 * M2) -
    q2 * r ^ 4 / (8 * M2 ^ 5 * r) * (1 - 2 * M2 / r) * Real.log (1 - 2 * M2 / r) +
    q2 * (4 * M2 ^ 4 + 4 * M2 ^ 3 * r + 6 * M2 ^ 2 * r ^ 2 - 6 * M2 * r ^ 3) /
      (24 * M2 ^ 5 * r)

theorem h01DSPaper_def (A M2 q1 q2 r : ℝ) :
    h01DSPaper A M2 q1 q2 r =
      -(A * r ^ 3 / 8) + q1 * r ^ 2 * (r - 2 * M2) -
        q2 * r ^ 4 / (8 * M2 ^ 5 * r) * (1 - 2 * M2 / r) * Real.log (1 - 2 * M2 / r) +
        q2 * (4 * M2 ^ 4 + 4 * M2 ^ 3 * r + 6 * M2 ^ 2 * r ^ 2 - 6 * M2 * r ^ 3) /
          (24 * M2 ^ 5 * r) := by rfl

private def logPolyDS (M K a3 a2 a1 a0 am1 t : ℝ) : ℝ :=
  K * (t ^ 3 - 2 * M * t ^ 2) * Real.log (1 - 2 * M / t) +
    (a3 * t ^ 3 + a2 * t ^ 2 + a1 * t + a0) + am1 / t

private lemma hasDerivAt_log_one_sub_two_div_ds {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 - 2 * M / t)) (2 * M / (r * (r - 2 * M))) r := by
  have hr0 : r ≠ 0 := by linarith
  have hrm : r - 2 * M ≠ 0 := by linarith
  have hg : 0 < 1 - 2 * M / r := by rw [sub_pos, div_lt_one (by linarith)]; exact hr
  have hdiv : HasDerivAt (fun t : ℝ ↦ 1 - 2 * M / t) (2 * M / r ^ 2) r := by
    refine ((hasDerivAt_const r (1 : ℝ)).fun_sub
      ((hasDerivAt_const r (2 * M)).fun_div (hasDerivAt_id' r) hr0)).congr_deriv ?_
    ring
  refine (hdiv.log hg.ne').congr_deriv ?_
  field_simp [hr0, hrm]

private lemma hasDerivAt_logPolyDS (M K a3 a2 a1 a0 am1 : ℝ) {r : ℝ} (hM : 0 < M)
    (hr : 2 * M < r) :
    HasDerivAt (logPolyDS M K a3 a2 a1 a0 am1)
      (K * ((3 * r ^ 2 - 4 * M * r) * Real.log (1 - 2 * M / r) + 2 * M * r) +
        (3 * a3 * r ^ 2 + 2 * a2 * r + a1 - am1 / r ^ 2)) r := by
  have hr0 : r ≠ 0 := by linarith
  have hcu : HasDerivAt (fun t : ℝ ↦ t ^ 3 - 2 * M * t ^ 2) (3 * r ^ 2 - 4 * M * r) r := by
    refine ((hasDerivAt_pow 3 r).fun_sub ((hasDerivAt_pow 2 r).const_mul (2 * M))).congr_deriv ?_
    norm_num; ring
  have hp3 : HasDerivAt (fun t : ℝ ↦ a3 * t ^ 3 + a2 * t ^ 2 + a1 * t + a0)
      (3 * a3 * r ^ 2 + 2 * a2 * r + a1) r := by
    refine ((((hasDerivAt_pow 3 r).const_mul a3).fun_add
      ((hasDerivAt_pow 2 r).const_mul a2)).fun_add
      ((hasDerivAt_id r).const_mul a1)).add_const a0 |>.congr_deriv ?_
    norm_num; ring
  have hinv : HasDerivAt (fun t : ℝ ↦ am1 / t) (-am1 / r ^ 2) r :=
    ((hasDerivAt_const r am1).fun_div (hasDerivAt_id' r) hr0).congr_deriv (by ring)
  refine (((((hcu.fun_mul (hasDerivAt_log_one_sub_two_div_ds hM hr)).const_mul K).fun_add
    hp3).fun_add hinv).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by dsimp [logPolyDS]; ring)
  have hr2 : r - M * 2 ≠ 0 := by linarith
  field_simp [hr0, hr2, (by linarith : r - 2 * M ≠ 0)]; ring

private lemma diffOpO_logPolyDS (M K a3 a2 a1 a0 am1 : ℝ) {r : ℝ} (hM : 0 < M)
    (hr : 2 * M < r) :
    diffOpO M 2 (logPolyDS M K a3 a2 a1 a0 am1) r =
      (-8 * a3 * M - 4 * a2 + 8 * K * M) + (-6 * a1 - 12 * K * M ^ 2) / r +
        (4 * a1 * M - 6 * a0) / r ^ 2 + (4 * a0 * M - 4 * am1) / r ^ 3 := by
  have hr0 : r ≠ 0 := by linarith
  have hq : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 4 * M * t) (6 * r - 4 * M) r := by
    refine (((hasDerivAt_pow 2 r).const_mul 3).fun_sub
      ((hasDerivAt_id r).const_mul (4 * M))).congr_deriv ?_
    norm_num; ring
  have hpoly1 : HasDerivAt (fun t : ℝ ↦ 3 * a3 * t ^ 2 + 2 * a2 * t + a1 - am1 / t ^ 2)
      (6 * a3 * r + 2 * a2 + 2 * am1 / r ^ 3) r := by
    have h1 := (((hasDerivAt_pow 2 r).const_mul (3 * a3)).fun_add
      ((hasDerivAt_id r).const_mul (2 * a2))).add_const a1
    have h2 : HasDerivAt (fun t : ℝ ↦ am1 / t ^ 2) (-2 * am1 / r ^ 3) r := by
      refine ((hasDerivAt_const r am1).fun_div (hasDerivAt_pow 2 r)
        (pow_ne_zero 2 hr0)).congr_deriv ?_
      norm_num; field_simp [hr0]
    refine (h1.fun_sub h2).congr_deriv ?_; norm_num; ring
  have hd2 := (((hq.fun_mul (hasDerivAt_log_one_sub_two_div_ds hM hr)).fun_add
    ((hasDerivAt_id' r).const_mul (2 * M))).const_mul K).fun_add hpoly1
  have hev : deriv (logPolyDS M K a3 a2 a1 a0 am1) =ᶠ[𝓝 r] fun t ↦
      K * ((3 * t ^ 2 - 4 * M * t) * Real.log (1 - 2 * M / t) + 2 * M * t) +
        (3 * a3 * t ^ 2 + 2 * a2 * t + a1 - am1 / t ^ 2) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht ↦
      (hasDerivAt_logPolyDS M K a3 a2 a1 a0 am1 hM ht).deriv
  rw [diffOpO_def, hev.deriv_eq, hd2.deriv, logPolyDS]
  norm_num; field_simp [hr0, (by linarith : r - 2 * M ≠ 0)]; ring

private lemma eqOn_h01DSPaper_logPoly (A M2 q1 q2 : ℝ) (hM2 : 0 < M2) :
    Set.EqOn (h01DSPaper A M2 q1 q2)
      (logPolyDS M2 (-q2 / (8 * M2 ^ 5)) (-A / 8 + q1) (-2 * q1 * M2 - q2 / (4 * M2 ^ 4))
        (q2 / (4 * M2 ^ 3)) (q2 / (6 * M2 ^ 2)) (q2 / (6 * M2))) (Set.Ioi (2 * M2)) := by
  intro r hr
  have hr0 : r ≠ 0 := by linarith [mem_Ioi.mp hr]
  rw [h01DSPaper_def, logPolyDS]; field_simp [hM2.ne', hr0]; ring

/-- `h01DSPaper` solves the paper's stated equation `O[h₀₁] = A M₂` (`main.tex:352–359`) on
`r > 2 * M₂ > 0`. -/
theorem diffOpO_h01DSPaper (A M2 q1 q2 : ℝ) (hM2 : 0 < M2) {r : ℝ} (hr : 2 * M2 < r) :
    diffOpO M2 2 (h01DSPaper A M2 q1 q2) r = A * M2 := by
  have hr0 : r ≠ 0 := by linarith
  have heq := eqOn_h01DSPaper_logPoly A M2 q1 q2 hM2
  have hev : h01DSPaper A M2 q1 q2 =ᶠ[𝓝 r]
      logPolyDS M2 (-q2 / (8 * M2 ^ 5)) (-A / 8 + q1) (-2 * q1 * M2 - q2 / (4 * M2 ^ 4))
        (q2 / (4 * M2 ^ 3)) (q2 / (6 * M2 ^ 2)) (q2 / (6 * M2)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr) fun _ hs ↦ heq hs
  rw [diffOpO_def, hev.eq_of_nhds, hev.deriv.deriv_eq, ← diffOpO_def,
    diffOpO_logPolyDS _ _ _ _ _ _ _ hM2 hr]
  field_simp [hM2.ne', hr0]; ring

/-- Throat derivative regularity for `h01DSPaper`: `deriv (h01DSPaper A M₂ q₁ q₂)` has a finite
right limit as `r → (2 M₂)+` if and only if `q₂ = 0` (`main.tex:360`). -/
theorem throat_regularity_h01DSPaper_iff (A M2 q1 q2 : ℝ) (hM2 : 0 < M2) :
    (∃ L : ℝ, Tendsto (deriv (h01DSPaper A M2 q1 q2)) (𝓝[>] (2 * M2)) (𝓝 L)) ↔ q2 = 0 := by
  let K := -q2 / (8 * M2 ^ 5)
  let restFn : ℝ → ℝ := fun r ↦ K * (2 * M2 * r) + (3 * (-A / 8 + q1) * r ^ 2 +
    2 * (-2 * q1 * M2 - q2 / (4 * M2 ^ 4)) * r + q2 / (4 * M2 ^ 3) - q2 / (6 * M2) / r ^ 2)
  have hev_deriv : deriv (h01DSPaper A M2 q1 q2) =ᶠ[𝓝[>] (2 * M2)]
      fun r ↦ (K * (3 * r ^ 2 - 4 * M2 * r)) * Real.log (1 - 2 * M2 / r) + restFn r := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 2 * M2 < r)
    have hev : h01DSPaper A M2 q1 q2 =ᶠ[𝓝 r] logPolyDS M2 K (-A / 8 + q1)
        (-2 * q1 * M2 - q2 / (4 * M2 ^ 4)) (q2 / (4 * M2 ^ 3)) (q2 / (6 * M2 ^ 2))
        (q2 / (6 * M2)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hr) fun _ hs ↦
        eqOn_h01DSPaper_logPoly A M2 q1 q2 hM2 hs
    rw [hev.deriv_eq, (hasDerivAt_logPolyDS M2 K _ _ _ _ _ hM2 hr).deriv]
    dsimp [restFn]; ring
  have h2M_ne : 2 * M2 ≠ 0 := mul_ne_zero two_ne_zero hM2.ne'
  have hrest_lim : Tendsto restFn (𝓝[>] (2 * M2)) (𝓝 (restFn (2 * M2))) :=
    (show ContinuousAt restFn (2 * M2) by
      dsimp [restFn]; fun_prop (disch := simp [h2M_ne])).tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · rintro ⟨L, hL⟩; by_contra hq2
    have hcoeff_lim : Tendsto (fun r ↦ K * (3 * r ^ 2 - 4 * M2 * r)) (𝓝[>] (2 * M2))
        (𝓝 (-(q2 / (2 * M2 ^ 3)))) := by
      have hc : ContinuousAt (fun r ↦ K * (3 * r ^ 2 - 4 * M2 * r)) (2 * M2) := by fun_prop
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; dsimp [K]; field_simp [hM2.ne']; ring
    have hlog_lim : Tendsto (fun r ↦ Real.log (1 - 2 * M2 / r)) (𝓝[>] (2 * M2)) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨by
        have hc : ContinuousAt (fun r : ℝ ↦ 1 - 2 * M2 / r) (2 * M2) := by
          fun_prop (disch := simp [h2M_ne])
        convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; field_simp [h2M_ne]; ring,
        eventually_of_mem self_mem_nhdsWithin fun r (hr : 2 * M2 < r) ↦ by
          rw [mem_Ioi, sub_pos, div_lt_one (by linarith)]; exact hr⟩)
    have hc_ne : -(q2 / (2 * M2 ^ 3)) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero hq2 (mul_ne_zero two_ne_zero (pow_ne_zero 3 hM2.ne')))
    have hL' : Tendsto (fun r ↦ |(K * (3 * r ^ 2 - 4 * M2 * r)) * Real.log (1 - 2 * M2 / r)|)
        (𝓝[>] (2 * M2)) (𝓝 |L - restFn (2 * M2)|) := by
      simpa using ((hL.congr' hev_deriv).sub hrest_lim).abs
    have hR' : Tendsto (fun r ↦ |(K * (3 * r ^ 2 - 4 * M2 * r)) * Real.log (1 - 2 * M2 / r)|)
        (𝓝[>] (2 * M2)) atTop := by
      simpa only [Function.comp_def, ← abs_mul] using Tendsto.pos_mul_atTop (abs_pos.mpr hc_ne)
        hcoeff_lim.abs (tendsto_abs_atBot_atTop.comp hlog_lim)
    exact not_tendsto_atTop_of_tendsto_nhds hL' hR'
  · intro hq2
    refine ⟨restFn (2 * M2), hrest_lim.congr' ?_⟩
    filter_upwards [hev_deriv] with r hr; rw [hr]; simp [K, hq2]

/-- Total throat-regular solution `h₀[r]` in `main.tex:362`. -/
def h0TotalDSPaper (A M2 q1 d2 r : ℝ) : ℝ :=
  -(A * d2 * r ^ 3) / 8 + (A + d2 * q1) * r ^ 3 * (1 - 2 * M2 / r)

theorem h0TotalDSPaper_def (A M2 q1 d2 r : ℝ) :
    h0TotalDSPaper A M2 q1 d2 r =
      -(A * d2 * r ^ 3) / 8 + (A + d2 * q1) * r ^ 3 * (1 - 2 * M2 / r) := by rfl

/-- Exact decomposition `h0TotalDSPaper = h00Mode + d2 * h01DSPaper` when `q₂ = 0` (`r ≠ 0`). -/
theorem h0TotalDSPaper_eq_add (A M2 q1 d2 : ℝ) {r : ℝ} (hr : r ≠ 0) :
    h0TotalDSPaper A M2 q1 d2 r = h00Mode A M2 r + d2 * h01DSPaper A M2 q1 0 r := by
  rw [h0TotalDSPaper_def, h00Mode_def, h01DSPaper_def]; field_simp [hr]; ring

/-- Black-hole-like throat vanishing `h₀(2 M₂) = 0` for `h0TotalDSPaper` is equivalent to `A = 0`
when `M₂ ≠ 0` and `δ² ≠ 0` (`main.tex:364`). -/
theorem h0TotalDSPaper_throat_eq_zero_iff (A M2 q1 d2 : ℝ) (hM2 : M2 ≠ 0) (hd2 : d2 ≠ 0) :
    h0TotalDSPaper A M2 q1 d2 (2 * M2) = 0 ↔ A = 0 := by
  rw [h0TotalDSPaper_def, div_self (mul_ne_zero two_ne_zero hM2), sub_self, mul_zero, add_zero]
  exact ⟨fun h ↦ (mul_eq_zero.mp (by linarith : A * (d2 * M2 ^ 3) = 0)).resolve_right
    (mul_ne_zero hd2 (pow_ne_zero 3 hM2)), fun h ↦ by simp [h]⟩

/-- Vanishing Love number in the paper's `O[h₀₁] = A M₂` model: under throat regularity `q₂ = 0`,
`h₀₀ + δ² h₀₁` equals `h0TotalDSPaper` up to `O(r⁻⁴)` (`main.tex:360–364`). -/
theorem vanishing_love_ds_paper (A M2 q1 q2 d2 : ℝ) (hM2 : 0 < M2) (hq2 : q2 = 0) :
    (fun r ↦ h00Mode A M2 r + d2 * h01DSPaper A M2 q1 q2 r - h0TotalDSPaper A M2 q1 d2 r)
      =O[atTop] (fun r ↦ r ^ (-4 : ℤ)) := by
  refine IsBigO.of_bound 0 ((eventually_gt_atTop (2 * M2)).mono fun r hr ↦ ?_)
  rw [hq2, ← h0TotalDSPaper_eq_add A M2 q1 d2 (by linarith : 0 < r).ne', sub_self, norm_zero,
    zero_mul]

/-! ### 5. Exact `O(δ²)` ODE `O[h₀₁] = -A M₂ / (1 - 2M₂/r)`, Blow-Up, and Non-Cancellation -/

/-- Exact inner antiderivative `G_D(x)` for the Damour–Solodukhin `O(δ²)` source on `x > 2`:
`G_D'(x) = -x³ / (1 - 2 / x)`. -/
def exactInnerGDS (x : ℝ) : ℝ :=
  -(x ^ 4 / 4 + 2 / 3 * x ^ 3 + 2 * x ^ 2 + 8 * x + 16 * Real.log (x - 2))

theorem exactInnerGDS_def (x : ℝ) :
    exactInnerGDS x =
      -(x ^ 4 / 4 + 2 / 3 * x ^ 3 + 2 * x ^ 2 + 8 * x + 16 * Real.log (x - 2)) := by rfl

/-- Outer variation-of-parameters integral `- ∫ t in Ioi x, exactInnerGDS t / homH0 t ^ 2`. -/
def exactOuterFDS (x : ℝ) : ℝ :=
  - ∫ t in Ioi x, exactInnerGDS t / homH0 t ^ 2

theorem exactOuterFDS_def (x : ℝ) :
    exactOuterFDS x = - ∫ t in Ioi x, exactInnerGDS t / homH0 t ^ 2 := by rfl

/-- Exact unapproximated solution `exactSolutionDS` of `O[h₀₁] = sourceSD` for `x = r / M₂`. -/
def exactSolutionDS (A M2 q1 q2 r : ℝ) : ℝ :=
  A * M2 ^ 3 * (q1 * homH0 (r / M2) + q2 * homH1 (r / M2) +
    homH0 (r / M2) * exactOuterFDS (r / M2))

theorem exactSolutionDS_def (A M2 q1 q2 r : ℝ) :
    exactSolutionDS A M2 q1 q2 r =
      A * M2 ^ 3 * (q1 * homH0 (r / M2) + q2 * homH1 (r / M2) +
        homH0 (r / M2) * exactOuterFDS (r / M2)) := by rfl

private lemma homH0_pos_of_gt_two {x : ℝ} (hx : 2 < x) : 0 < homH0 x := by
  rw [homH0_def]; exact mul_pos (sq_pos_of_pos (by linarith)) (by linarith)

/-- Exact derivative of `exactInnerGDS` on `x > 2`: `exactInnerGDS'(x) = -x³ / (1 - 2 / x)`. -/
theorem hasDerivAt_exactInnerGDS {x : ℝ} (hx : 2 < x) :
    HasDerivAt exactInnerGDS (-x ^ 3 / (1 - 2 / x)) x := by
  have hx0 : x ≠ 0 := by linarith
  have hx2 : x - 2 ≠ 0 := by linarith
  have hg : 1 - 2 / x ≠ 0 := (sub_pos.mpr ((div_lt_one (by linarith)).mpr hx)).ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 4 + 2 / 3 * t ^ 3 + 2 * t ^ 2 + 8 * t)
      (x ^ 3 + 2 * x ^ 2 + 4 * x + 8) x := by
    refine ((((hasDerivAt_pow 4 x).div_const 4).fun_add
      ((hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ))).fun_add
      ((hasDerivAt_pow 2 x).const_mul (2 : ℝ))).fun_add
      ((hasDerivAt_id x).const_mul (8 : ℝ)) |>.congr_deriv ?_
    norm_num; ring
  have hlog : HasDerivAt (fun t : ℝ ↦ 16 * Real.log (t - 2)) (16 / (x - 2)) x := by
    simpa [div_eq_mul_inv] using (((hasDerivAt_id' x).sub_const 2).log hx2).const_mul (16 : ℝ)
  have hfn : exactInnerGDS = fun t ↦
      -((t ^ 4 / 4 + 2 / 3 * t ^ 3 + 2 * t ^ 2 + 8 * t) + 16 * Real.log (t - 2)) :=
    funext exactInnerGDS_def
  rw [hfn]
  refine (h1.fun_add hlog).neg.congr_deriv ?_
  field_simp [hx0, hx2, hg]; ring

private lemma continuousOn_exactInnerGDS_integrand :
    ContinuousOn (fun t ↦ exactInnerGDS t / homH0 t ^ 2) (Ioi 2) := by
  intro t ht
  have ht2 : 2 < t := mem_Ioi.mp ht
  have ht2_ne : t - 2 ≠ 0 := by linarith
  have hH0 : homH0 t ^ 2 ≠ 0 := pow_ne_zero 2 (homH0_pos_of_gt_two ht2).ne'
  have hG : ContinuousAt exactInnerGDS t := by
    rw [show exactInnerGDS = fun u ↦
      -(u ^ 4 / 4 + 2 / 3 * u ^ 3 + 2 * u ^ 2 + 8 * u + 16 * Real.log (u - 2)) from
      funext exactInnerGDS_def]
    fun_prop (disch := exact ht2_ne)
  have hH : ContinuousAt (fun u ↦ homH0 u ^ 2) t := by
    rw [show (fun u ↦ homH0 u ^ 2) = fun u ↦ (u ^ 2 * (u - 2)) ^ 2 by ext u; rw [homH0_def]]
    fun_prop
  exact (hG.div hH hH0).continuousWithinAt

/-- Integrability of `exactInnerGDS t / homH0 t ^ 2` on `Ioi x` for `x > 2`. -/
theorem integrableOn_exactInnerGDS {x : ℝ} (hx : 2 < x) :
    IntegrableOn (fun t ↦ exactInnerGDS t / homH0 t ^ 2) (Ioi x) := by
  have hx0 : 0 < x := by linarith
  have hx2 : 0 < x - 2 := by linarith
  let c : ℝ := 1 - 2 / x
  have hc : 0 < c := sub_pos.mpr ((div_lt_one hx0).mpr hx)
  let K : ℝ := 1 / 4 + 2 / 3 + 2 + 8 + 16 * (|Real.log (x - 2)| + 1)
  refine ((integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hx0).const_mul
    (K / c ^ 2)).mono' ((continuousOn_exactInnerGDS_integrand.mono
    (Ioi_subset_Ioi hx.le)).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
  have ⟨ht_gt, ht2, ht1, ht0⟩ : x < t ∧ 2 < t ∧ 1 ≤ t ∧ 0 < t :=
    ⟨mem_Ioi.mp ht, hx.trans (mem_Ioi.mp ht), by linarith [mem_Ioi.mp ht],
      by linarith [mem_Ioi.mp ht]⟩
  have hlog_bd : |Real.log (t - 2)| ≤ (|Real.log (x - 2)| + 1) * t ^ 4 := by
    by_cases ht3 : t ≤ 3
    · have habs : |Real.log (t - 2)| ≤ |Real.log (x - 2)| := by
        rw [abs_of_nonpos (Real.log_nonpos (by linarith) (by linarith))]
        linarith [Real.log_le_log hx2 (by linarith : x - 2 ≤ t - 2), neg_le_abs (Real.log (x - 2))]
      nlinarith [abs_nonneg (Real.log (x - 2)), one_le_pow₀ ht1 (n := 4)]
    · have hle_t : Real.log (t - 2) ≤ t := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < t - 2)]
      have ht4 : t ≤ t ^ 4 := le_self_pow₀ ht1 (by norm_num)
      rw [abs_of_pos (Real.log_pos (by linarith))]
      nlinarith [abs_nonneg (Real.log (x - 2)), pow_pos ht0 4]
  have hG_bd : |exactInnerGDS t| ≤ K * t ^ 4 := by
    rw [exactInnerGDS_def, abs_neg]
    have hp_nn : 0 ≤ t ^ 4 / 4 + 2 / 3 * t ^ 3 + 2 * t ^ 2 + 8 * t := by positivity
    have hp_le : t ^ 4 / 4 + 2 / 3 * t ^ 3 + 2 * t ^ 2 + 8 * t ≤
        (1 / 4 + 2 / 3 + 2 + 8) * t ^ 4 := by
      have h1 : t ≤ t ^ 4 := le_self_pow₀ ht1 (by norm_num)
      have h2 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ ht1 (by norm_num)
      have h3 : t ^ 3 ≤ t ^ 4 := pow_le_pow_right₀ ht1 (by norm_num)
      linarith
    have a1 := abs_add_le (t ^ 4 / 4 + 2 / 3 * t ^ 3 + 2 * t ^ 2 + 8 * t) (16 * Real.log (t - 2))
    rw [abs_of_nonneg hp_nn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at a1
    dsimp [K]; nlinarith
  have hc_le : c * t ≤ t - 2 := by
    rw [show t - 2 = (1 - 2 / t) * t by field_simp [ht0.ne']]; dsimp [c]
    nlinarith [div_le_div_of_nonneg_left zero_le_two hx0 ht_gt.le]
  have hH_ge : c ^ 2 * t ^ 6 ≤ homH0 t ^ 2 := by
    rw [show c ^ 2 * t ^ 6 = (c * t ^ 3) ^ 2 by ring, homH0_def]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg t]) 2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (homH0_pos_of_gt_two ht2) 2)]
  refine (div_le_div₀ (by positivity) hG_bd (by positivity) hH_ge).trans_eq ?_
  rw [Real.rpow_neg ht0.le]; norm_num; field_simp [hc.ne', ht0.ne']

/-- Derivative of `exactOuterFDS` on `x > 2`. -/
theorem hasDerivAt_exactOuterFDS {x : ℝ} (hx : 2 < x) :
    HasDerivAt exactOuterFDS (exactInnerGDS x / homH0 x ^ 2) x := by
  set y : ℝ := (2 + x) / 2
  let f : ℝ → ℝ := fun t ↦ exactInnerGDS t / homH0 t ^ 2
  have ⟨hy2, hyx⟩ : 2 < y ∧ y < x := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  refine ((intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hyx.le).mpr
      ((integrableOn_exactInnerGDS hy2).mono_set Ioc_subset_Ioi_self))
    (isOpen_Ioi.nhdsWithin_eq (mem_Ioi.mpr hx) ▸
      continuousOn_exactInnerGDS_integrand.stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi x)
    (continuousOn_exactInnerGDS_integrand.continuousAt
      (isOpen_Ioi.mem_nhds hx))).sub_const (∫ t in Ioi y, f t)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hyx) fun z hz ↦ by
      have := intervalIntegral.integral_interval_add_Ioi (integrableOn_exactInnerGDS hy2)
        (integrableOn_exactInnerGDS (hy2.trans hz))
      change -∫ t in Ioi z, f t = (∫ t in y..z, f t) - ∫ t in Ioi y, f t; linarith)

private lemma contDiffAt_homH0_two (x : ℝ) : ContDiffAt ℝ 2 homH0 x := by
  have h : ContDiff ℝ ∞ homH0 := by
    rw [show homH0 = fun t : ℝ ↦ t ^ 2 * (t - 2) from funext homH0_def]
    exact (contDiff_id.pow 2).mul (contDiff_id.sub contDiff_const)
  exact (h.of_le (by simp)).contDiffAt

private lemma contDiffAt_homH1_two {x : ℝ} (hx : 2 < x) : ContDiffAt ℝ 2 homH1 x := by
  have hx0 : x ≠ 0 := by linarith
  have hg : 0 < 1 - 2 / x := by rw [sub_pos, div_lt_one (by linarith)]; exact hx
  have hlog : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.log (1 - 2 / t)) x :=
    (contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hx0)).log hg.ne'
  rw [show homH1 = fun t ↦ t ^ 2 * (t - 2) * Real.log (1 - 2 / t) -
      (4 + 4 * t + 6 * t ^ 2 - 6 * t ^ 3) / (3 * t) by ext t; rw [homH1_def, homH0_def]]
  exact (((contDiffAt_id.pow 2).mul (contDiffAt_id.sub contDiffAt_const)).mul hlog).sub
    ((((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add
      (contDiffAt_const.mul (contDiffAt_id.pow 2))).sub
      (contDiffAt_const.mul (contDiffAt_id.pow 3))).div
      (contDiffAt_const.mul contDiffAt_id) (mul_ne_zero three_ne_zero hx0))

private lemma diffOpONear_add_c2 {M r : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f r) (hg : ContDiffAt ℝ 2 g r) :
    diffOpONear M (fun t ↦ f t + g t) r = diffOpONear M f r + diffOpONear M g r := by
  have hd_ev : deriv (fun t ↦ f t + g t) =ᶠ[𝓝 r] fun t ↦ deriv f t + deriv g t := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with t h1 h2
    exact ((h1.differentiableAt (by norm_num)).hasDerivAt.fun_add
      (h2.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hf2 : DifferentiableAt ℝ (deriv f) r :=
    (hf.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hg2 : DifferentiableAt ℝ (deriv g) r :=
    (hg.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)
  rw [diffOpONear_def, hd_ev.deriv_eq, (hf2.hasDerivAt.fun_add hg2.hasDerivAt).deriv]
  simp only [diffOpONear_def]; ring

/-- Exact unapproximated `O(δ²)` ODE theorem: `exactSolutionDS A M₂ q₁ q₂` solves
`O[h₀₁] = sourceSD M₂ (h00Mode A M₂) (deriv (h00Mode A M₂)) = -A M₂ / (1 - 2M₂/r)`
on `r > 2 M₂ > 0`. -/
theorem diffOpO_exactSolutionDS (A M2 q1 q2 : ℝ) (hM2 : 0 < M2) {r : ℝ} (hr : 2 * M2 < r) :
    diffOpO M2 2 (exactSolutionDS A M2 q1 q2) r =
      sourceSD M2 (h00Mode A M2) (deriv (h00Mode A M2)) r := by
  have hx : 2 < r / M2 := (lt_div_iff₀ hM2).mpr hr
  have hr0 : r ≠ 0 := by linarith
  have hF_c2 : ContDiffAt ℝ 2 exactOuterFDS (r / M2) := by
    have hH_c : ContDiff ℝ ∞ (fun t : ℝ ↦ homH0 t ^ 2) := by
      rw [show (fun t : ℝ ↦ homH0 t ^ 2) = fun t ↦ (t ^ 2 * (t - 2)) ^ 2 by ext t; rw [homH0_def]]
      exact ((contDiff_id.pow 2).mul (contDiff_id.sub contDiff_const)).pow 2
    have hc1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ exactInnerGDS t / homH0 t ^ 2) (Ioi 2) := by
      refine ContDiffOn.div ?_ (hH_c.contDiffOn.of_le (by simp))
        (fun t ht ↦ pow_ne_zero 2 (homH0_pos_of_gt_two ht).ne')
      refine (contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mpr
        ⟨fun t ht ↦ (hasDerivAt_exactInnerGDS ht).differentiableAt.differentiableWithinAt,
         ContinuousOn.congr (f := fun t : ℝ ↦ -t ^ 3 / (1 - 2 / t)) ?_ fun t ht ↦ ?_⟩
      · intro t ht
        have ht0 : t ≠ 0 := by linarith [mem_Ioi.mp ht]
        have hg : 1 - 2 / t ≠ 0 := (sub_pos.mpr ((div_lt_one (by linarith [mem_Ioi.mp ht])).mpr
          ht)).ne'
        exact (by fun_prop (disch := first | exact ht0 | exact hg) :
          ContinuousAt (fun u : ℝ ↦ -u ^ 3 / (1 - 2 / u)) t).continuousWithinAt
      · rw [derivWithin_of_isOpen isOpen_Ioi ht, (hasDerivAt_exactInnerGDS ht).deriv]
    exact ((show (2 : ℕ∞ω) = 1 + 1 by rfl) ▸
      (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
        ⟨fun t ht ↦ (hasDerivAt_exactOuterFDS ht).differentiableAt.differentiableWithinAt,
         by simp, hc1.congr fun t ht ↦ (hasDerivAt_exactOuterFDS ht).deriv⟩).contDiffAt
      (isOpen_Ioi.mem_nhds hx)
  have hH0_c2 := contDiffAt_homH0_two (r / M2)
  have hH1_c2 := contDiffAt_homH1_two hx
  let partH : ℝ → ℝ := fun t ↦ (A * M2 ^ 3) * (homH0 (t / M2) * (q1 + exactOuterFDS (t / M2)))
  let part1 : ℝ → ℝ := fun t ↦ (A * M2 ^ 3 * q2) * homH1 (t / M2)
  have hsol_eq : exactSolutionDS A M2 q1 q2 = fun t ↦ partH t + part1 t := by
    ext t; rw [exactSolutionDS_def]; dsimp [partH, part1]; ring
  have hev_in : (fun t ↦ homH0 t ^ 2 * deriv (fun s ↦ q1 + exactOuterFDS s) t) =ᶠ[𝓝 (r / M2)]
      exactInnerGDS := Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
    dsimp only; rw [deriv_const_add, (hasDerivAt_exactOuterFDS ht).deriv,
      mul_div_cancel₀ _ (pow_ne_zero 2 (homH0_pos_of_gt_two ht).ne')]
  have hOpH : diffOpONear M2 partH r = -A * M2 / (1 - 2 * M2 / r) := by
    rw [show partH = fun t ↦ (A * M2 ^ 3) * (fun s ↦ homH0 s * (q1 + exactOuterFDS s)) (t / M2)
      from rfl, diffOpONear_comp_div hM2.ne' (hH0_c2.mul (contDiffAt_const.add hF_c2)),
      diffOpONear_homH0_mul hx (contDiffAt_const.add hF_c2), hev_in.deriv_eq,
      (hasDerivAt_exactInnerGDS hx).deriv, show 1 - 2 / (r / M2) = 1 - 2 * M2 / r by
        field_simp [hM2.ne']]
    field_simp [hM2.ne', hr0]
  have hOp1 : diffOpONear M2 part1 r = 0 := by
    rw [diffOpONear_comp_div hM2.ne' hH1_c2, diffOpONear_homH1 hx, mul_zero]
  have hpartH_c2 : ContDiffAt ℝ 2 partH r :=
    contDiffAt_const.mul ((hH0_c2.mul (contDiffAt_const.add hF_c2)).comp r
      (contDiffAt_id.div_const M2))
  have hpart1_c2 : ContDiffAt ℝ 2 part1 r :=
    contDiffAt_const.mul (hH1_c2.comp r (contDiffAt_id.div_const M2))
  rw [diffOpO_two_eq_diffOpONear, hsol_eq, diffOpONear_add_c2 hpartH_c2 hpart1_c2,
    hOpH, hOp1, add_zero, sourceSD_h00Mode A M2 hM2 hr]

private lemma tendsto_homH0_mul_exactOuterFDS_atBot :
    Tendsto (fun x ↦ homH0 x * exactOuterFDS x) (𝓝[>] 2) atBot := by
  let b : ℝ := 2 + Real.exp (-20)
  have hexp_lt : Real.exp (-20) < 1 / 4 := by
    have h4 : (4 : ℝ) < Real.exp 20 := by
      have h2_20 : (2 : ℝ) ^ 20 < Real.exp 1 ^ 20 := by gcongr; linarith [Real.exp_one_gt_d9]
      rw [← Real.exp_nat_mul] at h2_20; norm_num at h2_20; linarith
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 20) (by norm_num)]; linarith
  have ⟨hb2, hb3⟩ : 2 < b ∧ b < 9 / 4 :=
    ⟨by dsimp [b]; linarith [Real.exp_pos (-20)], by dsimp [b]; linarith⟩
  have hIoo : Ioo (2 : ℝ) b ∈ 𝓝[>] 2 := Ioo_mem_nhdsGT hb2
  let K : ℝ := (4 / 13) * ((Real.log (b - 2) + 1) / (b - 2)) +
    ∫ t in Ioi b, exactInnerGDS t / homH0 t ^ 2
  have hbound : ∀ x ∈ Ioo (2 : ℝ) b,
      homH0 x * exactOuterFDS x ≤ (16 / 13) * (Real.log (x - 2) + 1) - K * homH0 x := by
    intro x ⟨hx2, hxb⟩
    let g : ℝ → ℝ := fun t ↦ (Real.log (t - 2) + 1) / (t - 2)
    have hg_d : ∀ t ∈ uIcc x b, HasDerivAt g (-Real.log (t - 2) / (t - 2) ^ 2) t := fun t ht ↦ by
      rw [uIcc_of_le hxb.le] at ht
      have ht2 : 0 < t - 2 := by linarith [hx2.trans_le ht.1]
      refine (((((hasDerivAt_id' t).sub_const 2).log ht2.ne').add_const 1).fun_div
        ((hasDerivAt_id' t).sub_const 2) ht2.ne').congr_deriv ?_
      field_simp [ht2.ne']; ring
    have hdg_ii : IntervalIntegrable (fun t ↦ -Real.log (t - 2) / (t - 2) ^ 2) volume x b :=
      ContinuousOn.intervalIntegrable_of_Icc hxb.le fun t ht ↦ by
        have ht2 : 0 < t - 2 := by linarith [hx2.trans_le ht.1]
        fun_prop (disch := positivity)
    have hmono : ∫ t in x..b, (4 / 13 : ℝ) * (-Real.log (t - 2) / (t - 2) ^ 2) ≤
        ∫ t in x..b, exactInnerGDS t / homH0 t ^ 2 := by
      refine intervalIntegral.integral_mono_on hxb.le (hdg_ii.const_mul _)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxb.le).mpr
          ((integrableOn_exactInnerGDS hx2).mono_set Ioc_subset_Ioi_self)) fun t ⟨htx, htb⟩ ↦ ?_
      have ht2 : 2 < t := hx2.trans_le htx
      have htb_log : Real.log (t - 2) ≤ -20 := by
        simpa [Real.log_exp] using Real.log_le_log (by linarith)
          (by dsimp [b] at htb; linarith : t - 2 ≤ Real.exp (-20))
      have hpoly : t ^ 4 / 4 + 2 / 3 * t ^ 3 + 2 * t ^ 2 + 8 * t ≤ 81 := by
        nlinarith [sq_nonneg t, pow_pos (by linarith : 0 < t) 3]
      have hG_ge : -8 * Real.log (t - 2) ≤ exactInnerGDS t := by rw [exactInnerGDS_def]; linarith
      have hH_le : homH0 t ^ 2 ≤ 26 * (t - 2) ^ 2 := by
        rw [homH0_def, mul_pow, show (t ^ 2) ^ 2 = t ^ 4 by ring]
        have h2 : t ^ 2 ≤ (9 / 4) ^ 2 := by nlinarith [htb.trans_lt hb3]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg t]) (sq_nonneg _)
      calc (4 / 13 : ℝ) * (-Real.log (t - 2) / (t - 2) ^ 2)
          = (-8 * Real.log (t - 2)) / (26 * (t - 2) ^ 2) := by
            field_simp [(by linarith : t - 2 ≠ 0)]; ring
        _ ≤ exactInnerGDS t / homH0 t ^ 2 :=
            div_le_div₀ (by linarith) hG_ge (pow_pos (homH0_pos_of_gt_two ht2) 2) hH_le
    have hcalc : ∫ t in x..b, (4 / 13 : ℝ) * (-Real.log (t - 2) / (t - 2) ^ 2) =
        (4 / 13) * (g b - g x) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hg_d hdg_ii]
    have hsplit : exactOuterFDS x = -(∫ t in x..b, exactInnerGDS t / homH0 t ^ 2) -
        ∫ t in Ioi b, exactInnerGDS t / homH0 t ^ 2 := by
      have := intervalIntegral.integral_interval_add_Ioi (integrableOn_exactInnerGDS hx2)
        (integrableOn_exactInnerGDS hb2)
      rw [exactOuterFDS_def]; linarith
    have hF_le : exactOuterFDS x ≤ (4 / 13) * g x - K := by dsimp [K]; linarith
    have hx2_4 : 4 < x ^ 2 := by nlinarith
    have hlog_neg : Real.log (x - 2) + 1 < 0 := by
      have hlt : x - 2 < Real.exp (-20) := by dsimp [b] at hxb; linarith
      have hl : Real.log (x - 2) < -20 := by
        simpa [Real.log_exp] using Real.log_lt_log (by linarith) hlt
      linarith
    have hterm_le : (4 / 13) * homH0 x * g x ≤ (16 / 13) * (Real.log (x - 2) + 1) := by
      have heq : (4 / 13) * homH0 x * g x = (4 / 13) * x ^ 2 * (Real.log (x - 2) + 1) := by
        rw [homH0_def]; dsimp [g]; field_simp [(by linarith : x - 2 ≠ 0)]
      rw [heq]; nlinarith
    calc homH0 x * exactOuterFDS x
        ≤ homH0 x * ((4 / 13) * g x - K) :=
          mul_le_mul_of_nonneg_left hF_le (homH0_pos_of_gt_two hx2).le
      _ = (4 / 13) * homH0 x * g x - K * homH0 x := by ring
      _ ≤ (16 / 13) * (Real.log (x - 2) + 1) - K * homH0 x := sub_le_sub_right hterm_le _
  have hlog_bot : Tendsto (fun x : ℝ ↦ (16 / 13) * (Real.log (x - 2) + 1) - K * homH0 x)
      (𝓝[>] 2) atBot := by
    have hsub_t : Tendsto (fun x : ℝ ↦ x - 2) (𝓝[>] 2) (𝓝 0) := by
      simpa using (show ContinuousAt (fun x : ℝ ↦ x - 2) 2 by fun_prop).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (2 : ℝ) ≤ 𝓝 2)
    have hsub : Tendsto (fun x : ℝ ↦ x - 2) (𝓝[>] 2) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨hsub_t, eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ sub_pos.mpr hx⟩
    have h1 : Tendsto (fun x : ℝ ↦ (16 / 13) * (Real.log (x - 2) + 1)) (𝓝[>] 2) atBot :=
      Filter.Tendsto.const_mul_atBot (by norm_num)
        ((Real.tendsto_log_nhdsGT_zero.comp hsub).atBot_add tendsto_const_nhds)
    have h2 : Tendsto (fun x : ℝ ↦ K * homH0 x) (𝓝[>] 2) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ K * (x ^ 2 * (x - 2))) 2 := by fun_prop
      simpa [homH0_def] using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (2 : ℝ) ≤ 𝓝 2)
    simpa [sub_eq_add_neg] using h1.atBot_add h2.neg
  exact Filter.tendsto_atBot.2 fun C ↦
    ((eventually_of_mem hIoo hbound).and (Filter.tendsto_atBot.1 hlog_bot C)).mono
      fun _ ⟨h1, h2⟩ ↦ h1.trans h2

/-- Throat non-regularity of the exact `O(δ²)` Damour–Solodukhin solution: for `A ≠ 0` and
`0 < M₂`, `exactSolutionDS A M₂ q₁ q₂` has NO finite right limit at `r → (2 M₂)+` for ANY choice
of `(q₁, q₂)` (`Sec. 6` exact `O(δ²)` obstruction). -/
theorem not_tendsto_exactSolutionDS_throat (A M2 q1 q2 : ℝ) (hA : A ≠ 0) (hM2 : 0 < M2) :
    ¬ ∃ L : ℝ, Tendsto (exactSolutionDS A M2 q1 q2) (𝓝[>] (2 * M2)) (𝓝 L) := by
  have hscale : Tendsto (fun r : ℝ ↦ r / M2) (𝓝[>] (2 * M2)) (𝓝[>] 2) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc : ContinuousAt (fun r : ℝ ↦ r / M2) (2 * M2) := by fun_prop
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; field_simp [hM2.ne'],
      eventually_of_mem self_mem_nhdsWithin fun _ hr ↦ (lt_div_iff₀ hM2).mpr hr⟩
  have h0_lim : Tendsto (fun r : ℝ ↦ q1 * homH0 (r / M2)) (𝓝[>] (2 * M2)) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ q1 * (x ^ 2 * (x - 2))) 2 := by fun_prop
    simpa [Function.comp_def, homH0_def] using
      (hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (2 : ℝ) ≤ 𝓝 2)).comp hscale
  have h1_lim : Tendsto (fun r : ℝ ↦ q2 * homH1 (r / M2)) (𝓝[>] (2 * M2)) (𝓝 (2 * q2)) := by
    simpa [Function.comp_def, mul_comm] using (tendsto_homH1_nhdsGT_two.const_mul q2).comp hscale
  have hsum_bot : Tendsto (fun r : ℝ ↦ q1 * homH0 (r / M2) + q2 * homH1 (r / M2) +
      homH0 (r / M2) * exactOuterFDS (r / M2)) (𝓝[>] (2 * M2)) atBot :=
    (h0_lim.add h1_lim).add_atBot (tendsto_homH0_mul_exactOuterFDS_atBot.comp hscale)
  have h_abs_top : Tendsto (fun r ↦ |exactSolutionDS A M2 q1 q2 r|) (𝓝[>] (2 * M2)) atTop := by
    rw [show (fun r ↦ |exactSolutionDS A M2 q1 q2 r|) = fun r ↦ |A * M2 ^ 3| *
      |q1 * homH0 (r / M2) + q2 * homH1 (r / M2) + homH0 (r / M2) * exactOuterFDS (r / M2)| by
        ext r; rw [exactSolutionDS_def, abs_mul]]
    exact (tendsto_abs_atBot_atTop.comp hsum_bot).const_mul_atTop
      (abs_pos.mpr (mul_ne_zero hA (pow_ne_zero 3 hM2.ne')))
  rintro ⟨L, hL⟩; exact not_tendsto_atTop_of_tendsto_nhds hL.abs h_abs_top

private lemma one_lt_log_of_four_le_ds {t : ℝ} (ht : 4 ≤ t) : 1 < Real.log t := by
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

private lemma isLittleO_log_pow_ds {k : ℕ} (hk : 1 ≤ k) : Real.log =o[atTop] (fun x : ℝ ↦ x ^ k) :=
  Real.isLittleO_log_id_atTop.trans_isBigO (IsBigO.of_bound 1 ((eventually_ge_atTop (1 : ℝ)).mono
    fun x hx ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx)] using
      le_self_pow₀ hx (by omega)))

private lemma integrableOn_log_div_pow_seven_ds {x : ℝ} (hx4 : 4 ≤ x) :
    IntegrableOn (fun t ↦ Real.log t / t ^ 7) (Ioi x) ∧
      ∫ t in Ioi x, Real.log t / t ^ 7 = Real.log x / (6 * x ^ 6) + 1 / (36 * x ^ 6) := by
  set g := fun t : ℝ ↦ -(Real.log t / (6 * t ^ 6) + 1 / (36 * t ^ 6))
  have hg_d : ∀ t ∈ Ici x, HasDerivAt g (Real.log t / t ^ 7) t := fun t ht ↦ by
    have htp : 0 < t := by linarith [hx4.trans (mem_Ici.mp ht)]
    exact (((Real.hasDerivAt_log htp.ne').fun_div ((hasDerivAt_pow 6 t).const_mul 6)
      (by positivity)).fun_add ((hasDerivAt_const t (1 : ℝ)).fun_div
      ((hasDerivAt_pow 6 t).const_mul 36) (by positivity))).neg.congr_deriv
      (by field_simp [htp.ne']; ring)
  have hg_t : Tendsto g atTop (𝓝 0) := by
    simpa using (((isLittleO_log_pow_ds (k := 6) (by norm_num)).tendsto_div_nhds_zero.div_const
      6).add ((tendsto_inv_atTop_zero.pow 6).div_const 36)).neg.congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by dsimp [g]; field_simp [ht.ne'])
  have hnn : ∀ t ∈ Ioi x, 0 ≤ Real.log t / t ^ 7 := fun t ht ↦
    div_nonneg (Real.log_nonneg (by linarith [hx4.trans (mem_Ioi.mp ht).le]))
      (pow_nonneg (by linarith [hx4.trans ht.le]) 7)
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hg_d hnn hg_t,
    by simpa [g] using integral_Ioi_of_hasDerivAt_of_nonneg' hg_d hnn hg_t⟩

private lemma exactOuterFDS_asymptotic :
    (fun x ↦ homH0 x * exactOuterFDS x - ((1 / 4) * x ^ 2 + (1 / 3) * x + 8 / 9 +
      (26 / 9) / x + (16 / 5) * Real.log x / x ^ 2 + (308 / 75) / x ^ 2)) =O[atTop]
      (fun x ↦ Real.log x / x ^ 3) := by
  let A (t : ℝ) : ℝ := (1 / 4) * t ^ 2 + (1 / 3) * t + 8 / 9 + (26 / 9) / t +
    (16 / 5) * Real.log t / t ^ 2 + (308 / 75) / t ^ 2
  let A' (t : ℝ) : ℝ := (1 / 2) * t + (1 / 3) - (26 / 9) / t ^ 2 +
    (16 / 5) * (1 - 2 * Real.log t) / t ^ 3 - 2 * (308 / 75) / t ^ 3
  let V (t : ℝ) : ℝ := A t / homH0 t
  let V' (t : ℝ) : ℝ := (homH0 t * A' t - (3 * t ^ 2 - 4 * t) * A t) / homH0 t ^ 2
  let G₀ (t : ℝ) : ℝ := -(t ^ 4 / 4 + 2 / 3 * t ^ 3 + 2 * t ^ 2 + 8 * t + 16 * Real.log t)
  have hV_deriv : ∀ t : ℝ, 2 < t → HasDerivAt V (V' t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := by linarith
    have hA' : HasDerivAt A (A' t) t := by
      have hp := (((hasDerivAt_pow 2 t).const_mul (1 / 4 : ℝ)).fun_add
        ((hasDerivAt_id t).const_mul (1 / 3 : ℝ))).add_const (8 / 9 : ℝ)
      have hd1 : HasDerivAt (fun u : ℝ ↦ (26 / 9 : ℝ) / u) (-(26 / 9) / t ^ 2) t :=
        ((hasDerivAt_const t (26 / 9 : ℝ)).fun_div (hasDerivAt_id' t) ht0).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun u : ℝ ↦ (308 / 75 : ℝ) / u ^ 2) (-2 * (308 / 75) / t ^ 3) t := by
        refine ((hasDerivAt_const t (308 / 75 : ℝ)).fun_div (hasDerivAt_pow 2 t)
          (pow_ne_zero 2 ht0)).congr_deriv ?_
        norm_num; field_simp [ht0]; ring
      exact (((hp.fun_add hd1).fun_add (((Real.hasDerivAt_log ht0).const_mul (16 / 5 : ℝ)).fun_div
        (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0))).fun_add hd2).congr_deriv
        (by dsimp [A']; field_simp [ht0]; ring)
    have hH0 : HasDerivAt homH0 (3 * t ^ 2 - 4 * t) t := by
      rw [show homH0 = fun u ↦ u ^ 3 - 2 * u ^ 2 by ext u; rw [homH0_def]; ring]
      refine ((hasDerivAt_pow 3 t).fun_sub ((hasDerivAt_pow 2 t).const_mul 2)).congr_deriv ?_
      norm_num; ring
    exact (hA'.fun_div hH0 (homH0_pos_of_gt_two ht).ne').congr_deriv (by dsimp [V']; ring)
  have hG_approx : ∀ t : ℝ, 4 ≤ t → |exactInnerGDS t - G₀ t| ≤ 64 / t := fun t ht ↦ by
    have ht0 : 0 < t := by linarith
    have h1mu : 1 / 2 ≤ 1 - 2 / t := by rw [le_sub_comm, div_le_iff₀ ht0]; linarith
    have hid : exactInnerGDS t - G₀ t = -16 * Real.log (1 - 2 / t) := by
      rw [exactInnerGDS_def]; dsimp [G₀]
      rw [show t - 2 = t * (1 - 2 / t) by field_simp [ht0.ne'],
        Real.log_mul ht0.ne' (by linarith)]; ring
    have hlog_bd : |Real.log (1 - 2 / t)| ≤ 4 / t := by
      rw [abs_of_nonpos (Real.log_nonpos (by linarith) (by linarith [div_pos two_pos ht0])),
        ← Real.log_inv]
      refine (Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))).trans ?_
      rw [show (1 - 2 / t)⁻¹ - 1 = (2 / t) / (1 - 2 / t) by
        have h1m : 1 - 2 / t ≠ 0 := by linarith
        rw [eq_div_iff h1m, sub_mul, inv_mul_cancel₀ h1m]; ring]
      exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) h1mu).trans_eq (by ring)
    rw [hid, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    exact (mul_le_mul_of_nonneg_left hlog_bd (by norm_num)).trans_eq (by ring)
  let M : ℝ := 8 * (16 / 5) + |8 * (308 / 75) - 2 * (16 / 5)| + 64
  have hdiff_bd : ∀ t : ℝ, 4 ≤ t →
      |V' t - exactInnerGDS t / homH0 t ^ 2| ≤ 4 * M * (Real.log t / t ^ 7) := fun t ht ↦ by
    have ht0p : 0 < t := by linarith
    have hlog1 : 1 ≤ Real.log t := (one_lt_log_of_four_le_ds ht).le
    have hH0_pos : 0 < homH0 t ^ 2 := pow_pos (homH0_pos_of_gt_two (by linarith)) 2
    have hcancel : homH0 t * A' t - (3 * t ^ 2 - 4 * t) * A t - G₀ t =
        (8 * (16 / 5) * Real.log t + (8 * (308 / 75) - 2 * (16 / 5))) / t := by
      rw [homH0_def]; dsimp [A, A', G₀]; field_simp [ht0p.ne']; ring
    have hnum : |homH0 t * A' t - (3 * t ^ 2 - 4 * t) * A t - exactInnerGDS t| ≤
        M * Real.log t / t := by
      rw [show homH0 t * A' t - (3 * t ^ 2 - 4 * t) * A t - exactInnerGDS t =
          (8 * (16 / 5) * Real.log t + (8 * (308 / 75) - 2 * (16 / 5))) / t -
            (exactInnerGDS t - G₀ t) by linarith]
      refine ((abs_sub _ _).trans (add_le_add ((div_le_div_of_nonneg_right (abs_add_le _ _)
        ht0p.le).trans_eq' (by rw [abs_div, abs_of_pos ht0p])) (hG_approx t ht))).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_pos (by norm_num : (0 : ℝ) < 16 / 5), abs_of_nonneg (zero_le_one.trans hlog1),
        ← add_div]
      exact div_le_div_of_nonneg_right (by dsimp [M]; linarith) ht0p.le
    have hH_ge : t ^ 6 / 4 ≤ homH0 t ^ 2 := by
      rw [homH0_def]; nlinarith [show t ^ 3 / 2 ≤ t ^ 2 * (t - 2) by nlinarith [sq_nonneg t],
        sq_nonneg (t ^ 3 / 2)]
    rw [show V' t - exactInnerGDS t / homH0 t ^ 2 =
        (homH0 t * A' t - (3 * t ^ 2 - 4 * t) * A t - exactInnerGDS t) / homH0 t ^ 2 by
      dsimp [V']; ring, abs_div, abs_of_pos hH0_pos, div_le_iff₀ hH0_pos]
    exact hnum.trans ((mul_le_mul_of_nonneg_left hH_ge (by positivity)).trans_eq'
      (by field_simp [ht0p.ne']))
  have hV_tend : Tendsto V atTop (𝓝 0) := by
    have hi (k : ℕ) : Tendsto (fun t : ℝ ↦ 1 / t ^ (k + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (Nat.succ_ne_zero k))
    simpa using (((((((((hi 0).const_mul (1 / 4)).add ((hi 1).const_mul (1 / 3))).add
      ((hi 2).const_mul (8 / 9))).add ((hi 3).const_mul (26 / 9))).add
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.mul (hi 3)).const_mul (16 / 5))).add
      ((hi 4).const_mul (308 / 75))).mul ((tendsto_const_nhds (x := (1 : ℝ)).sub
        ((hi 0).const_mul 2)).inv₀ (by norm_num))).congr' ((eventually_gt_atTop (2 : ℝ)).mono
          fun t ht ↦ by dsimp [V, A]; rw [homH0_def]; field_simp [show t ≠ 0 by linarith,
            show t - 2 ≠ 0 by linarith]))
  refine IsBigO.of_bound (4 * M * (1 / 6 + 1 / 36)) ((eventually_ge_atTop (4 : ℝ)).mono
    fun x hx4' ↦ ?_)
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := (one_lt_log_of_four_le_ds hx4').le
  have hlog_int := integrableOn_log_div_pow_seven_ds hx4'
  have hdiff_ae : ∀ᵐ t ∂volume.restrict (Ioi x),
      ‖V' t - exactInnerGDS t / homH0 t ^ 2‖ ≤ 4 * M * (Real.log t / t ^ 7) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact hdiff_bd t (hx4'.trans (mem_Ioi.mp ht).le)
  have hV'_int : IntegrableOn V' (Ioi x) := by
    have hV'_c : ContinuousOn V' (Ioi 2) := fun t ht ↦ by
      have ⟨ht0p, ht2p⟩ : 0 < t ∧ 0 < t - 2 := ⟨lt_trans two_pos ht, sub_pos.mpr ht⟩
      dsimp only [V', A, A']; simp only [homH0_def]
      exact (show ContinuousAt _ t by fun_prop (disch := positivity)).continuousWithinAt
    rw [show V' = fun t ↦ (V' t - exactInnerGDS t / homH0 t ^ 2) + exactInnerGDS t / homH0 t ^ 2
      by ext; ring]
    exact ((hlog_int.1.const_mul (4 * M)).mono'
      (((hV'_c.sub continuousOn_exactInnerGDS_integrand).mono
        (Ioi_subset_Ioi (by linarith))).aestronglyMeasurable measurableSet_Ioi) hdiff_ae).add
      (integrableOn_exactInnerGDS (by linarith))
  have hsub : exactOuterFDS x - V x = ∫ t in Ioi x, (V' t - exactInnerGDS t / homH0 t ^ 2) := by
    rw [integral_sub hV'_int (integrableOn_exactInnerGDS (by linarith)),
      show ∫ t in Ioi x, V' t = -V x by
        simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht ↦ hV_deriv t
          (by linarith [hx4'.trans ht])) hV'_int hV_tend, exactOuterFDS_def]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (zero_le_one.trans hlog1) (pow_nonneg hx0.le 3)),
    show homH0 x * exactOuterFDS x - A x = homH0 x * (exactOuterFDS x - V x) by
      dsimp [V]; field_simp [(homH0_pos_of_gt_two (show 2 < x by linarith)).ne'],
    abs_mul, abs_of_pos (homH0_pos_of_gt_two (show 2 < x by linarith)), hsub, ← Real.norm_eq_abs]
  refine (mul_le_mul (show homH0 x ≤ x ^ 3 by rw [homH0_def]; nlinarith [sq_nonneg x])
    ((norm_integral_le_of_norm_le (hlog_int.1.const_mul (4 * M)) hdiff_ae).trans_eq
      (by rw [integral_const_mul, hlog_int.2])) (norm_nonneg _) (by positivity)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right hlog1 (by positivity : (0 : ℝ) ≤ 36 * x ^ 6)))
      (by dsimp [M]; positivity)) (pow_nonneg hx0.le 3)).trans_eq (by field_simp [hx0.ne']))

private lemma not_isLittleO_sum_pow_add_log_ds : ∀ (n : ℕ) (a : ℕ → ℝ) {cLog : ℝ}, cLog ≠ 0 →
    ¬ ((fun x ↦ (∑ i ∈ Finset.range n, a i * x ^ i) + cLog * Real.log x) =o[atTop] Real.log)
  | 0, _a, _c, hc, h => by
    rcases ((isLittleO_iff.mp (by simpa using h) (half_pos (abs_pos.mpr hc))).and
      (Ici_mem_atTop (4 : ℝ))).exists with ⟨x, hbd, hx4⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by linarith [one_lt_log_of_four_le_ds hx4] : 0 < Real.log x)] at hbd
    nlinarith [one_lt_log_of_four_le_ds hx4, abs_pos.mpr hc]
  | 1, a, _c, hc, h => not_isLittleO_sum_pow_add_log_ds 0 a hc
    (by simpa using h.sub ((isLittleO_const_id_atTop (a 0)).comp_tendsto Real.tendsto_log_atTop))
  | n + 2, a, cLog, hc, h => by
    have hsplit : (fun x ↦ a (n + 1) * x ^ (n + 1) + ((∑ i ∈ Finset.range (n + 1), a i * x ^ i)
        + cLog * Real.log x)) =o[atTop] Real.log :=
      h.congr' (Eventually.of_forall fun x ↦ by dsimp only; rw [Finset.sum_range_succ]; ring) .rfl
    have hsum : (fun x : ℝ ↦ ∑ i ∈ Finset.range (n + 1), a i * x ^ i) =o[atTop]
        (fun x : ℝ ↦ x ^ (n + 1)) :=
      (IsLittleO.sum fun i hi ↦ (isLittleO_pow_pow_atTop_of_lt
        (Finset.mem_range.mp hi)).const_mul_left (a i)).congr'
        (Eventually.of_forall fun _t ↦ by simp) .rfl
    have hpow : (fun x : ℝ ↦ a (n + 1) * x ^ (n + 1)) =o[atTop] (fun x : ℝ ↦ x ^ (n + 1)) := by
      simpa using (hsplit.trans (isLittleO_log_pow_ds (Nat.succ_pos n))).sub
        (hsum.add ((isLittleO_log_pow_ds (Nat.succ_pos n)).const_mul_left cLog))
    have han : a (n + 1) = 0 := tendsto_const_nhds_iff.mp (hpow.tendsto_div_nhds_zero.congr'
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦
        mul_div_cancel_right₀ _ (pow_ne_zero (n + 1) (by linarith))))
    exact not_isLittleO_sum_pow_add_log_ds (n + 1) a hc (hsplit.congr'
      (Eventually.of_forall fun x ↦ by dsimp only; rw [han, zero_mul, zero_add]) .rfl)

/-- Non-cancellation of the `(16 / 5) * (Real.log x) / x ^ 2` tail at `x = r / M₂ → ∞` when
`A = 1`: NO choice of integration constants `(q₁, q₂)` and Laurent coefficients
`(a₃, a₂, a₁, a₀, a_{-1}, a_{-2})` yields a pure Laurent expansion up to `o((ln x) / x²)`. -/
theorem no_laurent_cancel_exactSolutionDS (q1 q2 a3 a2 a1 a0 am1 am2 : ℝ) :
    ¬ ((fun x ↦ q1 * homH0 x + q2 * homH1 x + homH0 x * exactOuterFDS x -
        (a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 + am1 / x + am2 / x ^ 2)) =o[atTop]
        (fun x ↦ Real.log x / x ^ 2)) := by
  intro hcand
  have hasymp_o : (fun x ↦ homH0 x * exactOuterFDS x - ((1 / 4) * x ^ 2 + (1 / 3) * x + 8 / 9 +
      (26 / 9) / x + (16 / 5) * Real.log x / x ^ 2 + (308 / 75) / x ^ 2)) =o[atTop]
      (fun x ↦ Real.log x / x ^ 2) :=
    exactOuterFDS_asymptotic.trans_isLittleO (((isBigO_refl (fun x : ℝ ↦ Real.log x / x ^ 3)
      atTop).mul_isLittleO (isLittleO_const_id_atTop (1 : ℝ))).congr'
      (Eventually.of_forall fun _t ↦ by simp) ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
        simp only [id_eq]; field_simp [show x ≠ 0 by linarith]))
  have hH1_o : (fun x ↦ q2 * homH1 x) =o[atTop] (fun x ↦ Real.log x / x ^ 2) :=
    ((homH1_isBigO_inv_sq.const_mul_left q2).mul_isLittleO ((isLittleO_const_id_atTop
      (1 : ℝ)).comp_tendsto Real.tendsto_log_atTop)).congr'
      (Eventually.of_forall fun _t ↦ by simp)
      (Eventually.of_forall fun _t ↦ by simp only [Function.comp_def, id_eq]; ring)
  let coef : ℕ → ℝ := fun
    | 0 => 308 / 75 - am2 | 1 => 26 / 9 - am1 | 2 => 8 / 9 - a0
    | 3 => 1 / 3 - a1 | 4 => -2 * q1 + 1 / 4 - a2 | 5 => q1 - a3 | _ + 6 => 0
  exact not_isLittleO_sum_pow_add_log_ds 6 coef (cLog := 16 / 5) (by norm_num)
    (((isBigO_refl (fun x : ℝ ↦ x ^ 2) atTop).mul_isLittleO ((hcand.sub hasymp_o).sub hH1_o)).congr'
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        dsimp [coef]; rw [homH0_def]; field_simp [show x ≠ 0 by linarith]; ring)
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by field_simp [show x ≠ 0 by linarith]))

end Papers.arxiv_2605_03025
