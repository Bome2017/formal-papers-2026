module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isonormal potentials in
   one degree of freedom", arXiv:2608.24624, https://arxiv.org/abs/2608.24624. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_24624.FormalSeries
public import Papers.arxiv_2608_24624.PotentialEvolutionFormal

import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Analytic Evolution of the Potential

This module formalizes the complex-analytic part of Section 4 of Treschev (*Isonormal potentials
in one degree of freedom*, `arXiv:2608.24624v1`) under standard Lean axioms, building on
`Papers.arxiv_2608_24624.PotentialEvolutionFormal`.

## Main declarations

* `Papers.arxiv_2608_24624.formalCoordAtZero`, `isConvergentCoord_formalCoordAtZero`:
  formal Taylor coordinate at `0` extracted from a local holomorphic coordinate.
* `Papers.arxiv_2608_24624.oddInversePart_const_of_ave_plus_pde`: invariance of
  `oddInversePart` along holomorphic coordinate solutions of the first equation of `\eqref{ave+}`
  (Corollary 4.2).
* `Papers.arxiv_2608_24624.exists_analytic_pde_solution`: convergent formal evolution on
  `[0, δ₀]` and local holomorphic solution `V_sol(x, δ)` of the transport PDE on a uniform disk
  `ball 0 r_x` for `δ ∈ [0, δ₁]` preserving `oddInversePart` (Proposition 4.1 analytic part).

## Source correspondence

* `isonormal_01.tex`, Section 4 (`\label{prop:pde}`, Corollary
  4.2, `\eqref{pde}`, `\eqref{ave+}`).

## Formalization Notes

* See `Papers.arxiv_2608_24624.PotentialEvolutionFormal` and
  `README.md#formalization-notes` for the `\eqref{implicit}` vs `\eqref{pde}` sign
  discrepancy; all analytic theorems here are stated with a general sign parameter `s : ℂ`.
-/

public section

open Filter Function Interval Metric PowerSeries Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_24624

section AnalyticPotentialEvolution

open TauCeti

/-- Formal coordinate at `0` extracted from an origin-preserving function with nonvanishing
derivative at `0`. -/
noncomputable def formalCoordAtZero (f : ℂ → ℂ) (hf0 : f 0 = 0) (hf' : deriv f 0 ≠ 0) :
    FormalCoordinate ℂ where
  toPowerSeries := taylorSeries f 0
  constantCoeff_toPowerSeries := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorSeries, Function.iterate_zero_apply, hf0]
  isUnit_coeff_one := by
    rw [coeff_taylorSeries, Function.iterate_one]; dsimp [Function.swap]; rw [dslope_same]
    exact hf'.isUnit

theorem formalCoordAtZero_def (f : ℂ → ℂ) (hf0 : f 0 = 0) (hf' : deriv f 0 ≠ 0) :
    (formalCoordAtZero f hf0 hf').toPowerSeries = taylorSeries f 0 := by rfl

@[simp]
theorem toPowerSeries_formalCoordAtZero (f : ℂ → ℂ) (hf0 : f 0 = 0) (hf' : deriv f 0 ≠ 0) :
    (formalCoordAtZero f hf0 hf').toPowerSeries = taylorSeries f 0 := by rfl

theorem isConvergentCoord_formalCoordAtZero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0)
    (hf' : deriv f 0 ≠ 0) : IsConvergentCoord (formalCoordAtZero f hf0 hf') := by
  rw [isConvergentCoord_def, toPowerSeries_formalCoordAtZero]
  exact radius_pos_iff_exists_analyticAt.mpr ⟨f, hf, rfl⟩

private lemma coeff_one_taylorSeries_eq_deriv (f : ℂ → ℂ) (c : ℂ) :
    coeff 1 (taylorSeries f c) = deriv f c := by
  rw [coeff_taylorSeries, Function.iterate_one]; dsimp [Function.swap]; rw [dslope_same]

private lemma coeff_taylorSeries_eq_cauchy_integral {f : ℂ → ℂ} {c : ℂ} {R : ℝ≥0} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (n : ℕ) :
    coeff n (taylorSeries f c) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in 0..2 * Real.pi, (circleMap 0 R θ)⁻¹ ^ n * f (circleMap c R θ) := by
  have hp := hf.hasFPowerSeriesOnBall hR
  rw [hp.hasFPowerSeriesAt.coeff_taylorSeries]
  change ((cauchyPowerSeries f c R n) fun _ ↦ 1) = _
  rw [cauchyPowerSeries_apply]
  change (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      (∫ θ in 0..2 * Real.pi, deriv (circleMap c R) θ •
        ((1 / (circleMap c R θ - c)) ^ n • (circleMap c R θ - c)⁻¹ • f (circleMap c R θ))) = _
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hz_ne : circleMap 0 (R : ℝ) θ ≠ 0 := circleMap_ne_center (NNReal.coe_pos.mpr hR).ne'
  rw [deriv_circleMap, circleMap_sub_center]; simp only [smul_eq_mul, one_div]
  field_simp [hz_ne, Complex.I_ne_zero, Real.pi_ne_zero]

private lemma continuous_cauchy_circle_integral {α : Type*} [TopologicalSpace α] {R : ℝ≥0}
    (hR : 0 < R) {g : α → ℝ → ℂ} (hg : Continuous (uncurry g)) (n : ℕ) :
    Continuous fun a ↦
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in 0..2 * Real.pi, (circleMap 0 R θ)⁻¹ ^ n * g a θ :=
  continuous_const.mul <| intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (((((continuous_circleMap 0 R).comp continuous_snd).inv₀
      fun _ ↦ circleMap_ne_center (NNReal.coe_pos.mpr hR).ne').pow n |>.mul hg) :
      Continuous (uncurry fun a θ ↦ (circleMap 0 R θ)⁻¹ ^ n * g a θ)) 0 (2 * Real.pi)

private lemma norm_coeff_taylorSeries_le_of_closedBall {f : ℂ → ℂ} {c : ℂ} {R : ℝ≥0} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) {M : ℝ}
    (hM : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖coeff n (taylorSeries f c)‖ ≤ M * (R : ℝ)⁻¹ ^ n := by
  rw [coeff_taylorSeries_eq_cauchy_integral hR hf n, norm_mul]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hR' : 0 < (R : ℝ) := NNReal.coe_pos.mpr hR
  have hnorm : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hpi.le]
  have hint : ‖∫ θ in 0..2 * Real.pi, (circleMap 0 R θ)⁻¹ ^ n * f (circleMap c R θ)‖ ≤
      (M * (R : ℝ)⁻¹ ^ n) * (2 * Real.pi) := by
    simpa [abs_of_pos hpi] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
        (C := M * (R : ℝ)⁻¹ ^ n) fun θ _ ↦ by
        rw [norm_mul, norm_inv, norm_pow, norm_circleMap_zero, abs_of_pos hR', inv_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (hM _ (sphere_subset_closedBall (circleMap_mem_sphere c hR'.le θ))) (by positivity)
  rw [hnorm]
  calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (M * (R : ℝ)⁻¹ ^ n * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = M * (R : ℝ)⁻¹ ^ n := by field_simp [hpi.ne']

private lemma isEvenSeries_taylorSeries_zero {U : Set ℂ} (hU : IsOpen U) (h0U : (0 : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f U) (hf_even : ∀ z ∈ U, f (-z) = f z) :
    IsEvenSeries (taylorSeries f 0) := by
  have hnegX : taylorSeries (-(id : ℂ → ℂ)) 0 = -X := by
    rw [taylorSeries_neg, Function.id_def]; simpa using (taylorSeries_sub_const (𝕜 := ℂ) (a := 0))
  rw [isEvenSeries_def, ← hnegX,
    ← taylorSeries_comp_zero (hf_an 0 h0U) analyticAt_id.neg neg_zero]
  refine taylorSeries_congr ?_
  filter_upwards [continuous_neg.continuousAt.preimage_mem_nhds
    (by simpa using hU.mem_nhds h0U)] with z hz
  simpa using hf_even (-z) hz ▸ by simp

private lemma continuousOn_coeff_taylorSeries_param {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    {U : Set ℂ} (hU : IsOpen U) {c : ℂ} (hc : c ∈ U)
    {f : ℂ → ℝ → ℂ} (hf_cont : ContinuousOn (uncurry f) (U ×ˢ Icc 0 δ₀))
    (hf_an : ∀ δ ∈ Icc 0 δ₀, AnalyticOnNhd ℂ (fun z ↦ f z δ) U) (n : ℕ) :
    ContinuousOn (fun δ ↦ coeff n (taylorSeries (fun z ↦ f z δ) c)) (Icc 0 δ₀) := by
  obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.mp hU c hc
  let R : ℝ≥0 := ⟨R₀ / 2, by positivity⟩
  have hR_pos : 0 < R := NNReal.coe_pos.mp (by change 0 < R₀ / 2; linarith)
  have hcb_sub : closedBall c R ⊆ U :=
    (closedBall_subset_ball (by change R₀ / 2 < R₀; linarith)).trans hball
  let clamp : ℝ → ℝ := fun t ↦ (Set.projIcc 0 δ₀ hδ₀ t : ℝ)
  have hclamp_cont : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  have hg_cont : Continuous (uncurry fun t θ ↦ f (circleMap c R θ) (clamp t)) :=
    hf_cont.comp_continuous (((continuous_circleMap c R).comp continuous_snd).prodMk
      (hclamp_cont.comp continuous_fst)) fun p ↦
      ⟨hcb_sub (sphere_subset_closedBall
        (circleMap_mem_sphere c (NNReal.coe_pos.mpr hR_pos).le p.2)),
        (Set.projIcc 0 δ₀ hδ₀ p.1).2⟩
  refine (continuous_cauchy_circle_integral hR_pos hg_cont n).continuousOn.congr fun δ hδ ↦ ?_
  rw [coeff_taylorSeries_eq_cauchy_integral hR_pos ((hf_an δ hδ).differentiableOn.mono hcb_sub) n]
  exact congrArg _ (intervalIntegral.integral_congr fun θ _ ↦ by
    simp [clamp, Set.projIcc_of_mem hδ₀ hδ])

private lemma intervalIntegral_swap_of_continuous {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : ℝ → ℝ → ℂ} (hf : Continuous (uncurry f)) :
    (∫ x in 0..a, ∫ y in 0..b, f x y) = ∫ y in 0..b, ∫ x in 0..a, f x y := by
  simp only [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hb]
  refine MeasureTheory.integral_integral_swap ?_
  rw [MeasureTheory.Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma analyticOnNhd_evalAt_of_lt_radius {f : ℂ⟦X⟧} {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < f.radius) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ f.evalAt z) (ball 0 r) := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f
  have hpr : (r : ℝ≥0∞) < p.radius := by rwa [← radius_eq_radius_ofScalars ℂ f]
  have hp := (p.hasFPowerSeriesOnBall (bot_le.trans_lt hpr)).analyticOnNhd
  rw [show p.sum = fun z : ℂ ↦ f.evalAt z from funext fun z ↦ (evalAt_eq_ofScalarsSum f z).symm]
    at hp
  refine hp.mono fun z hz ↦ ?_
  rw [← Metric.eball_coe, Metric.mem_eball] at hz; exact Metric.mem_eball.mpr (hz.trans hpr)

private lemma summable_norm_coeff_evalAt {f : ℂ⟦X⟧} {z : ℂ} (hz : ‖z‖ₑ < f.radius) :
    Summable fun n ↦ ‖coeff n f • z ^ n‖ := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f
  have hmem : z ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right, ← radius_eq_radius_ofScalars ℂ f]; exact hz
  simpa [p, FormalMultilinearSeries.ofScalars, List.prod_ofFn, smul_eq_mul, mul_comm] using
    p.summable_norm_apply hmem

/-- **Corollary 4.2**: for any family of holomorphic coordinates `V_sol : ℂ → ℝ → ℂ` on
`U_x ×ˢ Icc 0 δ₀` solving the first equation of `\eqref{ave+}`
`∂_δ V_sol(x, δ) = s * φ(V_sol(x, δ), δ) * ∂_x V_sol(x, δ)` where `φ(·, δ)` is even and
holomorphic on `U` with `φ(0, δ) = 0`, the odd inverse series `oddInversePart` of the Taylor
coordinate of `V_sol(·, δ)` at `0` is independent of `δ ∈ Icc 0 δ₀`. -/
theorem oddInversePart_const_of_ave_plus_pde {s : ℂ} {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    {U_x U : Set ℂ} (hUx : IsOpen U_x) (h0Ux : (0 : ℂ) ∈ U_x)
    (hU : IsOpen U) (h0U : (0 : ℂ) ∈ U)
    {φ : ℂ → ℝ → ℂ} (hφ_cont : ContinuousOn (uncurry φ) (U ×ˢ Icc 0 δ₀))
    (hφ_an : ∀ δ ∈ Icc 0 δ₀, AnalyticOnNhd ℂ (fun z ↦ φ z δ) U)
    (hφ_zero : ∀ δ ∈ Icc 0 δ₀, φ 0 δ = 0)
    (hφ_even : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ U, φ (-z) δ = φ z δ)
    {V_sol : ℂ → ℝ → ℂ} (hV_cont : ContinuousOn (uncurry V_sol) (U_x ×ˢ Icc 0 δ₀))
    (hV_an : ∀ δ ∈ Icc 0 δ₀, AnalyticOnNhd ℂ (fun x ↦ V_sol x δ) U_x)
    (hV_zero : ∀ δ ∈ Icc 0 δ₀, V_sol 0 δ = 0)
    (hV_deriv : ∀ δ ∈ Icc 0 δ₀, deriv (fun x ↦ V_sol x δ) 0 ≠ 0)
    (hV_maps : ∀ x ∈ U_x, ∀ δ ∈ Icc 0 δ₀, V_sol x δ ∈ U)
    (hV_pde : ∀ x ∈ U_x, ∀ δ ∈ Icc 0 δ₀,
      HasDerivWithinAt (fun t ↦ V_sol x t)
        (s * φ (V_sol x δ) δ * deriv (fun z ↦ V_sol z δ) x)
        (Icc 0 δ₀) δ)
    {δ : ℝ} (hδ : δ ∈ Icc 0 δ₀) :
    oddInversePart (formalCoordAtZero (fun x ↦ V_sol x δ) (hV_zero δ hδ) (hV_deriv δ hδ)) =
      oddInversePart (formalCoordAtZero (fun x ↦ V_sol x 0) (hV_zero 0 ⟨le_rfl, hδ₀⟩)
        (hV_deriv 0 ⟨le_rfl, hδ₀⟩)) := by
  let clamp : ℝ → ℝ := fun t ↦ (Set.projIcc 0 δ₀ hδ₀ t : ℝ)
  have hclamp_cont : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  have hclamp_mem : ∀ t, clamp t ∈ Icc 0 δ₀ := fun t ↦ (Set.projIcc 0 δ₀ hδ₀ t).2
  let φS : ℝ → ℂ⟦X⟧ := fun t ↦ taylorSeries (fun z ↦ φ z (clamp t)) 0
  have hφS0 : ∀ t, constantCoeff (φS t) = 0 := fun t ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorSeries, Function.iterate_zero_apply,
      hφ_zero _ (hclamp_mem t)]
  have hφS_even : ∀ t, IsEvenSeries (φS t) := fun t ↦
    isEvenSeries_taylorSeries_zero hU h0U (hφ_an _ (hclamp_mem t)) (hφ_even _ (hclamp_mem t))
  have hφS_cont : ∀ n, ContinuousOn (fun t ↦ coeff n (φS t)) (Icc 0 δ₀) := fun n ↦
    (continuousOn_coeff_taylorSeries_param hδ₀ hU h0U hφ_cont hφ_an n).congr fun t ht ↦ by
      simp [φS, clamp, Set.projIcc_of_mem hδ₀ ht]
  let v : ℝ → FormalCoordinate ℂ := fun t ↦
    formalCoordAtZero (fun x ↦ V_sol x (clamp t)) (hV_zero _ (hclamp_mem t))
      (hV_deriv _ (hclamp_mem t))
  suffices hv_pde : ∀ τ ∈ Icc 0 δ₀, ∀ n,
      HasDerivWithinAt (fun t ↦ coeff n (v t).toPowerSeries)
        (coeff n (s • (φS τ).subst (v τ).toPowerSeries * d⁄dX (v τ).toPowerSeries))
        (Icc 0 δ₀) τ by
    have heq := oddInversePart_eq_of_formalPde hδ₀ hφS0 hφS_even hφS_cont hv_pde hδ
    have hvδ : v δ = formalCoordAtZero (fun x ↦ V_sol x δ) (hV_zero δ hδ) (hV_deriv δ hδ) :=
      FormalCoordinate.ext (congrArg (fun f ↦ taylorSeries f 0)
        (funext fun x ↦ by simp [clamp, Set.projIcc_of_mem hδ₀ hδ]))
    have hv0' : v 0 = formalCoordAtZero (fun x ↦ V_sol x 0)
        (hV_zero 0 ⟨le_rfl, hδ₀⟩) (hV_deriv 0 ⟨le_rfl, hδ₀⟩) :=
      FormalCoordinate.ext (congrArg (fun f ↦ taylorSeries f 0)
        (funext fun x ↦ by simp [clamp]))
    rwa [hvδ, hv0'] at heq
  obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.mp hUx 0 h0Ux
  let r_c : ℝ≥0 := ⟨R₀ / 4, by positivity⟩
  have hrc_pos : 0 < r_c := NNReal.coe_pos.mp (by change 0 < R₀ / 4; linarith)
  have hrc_real : 0 < (r_c : ℝ) := NNReal.coe_pos.mpr hrc_pos
  have hcb2_sub : closedBall (0 : ℂ) (2 * (r_c : ℝ)) ⊆ U_x :=
    (closedBall_subset_ball (by change 2 * (R₀ / 4) < R₀; linarith)).trans hball
  have hcb_sub : closedBall (0 : ℂ) r_c ⊆ U_x :=
    (closedBall_subset_closedBall (by linarith)).trans hcb2_sub
  let V_dot : ℂ → ℝ → ℂ := fun x t ↦ s * φ (V_sol x t) t * deriv (fun z ↦ V_sol z t) x
  have hcirc_mem : ∀ θ, circleMap 0 (r_c : ℝ) θ ∈ U_x := fun θ ↦
    hcb_sub (sphere_subset_closedBall (circleMap_mem_sphere 0 hrc_real.le θ))
  have hderiv_cont : Continuous (fun p : ℝ × ℝ ↦
      deriv (fun z ↦ V_sol z (clamp p.1)) (circleMap 0 r_c p.2)) := by
    have hw_cont : Continuous (uncurry fun (p : ℝ × ℝ) α ↦
        V_sol (circleMap (circleMap 0 r_c p.2) r_c α) (clamp p.1)) := by
      let map_q : (ℝ × ℝ) × ℝ → ℂ × ℝ :=
        fun q ↦ (circleMap (circleMap 0 (r_c : ℝ) q.1.2) r_c q.2, clamp q.1.1)
      have hmap_cont : Continuous map_q := by
        have heq : map_q =
            fun q ↦ (circleMap 0 (r_c : ℝ) q.1.2 + circleMap 0 (r_c : ℝ) q.2, clamp q.1.1) := by
          funext q
          simp [map_q, circleMap]
        rw [heq]
        exact (((continuous_circleMap 0 r_c).comp (continuous_snd.comp continuous_fst)).add
          ((continuous_circleMap 0 r_c).comp continuous_snd)).prodMk
          (hclamp_cont.comp (continuous_fst.comp continuous_fst))
      exact hV_cont.comp_continuous hmap_cont fun q ↦ by
        refine ⟨hcb2_sub (mem_closedBall_zero_iff.mpr ?_), hclamp_mem q.1.1⟩
        change ‖circleMap (circleMap 0 (r_c : ℝ) q.1.2) r_c q.2‖ ≤ 2 * (r_c : ℝ)
        rw [show circleMap (circleMap 0 (r_c : ℝ) q.1.2) r_c q.2 =
            circleMap 0 (r_c : ℝ) q.1.2 + circleMap 0 (r_c : ℝ) q.2 from (by simp [circleMap])]
        calc ‖circleMap 0 (r_c : ℝ) q.1.2 + circleMap 0 (r_c : ℝ) q.2‖
              ≤ ‖circleMap 0 (r_c : ℝ) q.1.2‖ + ‖circleMap 0 (r_c : ℝ) q.2‖ := norm_add_le _ _
          _ = 2 * (r_c : ℝ) := by simp [norm_circleMap_zero, abs_of_pos hrc_real, two_mul]
    refine (continuous_cauchy_circle_integral hrc_pos hw_cont 1).congr fun p ↦ ?_
    have hcb_z : closedBall (circleMap 0 (r_c : ℝ) p.2) r_c ⊆ U_x := fun w hw ↦
      hcb2_sub (mem_closedBall_zero_iff.mpr <| by
        rw [mem_closedBall, dist_eq_norm] at hw
        have := norm_add_le (w - circleMap 0 (r_c : ℝ) p.2) (circleMap 0 (r_c : ℝ) p.2)
        rw [sub_add_cancel, norm_circleMap_zero, abs_of_pos hrc_real] at this; linarith)
    rw [← coeff_one_taylorSeries_eq_deriv, coeff_taylorSeries_eq_cauchy_integral hrc_pos
      ((hV_an _ (hclamp_mem p.1)).differentiableOn.mono hcb_z) 1]
  have hVdot_cont : Continuous (fun p : ℝ × ℝ ↦ V_dot (circleMap 0 r_c p.2) (clamp p.1)) := by
    have hV_c : Continuous (fun p : ℝ × ℝ ↦ V_sol (circleMap 0 r_c p.2) (clamp p.1)) :=
      hV_cont.comp_continuous (((continuous_circleMap 0 r_c).comp continuous_snd).prodMk
        (hclamp_cont.comp continuous_fst)) fun p ↦ ⟨hcirc_mem p.2, hclamp_mem p.1⟩
    exact (continuous_const.mul (hφ_cont.comp_continuous (hV_c.prodMk
      (hclamp_cont.comp continuous_fst)) fun p ↦
      ⟨hV_maps _ (hcirc_mem p.2) _ (hclamp_mem p.1), hclamp_mem p.1⟩)).mul hderiv_cont
  intro τ hτ n
  have hVdot_an : ∀ ξ ∈ Icc 0 δ₀, AnalyticOnNhd ℂ (fun x ↦ V_dot x ξ) U_x := fun ξ hξ x hx ↦
    (analyticAt_const.mul ((hφ_an ξ hξ (V_sol x ξ) (hV_maps x hx ξ hξ)).comp_of_eq
      (hV_an ξ hξ x hx) rfl)).mul (hV_an ξ hξ x hx).deriv
  have hcoeff_ftc : ∀ t ∈ Icc 0 δ₀, coeff n (v t).toPowerSeries = coeff n (v 0).toPowerSeries +
      ∫ ξ in 0..t, coeff n (taylorSeries (fun x ↦ V_dot x (clamp ξ)) 0) := by
    intro t ht
    rw [show (v t).toPowerSeries = taylorSeries (fun x ↦ V_sol x t) 0 by
        simp [v, clamp, Set.projIcc_of_mem hδ₀ ht],
      show (v 0).toPowerSeries = taylorSeries (fun x ↦ V_sol x 0) 0 by simp [v, clamp],
      coeff_taylorSeries_eq_cauchy_integral hrc_pos
        ((hV_an t ht).differentiableOn.mono hcb_sub) n,
      coeff_taylorSeries_eq_cauchy_integral hrc_pos
        ((hV_an 0 ⟨le_rfl, hδ₀⟩).differentiableOn.mono hcb_sub) n]
    have hpt_ftc : ∀ θ : ℝ, V_sol (circleMap 0 r_c θ) t =
        V_sol (circleMap 0 r_c θ) 0 + ∫ ξ in 0..t, V_dot (circleMap 0 r_c θ) (clamp ξ) := by
      intro θ
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (fun ξ hξ ↦ ((hV_pde _ (hcirc_mem θ) ξ ⟨hξ.1, hξ.2.trans ht.2⟩).mono
          (Icc_subset_Icc_right ht.2)).continuousWithinAt)
        (fun ξ hξ ↦ by
          have hξm : ξ ∈ Icc 0 δ₀ := ⟨hξ.1.le, hξ.2.le.trans ht.2⟩
          simpa [clamp, Set.projIcc_of_mem hδ₀ hξm] using
            (hV_pde _ (hcirc_mem θ) ξ hξm).hasDerivAt (Icc_mem_nhds hξ.1 (hξ.2.trans_le ht.2)))
        ((hVdot_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 t)
      dsimp only [Function.comp_apply, id_eq] at hsub; linear_combination -hsub
    let K : ℝ → ℝ → ℂ := fun θ ξ ↦
      (circleMap 0 r_c θ)⁻¹ ^ n * V_dot (circleMap 0 r_c θ) (clamp ξ)
    have hK_cont : Continuous (uncurry K) :=
      ((((continuous_circleMap 0 r_c).comp continuous_fst).inv₀
        fun _ ↦ circleMap_ne_center hrc_real.ne').pow n).mul
        (hVdot_cont.comp (continuous_snd.prodMk continuous_fst))
    have hint_V0 : IntervalIntegrable
        (fun θ ↦ (circleMap 0 r_c θ)⁻¹ ^ n * V_sol (circleMap 0 r_c θ) 0)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((((continuous_circleMap 0 r_c).inv₀ fun _ ↦ circleMap_ne_center hrc_real.ne').pow n).mul
        (hV_cont.comp_continuous ((continuous_circleMap 0 r_c).prodMk continuous_const)
          fun θ ↦ ⟨hcirc_mem θ, ⟨le_rfl, hδ₀⟩⟩)).intervalIntegrable 0 (2 * Real.pi)
    have hcongr :
        (∫ θ in 0..2 * Real.pi, (circleMap 0 r_c θ)⁻¹ ^ n * V_sol (circleMap 0 r_c θ) t) =
        (∫ θ in 0..2 * Real.pi, (circleMap 0 r_c θ)⁻¹ ^ n * V_sol (circleMap 0 r_c θ) 0) +
        ∫ θ in 0..2 * Real.pi, ∫ ξ in 0..t, K θ ξ := by
      rw [← intervalIntegral.integral_add hint_V0
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK_cont
          0 t).intervalIntegrable 0 (2 * Real.pi))]
      exact intervalIntegral.integral_congr fun θ _ ↦ by
        rw [hpt_ftc θ, mul_add, ← intervalIntegral.integral_const_mul]
    rw [hcongr, mul_add, intervalIntegral_swap_of_continuous (by positivity) ht.1 hK_cont,
      ← intervalIntegral.integral_const_mul (2 * Real.pi : ℂ)⁻¹
        (fun ξ ↦ ∫ θ in 0..2 * Real.pi, K θ ξ)]
    exact congrArg _ (intervalIntegral.integral_congr fun ξ _ ↦
      (coeff_taylorSeries_eq_cauchy_integral hrc_pos
        ((hVdot_an _ (hclamp_mem ξ)).differentiableOn.mono hcb_sub) n).symm)
  have hVdot_coeff_cont : Continuous
      (fun ξ ↦ coeff n (taylorSeries (fun x ↦ V_dot x (clamp ξ)) 0)) :=
    (continuous_cauchy_circle_integral hrc_pos hVdot_cont n).congr fun ξ ↦
      (coeff_taylorSeries_eq_cauchy_integral hrc_pos
        ((hVdot_an _ (hclamp_mem ξ)).differentiableOn.mono hcb_sub) n).symm
  have hd_v : HasDerivWithinAt (fun t ↦ coeff n (v t).toPowerSeries)
      (coeff n (taylorSeries (fun x ↦ V_dot x τ) 0)) (Icc 0 δ₀) τ := by
    have hd_int := (hasDerivWithinAt_const τ (Icc 0 δ₀) (coeff n (v 0).toPowerSeries)).fun_add
      (intervalIntegral.integral_hasDerivAt_right
        (hVdot_coeff_cont.intervalIntegrable 0 τ)
        hVdot_coeff_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        hVdot_coeff_cont.continuousAt).hasDerivWithinAt
    simpa [clamp, Set.projIcc_of_mem hδ₀ hτ] using
      hd_int.congr (fun t ht ↦ hcoeff_ftc t ht) (hcoeff_ftc τ hτ)
  have hts_Vdot : taylorSeries (fun x ↦ V_dot x τ) 0 =
      s • (φS τ).subst (v τ).toPowerSeries * d⁄dX (v τ).toPowerSeries := by
    have hV0_an := hV_an τ hτ 0 h0Ux
    have hφ0_an := hφ_an τ hτ 0 h0U
    have hcomp_an : AnalyticAt ℂ (fun x ↦ φ (V_sol x τ) τ) 0 :=
      hφ0_an.comp_of_eq hV0_an (hV_zero τ hτ)
    have hsmul_an : AnalyticAt ℂ (s • fun x ↦ φ (V_sol x τ) τ) 0 :=
      analyticAt_const.smul hcomp_an
    rw [show (fun x ↦ V_dot x τ) = (s • fun x ↦ φ (V_sol x τ) τ) * deriv (fun z ↦ V_sol z τ) by
        ext x; simp [V_dot, mul_assoc],
      taylorSeries_mul hsmul_an hV0_an.deriv,
      taylorSeries_smul, ← hV0_an.derivative_taylorSeries,
      show (fun x ↦ φ (V_sol x τ) τ) = (fun z ↦ φ z τ) ∘ (fun x ↦ V_sol x τ) from rfl,
      taylorSeries_comp_zero hφ0_an hV0_an (hV_zero τ hτ),
      show taylorSeries (fun z ↦ φ z τ) 0 = φS τ from by
        simp [φS, clamp, Set.projIcc_of_mem hδ₀ hτ],
      show taylorSeries (fun x ↦ V_sol x τ) 0 = (v τ).toPowerSeries from by
        simp [v, clamp, Set.projIcc_of_mem hδ₀ hτ] ]
  rwa [hts_Vdot] at hd_v

/-- **Proposition 4.1, convergent formal and local holomorphic solution**:
if `v₀ ∈ ℱ_*` and `φ : ℂ → ℝ → ℂ` is jointly continuous on `U ×ˢ Icc 0 δ₀` (`0 ∈ U` open,
`0 ≤ δ₀`) with `z ↦ φ z δ` even, holomorphic on `U`, and vanishing at `0` for all `δ ∈ Icc 0 δ₀`,
then:
1. the Taylor series `taylorSeries (fun z ↦ φ z δ) 0` is even with zero constant term and
   coefficientwise continuous on `Icc 0 δ₀`;
2. the unique formal coordinate solution `v` of `∂_δ v = s • (φ δ ∘ v) * ∂_x v` with `v 0 = v₀`
   satisfies `IsConvergentCoord (v δ)` and `oddInversePart (v δ) = oddInversePart v₀` on
   `Icc 0 δ₀`;
3. when `0 < δ₀`, there exist `δ₁ ∈ Ioc 0 δ₀`, `r_x > 0`, and a classical solution
   `V_sol : ℂ → ℝ → ℂ` jointly continuous on `ball 0 r_x ×ˢ Icc 0 δ₁`, holomorphic in `x` on
   `ball 0 r_x` with Taylor series `(v δ).toPowerSeries` at `0`, matching `v₀.evalAt` at `δ = 0`,
   mapping into `U`, and solving `∂_δ V_sol(x, δ) = s * φ(V_sol(x, δ), δ) * ∂_x V_sol(x, δ)`. -/
theorem exists_analytic_pde_solution (s : ℂ) (v₀ : FormalCoordinate ℂ)
    (hv₀ : IsConvergentCoord v₀) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) {U : Set ℂ} (hU : IsOpen U)
    (h0U : (0 : ℂ) ∈ U) {φ : ℂ → ℝ → ℂ} (hφ_cont : ContinuousOn (uncurry φ) (U ×ˢ Icc 0 δ₀))
    (hφ_an : ∀ δ ∈ Icc 0 δ₀, AnalyticOnNhd ℂ (fun z ↦ φ z δ) U)
    (hφ_zero : ∀ δ ∈ Icc 0 δ₀, φ 0 δ = 0)
    (hφ_even : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ U, φ (-z) δ = φ z δ) :
    (∀ δ ∈ Icc 0 δ₀, constantCoeff (taylorSeries (fun z ↦ φ z δ) 0) = 0 ∧
      IsEvenSeries (taylorSeries (fun z ↦ φ z δ) 0)) ∧
    (∀ n : ℕ, ContinuousOn (fun δ ↦ coeff n (taylorSeries (fun z ↦ φ z δ) 0)) (Icc 0 δ₀)) ∧
    ∃ v : ℝ → FormalCoordinate ℂ,
      v 0 = v₀ ∧
      (∀ δ ∈ Icc 0 δ₀, ∀ n,
        HasDerivWithinAt (fun t ↦ coeff n (v t).toPowerSeries)
          (coeff n (s • (taylorSeries (fun z ↦ φ z δ) 0).subst (v δ).toPowerSeries *
            d⁄dX (v δ).toPowerSeries))
          (Icc 0 δ₀) δ) ∧
      (∀ u : ℝ → FormalCoordinate ℂ, u 0 = v₀ →
        (∀ δ ∈ Icc 0 δ₀, ∀ n,
          HasDerivWithinAt (fun t ↦ coeff n (u t).toPowerSeries)
            (coeff n (s • (taylorSeries (fun z ↦ φ z δ) 0).subst (u δ).toPowerSeries *
              d⁄dX (u δ).toPowerSeries))
            (Icc 0 δ₀) δ) →
        ∀ δ ∈ Icc 0 δ₀, u δ = v δ) ∧
      (∀ δ ∈ Icc 0 δ₀, IsConvergentCoord (v δ) ∧ oddInversePart (v δ) = oddInversePart v₀) ∧
      (0 < δ₀ →
        ∃ δ₁ ∈ Ioc 0 δ₀, ∃ r_x > 0, ∃ V_sol : ℂ → ℝ → ℂ,
          ContinuousOn (uncurry V_sol) (ball 0 r_x ×ˢ Icc 0 δ₁) ∧
          (∀ δ ∈ Icc 0 δ₁, AnalyticOnNhd ℂ (fun x ↦ V_sol x δ) (ball 0 r_x) ∧
            V_sol 0 δ = 0 ∧
            taylorSeries (fun x ↦ V_sol x δ) 0 = (v δ).toPowerSeries) ∧
          (∀ x ∈ ball 0 r_x, V_sol x 0 = v₀.toPowerSeries.evalAt x) ∧
          ∀ x ∈ ball 0 r_x, ∀ δ ∈ Icc 0 δ₁,
            V_sol x δ ∈ U ∧
            HasDerivWithinAt (fun t ↦ V_sol x t)
              (s * φ (V_sol x δ) δ * deriv (fun z ↦ V_sol z δ) x)
              (Icc 0 δ₁) δ) := by
  classical
  let clamp : ℝ → ℝ := fun t ↦ (Set.projIcc 0 δ₀ hδ₀ t : ℝ)
  have hclamp_cont : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  have hclamp_mem : ∀ t, clamp t ∈ Icc 0 δ₀ := fun t ↦ (Set.projIcc 0 δ₀ hδ₀ t).2
  let φS : ℝ → ℂ⟦X⟧ := fun t ↦ taylorSeries (fun z ↦ φ z (clamp t)) 0
  have hφS_eq : ∀ δ ∈ Icc 0 δ₀, φS δ = taylorSeries (fun z ↦ φ z δ) 0 := fun δ hδ ↦ by
    simp [φS, clamp, Set.projIcc_of_mem hδ₀ hδ]
  have hφS0 : ∀ t, constantCoeff (φS t) = 0 := fun t ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorSeries, Function.iterate_zero_apply,
      hφ_zero _ (hclamp_mem t)]
  have hφS_even : ∀ t, IsEvenSeries (φS t) := fun t ↦
    isEvenSeries_taylorSeries_zero hU h0U (hφ_an _ (hclamp_mem t)) (hφ_even _ (hclamp_mem t))
  have hφ_ts_cont : ∀ n, ContinuousOn (fun δ ↦ coeff n (taylorSeries (fun z ↦ φ z δ) 0))
      (Icc 0 δ₀) := continuousOn_coeff_taylorSeries_param hδ₀ hU h0U hφ_cont hφ_an
  have hφS_cont : ∀ n, Continuous (fun t ↦ coeff n (φS t)) :=
    fun n ↦ (hφ_ts_cont n).comp_continuous hclamp_cont hclamp_mem
  refine ⟨fun δ hδ ↦ ⟨hφS_eq δ hδ ▸ hφS0 δ, hφS_eq δ hδ ▸ hφS_even δ⟩, hφ_ts_cont, ?_⟩
  set w := formalPdeInv s v₀ φS hφS0 hφS_even
  set v := formalPdeSol s v₀ φS hφS0 hφS_even
  obtain ⟨R_U, hRU_pos, hRU_sub⟩ := Metric.isOpen_iff.mp hU 0 h0U
  let r : ℝ≥0 := ⟨R_U / 2, by positivity⟩
  have hr_pos : 0 < r := NNReal.coe_pos.mp (by change 0 < R_U / 2; linarith)
  have hr_real : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr_pos
  have hcb_r : closedBall (0 : ℂ) r ⊆ U :=
    (closedBall_subset_ball (by change R_U / 2 < R_U; linarith)).trans hRU_sub
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall (0 : ℂ) r).prod
    isCompact_Icc).exists_bound_of_continuousOn (hφ_cont.mono (Set.prod_mono_left hcb_r))
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hφ_le_M : ∀ z ∈ closedBall (0 : ℂ) r, ∀ δ ∈ Icc 0 δ₀, ‖φ z δ‖ ≤ M :=
    fun z hz δ hδ ↦ (hM₀ (z, δ) ⟨hz, hδ⟩).trans (le_max_left _ _)
  have hcoeff_φS_le : ∀ t n, ‖coeff n (φS t)‖ ≤ M * (r : ℝ)⁻¹ ^ n := fun t n ↦
    norm_coeff_taylorSeries_le_of_closedBall hr_pos
      ((hφ_an _ (hclamp_mem t)).differentiableOn.mono hcb_r)
      (fun z hz ↦ hφ_le_M z hz _ (hclamp_mem t)) n
  let E : ℝ → ℂ⟦X⟧ := fun δ ↦ PowerSeries.mk fun n ↦ ∫ t in 0..δ, coeff n (φS t)
  have hE_rad : ∀ δ : ℝ, (r : ℝ≥0∞) ≤ (E δ).radius ∧ (r : ℝ≥0∞) ≤ (-s • E δ).radius := fun δ ↦ by
    have hbE : ∀ n, ‖coeff n (E δ)‖ * (r : ℝ) ^ n ≤ M * |δ| := fun n ↦ by
      rw [coeff_mk]
      have hint : ‖∫ t in 0..δ, coeff n (φS t)‖ ≤ (M * (r : ℝ)⁻¹ ^ n) * |δ| := by
        simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ)
          fun t _ ↦ hcoeff_φS_le t n
      calc ‖∫ t in 0..δ, coeff n (φS t)‖ * (r : ℝ) ^ n
            ≤ (M * (r : ℝ)⁻¹ ^ n * |δ|) * (r : ℝ) ^ n :=
              mul_le_mul_of_nonneg_right hint (by positivity)
        _ = M * |δ| * ((r : ℝ)⁻¹ * r) ^ n := by rw [mul_pow]; ring
        _ = M * |δ| := by rw [inv_mul_cancel₀ hr_real.ne', one_pow, mul_one]
    refine ⟨le_radius_of_bound (M * |δ|) hbE, le_radius_of_bound (‖s‖ * (M * |δ|)) fun n ↦ ?_⟩
    rw [neg_smul, map_neg, LinearMap.map_smul, norm_neg, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbE n) (norm_nonneg s)
  have hw_rad_ge : ∀ δ : ℝ,
      min v₀⁻¹.toPowerSeries.radius (r : ℝ≥0∞) ≤ (w δ).toPowerSeries.radius := fun δ ↦ by
    rw [show (w δ).toPowerSeries = v₀⁻¹.toPowerSeries + (-s • E δ) from by
      simp [w, E, sub_eq_add_neg, neg_smul] ]
    exact (min_le_min_left _ (hE_rad δ).2).trans (min_radius_le_radius_add _ _)
  have hv₀_rad : 0 < v₀.toPowerSeries.radius := (isConvergentCoord_def v₀).mp hv₀
  have hv₀_inv_rad : 0 < v₀⁻¹.toPowerSeries.radius := by
    rw [FormalCoordinate.toPowerSeries_inv]
    exact radius_pos_substInvOfIsUnit v₀.constantCoeff_toPowerSeries v₀.isUnit_coeff_one hv₀_rad
  have hv_conv : ∀ δ : ℝ, IsConvergentCoord (v δ) := fun δ ↦ by
    rw [isConvergentCoord_def, show v δ = (w δ)⁻¹ from formalPdeSol_def _ _ _ _ _ _,
      FormalCoordinate.toPowerSeries_inv]
    exact radius_pos_substInvOfIsUnit (w δ).constantCoeff_toPowerSeries (w δ).isUnit_coeff_one
      ((lt_min hv₀_inv_rad (ENNReal.coe_pos.mpr hr_pos)).trans_le (hw_rad_ge δ))
  refine ⟨v, formalPdeSol_zero _ _ _ _ _, ?_, ?_,
    fun δ _ ↦ ⟨hv_conv δ, oddInversePart_formalPdeSol _ _ _ _ _ δ⟩, ?_⟩
  · intro δ hδ n
    simpa [v, hφS_eq δ hδ] using formalPdeSol_hasDerivWithinAt s v₀ hδ₀ hφS0
      hφS_even (fun m ↦ (hφS_cont m).continuousOn) hδ n
  · intro u hu0 hu_pde δ hδ
    exact formalPdeSol_unique hδ₀ hφS0 hφS_even (fun m ↦ (hφS_cont m).continuousOn) hu0
      (fun τ hτ n ↦ by simpa [hφS_eq τ hτ] using hu_pde τ hτ n) δ hδ
  intro hδ₀_pos
  have hE_eval : ∀ z ∈ ball (0 : ℂ) r, ∀ δ ∈ Icc 0 δ₀, (E δ).evalAt z = ∫ t in 0..δ, φ z t := by
    intro z hz δ hδ
    have hz_lt : ‖z‖ < (r : ℝ) := by simpa using hz
    let fn : ℕ → C(ℝ, ℂ) := fun n ↦
      ⟨fun t ↦ coeff n (φS t) * z ^ n, (hφS_cont n).mul continuous_const⟩
    let K_δ : TopologicalSpace.Compacts ℝ := ⟨uIcc 0 δ, isCompact_uIcc⟩
    have hfn_sum : Summable fun n ↦ ‖ContinuousMap.restrict (K_δ : Set ℝ) (fn n)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity)
          ((div_lt_one hr_real).mpr hz_lt)).mul_left M)
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
      change ‖coeff n (φS t.1) * z ^ n‖ ≤ M * (‖z‖ / (r : ℝ)) ^ n
      rw [norm_mul, norm_pow]
      calc ‖coeff n (φS t.1)‖ * ‖z‖ ^ n ≤ (M * (r : ℝ)⁻¹ ^ n) * ‖z‖ ^ n :=
            mul_le_mul_of_nonneg_right (hcoeff_φS_le t.1 n) (by positivity)
        _ = M * (‖z‖ / (r : ℝ)) ^ n := by rw [div_eq_inv_mul, mul_pow]; ring
    have hpt_sum : ∀ t ∈ uIcc 0 δ, ∑' n, fn n t = φ z t := by
      intro t ht; rw [Set.uIcc_of_le hδ.1] at ht
      have ht_mem : t ∈ Icc 0 δ₀ := ⟨ht.1, ht.2.trans hδ.2⟩
      have hp := ((hφ_an t ht_mem).differentiableOn.mono hcb_r).hasFPowerSeriesOnBall hr_pos
      have hsum := hp.hasSum (y := z) (by rwa [Metric.eball_coe]); rw [zero_add] at hsum
      have hterm : (fun n ↦ (cauchyPowerSeries (fun ζ ↦ φ ζ t) 0 r n) fun _ ↦ z) =
          fun n ↦ fn n t := by
        ext n
        rw [show (fun _ : Fin n ↦ z) = fun _ : Fin n ↦ z • (1 : ℂ) by simp,
          ContinuousMultilinearMap.map_smul_univ]
        simp only [Finset.prod_const, Finset.card_fin, smul_eq_mul]
        have hc := hp.hasFPowerSeriesAt.coeff_taylorSeries n
        change coeff n (taylorSeries (fun ζ ↦ φ ζ t) 0) =
          (cauchyPowerSeries (fun ζ ↦ φ ζ t) 0 r n) (fun _ ↦ 1) at hc
        simp only [fn, ContinuousMap.coe_mk, hφS_eq t ht_mem, hc, mul_comm]
      rw [hterm] at hsum; exact hsum.tsum_eq
    rw [evalAt_def]
    calc (∑' n, coeff n (E δ) • z ^ n) = ∑' n, ∫ t in 0..δ, fn n t := by
            congr 1; ext n; simp [E, fn, smul_eq_mul, intervalIntegral.integral_mul_const]
      _ = ∫ t in 0..δ, ∑' n, fn n t :=
            intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hfn_sum
      _ = ∫ t in 0..δ, φ z t := intervalIntegral.integral_congr hpt_sum
  obtain ⟨r_0_real, -, hr0_pos_enn, hr0_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (lt_min (ENNReal.ofReal_pos.mpr (by positivity : 0 < (r : ℝ) / 2)) hv₀_inv_rad)
  have hr0_pos : 0 < r_0_real := ENNReal.ofReal_pos.mp hr0_pos_enn
  let r_0 : ℝ≥0 := ⟨r_0_real, hr0_pos.le⟩
  have hr0_enn : (r_0 : ℝ≥0∞) = ENNReal.ofReal r_0_real := (ENNReal.ofReal_eq_coe_nnreal _).symm
  have hr0_le_half : (r_0 : ℝ) ≤ (r : ℝ) / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (lt_min_iff.mp hr0_lt).1.le
  have hr0_lt_v0inv : (r_0 : ℝ≥0∞) < v₀⁻¹.toPowerSeries.radius :=
    hr0_enn.symm ▸ (lt_min_iff.mp hr0_lt).2
  have hr0_lt_r : (r_0 : ℝ≥0∞) < (r : ℝ≥0∞) := by exact_mod_cast (by linarith : (r_0 : ℝ) < r)
  let W : ℂ → ℝ → ℂ := fun z δ ↦ (w δ).toPowerSeries.evalAt z
  let W₀ : ℂ → ℂ := fun z ↦ v₀⁻¹.toPowerSeries.evalAt z
  have hW_an : ∀ δ : ℝ, AnalyticOnNhd ℂ (fun z ↦ W z δ) (ball 0 r_0) := fun δ ↦
    analyticOnNhd_evalAt_of_lt_radius ((lt_min hr0_lt_v0inv hr0_lt_r).trans_le (hw_rad_ge δ))
  have hW_eq : ∀ z ∈ closedBall (0 : ℂ) r_0, ∀ δ ∈ Icc 0 δ₀,
      W z δ = W₀ z - s * ∫ t in 0..δ, φ z t := fun z hz δ hδ ↦ by
    have hz_enorm : ‖z‖ₑ ≤ (r_0 : ℝ≥0∞) := by
      rw [eNorm_le_coe]; exact NNReal.coe_le_coe.mp (mem_closedBall_zero_iff.mp hz)
    have heval_smul : (-s • E δ).evalAt z = -s * (E δ).evalAt z := by
      rw [evalAt_def, evalAt_def, ← tsum_mul_left]; congr 1; ext n; simp [smul_eq_mul, mul_assoc]
    have hz_in_r : z ∈ ball (0 : ℂ) r := by
      have := mem_closedBall_zero_iff.mp hz; rw [mem_ball_zero_iff]; linarith
    rw [show W z δ = (w δ).toPowerSeries.evalAt z from rfl,
      show (w δ).toPowerSeries = v₀⁻¹.toPowerSeries + (-s • E δ) from by
        simp [w, E, sub_eq_add_neg, neg_smul],
      evalAt_add_of_summable_norm (summable_norm_coeff_evalAt (hz_enorm.trans_lt hr0_lt_v0inv))
        (summable_norm_coeff_evalAt (hz_enorm.trans_lt (hr0_lt_r.trans_le (hE_rad δ).2))),
      heval_smul, hE_eval z hz_in_r δ hδ]
    simp [W₀, sub_eq_add_neg]
  set c₁ : ℂ := coeff 1 v₀⁻¹.toPowerSeries
  have hc₁_ne : c₁ ≠ 0 := v₀⁻¹.isUnit_coeff_one.ne_zero
  have hc₁_pos : 0 < ‖c₁‖ := norm_pos_iff.mpr hc₁_ne
  have hW₀_deriv0 : deriv W₀ 0 = c₁ := by
    rw [← coeff_one_taylorSeries_eq_deriv, taylorSeries_evalAt_of_radius_pos hv₀_inv_rad]
  obtain ⟨ρ_d, hρd_pos, hρd_le⟩ :=
    Metric.continuousAt_iff.mp (analyticAt_of_radius_pos hv₀_inv_rad).deriv.continuousAt
      (‖c₁‖ / 4) (by positivity)
  let r_w : ℝ := min ((r_0 : ℝ) / 3) (ρ_d / 3)
  have hrw_pos : 0 < r_w :=
    lt_min (by linarith [show (r_0 : ℝ) = r_0_real from rfl]) (by positivity)
  have hrw_le_r0 : 2 * r_w < (r_0 : ℝ) := by
    have : r_w ≤ (r_0 : ℝ) / 3 := min_le_left _ _; linarith
  have hcb_rw_r : closedBall (0 : ℂ) r_w ⊆ closedBall (0 : ℂ) r :=
    closedBall_subset_closedBall (by linarith)
  have hcb_rw_2rw : closedBall (0 : ℂ) r_w ⊆ ball (0 : ℂ) (2 * r_w) :=
    closedBall_subset_ball (by linarith)
  have h2rw_r0 : ball (0 : ℂ) (2 * r_w) ⊆ ball (0 : ℂ) r_0 := ball_subset_ball hrw_le_r0.le
  have hW₀_deriv_est : ∀ z ∈ ball (0 : ℂ) (2 * r_w), ‖deriv W₀ z - c₁‖ ≤ ‖c₁‖ / 4 := fun z hz ↦ by
    have hlt := hρd_le (by rw [mem_ball] at hz; linarith [min_le_right ((r_0 : ℝ) / 3) (ρ_d / 3)])
    rw [dist_eq_norm, hW₀_deriv0] at hlt; exact hlt.le
  set ρ_c : ℝ := (r : ℝ) / 4
  have hρc_pos : 0 < ρ_c := by positivity
  set L_P : ℝ := ‖s‖ * M / ρ_c
  have hLP_nonneg : 0 ≤ L_P := by positivity
  let δ₁ : ℝ := min δ₀ (‖c₁‖ / (4 * (L_P + 1)))
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (by positivity)
  have hδ₁_le : δ₁ ≤ δ₀ := min_le_left _ _
  have hLP_δ₁ : L_P * δ₁ ≤ ‖c₁‖ / 4 := by
    have hden : L_P + 1 ≠ 0 := by positivity
    calc L_P * δ₁ ≤ L_P * (‖c₁‖ / (4 * (L_P + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hLP_nonneg
      _ = (L_P / (L_P + 1)) * (‖c₁‖ / 4) := by field_simp [hden]
      _ ≤ 1 * (‖c₁‖ / 4) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = ‖c₁‖ / 4 := one_mul _
  have hW_deriv_est : ∀ δ ∈ Icc 0 δ₁, ∀ z ∈ ball (0 : ℂ) (2 * r_w),
      ‖deriv (fun ζ ↦ W ζ δ) z - c₁‖ ≤ ‖c₁‖ / 2 := by
    intro δ hδ z hz
    have hδ_0 : δ ∈ Icc 0 δ₀ := ⟨hδ.1, hδ.2.trans hδ₁_le⟩
    let P : ℂ → ℂ := fun ζ ↦ -s * (E δ).evalAt ζ
    have hP_an : AnalyticOnNhd ℂ P (ball 0 ((3 : ℝ) / 4 * r)) := by
      let r34 : ℝ≥0 := ⟨(3 : ℝ) / 4 * r, by positivity⟩
      have hr34_lt : (r34 : ℝ≥0∞) < (r : ℝ≥0∞) := by
        exact_mod_cast (show ((3 : ℝ) / 4 * r : ℝ) < r by linarith)
      change AnalyticOnNhd ℂ (fun ζ ↦ -s * (E δ).evalAt ζ) (ball 0 (r34 : ℝ))
      exact analyticOnNhd_const.mul
        (analyticOnNhd_evalAt_of_lt_radius (hr34_lt.trans_le (hE_rad δ).1))
    have hcb_sub_34 : closedBall z ρ_c ⊆ ball 0 ((3 : ℝ) / 4 * r) := fun ζ hζ ↦ by
      rw [mem_closedBall, dist_eq_norm] at hζ; rw [mem_ball_zero_iff] at hz ⊢
      have htri : ‖ζ‖ ≤ ‖ζ - z‖ + ‖z‖ := by simpa using norm_add_le (ζ - z) z
      linarith [show ρ_c = (r : ℝ) / 4 from rfl]
    have hP_bound : ∀ ζ ∈ sphere z ρ_c, ‖P ζ‖ ≤ ‖s‖ * M * δ := fun ζ hζ ↦ by
      have hζ_r : ζ ∈ ball (0 : ℂ) r :=
        ball_subset_ball (by linarith) (hcb_sub_34 (sphere_subset_closedBall hζ))
      change ‖-s * (E δ).evalAt ζ‖ ≤ ‖s‖ * M * δ
      rw [hE_eval ζ hζ_r δ hδ_0, norm_mul, norm_neg]
      have hint : ‖∫ t in 0..δ, φ ζ t‖ ≤ M * δ := by
        simpa [abs_of_nonneg hδ.1] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ) fun t ht ↦ by
            rw [Set.uIoc_of_le hδ.1] at ht
            exact hφ_le_M ζ (ball_subset_closedBall hζ_r) t ⟨ht.1.le, ht.2.trans hδ_0.2⟩
      calc ‖s‖ * ‖∫ t in 0..δ, φ ζ t‖ ≤ ‖s‖ * (M * δ) :=
            mul_le_mul_of_nonneg_left hint (norm_nonneg s)
        _ = ‖s‖ * M * δ := by ring
    have hP_der : ‖deriv P z‖ ≤ L_P * δ := by
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρc_pos
        ⟨hP_an.differentiableOn.mono (ball_subset_closedBall.trans hcb_sub_34),
          by rw [closure_ball z hρc_pos.ne']; exact hP_an.continuousOn.mono hcb_sub_34⟩ hP_bound
      linarith [show ‖s‖ * M * δ / ρ_c = L_P * δ by simp [L_P]; ring]
    have hW_add : (fun ζ ↦ W ζ δ) =ᶠ[𝓝 z] fun ζ ↦ W₀ ζ + P ζ := by
      filter_upwards [isOpen_ball.mem_nhds (h2rw_r0 hz)] with ζ hζ
      rw [hW_eq ζ (ball_subset_closedBall hζ) δ hδ_0,
        ← hE_eval ζ (ball_subset_ball (by linarith) hζ) δ hδ_0]
      simp [P, sub_eq_add_neg]
    rw [hW_add.deriv_eq, deriv_fun_add
      ((analyticOnNhd_evalAt_of_lt_radius hr0_lt_v0inv z (h2rw_r0 hz)).differentiableAt)
      ((hP_an z (hcb_sub_34 (mem_closedBall_self hρc_pos.le))).differentiableAt)]
    have htri : ‖deriv W₀ z + deriv P z - c₁‖ ≤ ‖deriv W₀ z - c₁‖ + ‖deriv P z‖ := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        norm_add_le (deriv W₀ z - c₁) (deriv P z)
    linarith [hW₀_deriv_est z hz, (mul_le_mul_of_nonneg_left hδ.2 hLP_nonneg).trans hLP_δ₁]
  obtain ⟨r_x, -, hrx_pos_enn, hrx_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (lt_min (ENNReal.ofReal_pos.mpr (by positivity : 0 < ‖c₁‖ * r_w / 2)) hv₀_rad)
  have hrx_pos : 0 < r_x := ENNReal.ofReal_pos.mp hrx_pos_enn
  have hrx_le : r_x ≤ ‖c₁‖ * r_w / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (lt_min_iff.mp hrx_lt).1.le
  have hrx_lt_v0 : ENNReal.ofReal r_x < v₀.toPowerSeries.radius := (lt_min_iff.mp hrx_lt).2
  have hW_zero : ∀ δ : ℝ, W 0 δ = 0 := fun δ ↦ by simp [W, (w δ).constantCoeff_toPowerSeries]
  have hT_lip : ∀ δ ∈ Icc 0 δ₁, ∀ x : ℂ, ∀ z₁ ∈ ball (0 : ℂ) (2 * r_w),
      ∀ z₂ ∈ ball (0 : ℂ) (2 * r_w),
      ‖(z₁ - c₁⁻¹ * (W z₁ δ - x)) - (z₂ - c₁⁻¹ * (W z₂ δ - x))‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro δ hδ x z₁ hz₁ z₂ hz₂
    let T : ℂ → ℂ := fun z ↦ z - c₁⁻¹ * (W z δ - x)
    refine (convex_ball (0 : ℂ) (2 * r_w)).norm_image_sub_le_of_norm_deriv_le (f := T)
      (C := (1 / 2 : ℝ)) (fun z hz ↦ differentiableAt_id.sub
        (((hW_an δ z (h2rw_r0 hz)).differentiableAt.sub_const x).const_mul c₁⁻¹))
      (fun z hz ↦ ?_) hz₂ hz₁
    have hT_hd : HasDerivAt T (1 - c₁⁻¹ * deriv (fun ζ ↦ W ζ δ) z) z :=
      (hasDerivAt_id z).sub
        (((hW_an δ z (h2rw_r0 hz)).differentiableAt.hasDerivAt.sub_const x).const_mul c₁⁻¹)
    rw [hT_hd.deriv, show 1 - c₁⁻¹ * deriv (fun ζ ↦ W ζ δ) z =
        -c₁⁻¹ * (deriv (fun ζ ↦ W ζ δ) z - c₁) by field_simp [hc₁_ne]; ring,
      norm_mul, norm_neg, norm_inv]
    calc ‖c₁‖⁻¹ * ‖deriv (fun ζ ↦ W ζ δ) z - c₁‖ ≤ ‖c₁‖⁻¹ * (‖c₁‖ / 2) :=
          mul_le_mul_of_nonneg_left (hW_deriv_est δ hδ z hz) (by positivity)
      _ = 1 / 2 := by field_simp [hc₁_pos.ne']
  have hT_maps : ∀ x ∈ ball (0 : ℂ) r_x, ∀ δ ∈ Icc 0 δ₁, ∀ z ∈ closedBall (0 : ℂ) r_w,
      z - c₁⁻¹ * (W z δ - x) ∈ ball (0 : ℂ) r_w := by
    intro x hx δ hδ z hz
    have hlip := hT_lip δ hδ x z (hcb_rw_2rw hz) 0 (mem_ball_self (by positivity))
    rw [hW_zero δ, sub_zero] at hlip
    have hlip' : ‖(z - c₁⁻¹ * (W z δ - x)) - c₁⁻¹ * x‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
      simpa [show (0 : ℂ) - c₁⁻¹ * (0 - x) = c₁⁻¹ * x by ring] using hlip
    have hx_norm : ‖c₁⁻¹ * x‖ < r_w / 2 := by
      rw [mem_ball_zero_iff] at hx; rw [norm_mul, norm_inv]
      calc ‖c₁‖⁻¹ * ‖x‖ < ‖c₁‖⁻¹ * (‖c₁‖ * r_w / 2) :=
            mul_lt_mul_of_pos_left (hx.trans_le hrx_le) (by positivity)
        _ = r_w / 2 := by field_simp [hc₁_pos.ne']
    rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hz
    have htri : ‖z - c₁⁻¹ * (W z δ - x)‖ ≤
        ‖(z - c₁⁻¹ * (W z δ - x)) - c₁⁻¹ * x‖ + ‖c₁⁻¹ * x‖ := by
      simpa using norm_add_le ((z - c₁⁻¹ * (W z δ - x)) - c₁⁻¹ * x) (c₁⁻¹ * x)
    linarith
  let CB := closedBall (0 : ℂ) r_w
  have : Nonempty CB := ⟨⟨0, mem_closedBall_self hrw_pos.le⟩⟩
  have : CompleteSpace CB := isClosed_closedBall.completeSpace_coe
  let T_map (x : ℂ) (hx : x ∈ ball 0 r_x) (δ : ℝ) (hδ : δ ∈ Icc 0 δ₁) : CB → CB :=
    fun z ↦ ⟨z.1 - c₁⁻¹ * (W z.1 δ - x), ball_subset_closedBall (hT_maps x hx δ hδ z.1 z.2)⟩
  have hT_contr (x : ℂ) (hx : x ∈ ball 0 r_x) (δ : ℝ) (hδ : δ ∈ Icc 0 δ₁) :
      ContractingWith ⟨1 / 2, by norm_num⟩ (T_map x hx δ hδ) := by
    refine ⟨NNReal.coe_lt_coe.mp (show ((1 / 2 : ℝ)) < 1 by norm_num),
      lipschitzWith_iff_dist_le_mul.mpr fun z₁ z₂ ↦ ?_⟩
    change dist (T_map x hx δ hδ z₁).1 (T_map x hx δ hδ z₂).1 ≤ (1 / 2 : ℝ) * dist z₁.1 z₂.1
    rw [dist_eq_norm, dist_eq_norm]
    exact hT_lip δ hδ x z₁.1 (hcb_rw_2rw z₁.2) z₂.1 (hcb_rw_2rw z₂.2)
  let V_sol : ℂ → ℝ → ℂ := fun x δ ↦
    if h : x ∈ ball 0 r_x ∧ δ ∈ Icc 0 δ₁ then
      (ContractingWith.fixedPoint (T_map x h.1 δ h.2) (hT_contr x h.1 δ h.2)).1
    else 0
  have hV_eq_fp : ∀ (x : ℂ) (hx : x ∈ ball 0 r_x) (δ : ℝ) (hδ : δ ∈ Icc 0 δ₁),
      V_sol x δ = (ContractingWith.fixedPoint (T_map x hx δ hδ) (hT_contr x hx δ hδ)).1 :=
    fun x hx δ hδ ↦ by
      dsimp only [V_sol]
      split_ifs with h
      · exact rfl
      · exact (h ⟨hx, hδ⟩).elim
  have hV_mem_cb : ∀ x ∈ ball 0 r_x, ∀ δ ∈ Icc 0 δ₁, V_sol x δ ∈ closedBall (0 : ℂ) r_w :=
    fun x hx δ hδ ↦ hV_eq_fp x hx δ hδ ▸
      (ContractingWith.fixedPoint (T_map x hx δ hδ) (hT_contr x hx δ hδ)).2
  have hV_eq_W : ∀ x ∈ ball 0 r_x, ∀ δ ∈ Icc 0 δ₁, W (V_sol x δ) δ = x ∧
      V_sol x δ ∈ ball (0 : ℂ) r_w := fun x hx δ hδ ↦ by
    let fp := ContractingWith.fixedPoint (T_map x hx δ hδ) (hT_contr x hx δ hδ)
    have hfp_val : fp.1 - c₁⁻¹ * (W fp.1 δ - x) = fp.1 :=
      congrArg Subtype.val ((hT_contr x hx δ hδ).fixedPoint_isFixedPt)
    rw [hV_eq_fp x hx δ hδ]
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -hfp_val)).resolve_left
      (inv_ne_zero hc₁_ne)), by rw [← hfp_val]; exact hT_maps x hx δ hδ fp.1 fp.2⟩
  have hV_unique : ∀ x ∈ ball 0 r_x, ∀ δ ∈ Icc 0 δ₁, ∀ z ∈ closedBall (0 : ℂ) r_w,
      W z δ = x → z = V_sol x δ := fun x hx δ hδ z hz hWz ↦ by
    rw [hV_eq_fp x hx δ hδ]
    exact congrArg Subtype.val ((hT_contr x hx δ hδ).fixedPoint_unique
      (show T_map x hx δ hδ ⟨z, hz⟩ = ⟨z, hz⟩ by
        ext; change z - c₁⁻¹ * (W z δ - x) = z; simp [hWz]))
  have hW_lower : ∀ δ ∈ Icc 0 δ₁, ∀ z₁ ∈ closedBall (0 : ℂ) r_w, ∀ z₂ ∈ closedBall (0 : ℂ) r_w,
      (‖c₁‖ / 2) * ‖z₁ - z₂‖ ≤ ‖W z₁ δ - W z₂ δ‖ := fun δ hδ z₁ hz₁ z₂ hz₂ ↦ by
    have hlip := hT_lip δ hδ 0 z₁ (hcb_rw_2rw hz₁) z₂ (hcb_rw_2rw hz₂)
    rw [show (z₁ - c₁⁻¹ * (W z₁ δ - 0)) - (z₂ - c₁⁻¹ * (W z₂ δ - 0)) =
        (z₁ - z₂) - c₁⁻¹ * (W z₁ δ - W z₂ δ) by ring] at hlip
    have htri : ‖z₁ - z₂‖ - ‖c₁‖⁻¹ * ‖W z₁ δ - W z₂ δ‖ ≤
        ‖(z₁ - z₂) - c₁⁻¹ * (W z₁ δ - W z₂ δ)‖ := by
      simpa [norm_mul, norm_inv] using norm_sub_norm_le (z₁ - z₂) (c₁⁻¹ * (W z₁ δ - W z₂ δ))
    have h2 := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) * ‖z₁ - z₂‖ ≤
      ‖c₁‖⁻¹ * ‖W z₁ δ - W z₂ δ‖ by linarith) hc₁_pos.le
    calc (‖c₁‖ / 2) * ‖z₁ - z₂‖ = ‖c₁‖ * ((1 / 2 : ℝ) * ‖z₁ - z₂‖) := by ring
      _ ≤ ‖c₁‖ * (‖c₁‖⁻¹ * ‖W z₁ δ - W z₂ δ‖) := h2
      _ = ‖W z₁ δ - W z₂ δ‖ := by field_simp [hc₁_pos.ne']
  have hφ_int_on : ∀ z ∈ closedBall (0 : ℂ) r_w, ∀ a ∈ Icc 0 δ₁, ∀ b ∈ Icc 0 δ₁,
      IntervalIntegrable (fun τ ↦ φ z τ) MeasureTheory.volume a b := fun z hz a ha b hb ↦ by
    have hsub : Set.uIcc a b ⊆ Icc 0 δ₀ :=
      Icc_subset_Icc (le_min ha.1 hb.1) (max_le (ha.2.trans hδ₁_le) (hb.2.trans hδ₁_le))
    exact (ContinuousOn.comp hφ_cont (continuousOn_const.prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hcb_r (hcb_rw_r hz), hsub hτ⟩).intervalIntegrable
  have hW_diff_t : ∀ z ∈ closedBall (0 : ℂ) r_w, ∀ δ ∈ Icc 0 δ₁, ∀ t ∈ Icc 0 δ₁,
      W z δ - W z t = s * ∫ τ in δ..t, φ z τ := fun z hz δ hδ t ht ↦ by
    have hz_r0 : z ∈ closedBall (0 : ℂ) r_0 := closedBall_subset_closedBall (by linarith) hz
    rw [hW_eq z hz_r0 δ ⟨hδ.1, hδ.2.trans hδ₁_le⟩, hW_eq z hz_r0 t ⟨ht.1, ht.2.trans hδ₁_le⟩]
    linear_combination -s * intervalIntegral.integral_add_adjacent_intervals
      (hφ_int_on z hz 0 ⟨le_rfl, hδ₁_pos.le⟩ δ hδ) (hφ_int_on z hz δ hδ t ht)
  have hV_lip : ∀ x₁ ∈ ball 0 r_x, ∀ x₂ ∈ ball 0 r_x, ∀ t₁ ∈ Icc 0 δ₁, ∀ t₂ ∈ Icc 0 δ₁,
      (‖c₁‖ / 2) * ‖V_sol x₁ t₁ - V_sol x₂ t₂‖ ≤ ‖x₁ - x₂‖ + ‖s‖ * M * |t₁ - t₂| := by
    intro x₁ hx₁ x₂ hx₂ t₁ ht₁ t₂ ht₂
    have hz₁ := hV_mem_cb x₁ hx₁ t₁ ht₁
    have hlow := hW_lower t₂ ht₂ (V_sol x₁ t₁) hz₁ (V_sol x₂ t₂) (hV_mem_cb x₂ hx₂ t₂ ht₂)
    rw [show W (V_sol x₁ t₁) t₂ - W (V_sol x₂ t₂) t₂ =
        (x₁ - x₂) + (W (V_sol x₁ t₁) t₂ - W (V_sol x₁ t₁) t₁) by
        rw [(hV_eq_W x₁ hx₁ t₁ ht₁).1, (hV_eq_W x₂ hx₂ t₂ ht₂).1]; ring,
      hW_diff_t (V_sol x₁ t₁) hz₁ t₂ ht₂ t₁ ht₁] at hlow
    have hint : ‖∫ τ in t₂..t₁, φ (V_sol x₁ t₁) τ‖ ≤ M * |t₁ - t₂| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦
        hφ_le_M _ (hcb_rw_r hz₁) τ
          ((Ioc_subset_Icc_self.trans (Icc_subset_Icc (le_min ht₂.1 ht₁.1)
            (max_le (ht₂.2.trans hδ₁_le) (ht₁.2.trans hδ₁_le)))) hτ)
    calc (‖c₁‖ / 2) * ‖V_sol x₁ t₁ - V_sol x₂ t₂‖
          ≤ ‖(x₁ - x₂) + s * ∫ τ in t₂..t₁, φ (V_sol x₁ t₁) τ‖ := hlow
      _ ≤ ‖x₁ - x₂‖ + ‖s‖ * ‖∫ τ in t₂..t₁, φ (V_sol x₁ t₁) τ‖ := by
          simpa [norm_mul] using norm_add_le (x₁ - x₂) (s * ∫ τ in t₂..t₁, φ (V_sol x₁ t₁) τ)
      _ ≤ ‖x₁ - x₂‖ + ‖s‖ * (M * |t₁ - t₂|) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hint (norm_nonneg s)) _
      _ = ‖x₁ - x₂‖ + ‖s‖ * M * |t₁ - t₂| := by ring
  have hV_cont : ContinuousOn (uncurry V_sol) (ball 0 r_x ×ˢ Icc 0 δ₁) := by
    rw [Metric.continuousOn_iff]; intro ⟨x₀, t₀⟩ ⟨hx₀, ht₀⟩ ε hε
    let C_t : ℝ := ‖s‖ * M + 1; have hCt_pos : 0 < C_t := by positivity
    refine ⟨min ((‖c₁‖ / 4) * ε) ((‖c₁‖ / (4 * C_t)) * ε), lt_min (by positivity) (by positivity),
      fun ⟨x, t⟩ ⟨hx, ht⟩ hdist ↦ ?_⟩
    have hdx : ‖x - x₀‖ < (‖c₁‖ / 4) * ε :=
      (dist_eq_norm x x₀ ▸ (max_lt_iff.mp hdist).1).trans_le (min_le_left _ _)
    have hdt : |t - t₀| < (‖c₁‖ / (4 * C_t)) * ε :=
      (Real.dist_eq t t₀ ▸ (max_lt_iff.mp hdist).2).trans_le (min_le_right _ _)
    have hdt_b : ‖s‖ * M * |t - t₀| < (‖c₁‖ / 4) * ε := by
      have h1 : ‖s‖ * M * |t - t₀| ≤ C_t * |t - t₀| :=
        mul_le_mul_of_nonneg_right (by dsimp [C_t]; linarith) (abs_nonneg _)
      have h2 := mul_lt_mul_of_pos_left hdt hCt_pos
      have h3 : C_t * (‖c₁‖ / (4 * C_t) * ε) = (‖c₁‖ / 4) * ε := by field_simp [hCt_pos.ne']
      linarith
    rw [dist_eq_norm]; dsimp only [uncurry]
    exact lt_of_mul_lt_mul_left (a := ‖c₁‖ / 2) (by linarith [hV_lip x hx x₀ hx₀ t ht t₀ ht₀])
      (by positivity)
  have hV_zero_all : ∀ δ ∈ Icc 0 δ₁, V_sol 0 δ = 0 := fun δ hδ ↦
    (hV_unique 0 (mem_ball_self hrx_pos) δ hδ 0 (mem_closedBall_self hrw_pos.le) (hW_zero δ)).symm
  have hV_an_all : ∀ δ ∈ Icc 0 δ₁, AnalyticOnNhd ℂ (fun x ↦ V_sol x δ) (ball 0 r_x) := by
    intro δ hδ x₀ hx₀
    set z₀ := V_sol x₀ δ
    have hz₀_ball : z₀ ∈ ball (0 : ℂ) r_w := (hV_eq_W x₀ hx₀ δ hδ).2
    have hz₀_2rw : z₀ ∈ ball (0 : ℂ) (2 * r_w) := hcb_rw_2rw (ball_subset_closedBall hz₀_ball)
    have hd_ne : deriv (fun z ↦ W z δ) z₀ ≠ 0 := fun h0 ↦ by
      have := hW_deriv_est δ hδ z₀ hz₀_2rw; rw [h0, zero_sub, norm_neg] at this; linarith
    let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd_ne)
    obtain ⟨Θ, hΘ_coe, hz₀_src, hΘ_sub, -, hΘ_symm⟩ :=
      (hW_an δ z₀ (h2rw_r0 hz₀_2rw)).exists_openPartialHomeomorph
        (by apply ContinuousLinearMap.ext_ring; simp [L] : fderiv ℂ (fun z ↦ W z δ) z₀ = L)
        (isOpen_ball.mem_nhds hz₀_ball)
    have hx₀_tgt : x₀ ∈ Θ.target := by
      have hm := Θ.map_source hz₀_src; rw [hΘ_coe] at hm
      simpa [z₀, (hV_eq_W x₀ hx₀ δ hδ).1] using hm
    refine (hΘ_symm x₀ hx₀_tgt).congr ?_
    filter_upwards [Θ.open_target.mem_nhds hx₀_tgt, isOpen_ball.mem_nhds hx₀] with x hx_t hx_b
    exact hV_unique x hx_b δ hδ (Θ.symm x) (ball_subset_closedBall (hΘ_sub (Θ.map_target hx_t)))
      (by simpa [hΘ_coe] using Θ.right_inv hx_t)
  have hV_ts : ∀ δ ∈ Icc 0 δ₁, taylorSeries (fun x ↦ V_sol x δ) 0 = (v δ).toPowerSeries := by
    intro δ hδ
    have hX : taylorSeries (id : ℂ → ℂ) 0 = X := by
      rw [Function.id_def]; simpa using (taylorSeries_sub_const (𝕜 := ℂ) (a := 0))
    have hcomp_ev : ((fun z ↦ W z δ) ∘ fun x ↦ V_sol x δ) =ᶠ[𝓝 (0 : ℂ)] id := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hrx_pos)] with x hx
      exact (hV_eq_W x hx δ hδ).1
    have hsubst : (w δ).toPowerSeries.subst (taylorSeries (fun x ↦ V_sol x δ) 0) = X := by
      rw [← taylorSeries_evalAt_of_radius_pos
          ((lt_min hv₀_inv_rad (ENNReal.coe_pos.mpr hr_pos)).trans_le (hw_rad_ge δ)),
        ← taylorSeries_comp_zero (hW_an δ 0 (mem_ball_self
          (NNReal.coe_pos.mpr (by exact_mod_cast hr0_pos))))
          (hV_an_all δ hδ 0 (mem_ball_self hrx_pos)) (hV_zero_all δ hδ),
        taylorSeries_congr hcomp_ev, hX]
    have hhas : HasSubst (taylorSeries (fun x ↦ V_sol x δ) 0) :=
      HasSubst.of_constantCoeff_zero' (by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorSeries,
          Function.iterate_zero_apply, hV_zero_all δ hδ])
    rw [show v δ = (w δ)⁻¹ from formalPdeSol_def _ _ _ _ _ _,
      FormalCoordinate.toPowerSeries_inv]
    exact eq_substInvOfIsUnit_of_subst_eq_X (w δ).toPowerSeries
      (w δ).constantCoeff_toPowerSeries (w δ).isUnit_coeff_one hhas hsubst
  have hV_at_0 : ∀ x ∈ ball 0 r_x, V_sol x 0 = v₀.toPowerSeries.evalAt x := by
    have h0_mem : (0 : ℝ) ∈ Icc 0 δ₁ := ⟨le_rfl, hδ₁_pos.le⟩
    let rx_nn : ℝ≥0 := ⟨r_x, hrx_pos.le⟩
    have heval_an : AnalyticOnNhd ℂ (fun x : ℂ ↦ v₀.toPowerSeries.evalAt x) (ball 0 r_x) :=
      analyticOnNhd_evalAt_of_lt_radius (r := rx_nn) (by
        rw [show (rx_nn : ℝ≥0∞) = ENNReal.ofReal r_x from (ENNReal.ofReal_eq_coe_nnreal _).symm]
        exact hrx_lt_v0)
    have hts_eq : taylorSeries (fun x ↦ V_sol x 0) 0 =
        taylorSeries (fun x : ℂ ↦ v₀.toPowerSeries.evalAt x) 0 := by
      rw [hV_ts 0 h0_mem, show v 0 = v₀ from formalPdeSol_zero _ _ _ _ _,
        taylorSeries_evalAt_of_radius_pos hv₀_rad]
    exact (hV_an_all 0 h0_mem).eqOn_of_preconnected_of_eventuallyEq heval_an
      (convex_ball 0 r_x).isPreconnected (mem_ball_self hrx_pos)
      (((hV_an_all 0 h0_mem 0 (mem_ball_self hrx_pos)).taylorSeries_eq_taylorSeries_iff
        (heval_an 0 (mem_ball_self hrx_pos))).mp hts_eq)
  refine ⟨δ₁, ⟨hδ₁_pos, hδ₁_le⟩, r_x, hrx_pos, V_sol, hV_cont,
    fun δ hδ ↦ ⟨hV_an_all δ hδ, hV_zero_all δ hδ, hV_ts δ hδ⟩, hV_at_0, ?_⟩
  intro x hx δ hδ
  set z₀ := V_sol x δ
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) r_w := (hV_eq_W x hx δ hδ).2
  have hz₀_2rw : z₀ ∈ ball (0 : ℂ) (2 * r_w) := hcb_rw_2rw (ball_subset_closedBall hz₀_ball)
  have hz₀_U : z₀ ∈ U := hcb_r (hcb_rw_r (ball_subset_closedBall hz₀_ball))
  refine ⟨hz₀_U, ?_⟩
  set a := deriv (fun z ↦ W z δ) z₀
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    have := hW_deriv_est δ hδ z₀ hz₀_2rw
    rw [show deriv (fun z ↦ W z δ) z₀ = a from rfl, h0, zero_sub, norm_neg] at this; linarith
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  have hW_hd : HasDerivAt (fun z ↦ W z δ) a z₀ :=
    (hW_an δ z₀ (h2rw_r0 hz₀_2rw)).differentiableAt.hasDerivAt
  have hchain_x : a * deriv (fun y ↦ V_sol y δ) x = 1 :=
    ((hW_hd.comp x (hV_an_all δ hδ x hx).differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (by filter_upwards [isOpen_ball.mem_nhds hx] with y hy
          exact ((hV_eq_W y hy δ hδ).1).symm)).unique (hasDerivAt_id x)
  rw [← (show a⁻¹ = deriv (fun y ↦ V_sol y δ) x by
      field_simp [ha_ne]; linear_combination -hchain_x),
    hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let L_t : ℝ := 2 * ‖s‖ * M / ‖c₁‖ + 1; have hLt_pos : 0 < L_t := by positivity
  obtain ⟨η_W, hηW_pos, hηW⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hW_hd)
      (c := ‖a‖ * ε / (2 * L_t)) (by positivity))
  obtain ⟨η_φ, hηφ_pos, hηφ⟩ := Metric.continuousWithinAt_iff.mp
    (hφ_cont (z₀, δ) ⟨hz₀_U, ⟨hδ.1, hδ.2.trans hδ₁_le⟩⟩)
    (‖a‖ * ε / (2 * (‖s‖ + 1))) (by positivity)
  let η : ℝ := min (η_W / L_t) (min (η_φ / L_t) η_φ)
  have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by positivity) hηφ_pos)
  filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds δ hη_pos)]
    with t ⟨ht_Icc, ht_ball⟩
  set z_t := V_sol x t
  have htd_lt : |t - δ| < η := by simpa [Real.dist_eq] using ht_ball
  have hzt_diff : ‖z_t - z₀‖ ≤ L_t * |t - δ| := by
    have hlip := hV_lip x hx x hx t ht_Icc δ hδ
    rw [sub_self, norm_zero, zero_add] at hlip
    have h1 : ‖z_t - z₀‖ ≤ (2 * ‖s‖ * M / ‖c₁‖) * |t - δ| := by
      have hc2_pos : 0 < ‖c₁‖ / 2 := by positivity
      calc ‖z_t - z₀‖ = (‖c₁‖ / 2) * ‖V_sol x t - V_sol x δ‖ / (‖c₁‖ / 2) := by
            dsimp [z_t, z₀]; field_simp [hc₁_pos.ne']
        _ ≤ (‖s‖ * M * |t - δ|) / (‖c₁‖ / 2) := (div_le_div_iff_of_pos_right hc2_pos).mpr hlip
        _ = (2 * ‖s‖ * M / ‖c₁‖) * |t - δ| := by field_simp [hc₁_pos.ne']
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp [L_t]; linarith) (abs_nonneg _))
  have hR1 : ‖W z_t δ - W z₀ δ - a * (z_t - z₀)‖ ≤ (‖a‖ * ε / 2) * |t - δ| := by
    have hzt_W : dist z_t z₀ < η_W := by
      rw [dist_eq_norm]
      calc ‖z_t - z₀‖ ≤ L_t * |t - δ| := hzt_diff
        _ < L_t * (η_W / L_t) :=
            mul_lt_mul_of_pos_left (htd_lt.trans_le (min_le_left _ _)) hLt_pos
        _ = η_W := mul_div_cancel₀ _ hLt_pos.ne'
    have h1 : ‖W z_t δ - W z₀ δ - a * (z_t - z₀)‖ ≤ (‖a‖ * ε / (2 * L_t)) * ‖z_t - z₀‖ := by
      simpa [smul_eq_mul, mul_comm a] using hηW hzt_W
    calc ‖W z_t δ - W z₀ δ - a * (z_t - z₀)‖
          ≤ (‖a‖ * ε / (2 * L_t)) * (L_t * |t - δ|) :=
            h1.trans (mul_le_mul_of_nonneg_left hzt_diff (by positivity))
      _ = (‖a‖ * ε / 2) * |t - δ| := by field_simp [hLt_pos.ne']
  have hzt_cb : z_t ∈ closedBall (0 : ℂ) r_w := hV_mem_cb x hx t ht_Icc
  have hW_id : W z_t δ - W z₀ δ = s * ∫ τ in δ..t, φ z_t τ := by
    rw [show W z₀ δ = W z_t t from by
      rw [(hV_eq_W x hx δ hδ).1, (hV_eq_W x hx t ht_Icc).1] ]
    exact hW_diff_t z_t hzt_cb δ hδ t ht_Icc
  have hR2 : ‖s * (∫ τ in δ..t, φ z_t τ) - ((t - δ) : ℂ) * (s * φ z₀ δ)‖ ≤
      (‖a‖ * ε / 2) * |t - δ| := by
    rw [show ((t - δ) : ℂ) * (s * φ z₀ δ) = s * ∫ _ in δ..t, φ z₀ δ by
        rw [intervalIntegral.integral_const, Complex.real_smul, Complex.ofReal_sub]; ring,
      ← mul_sub, ← intervalIntegral.integral_sub (hφ_int_on z_t hzt_cb δ hδ t ht_Icc)
        intervalIntegrable_const, norm_mul]
    have hint_err : ‖∫ τ in δ..t, (φ z_t τ - φ z₀ δ)‖ ≤
        (‖a‖ * ε / (2 * (‖s‖ + 1))) * |t - δ| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
      have hτ_0 : τ ∈ Icc 0 δ₀ :=
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc (le_min hδ.1 ht_Icc.1)
          (max_le (hδ.2.trans hδ₁_le) (ht_Icc.2.trans hδ₁_le)))) hτ
      have hd_pair : dist (z_t, τ) (z₀, δ) < η_φ := by
        rw [Prod.dist_eq]; refine max_lt ?_ ?_
        · rw [dist_eq_norm]
          calc ‖z_t - z₀‖ ≤ L_t * |t - δ| := hzt_diff
            _ < L_t * (η_φ / L_t) := mul_lt_mul_of_pos_left
                (htd_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hLt_pos
            _ = η_φ := mul_div_cancel₀ _ hLt_pos.ne'
        · rw [Real.dist_eq]
          have hτ_le : |τ - δ| ≤ |t - δ| := by
            rcases le_total δ t with hle | hle
            · rw [Set.uIoc_of_le hle] at hτ
              rw [abs_of_nonneg (by linarith [hτ.1]), abs_of_nonneg (by linarith)]; linarith [hτ.2]
            · rw [Set.uIoc_of_ge hle] at hτ
              rw [abs_of_nonpos (by linarith [hτ.2]), abs_of_nonpos (by linarith)]; linarith [hτ.1]
          exact hτ_le.trans_lt (htd_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      exact dist_eq_norm (φ z_t τ) (φ z₀ δ) ▸ (hηφ ⟨hcb_r (hcb_rw_r hzt_cb), hτ_0⟩ hd_pair).le
    calc ‖s‖ * ‖∫ τ in δ..t, (φ z_t τ - φ z₀ δ)‖
          ≤ ‖s‖ * ((‖a‖ * ε / (2 * (‖s‖ + 1))) * |t - δ|) :=
            mul_le_mul_of_nonneg_left hint_err (norm_nonneg s)
      _ = (‖s‖ / (‖s‖ + 1)) * ((‖a‖ * ε / 2) * |t - δ|) := by
            have hs1 : ‖s‖ + 1 ≠ 0 := by positivity
            field_simp [hs1]
      _ ≤ 1 * ((‖a‖ * ε / 2) * |t - δ|) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = (‖a‖ * ε / 2) * |t - δ| := one_mul _
  have halg_err : z_t - z₀ - (t - δ) • (s * φ z₀ δ * a⁻¹) =
      a⁻¹ * ((s * (∫ τ in δ..t, φ z_t τ) - ((t - δ) : ℂ) * (s * φ z₀ δ)) -
        (W z_t δ - W z₀ δ - a * (z_t - z₀))) := by
    rw [Complex.real_smul, Complex.ofReal_sub, ← hW_id]; field_simp [ha_ne]; ring
  rw [halg_err, norm_mul, norm_inv, Real.norm_eq_abs]
  calc ‖a‖⁻¹ * ‖(s * (∫ τ in δ..t, φ z_t τ) - ((t - δ) : ℂ) * (s * φ z₀ δ)) -
          (W z_t δ - W z₀ δ - a * (z_t - z₀))‖
        ≤ ‖a‖⁻¹ * ((‖a‖ * ε / 2) * |t - δ| + (‖a‖ * ε / 2) * |t - δ|) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hR2 hR1)) (by positivity)
    _ = ε * |t - δ| := by field_simp [ha_pos.ne']; ring

end AnalyticPotentialEvolution

end Papers.arxiv_2608_24624
