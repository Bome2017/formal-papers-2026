module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Hencl, Yi Ru-Ya Zhang, "Bounded
   continuous weak quasiregular mappings that fail to be quasiregular", arXiv:2605.01535 (v1),
   https://arxiv.org/abs/2605.01535, DOI: https://doi.org/10.1090/proc/17827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01535.Defs
public import PaperLib.Analysis.Quasiregular.VectorSobolev
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Distributional Jacobian Positivity from Nonnegative Ball Distributional Degree

This module establishes the distributional Jacobian positivity half of Proposition 1.4
(`\\label{positive part}`, lines 295–338) of Stanislav Hencl and Yi Ru-Ya Zhang, *Bounded Continuous
weak quasiregular mappings that fail to be quasiregular* (`arXiv:2605.01535`,
`arXiv:2605.01535`
`Bounded_weak_quasiregular_mappings_that_fail_to_be_quasiregular.tex`):

1. **Divergence surjectivity on `C¹_c` scalar functions** (`exists_contDiff_trace_fderiv_eq`):
   for `1 ≤ finrank ℝ E` and any compactly supported `C¹` function `ψ : E → ℝ`, integrating along a
   unit direction `e₀` produces a `C¹` vector field `g : E → E` with `tr(Dg(y)) = ψ(y)`.
2. **Smooth radial ball cutoffs and radial integration by parts** (`radialCutoff`):
   expressing `∫_{B(x₀, R)} η(‖x - x₀‖) det Du(x) dx` as
   `∫_0^R (-η'(ρ)) (∫_{B(x₀, ρ)} det Du(x) dx) dρ`.
3. **Mollification and spherical Morrey limit**: for `f ∈ W^{1,p}_loc(Ω; E) ∩ L^∞_loc(Ω; E)` with
   `2 ≤ n` and `n - 1 < p`, smooth bump mollifications on `B(x₀, R) ⋐ Ω` converge on almost every
   concentric sphere `∂B(x₀, r)` (`0 < r < R / 2`) in `L^∞` and in the adjugate cofactor pairing.
4. **Positivity of the distributional Jacobian on smooth radial ball cutoffs**
   (`distributionalJacobian_radialCutoff_nonneg`).

## Main declarations

* `Papers.«arxiv-2605.01535».exists_contDiff_trace_fderiv_eq`.
* `Papers.«arxiv-2605.01535».radialCutoff`,
  `Papers.«arxiv-2605.01535».radialCutoff_def`,
  `Papers.«arxiv-2605.01535».radialCutoff_contDiff`,
  `Papers.«arxiv-2605.01535».radialCutoff_nonneg`,
  `Papers.«arxiv-2605.01535».radialCutoff_le_one`,
  `Papers.«arxiv-2605.01535».radialCutoff_eq_one_of_mem_closedBall`,
  `Papers.«arxiv-2605.01535».radialCutoff_eq_zero_of_notMem_ball`,
  `Papers.«arxiv-2605.01535».tsupport_radialCutoff_subset`,
  `Papers.«arxiv-2605.01535».hasCompactSupport_radialCutoff`.
* `Papers.«arxiv-2605.01535».distributionalJacobian_radialCutoff_nonneg`.

## Source correspondence

* `arXiv:2605.01535`:
  * Lines 295–330 (`\\label{positive part}`, Proposition 1.4):
    `exists_contDiff_trace_fderiv_eq`, `distributionalJacobian_radialCutoff_nonneg`.

-/
@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Module Set Sobolev TauCeti TopologicalSpace
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace MeasureTheory NNReal
  RealInnerProductSpace Topology
namespace Papers.arxiv_2605_01535
section TraceSurjectivity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private lemma trace_smulRight_eq_apply (α : E →L[ℝ] ℝ) (v : E) :
    LinearMap.trace ℝ E ((α.smulRight v : E →L[ℝ] E) : E →ₗ[ℝ] E) = α v := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
    real_inner_smul_right]
  have hsum : ∑ i, α (b i) * ⟪b i, v⟫_ℝ = α (∑ i, ⟪b i, v⟫_ℝ • b i) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rw [hsum, b.sum_repr']

omit [FiniteDimensional ℝ E] in
/-- **Divergence surjectivity on `C¹_c(E; ℝ)`:** when `1 ≤ finrank ℝ E`, every compactly supported
`C¹` scalar function `ψ : E → ℝ` is the divergence `tr(Dg)` of a `C¹` vector field `g : E → E`. -/
theorem exists_contDiff_trace_fderiv_eq [FiniteDimensional ℝ E] (h1 : 1 ≤ finrank ℝ E)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψ_cpt : HasCompactSupport ψ) :
    ∃ g : E → E, ContDiff ℝ 1 g ∧
      ∀ y : E, LinearMap.trace ℝ E (fderiv ℝ g y : E →ₗ[ℝ] E) = ψ y := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  obtain ⟨R, hR⟩ := hψ_cpt.isCompact.isBounded.subset_closedBall (0 : E)
  set R₀ : ℝ := max R 0
  have hR₀_nn : 0 ≤ R₀ := le_max_right R 0
  have hR₀ : ∀ z ∈ tsupport ψ, ‖z‖ ≤ R₀ := fun z hz ↦
    (by simpa using hR hz : ‖z‖ ≤ R).trans (le_max_left R 0)
  let h : E → ℝ := fun y ↦ ∫ τ in Ioi (0 : ℝ), ψ (y - τ • e₀)
  let g : E → E := fun y ↦ h y • e₀
  have hvanish : ∀ (y₀ y : E) (τ : ℝ), y ∈ ball y₀ 1 → ‖y₀‖ + 1 + R₀ + 1 < τ →
      ψ (y - τ • e₀) = 0 := fun y₀ y τ hy hτ ↦ by
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    have hy_norm : ‖y‖ < ‖y₀‖ + 1 := by
      have hd : ‖y - y₀‖ < 1 := by simpa [dist_eq_norm] using hy
      linarith [norm_sub_norm_le y y₀]
    have htau_norm : τ ≤ ‖y‖ + ‖y - τ • e₀‖ := by
      have htau_pos : 0 ≤ τ := by linarith [norm_nonneg y₀]
      have h1' : ‖τ • e₀‖ = τ := by
        rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg htau_pos]
      calc τ = ‖τ • e₀‖ := h1'.symm
        _ = ‖y - (y - τ • e₀)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖y‖ + ‖y - τ • e₀‖ := norm_sub_le _ _
    linarith [hR₀ _ hz]
  have htrunc : ∀ (y₀ y : E), y ∈ ball y₀ 1 →
      h y = ∫ τ in Ioc (0 : ℝ) (‖y₀‖ + 1 + R₀ + 1), ψ (y - τ • e₀) := fun y₀ y hy ↦ by
    set T : ℝ := ‖y₀‖ + 1 + R₀ + 1
    have hT : 0 ≤ T := by positivity
    have hcont_τ : Continuous fun τ : ℝ ↦ ψ (y - τ • e₀) :=
      hψ.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))
    have hint1 : IntegrableOn (fun τ : ℝ ↦ ψ (y - τ • e₀)) (Ioc 0 T) :=
      hcont_τ.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun τ : ℝ ↦ ψ (y - τ • e₀)) (Ioi T) :=
      integrableOn_zero.congr_fun (fun τ (hτ : τ ∈ Ioi T) ↦ (hvanish y₀ y τ hy hτ).symm)
        measurableSet_Ioi
    have hzero2 : ∫ τ in Ioi T, ψ (y - τ • e₀) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun τ (hτ : τ ∈ Ioi T) ↦ hvanish y₀ y τ hy hτ
    dsimp only [h]
    rw [← Ioc_union_Ioi_eq_Ioi hT,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2, hzero2, add_zero]
  have hfderiv_loc : ∀ (y₀ y : E), y ∈ ball y₀ 1 →
      HasFDerivAt h (∫ τ in Ioc (0 : ℝ) (‖y₀‖ + 1 + R₀ + 1),
        fderiv ℝ (fun y' ↦ ψ (y' - τ • e₀)) y) y := fun y₀ y hy ↦ by
    set T : ℝ := ‖y₀‖ + 1 + R₀ + 1
    have hcd : ContDiffOn ℝ 1 (Function.uncurry fun y' (τ : ℝ) ↦ ψ (y' - τ • e₀))
        (ball y₀ 1 ×ˢ Icc 0 T) :=
      (hψ.comp (contDiff_fst.sub (contDiff_snd.smul contDiff_const))).contDiffOn
    have hd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (isOpen_ball.mem_nhds hy)
      isCompact_Icc measure_Ioc_lt_top.ne Ioc_subset_Icc_self hcd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
    exact htrunc y₀ y' hy'
  have hfd_shift : ∀ (y : E) (τ : ℝ),
      fderiv ℝ (fun y' ↦ ψ (y' - τ • e₀)) y = fderiv ℝ ψ (y - τ • e₀) := fun y τ ↦ by
    have h1' : HasFDerivAt (fun y' : E ↦ y' - τ • e₀) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).sub_const (τ • e₀)
    have h2' := ((hψ.differentiable one_ne_zero (y - τ • e₀)).hasFDerivAt.comp y h1').fderiv
    simpa [Function.comp_def] using h2'
  have hh_cd : ContDiff ℝ 1 h := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun y₀ ↦ (hfderiv_loc y₀ y₀ (mem_ball_self zero_lt_one)).differentiableAt,
      continuous_iff_continuousAt.2 fun y₀ ↦ ?_⟩
    set T : ℝ := ‖y₀‖ + 1 + R₀ + 1
    have hfd_eq : EqOn (fderiv ℝ h)
        (fun y ↦ ∫ τ in Ioc (0 : ℝ) T, fderiv ℝ ψ (y - τ • e₀)) (ball y₀ 1) := fun y hy ↦ by
      rw [(hfderiv_loc y₀ y hy).fderiv]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ hfd_shift y τ
    have hcont_prod : Continuous fun p : E × ℝ ↦ fderiv ℝ ψ (p.1 - p.2 • e₀) :=
      (hψ.continuous_fderiv one_ne_zero).comp
        (continuous_fst.sub (continuous_snd.smul continuous_const))
    obtain ⟨M, hM⟩ := ((isCompact_closedBall y₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
      hcont_prod.norm.continuousOn
    have hcont_fd : ContinuousOn (fderiv ℝ h) (ball y₀ 1) := by
      rw [continuousOn_congr hfd_eq]
      intro y hy
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) := ⟨by simp⟩
      have hdom := continuousAt_of_dominated (μ := volume.restrict (Ioc (0 : ℝ) T))
        (F := fun y' τ ↦ fderiv ℝ ψ (y' - τ • e₀)) (x₀ := y) (bound := fun _ ↦ max M 0)
        (Eventually.of_forall fun y' ↦
          (hcont_prod.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ?_ (integrable_const (max M 0))
        (ae_of_all _ fun τ ↦
          (hcont_prod.comp (continuous_id.prodMk continuous_const)).continuousAt)
      · exact hdom.continuousWithinAt
      · filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hmem : (y', τ) ∈ closedBall y₀ 1 ×ˢ Icc 0 T :=
          ⟨ball_subset_closedBall hy', Ioc_subset_Icc_self hτ⟩
        have hle : ‖fderiv ℝ ψ (y' - τ • e₀)‖ ≤ M := by
          simpa only [norm_norm] using hM (y', τ) hmem
        exact hle.trans (le_max_left M 0)
    exact hcont_fd.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  refine ⟨g, hh_cd.smul contDiff_const, fun y ↦ ?_⟩
  set T : ℝ := ‖y‖ + 1 + R₀ + 1
  have hT0 : 0 ≤ T := by positivity
  have hg_fd : HasFDerivAt g ((fderiv ℝ h y).smulRight e₀) y :=
    ((hh_cd.differentiable one_ne_zero y).hasFDerivAt).smul_const e₀
  rw [hg_fd.fderiv, trace_smulRight_eq_apply,
    (hfderiv_loc y y (mem_ball_self zero_lt_one)).fderiv]
  have hcont_fderiv : Continuous fun τ : ℝ ↦ fderiv ℝ (fun y' ↦ ψ (y' - τ • e₀)) y := by
    simp_rw [hfd_shift]
    exact (hψ.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub (continuous_id.smul continuous_const))
  have hint_fderiv : IntegrableOn (fun τ : ℝ ↦ fderiv ℝ (fun y' ↦ ψ (y' - τ • e₀)) y) (Ioc 0 T) :=
    hcont_fderiv.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [ContinuousLinearMap.integral_apply hint_fderiv e₀]
  have hftc : ∀ τ ∈ uIcc (0 : ℝ) (T + 1),
      HasDerivAt (fun s : ℝ ↦ ψ (y - s • e₀))
        (-(fderiv ℝ (fun y' ↦ ψ (y' - τ • e₀)) y e₀)) τ := fun τ _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ y - s • e₀) (-e₀) τ := by
      have h1' : HasDerivAt (fun s : ℝ ↦ s • e₀) ((1 : ℝ) • e₀) τ :=
        (hasDerivAt_id τ).smul_const e₀
      rw [one_smul] at h1'
      exact h1'.const_sub y
    have hcomp := (hψ.differentiable one_ne_zero (y - τ • e₀)).hasFDerivAt.comp_hasDerivAt τ hline
    refine hcomp.congr_deriv ?_
    rw [hfd_shift, map_neg]
  have hcont_deriv : Continuous fun τ : ℝ ↦ -(fderiv ℝ (fun y' ↦ ψ (y' - τ • e₀)) y e₀) := by
    have hcd_app : Continuous fun L : E →L[ℝ] ℝ ↦ L e₀ :=
      (ContinuousLinearMap.apply ℝ ℝ e₀).continuous
    exact (hcd_app.comp hcont_fderiv).neg
  have hvan_T : ψ (y - (T + 1) • e₀) = 0 :=
    hvanish y y (T + 1) (mem_ball_self zero_lt_one) (by dsimp [T]; linarith)
  have hzero_tail : ∫ τ in Ioc T (T + 1), -(fderiv ℝ (fun y' ↦ ψ (y' - τ • e₀)) y e₀) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    have hev0 : (fun s : ℝ ↦ ψ (y - s • e₀)) =ᶠ[𝓝 τ] 0 := by
      filter_upwards [Ioi_mem_nhds hτ.1] with s hs
      exact hvanish y y s (mem_ball_self zero_lt_one) hs
    have hτ_uIcc : τ ∈ uIcc (0 : ℝ) (T + 1) := by
      rw [uIcc_of_le (by linarith)]
      exact ⟨by linarith [hτ.1], hτ.2⟩
    exact ((hftc τ hτ_uIcc).congr_of_eventuallyEq hev0.symm).unique (hasDerivAt_const τ (0 : ℝ))
  have h1d := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
    (hcont_deriv.intervalIntegrable 0 (T + 1))
  rw [intervalIntegral.integral_of_le (by linarith),
    ← Ioc_union_Ioc_eq_Ioc hT0 (by linarith),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hcont_deriv.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hcont_deriv.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    hzero_tail, add_zero, integral_neg] at h1d
  simp only [zero_smul, sub_zero, hvan_T, zero_sub] at h1d
  linarith
end TraceSurjectivity
section RadialCutoffs
variable {E : Type*} [NormedAddCommGroup E]
/-- Smooth radial cutoff function on `E` equal to `1` on `closedBall x₀ r` and vanishing outside
`ball x₀ R` for `0 < r < R`. -/
def radialCutoff (x₀ : E) (r R : ℝ) (x : E) : ℝ :=
  Real.smoothTransition ((R - ‖x - x₀‖) / (R - r))
theorem radialCutoff_def (x₀ : E) (r R : ℝ) (x : E) :
    radialCutoff x₀ r R x = Real.smoothTransition ((R - ‖x - x₀‖) / (R - r)) := rfl
private def radialProfile (r R ρ : ℝ) : ℝ :=
  Real.smoothTransition ((R - ρ) / (R - r))
private lemma radialCutoff_eq_radialProfile (x₀ : E) (r R : ℝ) (x : E) :
    radialCutoff x₀ r R x = radialProfile r R ‖x - x₀‖ := rfl
private lemma radialProfile_contDiff (r R : ℝ) : ContDiff ℝ ∞ (radialProfile r R) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
private lemma deriv_radialProfile_eq (r R ρ : ℝ) :
    deriv (radialProfile r R) ρ =
      -(R - r)⁻¹ * deriv Real.smoothTransition ((R - ρ) / (R - r)) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (R - t) / (R - r)) (-(R - r)⁻¹) ρ := by
    have hsub : HasDerivAt (fun t : ℝ ↦ R - t) (-1) ρ := (hasDerivAt_id ρ).const_sub R
    simpa [div_eq_mul_inv] using hsub.div_const (R - r)
  have h2 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((R - ρ) / (R - r))) ((R - ρ) / (R - r)) :=
    (Real.smoothTransition.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasDerivAt
  rw [show radialProfile r R = Real.smoothTransition ∘ fun t : ℝ ↦ (R - t) / (R - r) from rfl,
    (h2.comp ρ h1).deriv]
  ring
private lemma deriv_radialProfile_nonpos {r R : ℝ} (hRr : r < R) (ρ : ℝ) :
    deriv (radialProfile r R) ρ ≤ 0 := by
  rw [deriv_radialProfile_eq]
  have hd : 0 ≤ deriv Real.smoothTransition ((R - ρ) / (R - r)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hinv : 0 ≤ (R - r)⁻¹ := inv_nonneg.2 (sub_pos.2 hRr).le
  nlinarith
theorem radialCutoff_nonneg (x₀ : E) (r R : ℝ) (x : E) : 0 ≤ radialCutoff x₀ r R x :=
  Real.smoothTransition.nonneg _
theorem radialCutoff_le_one (x₀ : E) (r R : ℝ) (x : E) : radialCutoff x₀ r R x ≤ 1 :=
  Real.smoothTransition.le_one _
theorem radialCutoff_eq_one_of_mem_closedBall {x₀ : E} {r R : ℝ} (hRr : r < R)
    {x : E} (hx : x ∈ closedBall x₀ r) : radialCutoff x₀ r R x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div (sub_pos.2 hRr)]
  have hnx : ‖x - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
  linarith
theorem radialCutoff_eq_zero_of_notMem_ball {x₀ : E} {r R : ℝ} (hRr : r < R)
    {x : E} (hx : x ∉ ball x₀ R) : radialCutoff x₀ r R x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hnx : R ≤ ‖x - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hx
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hnx) (sub_pos.2 hRr).le

theorem tsupport_radialCutoff_subset (x₀ : E) {r R : ℝ} (hRr : r < R) :
    tsupport (radialCutoff x₀ r R) ⊆ closedBall x₀ R := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  by_contra hnot
  have hnot_ball : x ∉ ball x₀ R := fun hb ↦ hnot (ball_subset_closedBall hb)
  exact hx (radialCutoff_eq_zero_of_notMem_ball hRr hnot_ball)

theorem hasCompactSupport_radialCutoff [ProperSpace E] (x₀ : E) {r R : ℝ} (hRr : r < R) :
    HasCompactSupport (radialCutoff x₀ r R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R)
    (subset_closure.trans (tsupport_radialCutoff_subset x₀ hRr))

theorem radialCutoff_contDiff [InnerProductSpace ℝ E] (x₀ : E) {r R : ℝ} (hr : 0 < r)
    (hRr : r < R) : ContDiff ℝ ∞ (radialCutoff x₀ r R) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ ball x₀ r
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact radialCutoff_eq_one_of_mem_closedBall hRr (ball_subset_closedBall hy)
  · have hne : x - x₀ ≠ 0 := by
      intro h0
      apply hx
      rw [mem_ball, dist_eq_norm, h0, norm_zero]
      exact hr
    exact (radialProfile_contDiff r R).contDiffAt.comp x
      ((contDiffAt_id.sub contDiffAt_const).norm ℝ hne)

private lemma radialCutoff_eq_of_mem_sphere (x₀ : E) (r R ρ : ℝ) {y : E} (hy : y ∈ sphere x₀ ρ) :
    radialCutoff x₀ r R y = radialProfile r R ρ := by
  rw [radialCutoff_eq_radialProfile, mem_sphere_iff_norm.1 hy]

section RadialIBP

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma continuous_scaled_sphere_det (x₀ : E) {u : E → E} (hu : ContDiff ℝ 2 u) :
    Continuous fun ρ : ℝ ↦ (max ρ 0) ^ (finrank ℝ E - 1) *
      ∫ z in sphere (0 : E) 1, (fderiv ℝ u (x₀ + ρ • z)).det ∂μHE[finrank ℝ E - 1] := by
  have hdet_cont : Continuous fun y : E ↦ (fderiv ℝ u y).det :=
    (ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp
      (hu.continuous_fderiv (by norm_num))
  refine ((continuous_id.max continuous_const).pow _).mul ?_
  have hprod : Continuous fun p : ℝ × sphere (0 : E) 1 ↦ (fderiv ℝ u (x₀ + p.1 • (p.2 : E))).det :=
    hdet_cont.comp (continuous_const.add
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
  have hemb : MeasurableEmbedding (Subtype.val : sphere (0 : E) 1 → E) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have hsub_eq : ∀ ρ : ℝ,
      (∫ z in sphere (0 : E) 1, (fderiv ℝ u (x₀ + ρ • z)).det ∂μHE[finrank ℝ E - 1]) =
        ∫ z : sphere (0 : E) 1, (fderiv ℝ u (x₀ + ρ • (z : E))).det
          ∂(volume : Measure E).toSphere := fun ρ ↦ by
    rw [TauCeti.euclideanHausdorffMeasure_restrict_sphere, hemb.integral_map]
  simp_rw [hsub_eq]
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  refine continuous_iff_continuousAt.2 fun ρ₀ ↦ ?_
  obtain ⟨M, hM⟩ := ((isCompact_closedBall ρ₀ 1).prod isCompact_univ).exists_bound_of_continuousOn
    hprod.norm.continuousOn
  refine continuousAt_of_dominated
    (Eventually.of_forall fun ρ ↦
      (hprod.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (integrable_const (max M 0))
    (ae_of_all _ fun z ↦ (hprod.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with ρ hρ
  filter_upwards with z
  have hmem : (ρ, z) ∈ closedBall ρ₀ 1 ×ˢ univ := ⟨ball_subset_closedBall hρ, mem_univ z⟩
  have hle : ‖(fderiv ℝ u (x₀ + ρ • (z : E))).det‖ ≤ M := by
    simpa only [norm_norm] using hM (ρ, z) hmem
  exact hle.trans (le_max_left M 0)

private lemma setIntegral_radialCutoff_det_eq_integral_Ioo (hdim : 2 ≤ finrank ℝ E)
    (x₀ : E) {r R : ℝ} (hr : 0 < r) (hRr : r < R) {u : E → E} (hu : ContDiff ℝ 2 u) :
    ∫ x in ball x₀ R, radialCutoff x₀ r R x * (fderiv ℝ u x).det =
      ∫ ρ in Ioo (0 : ℝ) R, (-deriv (radialProfile r R) ρ) *
        ∫ x in ball x₀ ρ, (fderiv ℝ u x).det := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  have hR : 0 < R := hr.trans hRr
  have hdet_cont : Continuous fun y : E ↦ (fderiv ℝ u y).det :=
    (ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp
      (hu.continuous_fderiv (by norm_num))
  have hint_ball : IntegrableOn (fun x ↦ radialCutoff x₀ r R x * (fderiv ℝ u x).det) (ball x₀ R) :=
    (((radialCutoff_contDiff x₀ hr hRr).continuous.mul hdet_cont).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall
  rw [TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere x₀ R hint_ball]
  let S : ℝ → ℝ := fun ρ ↦ (max ρ 0) ^ (finrank ℝ E - 1) *
    ∫ z in sphere (0 : E) 1, (fderiv ℝ u (x₀ + ρ • z)).det ∂μHE[finrank ℝ E - 1]
  have hS_eq : ∀ {ρ : ℝ}, 0 < ρ →
      S ρ = ∫ y in sphere x₀ ρ, (fderiv ℝ u y).det ∂μHE[finrank ℝ E - 1] := fun hρ ↦ by
    dsimp only [S]
    rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one _ x₀ hρ,
      smul_eq_mul, max_eq_left hρ.le]
  have hsphere_eq : EqOn
      (fun ρ ↦ ∫ y in sphere x₀ ρ, radialCutoff x₀ r R y * (fderiv ℝ u y).det ∂μHE[finrank ℝ E - 1])
      (fun ρ ↦ radialProfile r R ρ * S ρ) (Ioo 0 R) := fun ρ hρ ↦ by
    dsimp only
    have hcongr : EqOn (fun y ↦ radialCutoff x₀ r R y * (fderiv ℝ u y).det)
        (fun y ↦ radialProfile r R ρ * (fderiv ℝ u y).det) (sphere x₀ ρ) := fun y hy ↦ by
      dsimp only
      rw [radialCutoff_eq_of_mem_sphere x₀ r R ρ hy]
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hcongr, integral_const_mul,
      hS_eq hρ.1]
  rw [setIntegral_congr_fun measurableSet_Ioo hsphere_eq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le]
  let G : ℝ → ℝ := fun ρ ↦ ∫ t in (0 : ℝ)..ρ, S t
  have hS_cont : Continuous S := continuous_scaled_sphere_det x₀ hu
  have hG_deriv : ∀ ρ ∈ uIcc (0 : ℝ) R, HasDerivAt G (S ρ) ρ := fun ρ _ ↦
    intervalIntegral.integral_hasDerivAt_right (hS_cont.intervalIntegrable _ _)
      (hS_cont.stronglyMeasurableAtFilter _ _) hS_cont.continuousAt
  have hprof_deriv : ∀ ρ ∈ uIcc (0 : ℝ) R,
      HasDerivAt (radialProfile r R) (deriv (radialProfile r R) ρ) ρ := fun ρ _ ↦
    ((radialProfile_contDiff r R).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) ρ).hasDerivAt
  have hd_prof_cont : Continuous (deriv (radialProfile r R)) :=
    ((radialProfile_contDiff r R).continuous_deriv (by simp))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hprof_deriv hG_deriv
    (hd_prof_cont.intervalIntegrable 0 R) (hS_cont.intervalIntegrable 0 R)
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  have hprofR : radialProfile r R R = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    simp
  rw [hibp, hprofR, zero_mul, hG0, mul_zero, sub_self, zero_sub,
    ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hR.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
  have hG_ball : G ρ = ∫ x in ball x₀ ρ, (fderiv ℝ u x).det := by
    dsimp only [G]
    rw [intervalIntegral.integral_of_le hρ.1.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ hS_eq ht.1),
      TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere x₀ ρ
        ((hdet_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ ρ)).mono_set
          ball_subset_closedBall)]
  rw [hG_ball]
  ring

private lemma setIntegral_radialCutoff_det_eq_distributionalJacobian (hdim : 2 ≤ finrank ℝ E)
    (x₀ : E) {r R : ℝ} (hr : 0 < r) (hRr : r < R) {u : E → E} (hu : ContDiff ℝ 2 u) :
    ∫ x in ball x₀ R, radialCutoff x₀ r R x * (fderiv ℝ u x).det =
      -(1 / (finrank ℝ E : ℝ)) *
        ∫ x in ball x₀ R, ⟪(fderiv ℝ u x).adjugate (u x), gradient (radialCutoff x₀ r R) x⟫_ℝ := by
  have h1 : 1 ≤ finrank ℝ E := by omega
  have hR : 0 < R := hr.trans hRr
  let η : E → ℝ := radialCutoff x₀ r R
  have hη : ContDiff ℝ 1 η := (radialCutoff_contDiff x₀ hr hRr).of_le (by simp)
  let W : E → E := fun x ↦ η x • ((fderiv ℝ u x).adjugate (u x))
  have hadj_u : ContDiff ℝ 1 (fun x ↦ (fderiv ℝ u x).adjugate (u x)) :=
    ((ContinuousLinearMap.contDiff_adjugate (k := 1)).comp
      (hu.fderiv_right (by norm_num))).clm_apply (hu.of_le (by simp))
  have hW_cd : ContDiff ℝ 1 W := hη.smul hadj_u
  have hgg := TauCeti.setIntegral_ball_trace_fderiv_eq_sphere h1 x₀ hR hW_cd
  have hsph_zero : ∫ y in sphere x₀ R, ⟪W y, R⁻¹ • (y - x₀)⟫_ℝ ∂μHE[finrank ℝ E - 1] = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hnot : y ∉ ball x₀ R := by
      rw [mem_ball, mem_sphere.1 hy]
      exact lt_irrefl R
    simp [W, η, radialCutoff_eq_zero_of_notMem_ball hRr hnot]
  rw [hsph_zero] at hgg
  have htrace_W : ∀ x : E, LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) =
      ⟪(fderiv ℝ u x).adjugate (u x), gradient η x⟫_ℝ +
        (finrank ℝ E : ℝ) * (η x * (fderiv ℝ u x).det) := fun x ↦ by
    have hfd_W : HasFDerivAt W
        ((fderiv ℝ η x).smulRight ((fderiv ℝ u x).adjugate (u x)) +
          η x • fderiv ℝ (fun y ↦ (fderiv ℝ u y).adjugate (u y)) x) x := by
      rw [add_comm]
      exact ((hη.differentiable one_ne_zero x).hasFDerivAt).smul
        ((hadj_u.differentiable one_ne_zero x).hasFDerivAt)
    have hpiola : LinearMap.trace ℝ E
        (fderiv ℝ (fun y ↦ (fderiv ℝ u y).adjugate (u y)) x : E →ₗ[ℝ] E) =
        (finrank ℝ E : ℝ) * (fderiv ℝ u x).det := by
      simpa using Sobolev.trace_fderiv_adjugate_comp (g := id) isOpen_univ hu.contDiffOn
        contDiff_id (mem_univ x)
    rw [hfd_W.fderiv]
    change LinearMap.trace ℝ E
      (((fderiv ℝ η x).smulRight ((fderiv ℝ u x).adjugate (u x)) : E →L[ℝ] E) +
        (η x • fderiv ℝ (fun y ↦ (fderiv ℝ u y).adjugate (u y)) x : E →L[ℝ] E) : E →ₗ[ℝ] E) = _
    have hsmul_coe : ((η x • fderiv ℝ (fun y ↦ (fderiv ℝ u y).adjugate (u y)) x : E →L[ℝ] E) :
        E →ₗ[ℝ] E) =
        η x • (fderiv ℝ (fun y ↦ (fderiv ℝ u y).adjugate (u y)) x : E →ₗ[ℝ] E) := rfl
    rw [map_add, hsmul_coe, map_smul, trace_smulRight_eq_apply, hpiola,
      _root_.gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]
    ring
  have hint1 : IntegrableOn
      (fun x ↦ ⟪(fderiv ℝ u x).adjugate (u x), gradient η x⟫_ℝ) (ball x₀ R) :=
    (((hadj_u.continuous).inner
      (hη.continuous_gradient one_ne_zero)).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall
  have hint2 : IntegrableOn (fun x ↦ (finrank ℝ E : ℝ) * (η x * (fderiv ℝ u x).det)) (ball x₀ R) :=
    ((continuous_const.mul (hη.continuous.mul
      ((ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp
        (hu.continuous_fderiv (by norm_num))))).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall
  rw [setIntegral_congr_fun measurableSet_ball fun x _ ↦ htrace_W x,
    integral_add hint1 hint2, integral_const_mul] at hgg
  have hn0 : (finrank ℝ E : ℝ) ≠ 0 := by
    have : 0 < finrank ℝ E := by omega
    positivity
  have hsolve : ∫ x in ball x₀ R, η x * (fderiv ℝ u x).det =
      -(1 / (finrank ℝ E : ℝ)) *
        ∫ x in ball x₀ R, ⟪(fderiv ℝ u x).adjugate (u x), gradient η x⟫_ℝ := by
    field_simp [hn0]
    linarith
  exact hsolve

end RadialIBP
end RadialCutoffs
section MollificationLimitAndPositivity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma norm_indicator_convolution_normed_le {s : Set E} (hs : MeasurableSet s)
    {f : E → E} {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ᵐ z ∂volume.restrict s, ‖f z‖ ≤ C)
    (φ : ContDiffBump (0 : E)) (x : E) :
    ‖(((s.indicator f) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip, volume]
      φ.normed volume) x)‖ ≤ C := by
  rw [convolution_flip, convolution_def]
  have hf_ae : ∀ᵐ z : E, ‖s.indicator f z‖ ≤ C := by
    rw [ae_iff] at hfC ⊢
    refine measure_mono_null (fun z hz ↦ ?_) (by simpa [Measure.restrict_apply' hs] using hfC)
    simp only [mem_ofPred_eq] at hz ⊢
    by_cases hzs : z ∈ s
    · exact ⟨by simpa [indicator_of_mem hzs] using hz, hzs⟩
    · exact False.elim (hz (by simp [indicator_of_notMem hzs, hC]))
  have hshift := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hf_ae
  calc ‖∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) (φ.normed volume t) (s.indicator f (x - t))‖
      ≤ ∫ t, φ.normed volume t * C := norm_integral_le_of_norm_le
        (φ.integrable_normed.mul_const C) (hshift.mono fun t ht ↦ by
          simp only [ContinuousLinearMap.lsmul_apply, norm_smul,
            Real.norm_of_nonneg (φ.nonneg_normed t)]
          exact mul_le_mul_of_nonneg_left ht (φ.nonneg_normed t))
    _ = C := by rw [integral_mul_const, φ.integral_normed, one_mul]

private lemma memLp_of_continuous_on_ball {H : Type*} [NormedAddCommGroup H]
    {x₀ : E} {R : ℝ} {w : E → H} (hw : Continuous w) (p : ℝ≥0∞) :
    MemLp w p (volume.restrict (ball x₀ R)) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hw.norm.continuousOn
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) := ⟨by simpa using measure_ball_lt_top⟩
  refine (memLp_top_of_bound hw.aestronglyMeasurable (max M 0)
    ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_)).mono_exponent le_top
  exact (by simpa only [norm_norm] using hM x (ball_subset_closedBall hx) : ‖w x‖ ≤ M).trans
    (le_max_left M 0)

private lemma ofReal_setIntegral_norm_rpow_eq_eLpNorm_rpow {H : Type*} [NormedAddCommGroup H]
    {s : Set E} {q : ℝ} (hq : 0 < q) {w : E → H}
    (hw : MemLp w (ENNReal.ofReal q) (volume.restrict s)) :
    ENNReal.ofReal (∫ x in s, ‖w x‖ ^ q) =
      (eLpNorm w (ENNReal.ofReal q) (volume.restrict s)) ^ q := by
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hint : Integrable (fun x ↦ ‖w x‖ ^ q) (volume.restrict s) := by
    have h0 := hw.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hq.le] at h0
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hw.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
  refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (w x)) hq.le, ofReal_norm]

private lemma tendsto_setIntegral_rpow_of_tendsto_eLpNorm {H : Type*} [NormedAddCommGroup H]
    {s : Set E} {q : ℝ} (hq : 1 ≤ q)
    {w : ℕ → E → H} (hw : ∀ k, MemLp (w k) (ENNReal.ofReal q) (volume.restrict s))
    (hlim : Tendsto (fun k ↦ eLpNorm (w k) (ENNReal.ofReal q) (volume.restrict s)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x in s, ‖w k x‖ ^ q) atTop (𝓝 0) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hc' := ((ENNReal.continuous_rpow_const (y := q)).continuousAt (x := 0)).tendsto
  rw [ENNReal.zero_rpow_of_pos hq_pos] at hc'
  have hreal : Tendsto (fun k ↦ (ENNReal.ofReal (∫ x in s, ‖w k x‖ ^ q)).toReal)
      atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      ((hc'.comp hlim).congr fun k ↦
        (ofReal_setIntegral_norm_rpow_eq_eLpNorm_rpow hq_pos (hw k)).symm)
  exact hreal.congr fun k ↦ ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦
    Real.rpow_nonneg (norm_nonneg _) q))

private lemma memLp_one_adjugate_apply (hdim : 2 ≤ finrank ℝ E) {p : ℝ}
    (hp : (finrank ℝ E : ℝ) - 1 < p) {Ω : Opens E} {f : E → E}
    (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f) {x₀ : E} {R : ℝ}
    (hballΩ : closedBall x₀ R ⊆ (Ω : Set E)) {C : ℝ} (_hC : 0 ≤ C)
    (hfC : ∀ᵐ x ∂volume.restrict (ball x₀ R), ‖f x‖ ≤ C) :
    MemLp (fun x ↦ (weakFDeriv Ω f x).adjugate (f x)) 1 (volume.restrict (ball x₀ R)) := by
  have hf_Lp : MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) :=
    (memW1pLoc_memLp_on_compact hf hballΩ (isCompact_closedBall x₀ R)).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hadj_f := (memW1pLoc_adjugate_weakFDeriv_memLpLoc hf
    (by
      rw [← ENNReal.ofReal_natCast, Nat.cast_sub (by omega : 1 ≤ finrank ℝ E), Nat.cast_one]
      exact ENNReal.ofReal_le_ofReal hp.le) hballΩ (isCompact_closedBall x₀ R)).2.mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)
  refine (hadj_f.norm.const_mul C).mono'
    ((ContinuousLinearMap.apply ℝ E
      (E' := E)).isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      (hf_Lp.aestronglyMeasurable.prodMk hadj_f.aestronglyMeasurable)) ?_
  filter_upwards [hfC] with x hx
  rw [mul_comm C]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

private lemma tendsto_setIntegral_adjugate_apply_sub_zero (hdim : 2 ≤ finrank ℝ E)
    {p : ℝ} (hp : (finrank ℝ E : ℝ) - 1 < p) {Ω : Opens E} {f : E → E}
    (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f) {x₀ : E} {R : ℝ}
    (hballΩ : closedBall x₀ R ⊆ (Ω : Set E)) {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ᵐ x ∂volume.restrict (ball x₀ R), ‖f x‖ ≤ C)
    {u : ℕ → E → E} (hu_cd : ∀ k, ContDiff ℝ 2 (u k)) (huC : ∀ k x, ‖u k x‖ ≤ C)
    (hu_lim : Tendsto (fun k ↦ eLpNorm (fun x ↦ u k x - f x) (ENNReal.ofReal p)
      (volume.restrict (ball x₀ R))) atTop (𝓝 0))
    (hDu_lim : Tendsto (fun k ↦ eLpNorm (fun x ↦ fderiv ℝ (u k) x - weakFDeriv Ω f x)
      (ENNReal.ofReal p) (volume.restrict (ball x₀ R))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x in ball x₀ R,
      ‖(fderiv ℝ (u k) x).adjugate (u k x) - (weakFDeriv Ω f x).adjugate (f x)‖)
      atTop (𝓝 0) := by
  have hn_real : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hdim
  have hp1 : 1 < p := by linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  let μ := volume.restrict (ball x₀ R)
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using measure_ball_lt_top⟩
  have hf_Lp : MemLp f (ENNReal.ofReal p) μ :=
    (memW1pLoc_memLp_on_compact hf hballΩ (isCompact_closedBall x₀ R)).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hDf_Lp : MemLp (weakFDeriv Ω f) (ENNReal.ofReal p) μ :=
    (memW1pLoc_memLp_weakFDeriv_on_compact hf hballΩ (isCompact_closedBall x₀ R)).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hu_Lp : ∀ k, MemLp (u k) (ENNReal.ofReal p) μ := fun k ↦
    memLp_of_continuous_on_ball (hu_cd k).continuous (ENNReal.ofReal p)
  have hDu_Lp : ∀ k, MemLp (fderiv ℝ (u k)) (ENNReal.ofReal p) μ := fun k ↦
    memLp_of_continuous_on_ball ((hu_cd k).continuous_fderiv (by norm_num)) (ENNReal.ofReal p)
  -- Term 1: `‖(Du_k - Df)_adj (u_k)‖` tends to `0` in `L^1(ball x₀ R)`.
  let q : ℝ := (finrank ℝ E : ℝ) - 1
  have hq1 : 1 ≤ q := by dsimp [q]; linarith
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  have hq_lt_p : q < p := hp
  have hq_le_p : ENNReal.ofReal q ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hq_lt_p.le
  have hDu_q_lim : Tendsto (fun k ↦ eLpNorm (fun x ↦ fderiv ℝ (u k) x - weakFDeriv Ω f x)
      (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ eLpNorm (fun x ↦ fderiv ℝ (u k) x - weakFDeriv Ω f x)
        (ENNReal.ofReal p) μ * (μ univ) ^ (1 / q - 1 / p)) atTop (𝓝 0) := by
      have hne : (μ univ) ^ (1 / q - 1 / p) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le hq_pos hq_lt_p.le))
          (measure_ne_top μ univ)
      simpa using ENNReal.Tendsto.mul_const hDu_lim (Or.inr hne)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ ↦ bot_le) (fun k ↦ ?_)
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq_le_p
      ((hDu_Lp k).aestronglyMeasurable.sub hDf_Lp.aestronglyMeasurable)
    rwa [ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_ofReal hp_pos.le] at h
  have hDu_q_int : Tendsto (fun k ↦ ∫ x in ball x₀ R, ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖ ^ q)
      atTop (𝓝 0) :=
    tendsto_setIntegral_rpow_of_tendsto_eLpNorm hq1
      (fun k ↦ ((hDu_Lp k).sub hDf_Lp).mono_exponent hq_le_p) hDu_q_lim
  have hterm1 : Tendsto (fun k ↦ ∫ x in ball x₀ R,
      ‖(fderiv ℝ (u k) x).adjugate - (weakFDeriv Ω f x).adjugate‖ * ‖u k x‖) atTop (𝓝 0) := by
    let K₁ : ℝ := (finrank ℝ E : ℝ) * ((finrank ℝ E - 1 : ℕ) : ℝ) * C
    have hK₁ : 0 ≤ K₁ := by positivity
    have hbound : ∀ k, ∫ x in ball x₀ R,
        ‖(fderiv ℝ (u k) x).adjugate - (weakFDeriv Ω f x).adjugate‖ * ‖u k x‖ ≤
        K₁ * ∫ x in ball x₀ R, (‖fderiv ℝ (u k) x‖ + ‖weakFDeriv Ω f x‖) ^ (finrank ℝ E - 2) *
          ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖ := fun k ↦ by
      rw [← integral_const_mul]
      have hint_rhs : Integrable (fun x ↦
          (‖fderiv ℝ (u k) x‖ + ‖weakFDeriv Ω f x‖) ^ (finrank ℝ E - 2) *
            ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖) μ := by
        have hsum_Lp : MemLp (fun x ↦ ‖fderiv ℝ (u k) x‖ + ‖weakFDeriv Ω f x‖)
            (ENNReal.ofReal q) μ :=
          ((hDu_Lp k).norm.mono_exponent hq_le_p).add (hDf_Lp.norm.mono_exponent hq_le_p)
        have hdiff_Lp : MemLp (fun x ↦ ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖)
            (ENNReal.ofReal q) μ :=
          ((hDu_Lp k).sub hDf_Lp).norm.mono_exponent hq_le_p
        by_cases hn2 : finrank ℝ E = 2
        · simpa [hn2] using hdiff_Lp.integrable (by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1)
        · have hn3 : 3 ≤ finrank ℝ E := by omega
          have hq_gt1 : 1 < q := by
            have : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn3
            dsimp [q]; linarith
          let q' : ℝ := q / (q - 1)
          have hconj : ENNReal.HolderConjugate (ENNReal.ofReal q') (ENNReal.ofReal q) := by
            have hq'_pos : 0 < q' := div_pos (by linarith) (by linarith)
            refine ⟨?_⟩
            rw [← ENNReal.ofReal_inv_of_pos hq'_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
              ← ENNReal.ofReal_add (inv_nonneg.2 hq'_pos.le) (inv_nonneg.2 hq_pos.le),
              ← ENNReal.ofReal_one]
            dsimp [q']; field_simp [show q - 1 ≠ 0 by linarith]
            rw [sub_add_cancel, div_self hq_pos.ne']
            simp
          have hpow_Lp : MemLp (fun x ↦ (‖fderiv ℝ (u k) x‖ + ‖weakFDeriv Ω f x‖) ^
              (finrank ℝ E - 2)) (ENNReal.ofReal q') μ := by
            set m : ℝ := ((finrank ℝ E - 2 : ℕ) : ℝ)
            have hm_pos : 0 < m := by
              have : (1 : ℝ) ≤ (finrank ℝ E - 2 : ℕ) := by
                exact_mod_cast (by omega : 1 ≤ finrank ℝ E - 2)
              dsimp [m]; linarith
            have hpow : MemLp (fun x ↦ ‖‖fderiv ℝ (u k) x‖ + ‖weakFDeriv Ω f x‖‖ ^
                (ENNReal.ofReal m).toReal) (ENNReal.ofReal q / ENNReal.ofReal m) μ :=
              hsum_Lp.norm_rpow_div (ENNReal.ofReal m)
            have hdiv_eq : ENNReal.ofReal q / ENNReal.ofReal m = ENNReal.ofReal q' := by
              rw [← ENNReal.ofReal_div_of_pos hm_pos]
              congr 1
              have hq_sub : q - 1 = m := by
                dsimp [m, q]; rw [Nat.cast_sub (by omega : 2 ≤ finrank ℝ E)]; push_cast; ring
              dsimp [q']; rw [hq_sub]
            rw [hdiv_eq] at hpow
            refine hpow.ae_eq (ae_of_all _ fun x ↦ ?_)
            dsimp only [Pi.add_apply]
            rw [Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofReal hm_pos.le,
              Real.rpow_natCast]
          exact (hpow_Lp.mul hdiff_Lp).integrable le_rfl
      refine integral_mono_of_nonneg
        (ae_of_all _ fun x ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (hint_rhs.const_mul K₁) (ae_of_all _ fun x ↦ ?_)
      have hadj := ContinuousLinearMap.opNorm_adjugate_sub_le (fderiv ℝ (u k) x) (weakFDeriv Ω f x)
      calc ‖(fderiv ℝ (u k) x).adjugate - (weakFDeriv Ω f x).adjugate‖ * ‖u k x‖
          ≤ ((finrank ℝ E : ℝ) * ((finrank ℝ E - 1 : ℕ) : ℝ) *
              (‖fderiv ℝ (u k) x‖ + ‖weakFDeriv Ω f x‖) ^ (finrank ℝ E - 2) *
              ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖) * C :=
            mul_le_mul hadj (huC k x) (norm_nonneg _) (by positivity)
        _ = K₁ * ((‖fderiv ℝ (u k) x‖ + ‖weakFDeriv Ω f x‖) ^ (finrank ℝ E - 2) *
              ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖) := by dsimp [K₁]; ring
    by_cases hn2 : finrank ℝ E = 2
    · have hq_eq1 : q = 1 := by simp [q, hn2]; norm_num
      have h1_lim : Tendsto (fun k ↦ ∫ x in ball x₀ R, ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖)
          atTop (𝓝 0) := by
        simpa [hq_eq1] using hDu_q_int
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using h1_lim.const_mul K₁)
        (fun _ ↦ setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦
          mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        (fun k ↦ by simpa [hn2] using hbound k)
    · have hn3 : 3 ≤ finrank ℝ E := by omega
      have hq_gt1 : 1 < q := by
        have : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn3
        dsimp [q]; linarith
      let q' : ℝ := q / (q - 1)
      have hq'_pos : 0 < q' := div_pos (by linarith) (by linarith)
      have hconj : Real.HolderConjugate q' q := by
        rw [Real.holderConjugate_iff]
        refine ⟨by dsimp [q']; rw [lt_div_iff₀ (by linarith)]; linarith, ?_⟩
        dsimp [q']; field_simp [show q - 1 ≠ 0 by linarith]; ring
      let B : ℝ := 1 + 2 * (∫ x in ball x₀ R, ‖weakFDeriv Ω f x‖ ^ q) ^ (1 / q)
      have hB_pos : 0 < B := by
        have : 0 ≤ ∫ x in ball x₀ R, ‖weakFDeriv Ω f x‖ ^ q :=
          setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
        dsimp [B]; positivity
      have hholder : ∀ᶠ k in atTop, ∫ x in ball x₀ R,
          (‖fderiv ℝ (u k) x‖ + ‖weakFDeriv Ω f x‖) ^ (finrank ℝ E - 2) *
            ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖ ≤
          B ^ (finrank ℝ E - 2) *
            (∫ x in ball x₀ R, ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖ ^ q) ^ (1 / q) := by
        filter_upwards [hDu_q_int.eventually (gt_mem_nhds zero_lt_one)] with k hk1
        have hholder_e := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
          (f := fun x ↦ ‖(‖fderiv ℝ (u k) x‖ + ‖weakFDeriv Ω f x‖) ^ (finrank ℝ E - 2)‖ₑ)
          (g := fun x ↦ ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖ₑ)
          (((hDu_Lp k).norm.add hDf_Lp.norm).aestronglyMeasurable.pow
            (finrank ℝ E - 2)).aemeasurable.eNorm
          ((hDu_Lp k).sub hDf_Lp).aemeasurable.eNorm
        have hq'_mul : ((finrank ℝ E - 2 : ℕ) : ℝ) * q' = q := by
          have hm_ne : ((finrank ℝ E - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          have hq_sub : q - 1 = ((finrank ℝ E - 2 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 2 ≤ finrank ℝ E)]; dsimp [q]; ring
          dsimp [q']; rw [hq_sub]; field_simp [hm_ne]
        have hsum_Lp' : MemLp (fun x ↦ ‖fderiv ℝ (u k) x‖ + ‖weakFDeriv Ω f x‖)
            (ENNReal.ofReal q) μ :=
          ((hDu_Lp k).norm.mono_exponent hq_le_p).add (hDf_Lp.norm.mono_exponent hq_le_p)
        have hsum_bd : (∫⁻ x in ball x₀ R,
            ‖(‖fderiv ℝ (u k) x‖ + ‖weakFDeriv Ω f x‖) ^ (finrank ℝ E - 2)‖ₑ ^ q') ^ (1 / q') ≤
            ENNReal.ofReal (B ^ (finrank ℝ E - 2)) := by
          have hl_eq : (∫⁻ x in ball x₀ R,
              ‖(‖fderiv ℝ (u k) x‖ + ‖weakFDeriv Ω f x‖) ^ (finrank ℝ E - 2)‖ₑ ^ q') =
              (eLpNorm (fun x ↦ ‖fderiv ℝ (u k) x‖ + ‖weakFDeriv Ω f x‖)
                (ENNReal.ofReal q) μ) ^ q := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq_pos).ne'
              ENNReal.ofReal_ne_top hsum_Lp'.aestronglyMeasurable,
              ENNReal.toReal_ofReal hq_pos.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
            refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only
            have hnn : 0 ≤ ‖fderiv ℝ (u k) x‖ + ‖weakFDeriv Ω f x‖ := by positivity
            rw [← Real.rpow_natCast, Real.eNorm_of_nonneg (Real.rpow_nonneg hnn _),
              ← ENNReal.ofReal_rpow_of_nonneg hnn (Nat.cast_nonneg _), ← ENNReal.rpow_mul,
              hq'_mul, Real.eNorm_of_nonneg hnn]
          rw [hl_eq, ← ENNReal.rpow_mul, mul_one_div,
            show q / q' = ((finrank ℝ E - 2 : ℕ) : ℝ) by
              have hm_ne : ((finrank ℝ E - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
              have hq_sub : q - 1 = ((finrank ℝ E - 2 : ℕ) : ℝ) := by
                rw [Nat.cast_sub (by omega : 2 ≤ finrank ℝ E)]; dsimp [q]; ring
              dsimp [q']; rw [hq_sub]; field_simp [hm_ne],
            ENNReal.rpow_natCast, ENNReal.ofReal_pow hB_pos.le]
          refine pow_le_pow_left' ?_ _
          have hle_sum : eLpNorm (fun x ↦ ‖fderiv ℝ (u k) x‖ + ‖weakFDeriv Ω f x‖)
              (ENNReal.ofReal q) μ ≤
              eLpNorm (fun x ↦ ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖) (ENNReal.ofReal q) μ +
                eLpNorm (fun x ↦ 2 * ‖weakFDeriv Ω f x‖) (ENNReal.ofReal q) μ :=
            (eLpNorm_mono_real hsum_Lp'.aestronglyMeasurable fun x ↦ by
              dsimp only [Pi.add_apply]
              rw [Real.norm_of_nonneg (by positivity)]
              linarith [norm_sub_norm_le (fderiv ℝ (u k) x) (weakFDeriv Ω f x)]).trans
              (eLpNorm_add_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1))
          refine hle_sum.trans ?_
          rw [ENNReal.ofReal_add zero_le_one (by positivity)]
          refine add_le_add ?_ ?_
          · have hsub_lp : MemLp (fun x ↦ ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖)
                (ENNReal.ofReal q) μ :=
              ((hDu_Lp k).sub hDf_Lp).norm.mono_exponent hq_le_p
            rw [← ENNReal.rpow_le_rpow_iff hq_pos, ENNReal.ofReal_one, ENNReal.one_rpow,
              ← ofReal_setIntegral_norm_rpow_eq_eLpNorm_rpow hq_pos hsub_lp,
              ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]
            simp only [norm_norm]
            exact hk1.le
          · have h2f : (eLpNorm (fun x ↦ 2 * ‖weakFDeriv Ω f x‖) (ENNReal.ofReal q) μ) ^ q =
                ENNReal.ofReal
                  ((2 * (∫ x in ball x₀ R, ‖weakFDeriv Ω f x‖ ^ q) ^ (1 / q)) ^ q) := by
              change (eLpNorm ((2 : ℝ) • fun x ↦ ‖weakFDeriv Ω f x‖) (ENNReal.ofReal q) μ) ^ q = _
              rw [eLpNorm_const_smul, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
                ← ofReal_setIntegral_norm_rpow_eq_eLpNorm_rpow hq_pos
                  (hDf_Lp.norm.mono_exponent hq_le_p),
                Real.mul_rpow (by norm_num) (Real.rpow_nonneg
                  (setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦
                    Real.rpow_nonneg (norm_nonneg _) q)) _),
                ← Real.rpow_mul (setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦
                  Real.rpow_nonneg (norm_nonneg _) q)),
                one_div_mul_cancel hq_pos.ne', Real.rpow_one, Real.eNorm_of_nonneg (by norm_num),
                ENNReal.ofReal_rpow_of_nonneg (by norm_num) hq_pos.le,
                ← ENNReal.ofReal_mul (by positivity)]
              simp only [norm_norm]
            rw [← ENNReal.rpow_le_rpow_iff hq_pos, h2f,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le]
        have hrhs_q : (∫⁻ x in ball x₀ R,
            ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖ₑ ^ q) ^ (1 / q) =
            ENNReal.ofReal ((∫ x in ball x₀ R, ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖ ^ q) ^
              (1 / q)) := by
          have h1' : (∫⁻ x in ball x₀ R, ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖ₑ ^ q) =
              ENNReal.ofReal (∫ x in ball x₀ R, ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖ ^ q) := by
            have h0 := (ofReal_setIntegral_norm_rpow_eq_eLpNorm_rpow hq_pos
              (((hDu_Lp k).sub hDf_Lp).mono_exponent hq_le_p)).symm
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq_pos).ne'
              ENNReal.ofReal_ne_top
              (((hDu_Lp k).sub hDf_Lp).mono_exponent hq_le_p).aestronglyMeasurable,
              ENNReal.toReal_ofReal hq_pos.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h0
            exact h0
          rw [h1', ENNReal.ofReal_rpow_of_nonneg
            (setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q))
            (by positivity)]
        have hint_lhs : Integrable (fun x ↦
            (‖fderiv ℝ (u k) x‖ + ‖weakFDeriv Ω f x‖) ^ (finrank ℝ E - 2) *
              ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖) μ := by
          have hq_int : Integrable (fun x ↦
              (‖fderiv ℝ (u k) x‖ + ‖weakFDeriv Ω f x‖) ^ (finrank ℝ E - 1)) μ := by
            have h0 := (((hDu_Lp k).norm.add hDf_Lp.norm).mono_exponent
              hq_le_p).integrable_norm_rpow (ENNReal.ofReal_pos.2 hq_pos).ne' ENNReal.ofReal_ne_top
            refine h0.congr (ae_of_all _ fun x ↦ ?_)
            dsimp only [Pi.add_apply]
            rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
              ENNReal.toReal_ofReal hq_pos.le,
              show q = ((finrank ℝ E - 1 : ℕ) : ℝ) by
                rw [Nat.cast_sub (by omega : 1 ≤ finrank ℝ E), Nat.cast_one], Real.rpow_natCast]
          refine hq_int.mono'
            ((((hDu_Lp k).norm.add hDf_Lp.norm).aestronglyMeasurable.pow _).mul
              ((hDu_Lp k).sub hDf_Lp).norm.aestronglyMeasurable)
            (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg
              (pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _) (norm_nonneg _)),
            show finrank ℝ E - 1 = (finrank ℝ E - 2) + 1 by omega, pow_succ]
          exact mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (by rw [add_comm]))
            (pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)
        rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
          ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun _ ↦ by positivity),
          ENNReal.ofReal_mul (by positivity)]
        refine (lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)).le.trans
          (hholder_e.trans (mul_le_mul' hsum_bd hrhs_q.le))
        dsimp only [Pi.mul_apply]
        rw [ENNReal.ofReal_mul (pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _),
          Real.eNorm_of_nonneg (pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _),
          ofReal_norm]
      have hrpow_lim : Tendsto (fun k ↦ K₁ * (B ^ (finrank ℝ E - 2) *
          (∫ x in ball x₀ R, ‖fderiv ℝ (u k) x - weakFDeriv Ω f x‖ ^ q) ^ (1 / q)))
          atTop (𝓝 0) := by
        have hc :=
          (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / q)).continuousAt (x := 0)
        have hc' := hc.tendsto
        rw [Real.zero_rpow (by positivity)] at hc'
        simpa using ((hc'.comp hDu_q_int).const_mul (B ^ (finrank ℝ E - 2))).const_mul K₁
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_lim
        (Eventually.of_forall fun _ ↦ setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦
          mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        (hholder.mono fun k hk ↦ (hbound k).trans
          (mul_le_mul_of_nonneg_left hk hK₁))
  -- Term 2: `‖(Df)_adj (u_k - f)‖` tends to `0` in `L^1(ball x₀ R)`.
  have hadj_Lp := (memW1pLoc_adjugate_weakFDeriv_memLpLoc hf
    (by
      rw [← ENNReal.ofReal_natCast, Nat.cast_sub (by omega : 1 ≤ finrank ℝ E), Nat.cast_one]
      exact hq_le_p) hballΩ (isCompact_closedBall x₀ R)).1.mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)
  let r : ℝ := p / ((finrank ℝ E - 1 : ℕ) : ℝ)
  have hm_pos : (0 : ℝ) < (finrank ℝ E - 1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ finrank ℝ E), Nat.cast_one]; linarith
  have hr1 : 1 < r := by
    dsimp [r]; rw [one_lt_div hm_pos, Nat.cast_sub (by omega : 1 ≤ finrank ℝ E), Nat.cast_one]
    exact hp
  have hr_eq : ENNReal.ofReal p / ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hm_pos]
  rw [hr_eq] at hadj_Lp
  have hadj_L1 : MemLp (fun x ↦ (weakFDeriv Ω f x).adjugate) 1 μ :=
    hadj_Lp.mono_exponent (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1.le)
  let r' : ℝ := r / (r - 1)
  have hr'1 : 1 < r' := by dsimp [r']; rw [one_lt_div (by linarith)]; linarith
  have hconj2 : Real.HolderConjugate r r' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr1, ?_⟩
    dsimp [r']; field_simp [show r - 1 ≠ 0 by linarith]; ring
  have hu_1_lim : Tendsto (fun k ↦ ∫ x in ball x₀ R, ‖u k x - f x‖) atTop (𝓝 0) := by
    have hp_ge1' : ENNReal.ofReal 1 ≤ ENNReal.ofReal p := by
      rw [ENNReal.ofReal_one]; exact hp_ge1
    have hu1_eLp : Tendsto (fun k ↦ eLpNorm (fun x ↦ u k x - f x) (ENNReal.ofReal 1) μ)
        atTop (𝓝 0) := by
      have hmul : Tendsto (fun k ↦ eLpNorm (fun x ↦ u k x - f x) (ENNReal.ofReal p) μ *
          (μ univ) ^ (1 / (1 : ℝ) - 1 / p)) atTop (𝓝 0) := by
        have hne : (μ univ) ^ (1 / (1 : ℝ) - 1 / p) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le zero_lt_one hp1.le))
            (measure_ne_top μ univ)
        simpa using ENNReal.Tendsto.mul_const hu_lim (Or.inr hne)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
        (fun _ ↦ bot_le) (fun k ↦ ?_)
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_ge1'
        ((hu_Lp k).aestronglyMeasurable.sub hf_Lp.aestronglyMeasurable)
      rwa [ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal hp_pos.le] at h
    simpa [Real.rpow_one] using tendsto_setIntegral_rpow_of_tendsto_eLpNorm (q := 1) le_rfl
      (fun k ↦ ((hu_Lp k).sub hf_Lp).mono_exponent hp_ge1') hu1_eLp
  have hintB : ∀ k, Integrable (fun x ↦ ‖(weakFDeriv Ω f x).adjugate‖ * ‖u k x - f x‖) μ :=
    fun k ↦ ((hadj_L1.norm.const_mul (2 * C)).mono'
      (hadj_L1.norm.aestronglyMeasurable.mul ((hu_Lp k).sub hf_Lp).norm.aestronglyMeasurable)
      (hfC.mono fun x hx ↦ by
        dsimp only [Pi.mul_apply, Pi.norm_def, Pi.sub_apply]
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm (2 * C)]
        exact mul_le_mul_of_nonneg_left
          (by linarith [norm_sub_le (u k x) (f x), huC k x]) (norm_nonneg _))).integrable le_rfl
  have hterm2 : Tendsto (fun k ↦ ∫ x in ball x₀ R,
      ‖(weakFDeriv Ω f x).adjugate‖ * ‖u k x - f x‖) atTop (𝓝 0) := by
    let M_adj : ℝ := (eLpNorm (fun x ↦ (weakFDeriv Ω f x).adjugate) (ENNReal.ofReal r) μ).toReal
    have hM_adj : 0 ≤ M_adj := ENNReal.toReal_nonneg
    have hC2 : 0 ≤ (2 * C) ^ (r' - 1) := Real.rpow_nonneg (by positivity) _
    have hholder2 : ∀ k, ∫ x in ball x₀ R, ‖(weakFDeriv Ω f x).adjugate‖ * ‖u k x - f x‖ ≤
        M_adj * ((2 * C) ^ (r' - 1) * ∫ x in ball x₀ R, ‖u k x - f x‖) ^ (1 / r') := fun k ↦ by
      have hhe := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj2
        (f := fun x ↦ ‖(weakFDeriv Ω f x).adjugate‖ₑ)
        (g := fun x ↦ ‖u k x - f x‖ₑ)
        hadj_Lp.aemeasurable.eNorm ((hu_Lp k).sub hf_Lp).aemeasurable.eNorm
      have hr'_int : ∫⁻ x in ball x₀ R, ‖u k x - f x‖ₑ ^ r' ≤
          ENNReal.ofReal ((2 * C) ^ (r' - 1) * ∫ x in ball x₀ R, ‖u k x - f x‖) := by
        have hmul_int : Integrable (fun x ↦ (2 * C) ^ (r' - 1) * ‖u k x - f x‖) μ :=
          (((hu_Lp k).sub hf_Lp).norm.integrable hp_ge1).const_mul _
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hmul_int
          (ae_of_all _ fun _ ↦ mul_nonneg hC2 (norm_nonneg _))]
        refine lintegral_mono_ae ?_
        filter_upwards [hfC] with x hx
        have hdiff_le : ‖u k x - f x‖ ≤ 2 * C := by
          linarith [norm_sub_le (u k x) (f x), huC k x]
        rw [ENNReal.ofReal_mul hC2, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (u k x - f x)) (by linarith : 0 ≤ r'),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsplit : ‖u k x - f x‖ ^ r' = ‖u k x - f x‖ ^ (r' - 1) * ‖u k x - f x‖ := by
          rw [← Real.rpow_add_one' (norm_nonneg _) (by linarith)]; ring_nf
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) hdiff_le (by linarith)) (norm_nonneg _)
      have htot : ∫⁻ x in ball x₀ R,
          ‖(weakFDeriv Ω f x).adjugate‖ₑ * ‖u k x - f x‖ₑ ≤
          ENNReal.ofReal (M_adj * ((2 * C) ^ (r' - 1) *
            ∫ x in ball x₀ R, ‖u k x - f x‖) ^ (1 / r')) := by
        refine hhe.trans ?_
        have h1' : (∫⁻ x in ball x₀ R, ‖(weakFDeriv Ω f x).adjugate‖ₑ ^ r) ^ (1 / r) =
            ENNReal.ofReal M_adj := by
          rw [← ENNReal.toReal_ofReal (by linarith : 0 ≤ r),
            ← eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 (by linarith)).ne'
              ENNReal.ofReal_ne_top hadj_Lp.aestronglyMeasurable,
            ENNReal.ofReal_toReal hadj_Lp.eLpNorm_ne_top]
        rw [h1', ENNReal.ofReal_mul hM_adj]
        refine mul_le_mul_of_nonneg_left ((ENNReal.rpow_le_rpow hr'_int
          (one_div_nonneg.2 (zero_lt_one.trans hr'1).le)).trans ?_) bot_le
        exact (ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC2
          (setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦ norm_nonneg _)))
          (one_div_nonneg.2 (zero_lt_one.trans hr'1).le)).le
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ofReal_integral_eq_lintegral_ofReal (hintB k)
          (ae_of_all _ fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      refine (lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)).le.trans htot
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    have hr'lim : Tendsto (fun k ↦ M_adj * ((2 * C) ^ (r' - 1) *
        ∫ x in ball x₀ R, ‖u k x - f x‖) ^ (1 / r')) atTop (𝓝 0) := by
      have hc :=
        (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / r')).continuousAt (x := 0)
      have hc' := hc.tendsto
      rw [Real.zero_rpow (by positivity)] at hc'
      have hu_mul : Tendsto (fun k ↦ (2 * C) ^ (r' - 1) * ∫ x in ball x₀ R, ‖u k x - f x‖)
          atTop (𝓝 0) := by
        simpa using hu_1_lim.const_mul ((2 * C) ^ (r' - 1))
      simpa using (hc'.comp hu_mul).const_mul M_adj
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr'lim
      (fun _ ↦ setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦
        mul_nonneg (norm_nonneg _) (norm_nonneg _))) hholder2
  have hsum_lim : Tendsto (fun k ↦
      (∫ x in ball x₀ R, ‖(fderiv ℝ (u k) x).adjugate - (weakFDeriv Ω f x).adjugate‖ * ‖u k x‖) +
      (∫ x in ball x₀ R, ‖(weakFDeriv Ω f x).adjugate‖ * ‖u k x - f x‖)) atTop (𝓝 0) := by
    simpa using hterm1.add hterm2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
    (fun _ ↦ setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦ norm_nonneg _)) fun k ↦ ?_
  have hintA : Integrable (fun x ↦
      ‖(fderiv ℝ (u k) x).adjugate - (weakFDeriv Ω f x).adjugate‖ * ‖u k x‖) μ := by
    have hadj_u : MemLp (fun x ↦ (fderiv ℝ (u k) x).adjugate) 1 μ :=
      memLp_of_continuous_on_ball ((ContinuousLinearMap.contDiff_adjugate (k := 0)).continuous.comp
        ((hu_cd k).continuous_fderiv (by norm_num))) 1
    have hdiff_adj := hadj_u.sub hadj_L1
    exact ((hdiff_adj.norm.const_mul C).mono'
      (hdiff_adj.norm.aestronglyMeasurable.mul (hu_Lp k).norm.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply, Pi.norm_def]
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm C]
        exact mul_le_mul_of_nonneg_left (huC k x) (norm_nonneg _))).integrable le_rfl
  rw [← integral_add hintA (hintB k)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    (hintA.add (hintB k)) (ae_of_all _ fun x ↦ ?_)
  have hsplit : (fderiv ℝ (u k) x).adjugate (u k x) - (weakFDeriv Ω f x).adjugate (f x) =
      ((fderiv ℝ (u k) x).adjugate - (weakFDeriv Ω f x).adjugate) (u k x) +
        (weakFDeriv Ω f x).adjugate (u k x - f x) := by
    simp [map_sub]
  simp only [hsplit]
  exact (norm_add_le _ _).trans (add_le_add
    (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _))

/-- For `f ∈ W^{1,p}_loc(Ω; E) ∩ L^∞_loc(Ω; E)` (`2 ≤ finrank ℝ E`, `finrank ℝ E - 1 < p`)
weakly preserving orientation on balls, the distributional Jacobian pairing against any smooth
radial ball cutoff `radialCutoff x₀ r R` (`0 < r < R`, `closedBall x₀ R ⊆ Ω`) is nonnegative. -/
theorem distributionalJacobian_radialCutoff_nonneg (hdim : 2 ≤ finrank ℝ E) {p : ℝ}
    (hp : (finrank ℝ E : ℝ) - 1 < p) {Ω : Opens E} {f : E → E}
    (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f)
    (hf_bdd : ∀ K : Set E, K ⊆ (Ω : Set E) → IsCompact K → MemLp f ∞ (volume.restrict K))
    (hwop : IsWeaklyOrientationPreservingOnBalls Ω f)
    {x₀ : E} {r R : ℝ} (hr : 0 < r) (hRr : r < R) (hballΩ : closedBall x₀ R ⊆ (Ω : Set E)) :
    0 ≤ distributionalJacobian Ω f (radialCutoff x₀ r R) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  have h1 : 1 ≤ finrank ℝ E := by omega
  have hR : 0 < R := hr.trans hRr
  have hn_real : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hdim
  have hp1 : 1 < p := by linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_closedBall x₀ R).exists_cthickening_subset_open Ω.isOpen hballΩ
  set R₁ : ℝ := R + δ
  have hR₁_gt : R < R₁ := by dsimp [R₁]; linarith
  have hR₁_pos : 0 < R₁ := hR.trans hR₁_gt
  have hball₁Ω : closedBall x₀ R₁ ⊆ (Ω : Set E) := by
    refine Subset.trans (fun z hz ↦ ?_) hthick
    rw [cthickening, mem_ofPred_eq]
    by_cases hzr : dist z x₀ ≤ R
    · rw [infEDist_zero_of_mem hzr]; exact bot_le
    · push Not at hzr
      have hdz : 0 < dist z x₀ := hR.trans hzr
      let y : E := x₀ + (R / dist z x₀) • (z - x₀)
      have hy : y ∈ closedBall x₀ R := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg hR.le hdz.le), ← dist_eq_norm,
          div_mul_cancel₀ _ hdz.ne']
      refine (infEDist_le_edist_of_mem hy).trans ?_
      rw [edist_dist]
      have hzy : dist z y = dist z x₀ - R := by
        rw [dist_eq_norm, dist_eq_norm,
          show z - y = (1 - R / dist z x₀) • (z - x₀) by dsimp [y]; rw [sub_smul, one_smul]; abel,
          norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ((div_le_one hdz).2 hzr.le)),
          ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ _ hdz.ne']
      rw [hzy]
      exact ENNReal.ofReal_le_ofReal (by linarith [mem_closedBall.1 hz, show R₁ = R + δ from rfl])
  let B₁ : Opens E := ⟨ball x₀ R₁, isOpen_ball⟩
  have hB₁_sub : (B₁ : Set E) ⊆ (Ω : Set E) := ball_subset_closedBall.trans hball₁Ω
  have : IsFiniteMeasure (volume.restrict (B₁ : Set E)) := ⟨by simpa [B₁] using measure_ball_lt_top⟩
  have hres_B₁ : volume.restrict (B₁ : Set E) ≤ volume.restrict (closedBall x₀ R₁) :=
    Measure.restrict_mono ball_subset_closedBall le_rfl
  have hf_B₁ := (memW1pLoc_memLp_on_compact hf hball₁Ω (isCompact_closedBall x₀ R₁)).mono_measure
    hres_B₁
  have hDf_B₁ := (memW1pLoc_memLp_weakFDeriv_on_compact hf hball₁Ω
    (isCompact_closedBall x₀ R₁)).mono_measure hres_B₁
  have hwd_B₁ : HasWeakFDerivOn volume B₁ f (weakFDeriv Ω f) :=
    (memW1pLoc_hasWeakFDerivOn_weakFDeriv hf).mono hB₁_sub
  have hf_inf := hf_bdd (closedBall x₀ R₁) hball₁Ω (isCompact_closedBall x₀ R₁)
  let C : ℝ := (eLpNormEssSup f (volume.restrict (closedBall x₀ R₁))).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hfC₁ : ∀ᵐ z ∂volume.restrict (closedBall x₀ R₁), ‖f z‖ ≤ C := by
    have hne : eLpNormEssSup f (volume.restrict (closedBall x₀ R₁)) ≠ ⊤ :=
      ne_top_of_le_ne_top hf_inf.eLpNorm_ne_top eLpNormEssSup_le_eLpNorm_top
    filter_upwards [ae_le_eLpNormEssSup (f := f)] with z hz
    rw [← ENNReal.ofReal_le_ofReal_iff hC, ofReal_norm, ENNReal.ofReal_toReal hne]
    exact hz
  have hfC_ball : ∀ᵐ z ∂volume.restrict (ball x₀ R), ‖f z‖ ≤ C :=
    ae_mono (Measure.restrict_mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall hR₁_gt.le)) le_rfl) hfC₁
  -- Smooth mollifications `u k` on `ball x₀ R₁`.
  let φ : ℕ → ContDiffBump (0 : E) := fun k ↦
    { rIn := δ / (4 * (k + 2 : ℝ))
      rOut := δ / (2 * (k + 2 : ℝ))
      rIn_pos := by positivity
      rIn_lt_rOut := div_lt_div_of_pos_left hδ (by positivity) (by linarith) }
  have hφ_lim : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) := by
    simpa [φ] using tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two)
  let u : ℕ → E → E := fun k ↦ (((B₁ : Set E).indicator f) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] E →L[ℝ] E).flip, volume] (φ k).normed volume)
  have hu_cd : ∀ k, ContDiff ℝ 2 (u k) := fun k ↦
    (φ k).hasCompactSupport_normed.contDiff_convolution_right _
      (memLp_one_iff_integrable.1 ((memLp_indicator_iff_restrict
        isOpen_ball.measurableSet.nullMeasurableSet).2
          (hf_B₁.mono_exponent hp_ge1))).locallyIntegrable
      ((φ k).contDiff_normed (n := 2))
  have huC : ∀ k x, ‖u k x‖ ≤ C := fun k x ↦
    norm_indicator_convolution_normed_le isOpen_ball.measurableSet hC
      (ae_mono (Measure.restrict_mono ball_subset_closedBall le_rfl) hfC₁) (φ k) x
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp_ge1⟩
  have hu_lim : Tendsto (fun k ↦ eLpNorm (fun x ↦ u k x - f x) (ENNReal.ofReal p)
      (volume.restrict (ball x₀ R))) atTop (𝓝 0) := by
    have hfull := TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofReal_ne_top hφ_lim
      ((memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet).2 hf_B₁)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfull
      (fun _ ↦ bot_le) fun k ↦ ?_
    have hcongr : eLpNorm (fun x ↦ u k x - f x) (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) =
        eLpNorm (fun x ↦ u k x - (B₁ : Set E).indicator f x) (ENNReal.ofReal p)
          (volume.restrict (ball x₀ R)) :=
      eLpNorm_congr_ae ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
        dsimp only
        rw [indicator_of_mem (show x ∈ (B₁ : Set E) from ball_subset_ball hR₁_gt.le hx)])
    refine hcongr.trans_le ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq
      (eLpNorm_congr_ae (ae_of_all _ fun x ↦ by simp [u, B₁, convolution_flip])))
  have hDu_eq : ∀ k, ∀ x ∈ closedBall x₀ R, fderiv ℝ (u k) x = (((B₁ : Set E).indicator
      (weakFDeriv Ω f)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E).flip, volume] (φ k).normed volume) x :=
    fun k x hx ↦ by
      refine hwd_B₁.fderiv_indicator_convolution_normed hf_B₁ hDf_B₁ hp_ge1 hp_ge1 (φ k) x ?_
      intro y hy
      change y ∈ ball x₀ R₁
      rw [mem_closedBall, dist_eq_norm] at hx hy
      rw [mem_ball, dist_eq_norm]
      have hφ_lt : (φ k).rOut < δ := by
        dsimp [φ]; rw [div_lt_iff₀ (by positivity)]; nlinarith
      calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
        _ ≤ (φ k).rOut + R := add_le_add hy hx
        _ < R₁ := by dsimp [R₁]; linarith
  have hDu_lim : Tendsto (fun k ↦ eLpNorm (fun x ↦ fderiv ℝ (u k) x - weakFDeriv Ω f x)
      (ENNReal.ofReal p) (volume.restrict (ball x₀ R))) atTop (𝓝 0) := by
    have hfull := TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofReal_ne_top hφ_lim
      ((memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet).2 hDf_B₁)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfull
      (fun _ ↦ bot_le) fun k ↦ ?_
    have hcongr : eLpNorm (fun x ↦ fderiv ℝ (u k) x - weakFDeriv Ω f x) (ENNReal.ofReal p)
        (volume.restrict (ball x₀ R)) =
        eLpNorm (fun x ↦ (((B₁ : Set E).indicator (weakFDeriv Ω f))
          ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
            ℝ →L[ℝ] (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E).flip, volume] (φ k).normed volume) x -
          (B₁ : Set E).indicator (weakFDeriv Ω f) x) (ENNReal.ofReal p)
          (volume.restrict (ball x₀ R)) :=
      eLpNorm_congr_ae ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
        dsimp only
        rw [hDu_eq k x (ball_subset_closedBall hx),
          indicator_of_mem (show x ∈ (B₁ : Set E) from ball_subset_ball hR₁_gt.le hx)])
    refine hcongr.trans_le ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq
      (eLpNorm_congr_ae (ae_of_all _ fun x ↦ by simp [B₁, convolution_flip])))
  have hadj_lim := tendsto_setIntegral_adjugate_apply_sub_zero hdim hp hf hballΩ hC hfC_ball
    hu_cd huC hu_lim hDu_lim
  have hpair_f := memLp_one_adjugate_apply hdim hp hf hballΩ hC hfC_ball
  let η : E → ℝ := radialCutoff x₀ r R
  have hn_pos : 0 < finrank ℝ E := by omega
  have hn0 : (finrank ℝ E : ℝ) ≠ 0 := by positivity
  have hRHS_eq : ∀ k, -(1 / (finrank ℝ E : ℝ)) *
      ∫ x in ball x₀ R, ⟪(fderiv ℝ (u k) x).adjugate (u k x), gradient η x⟫_ℝ =
      (1 / (finrank ℝ E : ℝ)) * ∫ ρ in Ioo (0 : ℝ) R, (-deriv (radialProfile r R) ρ) *
        ∫ y in sphere x₀ ρ, ⟪(fderiv ℝ (u k) y).adjugate (u k y), ρ⁻¹ • (y - x₀)⟫_ℝ
          ∂μHE[finrank ℝ E - 1] := fun k ↦ by
    rw [← setIntegral_radialCutoff_det_eq_distributionalJacobian hdim x₀ hr hRr (hu_cd k),
      setIntegral_radialCutoff_det_eq_integral_Ioo hdim x₀ hr hRr (hu_cd k),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    have hst := Sobolev.setIntegral_sphere_adjugate_eq_ball_det h1 x₀ hρ.1 isOpen_univ
      (subset_univ _) ((hu_cd k).of_le (by norm_num)).contDiffOn contDiff_id
    simp only [fderiv_id, ContinuousLinearMap.coe_id, LinearMap.trace_id,
      integral_const_mul, id_eq] at hst
    calc (-deriv (radialProfile r R) ρ) * ∫ x in ball x₀ ρ, (fderiv ℝ (u k) x).det
        = (1 / (finrank ℝ E : ℝ)) * ((-deriv (radialProfile r R) ρ) *
            ((finrank ℝ E : ℝ) * ∫ x in ball x₀ ρ, (fderiv ℝ (u k) x).det)) := by
          field_simp [hn0]
      _ = (1 / (finrank ℝ E : ℝ)) * ((-deriv (radialProfile r R) ρ) *
            ∫ y in sphere x₀ ρ, ⟪(fderiv ℝ (u k) y).adjugate (u k y), ρ⁻¹ • (y - x₀)⟫_ℝ
              ∂μHE[finrank ℝ E - 1]) := by rw [hst]
  obtain ⟨D_st, hD_st⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).norm.continuousOn)
  let D_max : ℝ := (R - r)⁻¹ * max D_st 0
  have hD_max_nn : 0 ≤ D_max := mul_nonneg (inv_nonneg.2 (sub_pos.2 hRr).le) (le_max_right D_st 0)
  have hd_prof_bd : ∀ ρ : ℝ, -deriv (radialProfile r R) ρ ≤ D_max := fun ρ ↦ by
    rw [deriv_radialProfile_eq]
    have hhd : deriv Real.smoothTransition ((R - ρ) / (R - r)) ≤ max D_st 0 := by
      by_cases h0 : (R - ρ) / (R - r) < 0
      · have hev : Real.smoothTransition =ᶠ[𝓝 ((R - ρ) / (R - r))] 0 := by
          filter_upwards [Iio_mem_nhds h0] with t ht
          exact Real.smoothTransition.zero_of_nonpos ht.le
        rw [hev.deriv_eq]; simp [le_max_right D_st 0]
      · by_cases h1' : 1 < (R - ρ) / (R - r)
        · have hev : Real.smoothTransition =ᶠ[𝓝 ((R - ρ) / (R - r))] 1 := by
            filter_upwards [Ioi_mem_nhds h1'] with t ht
            exact Real.smoothTransition.one_of_one_le ht.le
          rw [hev.deriv_eq]; simp [le_max_right D_st 0]
        · have hmem : (R - ρ) / (R - r) ∈ Icc (0 : ℝ) 1 := ⟨not_lt.1 h0, not_lt.1 h1'⟩
          have hle : ‖deriv Real.smoothTransition ((R - ρ) / (R - r))‖ ≤ D_st := by
            simpa only [norm_norm] using hD_st _ hmem
          exact (le_abs_self _).trans (hle.trans (le_max_left D_st 0))
    have hinv : 0 ≤ (R - r)⁻¹ := inv_nonneg.2 (sub_pos.2 hRr).le
    calc -(-(R - r)⁻¹ * deriv Real.smoothTransition ((R - ρ) / (R - r)))
        = (R - r)⁻¹ * deriv Real.smoothTransition ((R - ρ) / (R - r)) := by ring
      _ ≤ (R - r)⁻¹ * max D_st 0 := mul_le_mul_of_nonneg_left hhd hinv
  -- Polar comparison with the exact distributional degree integral on a.e. sphere `sphere x₀ ρ`.
  let J : ℝ → ℝ := fun ρ ↦
    ∫ y in sphere x₀ ρ, ⟪(weakFDeriv Ω f y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ
      ∂μHE[finrank ℝ E - 1]
  have hJ_nonneg : ∀ᵐ ρ ∂volume.restrict (Ioo (0 : ℝ) R), 0 ≤ J ρ := by
    have hsub_set : Ioo (0 : ℝ) R ⊆ {ρ : ℝ | 0 < ρ ∧ closedBall x₀ ρ ⊆ (Ω : Set E)} :=
      fun ρ hρ ↦ ⟨hρ.1, (closedBall_subset_closedBall hρ.2.le).trans hballΩ⟩
    have hwop_x₀ := ae_mono (Measure.restrict_mono hsub_set le_rfl)
      (hwop x₀ (hballΩ (mem_closedBall_self hR.le)))
    filter_upwards [hwop_x₀] with ρ ⟨d, hd_deg, hd_nn⟩
    have hid := hd_deg.2 id contDiff_id
    have htr : ∀ y : E, LinearMap.trace ℝ E (fderiv ℝ (id : E → E) y : E →ₗ[ℝ] E) =
        (finrank ℝ E : ℝ) := fun y ↦ by
      simp [fderiv_id, LinearMap.trace_id]
    simp_rw [htr, integral_mul_const, id_eq] at hid
    dsimp [J]
    rw [← hid]
    exact mul_nonneg (integral_nonneg_of_ae hd_nn) (Nat.cast_nonneg _)
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) := ⟨by simpa using measure_ball_lt_top⟩
  have hpair_uk : ∀ k, MemLp (fun x ↦ (fderiv ℝ (u k) x).adjugate (u k x)) 1
      (volume.restrict (ball x₀ R)) := fun k ↦
    memLp_one_iff_integrable.2 ((((ContinuousLinearMap.contDiff_adjugate (k := 0)).continuous.comp
      ((hu_cd k).continuous_fderiv (by norm_num))).clm_apply
      (hu_cd k).continuous).continuousOn.integrableOn_compact (isCompact_closedBall x₀ R)
      |>.mono_set ball_subset_closedBall)
  obtain ⟨G_max, hG_max⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    (((radialCutoff_contDiff x₀ hr hRr).continuous_gradient (by simp)).norm.continuousOn)
  have hLHS_lim : Tendsto (fun k ↦ -(1 / (finrank ℝ E : ℝ)) *
      ∫ x in ball x₀ R, ⟪(fderiv ℝ (u k) x).adjugate (u k x), gradient η x⟫_ℝ)
      atTop (𝓝 (distributionalJacobian Ω f η)) := by
    have hdj_eq : distributionalJacobian Ω f η = -(1 / (finrank ℝ E : ℝ)) *
        ∫ x in ball x₀ R, ⟪(weakFDeriv Ω f x).adjugate (f x), gradient η x⟫_ℝ := by
      rw [distributionalJacobian_def]; congr 1
      rw [← integral_indicator Ω.isOpen.measurableSet, ← integral_indicator measurableSet_ball]
      refine integral_congr_ae ?_
      have hsph0 : ∀ᵐ x, x ∉ sphere x₀ R :=
        compl_mem_ae_iff.2 (Measure.addHaar_sphere volume x₀ R)
      filter_upwards [hsph0] with x hxs
      by_cases hx : x ∈ ball x₀ R
      · simp [indicator_of_mem hx, indicator_of_mem (hballΩ (ball_subset_closedBall hx))]
      · have hxc : x ∉ closedBall x₀ R := fun hmem ↦
          (eq_or_lt_of_le (mem_closedBall.1 hmem)).elim
            (fun heq ↦ hxs (mem_sphere.2 heq)) (fun hlt ↦ hx (mem_ball.2 hlt))
        have hev : η =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1
          (fun ht ↦ hxc (tsupport_radialCutoff_subset x₀ hRr ht))
        simp [indicator_of_notMem hx, hev.fderiv_eq]
    rw [hdj_eq]
    refine tendsto_const_nhds.mul ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hadj_lim.const_mul (max G_max 0)) (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hgrad_bd : ∀ᵐ x ∂volume.restrict (ball x₀ R), ‖gradient η x‖ ≤ max G_max 0 :=
      (ae_restrict_mem measurableSet_ball).mono fun x hx ↦
        (by simpa only [norm_norm] using hG_max x (ball_subset_closedBall hx) :
          ‖gradient η x‖ ≤ G_max).trans (le_max_left G_max 0)
    have hgrad_m : AEStronglyMeasurable (gradient η) (volume.restrict (ball x₀ R)) :=
      ((radialCutoff_contDiff x₀ hr hRr).continuous_gradient (by simp)).aestronglyMeasurable
    have hinner_c : Continuous (fun p : E × E ↦ ⟪p.1, p.2⟫_ℝ) := continuous_inner
    have hint_f_g : IntegrableOn
        (fun x ↦ ⟪(weakFDeriv Ω f x).adjugate (f x), gradient η x⟫_ℝ) (ball x₀ R) :=
      ((hpair_f.norm.const_mul (max G_max 0)).mono'
        (hinner_c.comp_aestronglyMeasurable (hpair_f.aestronglyMeasurable.prodMk hgrad_m))
        (hgrad_bd.mono fun x hgl ↦ by
          dsimp only [Pi.mul_apply, Pi.norm_def]
          rw [Real.norm_eq_abs, mul_comm (max G_max 0)]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left hgl (norm_nonneg _)))).integrable le_rfl
    have hint_uk_g : IntegrableOn
        (fun x ↦ ⟪(fderiv ℝ (u k) x).adjugate (u k x), gradient η x⟫_ℝ) (ball x₀ R) :=
      (((hpair_uk k).norm.const_mul (max G_max 0)).mono'
        (hinner_c.comp_aestronglyMeasurable ((hpair_uk k).aestronglyMeasurable.prodMk hgrad_m))
        (hgrad_bd.mono fun x hgl ↦ by
          dsimp only [Pi.mul_apply, Pi.norm_def]
          rw [Real.norm_eq_abs, mul_comm (max G_max 0)]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left hgl (norm_nonneg _)))).integrable le_rfl
    rw [← integral_sub hint_uk_g hint_f_g]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      ((((hpair_uk k).sub hpair_f).norm.const_mul (max G_max 0)).integrable le_rfl) ?_
    filter_upwards [hgrad_bd] with x hgl
    rw [Real.norm_eq_abs, ← inner_sub_left, mul_comm (max G_max 0)]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hgl (norm_nonneg _))
  have hinner_c : Continuous (fun p : E × E ↦ ⟪p.1, p.2⟫_ℝ) := continuous_inner
  have hdiff_polar : ∀ k,
      |∫ ρ in Ioo (0 : ℝ) R, (-deriv (radialProfile r R) ρ) *
        (∫ y in sphere x₀ ρ, ⟪(fderiv ℝ (u k) y).adjugate (u k y), ρ⁻¹ • (y - x₀)⟫_ℝ
          ∂μHE[finrank ℝ E - 1] - J ρ)| ≤
      D_max * ∫ x in ball x₀ R,
        ‖(fderiv ℝ (u k) x).adjugate (u k x) - (weakFDeriv Ω f x).adjugate (f x)‖ := fun k ↦ by
    let g : E → ℝ := fun x ↦
      ‖(fderiv ℝ (u k) x).adjugate (u k x) - (weakFDeriv Ω f x).adjugate (f x)‖
    have hg_int : IntegrableOn g (ball x₀ R) := ((hpair_uk k).sub hpair_f).norm.integrable le_rfl
    have hg_ext : Integrable ((ball x₀ R).indicator g) :=
      (integrable_indicator_iff measurableSet_ball).2 hg_int
    have hpolar := TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere x₀ R hg_int
    have hint_sph_g : IntegrableOn
        (fun ρ ↦ ∫ y in sphere x₀ ρ, g y ∂μHE[finrank ℝ E - 1]) (Ioo 0 R) := by
      refine (TauCeti.integrableOn_Ioi_setIntegral_sphere x₀ hg_ext).mono_set Ioo_subset_Ioi_self
        |>.congr_fun (fun ρ hρ ↦ ?_) measurableSet_Ioo
      refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
      have hyb : y ∈ ball x₀ R := by rw [mem_ball, mem_sphere.1 hy]; exact hρ.2
      exact indicator_of_mem hyb g
    rw [hpolar, ← integral_const_mul]
    calc |∫ ρ in Ioo (0 : ℝ) R, (-deriv (radialProfile r R) ρ) *
            (∫ y in sphere x₀ ρ, ⟪(fderiv ℝ (u k) y).adjugate (u k y), ρ⁻¹ • (y - x₀)⟫_ℝ
              ∂μHE[finrank ℝ E - 1] - J ρ)|
        ≤ ∫ ρ in Ioo (0 : ℝ) R, |(-deriv (radialProfile r R) ρ) *
            (∫ y in sphere x₀ ρ, ⟪(fderiv ℝ (u k) y).adjugate (u k y), ρ⁻¹ • (y - x₀)⟫_ℝ
              ∂μHE[finrank ℝ E - 1] - J ρ)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ρ in Ioo (0 : ℝ) R, D_max * ∫ y in sphere x₀ ρ, g y ∂μHE[finrank ℝ E - 1] := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (hint_sph_g.const_mul D_max) ?_
          have hpair_ext : Integrable
              ((ball x₀ R).indicator (fun x ↦ (weakFDeriv Ω f x).adjugate (f x))) :=
            (integrable_indicator_iff measurableSet_ball).2 (hpair_f.integrable le_rfl)
          filter_upwards [ae_restrict_mem measurableSet_Ioo,
            ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
              (TauCeti.ae_integrableOn_sphere x₀ hpair_ext),
            ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
              (TauCeti.ae_integrableOn_sphere x₀ hg_ext)] with ρ hρ hf_vec_sph hg_sph
          have hf_vec_sph' : IntegrableOn (fun y ↦ (weakFDeriv Ω f y).adjugate (f y))
              (sphere x₀ ρ) μHE[finrank ℝ E - 1] :=
            hf_vec_sph.congr_fun (fun y hy ↦ indicator_of_mem (by
              rw [mem_ball, mem_sphere.1 hy]; exact hρ.2) _) isClosed_sphere.measurableSet
          have hg_sph' : IntegrableOn g (sphere x₀ ρ) μHE[finrank ℝ E - 1] :=
            hg_sph.congr_fun (fun y hy ↦ indicator_of_mem (by
              rw [mem_ball, mem_sphere.1 hy]; exact hρ.2) g) isClosed_sphere.measurableSet
          have hprof_nn : 0 ≤ -deriv (radialProfile r R) ρ :=
            neg_nonneg.2 (deriv_radialProfile_nonpos hRr ρ)
          rw [abs_mul, abs_of_nonneg hprof_nn]
          refine mul_le_mul (hd_prof_bd ρ) ?_ (abs_nonneg _) hD_max_nn
          have hrad_c : Continuous (fun y : E ↦ ρ⁻¹ • (y - x₀)) :=
            continuous_const.smul (continuous_id.sub continuous_const)
          have hint_uk_s : IntegrableOn
              (fun y ↦ ⟪(fderiv ℝ (u k) y).adjugate (u k y), ρ⁻¹ • (y - x₀)⟫_ℝ)
              (sphere x₀ ρ) μHE[finrank ℝ E - 1] := by
            have hfin_s : IsFiniteMeasure (μHE[finrank ℝ E - 1].restrict (sphere x₀ ρ)) := by
              constructor
              rw [Measure.restrict_apply_univ, TauCeti.euclideanHausdorffMeasure_sphere x₀ hρ.1]
              exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
                measure_ball_lt_top) (by simp)
            have hcont_s : Continuous
                (fun y ↦ ⟪(fderiv ℝ (u k) y).adjugate (u k y), ρ⁻¹ • (y - x₀)⟫_ℝ) :=
              (((ContinuousLinearMap.contDiff_adjugate (k := 0)).continuous.comp
                ((hu_cd k).continuous_fderiv (by norm_num))).clm_apply
                (hu_cd k).continuous).inner hrad_c
            obtain ⟨Ms, hMs⟩ := (isCompact_sphere x₀ ρ).exists_bound_of_continuousOn
              hcont_s.norm.continuousOn
            exact (memLp_top_of_bound hcont_s.aestronglyMeasurable (max Ms 0)
              ((ae_restrict_mem isClosed_sphere.measurableSet).mono fun y hy ↦
                (by simpa only [norm_norm] using hMs y hy :
                  ‖⟪(fderiv ℝ (u k) y).adjugate (u k y), ρ⁻¹ • (y - x₀)⟫_ℝ‖ ≤ Ms).trans
                  (le_max_left Ms 0))).integrable le_top
          have hn1 : ∀ y ∈ sphere x₀ ρ, ‖ρ⁻¹ • (y - x₀)‖ = 1 := fun y hy ↦ by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.1.le),
              mem_sphere_iff_norm.1 hy, inv_mul_cancel₀ hρ.1.ne']
          have hint_f_s : IntegrableOn
              (fun y ↦ ⟪(weakFDeriv Ω f y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ)
              (sphere x₀ ρ) μHE[finrank ℝ E - 1] :=
            (hf_vec_sph'.norm.mono'
              (hinner_c.comp_aestronglyMeasurable
                (hf_vec_sph'.aestronglyMeasurable.prodMk hrad_c.aestronglyMeasurable))
              ((ae_restrict_mem isClosed_sphere.measurableSet).mono fun y hy ↦
                (abs_real_inner_le_norm _ _).trans (by rw [hn1 y hy, mul_one])))
          dsimp [J]
          rw [← integral_sub hint_uk_s hint_f_s, ← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans
            (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hg_sph' ?_)
          filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with y hy
          simp only [Real.norm_eq_abs, ← inner_sub_left, g]
          exact (abs_real_inner_le_norm _ _).trans (by rw [hn1 y hy, mul_one])
  have hunit_m : Measurable (fun x : E ↦ ‖x - x₀‖⁻¹ • (x - x₀)) := by fun_prop
  have hunit_bd : ∀ x : E, ‖‖x - x₀‖⁻¹ • (x - x₀)‖ ≤ 1 := fun x ↦ by
    by_cases hx0 : x - x₀ = 0
    · simp [hx0]
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
  have hJ_int : IntegrableOn (fun ρ ↦ (-deriv (radialProfile r R) ρ) * J ρ) (Ioo 0 R) := by
    let H : E → ℝ := (ball x₀ R).indicator
      (fun x ↦ ⟪(weakFDeriv Ω f x).adjugate (f x), ‖x - x₀‖⁻¹ • (x - x₀)⟫_ℝ)
    have hH_int : Integrable H := by
      refine (integrable_indicator_iff measurableSet_ball).2 ?_
      refine (hpair_f.integrable le_rfl).norm.mono'
        (hinner_c.comp_aestronglyMeasurable (hpair_f.aestronglyMeasurable.prodMk
          (hunit_m.aestronglyMeasurable.mono_measure Measure.restrict_le_self))) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x _
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hunit_bd x) (norm_nonneg _)).trans (by simp))
    have hJ_base : IntegrableOn J (Ioo 0 R) := by
      refine (TauCeti.integrableOn_Ioi_setIntegral_sphere x₀ hH_int).mono_set
        Ioo_subset_Ioi_self |>.congr_fun (fun ρ hρ ↦ ?_) measurableSet_Ioo
      refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
      simp [H, indicator_of_mem (mem_ball.2 (mem_sphere.1 hy ▸ hρ.2)), mem_sphere_iff_norm.1 hy]
    refine (hJ_base.norm.const_mul D_max).mono'
      (((radialProfile_contDiff r R).continuous_deriv (by simp)).neg.aestronglyMeasurable.mul
        hJ_base.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (neg_nonneg.2 (deriv_radialProfile_nonpos hRr ρ))]
    exact mul_le_mul (hd_prof_bd ρ) le_rfl (abs_nonneg _) hD_max_nn
  have hI_int : ∀ k, IntegrableOn (fun ρ ↦ (-deriv (radialProfile r R) ρ) *
      ∫ y in sphere x₀ ρ, ⟪(fderiv ℝ (u k) y).adjugate (u k y), ρ⁻¹ • (y - x₀)⟫_ℝ
        ∂μHE[finrank ℝ E - 1]) (Ioo 0 R) := fun k ↦ by
    let Fk : E → ℝ := (ball x₀ R).indicator
      (fun x ↦ ⟪(fderiv ℝ (u k) x).adjugate (u k x), ‖x - x₀‖⁻¹ • (x - x₀)⟫_ℝ)
    have hFk_int : Integrable Fk := by
      have hcont_fk : Continuous (fun x ↦ (fderiv ℝ (u k) x).adjugate (u k x)) :=
        ((ContinuousLinearMap.contDiff_adjugate (k := 0)).continuous.comp
          ((hu_cd k).continuous_fderiv (by norm_num))).clm_apply (hu_cd k).continuous
      obtain ⟨Mk, hMk⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
        hcont_fk.norm.continuousOn
      refine (integrable_indicator_iff measurableSet_ball).2 ((memLp_top_of_bound
        (hinner_c.comp_aestronglyMeasurable (hcont_fk.aestronglyMeasurable.prodMk
          (hunit_m.aestronglyMeasurable.mono_measure Measure.restrict_le_self))) (max Mk 0)
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_)).integrable le_top)
      refine (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hunit_bd x) (norm_nonneg _)).trans ?_)
      rw [mul_one]
      exact (by simpa only [norm_norm] using hMk x (ball_subset_closedBall hx) :
        ‖(fderiv ℝ (u k) x).adjugate (u k x)‖ ≤ Mk).trans (le_max_left Mk 0)
    have hIk_base : IntegrableOn (fun ρ ↦
        ∫ y in sphere x₀ ρ, ⟪(fderiv ℝ (u k) y).adjugate (u k y), ρ⁻¹ • (y - x₀)⟫_ℝ
          ∂μHE[finrank ℝ E - 1]) (Ioo 0 R) := by
      refine (TauCeti.integrableOn_Ioi_setIntegral_sphere x₀ hFk_int).mono_set
        Ioo_subset_Ioi_self |>.congr_fun (fun ρ hρ ↦ ?_) measurableSet_Ioo
      refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
      simp [Fk, indicator_of_mem (mem_ball.2 (mem_sphere.1 hy ▸ hρ.2)), mem_sphere_iff_norm.1 hy]
    refine (hIk_base.norm.const_mul D_max).mono'
      (((radialProfile_contDiff r R).continuous_deriv (by simp)).neg.aestronglyMeasurable.mul
        hIk_base.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (neg_nonneg.2 (deriv_radialProfile_nonpos hRr ρ))]
    exact mul_le_mul (hd_prof_bd ρ) le_rfl (abs_nonneg _) hD_max_nn
  have hRHS_nonneg : 0 ≤ ∫ ρ in Ioo (0 : ℝ) R, (-deriv (radialProfile r R) ρ) * J ρ :=
    setIntegral_nonneg_of_ae_restrict (hJ_nonneg.mono fun ρ hJρ ↦
      mul_nonneg (neg_nonneg.2 (deriv_radialProfile_nonpos hRr ρ)) hJρ)
  have hdiff_lim : Tendsto (fun k ↦ ∫ ρ in Ioo (0 : ℝ) R, (-deriv (radialProfile r R) ρ) *
      (∫ y in sphere x₀ ρ, ⟪(fderiv ℝ (u k) y).adjugate (u k y), ρ⁻¹ • (y - x₀)⟫_ℝ
        ∂μHE[finrank ℝ E - 1] - J ρ)) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hadj_lim.const_mul D_max) (fun _ ↦ norm_nonneg _)
        fun k ↦ by simpa using hdiff_polar k)
  have hRHS_lim : Tendsto (fun k ↦ -(1 / (finrank ℝ E : ℝ)) *
      ∫ x in ball x₀ R, ⟪(fderiv ℝ (u k) x).adjugate (u k x), gradient η x⟫_ℝ)
      atTop (𝓝 ((1 / (finrank ℝ E : ℝ)) *
        ∫ ρ in Ioo (0 : ℝ) R, (-deriv (radialProfile r R) ρ) * J ρ)) := by
    have hlim0 : Tendsto (fun k ↦ (1 / (finrank ℝ E : ℝ)) *
        ((∫ ρ in Ioo (0 : ℝ) R, (-deriv (radialProfile r R) ρ) * J ρ) +
          ∫ ρ in Ioo (0 : ℝ) R, (-deriv (radialProfile r R) ρ) *
            (∫ y in sphere x₀ ρ, ⟪(fderiv ℝ (u k) y).adjugate (u k y), ρ⁻¹ • (y - x₀)⟫_ℝ
              ∂μHE[finrank ℝ E - 1] - J ρ)))
        atTop (𝓝 ((1 / (finrank ℝ E : ℝ)) *
          ∫ ρ in Ioo (0 : ℝ) R, (-deriv (radialProfile r R) ρ) * J ρ)) := by
      simpa using (tendsto_const_nhds (x := (1 / (finrank ℝ E : ℝ)))).mul
        ((tendsto_const_nhds (x := ∫ ρ in Ioo (0 : ℝ) R,
          (-deriv (radialProfile r R) ρ) * J ρ)).add hdiff_lim)
    refine hlim0.congr fun k ↦ ?_
    rw [hRHS_eq k, ← integral_add hJ_int (((hI_int k).sub hJ_int).congr_fun
      (fun ρ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioo)]
    exact congrArg ((1 / (finrank ℝ E : ℝ)) * ·)
      (setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ by ring)
  change 0 ≤ distributionalJacobian Ω f η
  rw [tendsto_nhds_unique hLHS_lim hRHS_lim]
  exact mul_nonneg (by positivity) hRHS_nonneg
end MollificationLimitAndPositivity
end Papers.arxiv_2605_01535
