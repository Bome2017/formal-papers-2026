module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kaminaga, "Strong-disorder
   expansion of the root-averaged density of states for the Anderson model on the Bethe
   lattice", arXiv:2605.00478 (v1), https://arxiv.org/abs/2605.00478v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Holomorphic Continuation of Single-Site Stieltjes Transforms

This module formalizes the single-site Stieltjes transforms `s_k(ζ)` and their holomorphic
continuation across the spectral interval `I = (a, b)` into the complex `δ`-neighborhood
`Ω_δ(I)` (`0 < δ < δ₀`) via contour deformation onto the lower boundary arc `η` of `Ω_{δ₀}(I)`
for Masahiro Kaminaga, *Strong-disorder expansion of the root-averaged density of states for
the Anderson model on the Bethe lattice* (`arXiv:2605.00478v1`, Sections 2 and 4).

## Main declarations

* `singleSiteTransform`: the `k`-th single-site Stieltjes transform
  `s_k(ζ) = ∫ t, ((t : ℂ) - ζ)⁻¹ ^ k ∂μ`.
* `singleSiteTransform_one_eq_resolventTransform`: identification of `s_1` with
  `MeasureTheory.resolventTransform`.
* `complexNbhd`: the complex `δ`-neighborhood `Ω_δ(I) = {z ∈ ℂ : infDist z ((↑) '' Ioo a b) < δ}`
  together with openness, connectedness (both of `Ω_δ(I)` and of `Ω_δ(I) ∩ {z | 0 < z.im}`),
  monotonicity in `δ`, and separation estimates between `Ω_δ(I)` and `Ω_{δ₀}(I)ᶜ`.
* `HasLocalAnalyticDensity`: local analyticity of the single-site density `ρ` on `Ω_{δ₀}(I)`
  extending the Lebesgue density of `μ` on `I♯ = (a - δ₀, b + δ₀)`.
* `lowerContourIntegral` and `integral_Isharp_eq_lowerContourIntegral`: contour integral along the
  lower boundary arc `η` of `Ω_{δ₀}(I)` and Cauchy's theorem on the lower half-lens.
* `continuedSingleSiteTransform`, `continuedSingleSiteTransform_eq_of_im_pos`,
  `differentiableOn_continuedSingleSiteTransform`, and
  `exists_bound_continuedSingleSiteTransform`: holomorphic continuation of `s_k` to `Ω_δ(I)` and
  uniform decay bound `‖s_k(ζ)‖ ≤ C_δ (δ₀ - δ)⁻¹ ^ k`.

## Source correspondence

* Equation `(eq:single-site-transform)` (`BetheLatticeDSarXiv.tex`, Section 2):
  `singleSiteTransform`.
* Equations `(190)` and `(281)` (`BetheLatticeDSarXiv.tex`, Sections 1 and 2): `complexNbhd`.
* Local analyticity assumption (`BetheLatticeDSarXiv.tex`, Section 2, lines 274–289):
  `HasLocalAnalyticDensity`.
* Lower boundary contour `η` (`BetheLatticeDSarXiv.tex`, Section 4, lines 770–790, Figure 1):
  `lowerContourIntegral` and `integral_Isharp_eq_lowerContourIntegral`.
* Lemma `(lem:single-site-continuation)` (`BetheLatticeDSarXiv.tex`, Section 4, lines 792–885):
  `continuedSingleSiteTransform`, `continuedSingleSiteTransform_eq_of_im_pos`,
  `differentiableOn_continuedSingleSiteTransform`, and
  `exists_bound_continuedSingleSiteTransform`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2605_00478

/-! ### Single-site Stieltjes transforms -/

/-- The `k`-th single-site Stieltjes transform `s_k(ζ) = ∫ t, ((t : ℂ) - ζ)⁻¹ ^ k ∂μ`
(`BetheLatticeDSarXiv.tex`, Section 2). -/
noncomputable def singleSiteTransform (μ : Measure ℝ) (k : ℕ) (ζ : ℂ) : ℂ :=
  ∫ t : ℝ, ((t : ℂ) - ζ)⁻¹ ^ k ∂μ

/-- Definitional unfolding of `singleSiteTransform`. -/
lemma singleSiteTransform_def (μ : Measure ℝ) (k : ℕ) (ζ : ℂ) :
    singleSiteTransform μ k ζ = ∫ t : ℝ, ((t : ℂ) - ζ)⁻¹ ^ k ∂μ :=
  rfl

/-- For `k = 1`, `singleSiteTransform μ 1 ζ` agrees with `MeasureTheory.resolventTransform μ ζ`. -/
theorem singleSiteTransform_one_eq_resolventTransform (μ : Measure ℝ) (ζ : ℂ) :
    singleSiteTransform μ 1 ζ = MeasureTheory.resolventTransform μ ζ := by
  rw [singleSiteTransform_def, MeasureTheory.resolventTransform_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [resolvent, Ring.inverse_eq_inv']

/-! ### Complex `δ`-neighborhood of `I = (a, b)` -/

/-- The complex `δ`-neighborhood `Ω_δ(I) = {z ∈ ℂ : dist(z, (a, b)) < δ}` of `I = (a, b)`
(`BetheLatticeDSarXiv.tex`, Sections 1 and 2). -/
def complexNbhd (a b δ : ℝ) : Set ℂ :=
  {z : ℂ | Metric.infDist z ((↑) '' Ioo a b) < δ}

/-- Definitional unfolding of `complexNbhd`. -/
lemma complexNbhd_def (a b δ : ℝ) :
    complexNbhd a b δ = {z : ℂ | Metric.infDist z ((↑) '' Ioo a b) < δ} :=
  rfl

/-- Membership characterization for `complexNbhd a b δ` when `a < b`. -/
theorem mem_complexNbhd_iff {a b δ : ℝ} (hab : a < b) {z : ℂ} :
    z ∈ complexNbhd a b δ ↔ ∃ x ∈ Ioo a b, dist z (x : ℂ) < δ := by
  have hne : ((↑) '' Ioo a b : Set ℂ).Nonempty := (nonempty_Ioo.mpr hab).image _
  rw [complexNbhd_def, mem_ofPred_eq, Metric.infDist_lt_iff hne]
  simp only [mem_image, exists_exists_and_eq_and]

/-- The complex `δ`-neighborhood `Ω_δ(I)` is open in `ℂ`. -/
theorem isOpen_complexNbhd (a b δ : ℝ) : IsOpen (complexNbhd a b δ) :=
  isOpen_lt (Metric.continuous_infDist_pt _) continuous_const

/-- Decomposition of `Ω_δ(I)` as the union of open balls centered on `I = (a, b)`. -/
theorem complexNbhd_eq_iUnion_ball {a b δ : ℝ} (hab : a < b) :
    complexNbhd a b δ = ⋃ x ∈ Ioo a b, Metric.ball (x : ℂ) δ := by
  ext z
  simp [mem_complexNbhd_iff hab, Metric.mem_ball]

/-- For `a < b` and `0 < δ`, the complex `δ`-neighborhood `Ω_δ(I)` is connected. -/
theorem isConnected_complexNbhd {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    IsConnected (complexNbhd a b δ) := by
  rw [complexNbhd_eq_iUnion_ball hab]
  have hI : IsConnected ((↑) '' Ioo a b : Set ℂ) :=
    ((convex_Ioo a b).isConnected (nonempty_Ioo.mpr hab)).image _
      Complex.continuous_ofReal.continuousOn
  have hsub : ((↑) '' Ioo a b : Set ℂ) ⊆ ⋃ x ∈ Ioo a b, Metric.ball (x : ℂ) δ := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_biUnion hx (Metric.mem_ball_self hδ)
  refine ⟨hI.nonempty.mono hsub, isPreconnected_of_forall_pair fun z hz w hw ↦ ?_⟩
  rcases mem_iUnion₂.mp hz with ⟨x₁, hx₁, hz₁⟩
  rcases mem_iUnion₂.mp hw with ⟨x₂, hx₂, hw₂⟩
  have hB₁ : IsConnected (Metric.ball (x₁ : ℂ) δ) :=
    (convex_ball (x₁ : ℂ) δ).isConnected (Metric.nonempty_ball.mpr hδ)
  have hB₂ : IsConnected (Metric.ball (x₂ : ℂ) δ) :=
    (convex_ball (x₂ : ℂ) δ).isConnected (Metric.nonempty_ball.mpr hδ)
  have h12 : IsConnected (Metric.ball (x₁ : ℂ) δ ∪ ((↑) '' Ioo a b : Set ℂ)) :=
    hB₁.union ⟨(x₁ : ℂ), Metric.mem_ball_self hδ, mem_image_of_mem _ hx₁⟩ hI
  have h123 : IsConnected
      ((Metric.ball (x₁ : ℂ) δ ∪ ((↑) '' Ioo a b : Set ℂ)) ∪ Metric.ball (x₂ : ℂ) δ) :=
    h12.union ⟨(x₂ : ℂ), Or.inr (mem_image_of_mem _ hx₂), Metric.mem_ball_self hδ⟩ hB₂
  refine ⟨_, union_subset (union_subset (subset_biUnion_of_mem hx₁) hsub)
    (subset_biUnion_of_mem hx₂),
    Or.inl (Or.inl hz₁), Or.inr hw₂, h123.isPreconnected⟩

/-- For `a < b` and `0 < δ`, the upper half `Ω_δ(I) ∩ {z : ℂ | 0 < z.im}` is connected. -/
theorem isConnected_complexNbhd_inter_upperHalfPlane {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    IsConnected (complexNbhd a b δ ∩ {z : ℂ | 0 < z.im}) := by
  have heq : complexNbhd a b δ ∩ {z : ℂ | 0 < z.im} =
      ⋃ x ∈ Ioo a b, (Metric.ball (x : ℂ) δ ∩ {z : ℂ | 0 < z.im}) := by
    rw [complexNbhd_eq_iUnion_ball hab, iUnion₂_inter]
  rw [heq]
  let spine : ℝ → ℂ := fun x ↦ (x : ℂ) + ((δ / 2 : ℝ) : ℂ) * Complex.I
  have hspine_cont : Continuous spine := by fun_prop
  have hS : IsConnected (spine '' Ioo a b) :=
    ((convex_Ioo a b).isConnected (nonempty_Ioo.mpr hab)).image _ hspine_cont.continuousOn
  have hUHP : Convex ℝ {z : ℂ | 0 < z.im} := by
    intro z hz w hw u v hu hv huv
    simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hz hw ⊢
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [zero_mul, zero_add] at huv ⊢
      subst huv
      simpa using hw
    · nlinarith
  have hspine_mem (x : ℝ) : spine x ∈ Metric.ball (x : ℂ) δ ∩ {z : ℂ | 0 < z.im} := by
    refine ⟨?_, ?_⟩
    · simp only [spine, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos (half_pos hδ)]
      linarith
    · simp [spine, half_pos hδ]
  have hsub : spine '' Ioo a b ⊆ ⋃ x ∈ Ioo a b, (Metric.ball (x : ℂ) δ ∩ {z : ℂ | 0 < z.im}) := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_biUnion hx (hspine_mem x)
  refine ⟨hS.nonempty.mono hsub, isPreconnected_of_forall_pair fun z hz w hw ↦ ?_⟩
  rcases mem_iUnion₂.mp hz with ⟨x₁, hx₁, hz₁⟩
  rcases mem_iUnion₂.mp hw with ⟨x₂, hx₂, hw₂⟩
  have hB₁ : IsConnected (Metric.ball (x₁ : ℂ) δ ∩ {z : ℂ | 0 < z.im}) :=
    ((convex_ball (x₁ : ℂ) δ).inter hUHP).isConnected ⟨spine x₁, hspine_mem x₁⟩
  have hB₂ : IsConnected (Metric.ball (x₂ : ℂ) δ ∩ {z : ℂ | 0 < z.im}) :=
    ((convex_ball (x₂ : ℂ) δ).inter hUHP).isConnected ⟨spine x₂, hspine_mem x₂⟩
  have h12 : IsConnected ((Metric.ball (x₁ : ℂ) δ ∩ {z : ℂ | 0 < z.im}) ∪ (spine '' Ioo a b)) :=
    hB₁.union ⟨spine x₁, hspine_mem x₁, mem_image_of_mem _ hx₁⟩ hS
  have h123 : IsConnected
      (((Metric.ball (x₁ : ℂ) δ ∩ {z : ℂ | 0 < z.im}) ∪ (spine '' Ioo a b)) ∪
        (Metric.ball (x₂ : ℂ) δ ∩ {z : ℂ | 0 < z.im})) :=
    h12.union ⟨spine x₂, Or.inr (mem_image_of_mem _ hx₂), hspine_mem x₂⟩ hB₂
  refine ⟨_, union_subset (union_subset (subset_biUnion_of_mem hx₁) hsub)
    (subset_biUnion_of_mem hx₂), Or.inl (Or.inl hz₁), Or.inr hw₂, h123.isPreconnected⟩

/-- Monotonicity of `complexNbhd a b δ` with respect to `δ`. -/
theorem complexNbhd_subset_of_le {a b δ δ₀ : ℝ} (hδ : δ ≤ δ₀) :
    complexNbhd a b δ ⊆ complexNbhd a b δ₀ :=
  fun _ hz ↦ lt_of_lt_of_le hz hδ

/-- Separation bound: any `ζ ∈ Ω_δ(I)` and `w ∉ Ω_{δ₀}(I)` satisfy `δ₀ - δ ≤ dist w ζ`. -/
theorem dist_ge_of_mem_complexNbhd_of_notMem {a b δ δ₀ : ℝ}
    {ζ w : ℂ} (hζ : ζ ∈ complexNbhd a b δ) (hw : w ∉ complexNbhd a b δ₀) :
    δ₀ - δ ≤ dist w ζ := by
  have h1 : δ₀ ≤ Metric.infDist w ((↑) '' Ioo a b) := not_lt.mp hw
  have h2 : Metric.infDist w ((↑) '' Ioo a b) ≤ Metric.infDist ζ ((↑) '' Ioo a b) + dist w ζ :=
    Metric.infDist_le_infDist_add_dist
  linarith [show Metric.infDist ζ ((↑) '' Ioo a b) < δ from hζ]

/-- Norm form of `dist_ge_of_mem_complexNbhd_of_notMem`. -/
theorem norm_sub_ge_of_mem_complexNbhd_of_notMem {a b δ δ₀ : ℝ}
    {ζ w : ℂ} (hζ : ζ ∈ complexNbhd a b δ) (hw : w ∉ complexNbhd a b δ₀) :
    δ₀ - δ ≤ ‖w - ζ‖ := by
  rw [← dist_eq_norm]
  exact dist_ge_of_mem_complexNbhd_of_notMem hζ hw

/-- Every real point `t ∈ I♯ = (a - δ₀, b + δ₀)` lies in `Ω_{δ₀}(I)` when `a < b` and `0 < δ₀`. -/
theorem mem_complexNbhd_of_mem_Isharp {a b δ₀ t : ℝ} (hab : a < b) (hδ₀ : 0 < δ₀)
    (ht : t ∈ Ioo (a - δ₀) (b + δ₀)) :
    (t : ℂ) ∈ complexNbhd a b δ₀ := by
  rw [mem_complexNbhd_iff hab]
  rcases lt_trichotomy t a with hta | hta_eq | hat
  · let x := min ((a + b) / 2) (a + (δ₀ - (a - t)) / 2)
    have hax : a < x := lt_min (by linarith) (by linarith [ht.1])
    refine ⟨x, ⟨hax, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩, ?_⟩
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    have hx_le : x ≤ a + (δ₀ - (a - t)) / 2 := min_le_right _ _
    linarith [ht.1]
  · let x := min ((a + b) / 2) (a + δ₀ / 2)
    have hax : a < x := lt_min (by linarith) (by linarith)
    refine ⟨x, ⟨hax, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩, ?_⟩
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    have hx_le : x ≤ a + δ₀ / 2 := min_le_right _ _
    linarith
  · rcases lt_trichotomy t b with htb | htb_eq | hbt
    · exact ⟨t, ⟨hat, htb⟩, by simp [hδ₀]⟩
    · let x := max ((a + b) / 2) (b - δ₀ / 2)
      have hxb : x < b := max_lt (by linarith) (by linarith)
      refine ⟨x, ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), hxb⟩, ?_⟩
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      have hx_ge : b - δ₀ / 2 ≤ x := le_max_right _ _
      linarith
    · let x := max ((a + b) / 2) (b - (δ₀ - (t - b)) / 2)
      have hxb : x < b := max_lt (by linarith) (by linarith [ht.2])
      refine ⟨x, ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), hxb⟩, ?_⟩
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      have hx_ge : b - (δ₀ - (t - b)) / 2 ≤ x := le_max_right _ _
      linarith [ht.2]

/-- Conversely, any real `t` with `(t : ℂ) ∈ Ω_{δ₀}(I)` belongs to `I♯ = (a - δ₀, b + δ₀)`. -/
theorem mem_Isharp_of_mem_complexNbhd {a b δ₀ t : ℝ} (hab : a < b)
    (ht : (t : ℂ) ∈ complexNbhd a b δ₀) :
    t ∈ Ioo (a - δ₀) (b + δ₀) := by
  rw [mem_complexNbhd_iff hab] at ht
  rcases ht with ⟨x, hx, hdist⟩
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hdist
  exact ⟨by linarith [hx.1, hdist.1], by linarith [hx.2, hdist.2]⟩

/-- The closed interval `[a - δ₀, b + δ₀]` embeds into `closure (complexNbhd a b δ₀)`. -/
theorem image_Icc_subset_closure_complexNbhd {a b δ₀ : ℝ} (hab : a < b) (hδ₀ : 0 < δ₀) :
    ((↑) '' Icc (a - δ₀) (b + δ₀) : Set ℂ) ⊆ closure (complexNbhd a b δ₀) := by
  have hcl : Icc (a - δ₀) (b + δ₀) = closure (Ioo (a - δ₀) (b + δ₀)) :=
    (closure_Ioo (by linarith : a - δ₀ ≠ b + δ₀)).symm
  rw [hcl]
  refine (image_closure_subset_closure_image Complex.continuous_ofReal).trans (closure_mono ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact mem_complexNbhd_of_mem_Isharp hab hδ₀ ht

/-- `closure (complexNbhd a b δ₀)` is compact for `a < b`. -/
theorem isCompact_closure_complexNbhd {a b δ₀ : ℝ} (hab : a < b) :
    IsCompact (closure (complexNbhd a b δ₀)) := by
  refine (isCompact_closedBall (0 : ℂ) (max |a| |b| + δ₀)).of_isClosed_subset isClosed_closure
    (closure_minimal (fun z hz ↦ ?_) Metric.isClosed_closedBall)
  rcases (mem_complexNbhd_iff hab).mp hz with ⟨x, hx, hdist⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx_norm : ‖(x : ℂ)‖ ≤ max |a| |b| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [hx.1, neg_abs_le a, le_max_left |a| |b|]
    · linarith [hx.2, le_abs_self b, le_max_right |a| |b|]
  calc ‖z‖ ≤ ‖(x : ℂ)‖ + ‖z - (x : ℂ)‖ := norm_le_insert' z (x : ℂ)
    _ = ‖(x : ℂ)‖ + dist z (x : ℂ) := by rw [Complex.dist_eq]
    _ ≤ max |a| |b| + δ₀ := by linarith

/-! ### Local analyticity hypothesis -/

/-- Local analyticity assumption on the single-site distribution `μ`: on `I♯ = (a - δ₀, b + δ₀)`,
`μ` has Lebesgue density `ρ` which extends holomorphically to `Ω_{δ₀}(I)` and continuously to
`closure (Ω_{δ₀}(I))` (`BetheLatticeDSarXiv.tex`, Section 2). -/
structure HasLocalAnalyticDensity (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ) : Prop where
  hab : a < b
  hδ₀ : 0 < δ₀
  holo : DifferentiableOn ℂ ρ (complexNbhd a b δ₀)
  cont : ContinuousOn ρ (closure (complexNbhd a b δ₀))
  real_on_Isharp : ∀ t ∈ Ioo (a - δ₀) (b + δ₀), (ρ t).im = 0
  nonneg_on_Isharp : ∀ t ∈ Ioo (a - δ₀) (b + δ₀), 0 ≤ (ρ t).re
  density_eq : μ.restrict (Ioo (a - δ₀) (b + δ₀)) =
    (MeasureTheory.volume.restrict (Ioo (a - δ₀) (b + δ₀))).withDensity
      (fun t ↦ ENNReal.ofReal (ρ t).re)

/-! ### Lower boundary contour `η` and Cauchy's theorem on the lower lens -/

/-- Contour integral along the lower boundary arc `η` of `Ω_{δ₀}(I)` connecting `a - δ₀` to
`b + δ₀`, decomposed into the left quarter-circle around `a`, the bottom horizontal segment
at `Im = -δ₀`, and the right quarter-circle around `b`
(`BetheLatticeDSarXiv.tex`, Section 4). -/
noncomputable def lowerContourIntegral (g : ℂ → ℂ) (a b δ₀ : ℝ) : ℂ :=
  (∫ θ in Real.pi..(3 * Real.pi / 2),
      (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
        g ((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ))) +
    (∫ x in a..b, g ((x : ℂ) - (δ₀ : ℂ) * Complex.I)) +
    (∫ θ in (-Real.pi / 2)..(0 : ℝ),
      (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
        g ((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)))

/-- Definitional unfolding of `lowerContourIntegral`. -/
lemma lowerContourIntegral_def (g : ℂ → ℂ) (a b δ₀ : ℝ) :
    lowerContourIntegral g a b δ₀ =
      (∫ θ in Real.pi..(3 * Real.pi / 2),
          (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
            g ((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ))) +
        (∫ x in a..b, g ((x : ℂ) - (δ₀ : ℂ) * Complex.I)) +
        (∫ θ in (-Real.pi / 2)..(0 : ℝ),
          (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
            g ((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ))) :=
  rfl

private lemma sin_neg_of_Ioo_pi_three_pi_div_two {θ : ℝ}
    (hθ : θ ∈ Ioo Real.pi (3 * Real.pi / 2)) : Real.sin θ < 0 := by
  have heq : θ = (θ - Real.pi) + Real.pi := by ring
  rw [heq, Real.sin_add_pi, neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ.1) (by linarith [hθ.2, Real.pi_pos])

private lemma sin_nonpos_of_Icc_pi_three_pi_div_two {θ : ℝ}
    (hθ : θ ∈ Icc Real.pi (3 * Real.pi / 2)) : Real.sin θ ≤ 0 := by
  have heq : θ = (θ - Real.pi) + Real.pi := by ring
  rw [heq, Real.sin_add_pi, neg_nonpos]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ.1) (by linarith [hθ.2, Real.pi_pos])

private lemma cos_nonpos_of_Icc_pi_three_pi_div_two {θ : ℝ}
    (hθ : θ ∈ Icc Real.pi (3 * Real.pi / 2)) : Real.cos θ ≤ 0 := by
  have heq : θ = (θ - Real.pi) + Real.pi := by ring
  rw [heq, Real.cos_add_pi, neg_nonpos]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩

private lemma sin_neg_of_Ioo_neg_pi_div_two_zero {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi / 2) 0) : Real.sin θ < 0 := by
  have hpos : 0 < Real.sin (-θ) :=
    Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hθ.2) (by linarith [hθ.1, Real.pi_pos])
  rw [Real.sin_neg] at hpos
  linarith

private lemma sin_nonpos_of_Icc_neg_pi_div_two_zero {θ : ℝ}
    (hθ : θ ∈ Icc (-Real.pi / 2) 0) : Real.sin θ ≤ 0 := by
  have hnn : 0 ≤ Real.sin (-θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hθ.2) (by linarith [hθ.1, Real.pi_pos])
  rw [Real.sin_neg] at hnn
  linarith

private lemma leftQuarterDisk_mem_nbhd {a b δ₀ r θ : ℝ} (hab : a < b)
    (hr : r ∈ Ioo 0 δ₀) (hθ : θ ∈ Ioo Real.pi (3 * Real.pi / 2)) :
    (a : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ) ∈ complexNbhd a b δ₀ ∩ {z : ℂ | z.im < 0} := by
  refine ⟨?_, ?_⟩
  · rw [mem_complexNbhd_iff hab]
    let x := min ((a + b) / 2) (a + (δ₀ - r) / 2)
    have hax : a < x := lt_min (by linarith) (by linarith [hr.2])
    refine ⟨x, ⟨hax, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩, ?_⟩
    calc dist ((a : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ)) (x : ℂ)
        ≤ dist ((a : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ)) (a : ℂ) +
            dist (a : ℂ) (x : ℂ) := dist_triangle _ _ _
      _ = r + (x - a) := by
          rw [Complex.dist_eq, add_sub_cancel_left, Complex.dist_eq, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith : a - x < 0)]
          simp [Complex.norm_exp_I_mul_ofReal, abs_of_pos hr.1]
      _ ≤ r + (δ₀ - r) / 2 := by linarith [min_le_right ((a + b) / 2) (a + (δ₀ - r) / 2)]
      _ < δ₀ := by linarith [hr.2]
  · simp only [mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, zero_mul, add_zero]
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    exact mul_neg_of_pos_of_neg hr.1 (sin_neg_of_Ioo_pi_three_pi_div_two hθ)

private lemma rightQuarterDisk_mem_nbhd {a b δ₀ r θ : ℝ} (hab : a < b)
    (hr : r ∈ Ioo 0 δ₀) (hθ : θ ∈ Ioo (-Real.pi / 2) 0) :
    (b : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ) ∈ complexNbhd a b δ₀ ∩ {z : ℂ | z.im < 0} := by
  refine ⟨?_, ?_⟩
  · rw [mem_complexNbhd_iff hab]
    let x := max ((a + b) / 2) (b - (δ₀ - r) / 2)
    have hxb : x < b := max_lt (by linarith) (by linarith [hr.2])
    refine ⟨x, ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), hxb⟩, ?_⟩
    calc dist ((b : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ)) (x : ℂ)
        ≤ dist ((b : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ)) (b : ℂ) +
            dist (b : ℂ) (x : ℂ) := dist_triangle _ _ _
      _ = r + (b - x) := by
          rw [Complex.dist_eq, add_sub_cancel_left, Complex.dist_eq, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < b - x)]
          simp [Complex.norm_exp_I_mul_ofReal, abs_of_pos hr.1]
      _ ≤ r + (δ₀ - r) / 2 := by linarith [le_max_right ((a + b) / 2) (b - (δ₀ - r) / 2)]
      _ < δ₀ := by linarith [hr.2]
  · simp only [mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, zero_mul, add_zero]
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    exact mul_neg_of_pos_of_neg hr.1 (sin_neg_of_Ioo_neg_pi_div_two_zero hθ)

private lemma leftQuarterSector_mem_closure {a b δ₀ r θ : ℝ} (hab : a < b) (hδ₀ : 0 < δ₀)
    (hr : r ∈ Icc 0 δ₀) (hθ : θ ∈ Icc Real.pi (3 * Real.pi / 2)) :
    (a : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ) ∈
      closure (complexNbhd a b δ₀) ∩ {z : ℂ | z.im ≤ 0} := by
  refine ⟨?_, ?_⟩
  · have hcl : Icc 0 δ₀ ×ˢ Icc Real.pi (3 * Real.pi / 2) =
        closure (Ioo 0 δ₀ ×ˢ Ioo Real.pi (3 * Real.pi / 2)) := by
      rw [closure_prod_eq, closure_Ioo (ne_of_lt hδ₀),
        closure_Ioo (by linarith [Real.pi_pos] : Real.pi ≠ 3 * Real.pi / 2)]
    let φ : ℝ × ℝ → ℂ := fun p ↦ (a : ℂ) + (p.1 : ℂ) * Complex.exp (Complex.I * p.2)
    have hcont : Continuous φ := by fun_prop
    have hp : (r, θ) ∈ closure (Ioo 0 δ₀ ×ˢ Ioo Real.pi (3 * Real.pi / 2)) := hcl ▸ ⟨hr, hθ⟩
    refine image_closure_subset_closure_image hcont ⟨(r, θ), hp, rfl⟩ |> closure_mono ?_
    rintro _ ⟨⟨r', θ'⟩, ⟨hr', hθ'⟩, rfl⟩
    exact (leftQuarterDisk_mem_nbhd hab hr' hθ').1
  · simp only [mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, zero_mul, add_zero]
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    nlinarith [hr.1, sin_nonpos_of_Icc_pi_three_pi_div_two hθ]

private lemma rightQuarterSector_mem_closure {a b δ₀ r θ : ℝ} (hab : a < b) (hδ₀ : 0 < δ₀)
    (hr : r ∈ Icc 0 δ₀) (hθ : θ ∈ Icc (-Real.pi / 2) 0) :
    (b : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ) ∈
      closure (complexNbhd a b δ₀) ∩ {z : ℂ | z.im ≤ 0} := by
  refine ⟨?_, ?_⟩
  · have hcl : Icc 0 δ₀ ×ˢ Icc (-Real.pi / 2) 0 =
        closure (Ioo 0 δ₀ ×ˢ Ioo (-Real.pi / 2) 0) := by
      rw [closure_prod_eq, closure_Ioo (ne_of_lt hδ₀),
        closure_Ioo (by linarith [Real.pi_pos] : -Real.pi / 2 ≠ 0)]
    let φ : ℝ × ℝ → ℂ := fun p ↦ (b : ℂ) + (p.1 : ℂ) * Complex.exp (Complex.I * p.2)
    have hcont : Continuous φ := by fun_prop
    have hp : (r, θ) ∈ closure (Ioo 0 δ₀ ×ˢ Ioo (-Real.pi / 2) 0) := hcl ▸ ⟨hr, hθ⟩
    refine image_closure_subset_closure_image hcont ⟨(r, θ), hp, rfl⟩ |> closure_mono ?_
    rintro _ ⟨⟨r', θ'⟩, ⟨hr', hθ'⟩, rfl⟩
    exact (rightQuarterDisk_mem_nbhd hab hr' hθ').1
  · simp only [mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, zero_mul, add_zero]
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    nlinarith [hr.1, sin_nonpos_of_Icc_neg_pi_div_two_zero hθ]

/-- Every point on the left quarter-circle arc of `η` lies in
`closure (complexNbhd a b δ₀) \ complexNbhd a b δ₀` with `Im ≤ 0`. -/
theorem leftQuarterArc_mem_closure_sdiff {a b δ₀ θ : ℝ} (hab : a < b) (hδ₀ : 0 < δ₀)
    (hθ : θ ∈ Icc Real.pi (3 * Real.pi / 2)) :
    (a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ) ∈
      (closure (complexNbhd a b δ₀) \ complexNbhd a b δ₀) ∩ {z : ℂ | z.im ≤ 0} := by
  have hcl := leftQuarterSector_mem_closure hab hδ₀ (right_mem_Icc.mpr hδ₀.le) hθ
  refine ⟨⟨hcl.1, ?_⟩, hcl.2⟩
  rw [mem_complexNbhd_iff hab]
  rintro ⟨x, hx, hdist⟩
  have hcos : Real.cos θ ≤ 0 := cos_nonpos_of_Icc_pi_three_pi_div_two hθ
  have hre : ((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)).re ≤ a := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    nlinarith
  have hnorm_a : ‖((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) - (a : ℂ)‖ = δ₀ := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ₀,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsq_a :
      Complex.normSq (((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) - (a : ℂ)) = δ₀ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, hnorm_a]
  rw [Complex.dist_eq, Complex.norm_def, Real.sqrt_lt' hδ₀] at hdist
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero] at hdist hsq_a
  have hsq : (a - ((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)).re) ^ 2 <
      (x - ((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)).re) ^ 2 := by
    nlinarith [hx.1]
  nlinarith

/-- Every point on the bottom horizontal segment of `η` lies in
`closure (complexNbhd a b δ₀) \ complexNbhd a b δ₀` with `Im ≤ 0`. -/
theorem bottomSegment_mem_closure_sdiff {a b δ₀ x : ℝ} (hab : a < b) (hδ₀ : 0 < δ₀)
    (hx : x ∈ Icc a b) :
    (x : ℂ) - (δ₀ : ℂ) * Complex.I ∈
      (closure (complexNbhd a b δ₀) \ complexNbhd a b δ₀) ∩ {z : ℂ | z.im ≤ 0} := by
  refine ⟨⟨?_, ?_⟩, by simp [hδ₀.le]⟩
  · have hcl : Icc a b ×ˢ Icc (-δ₀) 0 = closure (Ioo a b ×ˢ Ioo (-δ₀) 0) := by
      rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo (by linarith : -δ₀ ≠ 0)]
    let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    have hcont : Continuous φ := by fun_prop
    have hp : (x, -δ₀) ∈ closure (Ioo a b ×ˢ Ioo (-δ₀) 0) :=
      hcl ▸ ⟨hx, left_mem_Icc.mpr (by linarith)⟩
    have hval : φ (x, -δ₀) = (x : ℂ) - (δ₀ : ℂ) * Complex.I := by
      simp [φ, sub_eq_add_neg]
    rw [← hval]
    refine image_closure_subset_closure_image hcont ⟨(x, -δ₀), hp, rfl⟩ |> closure_mono ?_
    rintro _ ⟨⟨x', y'⟩, ⟨hx', hy'⟩, rfl⟩
    rw [mem_complexNbhd_iff hab]
    refine ⟨x', hx', ?_⟩
    simp only [φ, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_neg hy'.2]
    linarith [hy'.1]
  · rw [mem_complexNbhd_iff hab]
    rintro ⟨y, _, hdist⟩
    rw [Complex.dist_eq] at hdist
    have him : δ₀ ≤ ‖(x : ℂ) - (δ₀ : ℂ) * Complex.I - (y : ℂ)‖ := by
      calc δ₀ = |((x : ℂ) - (δ₀ : ℂ) * Complex.I - (y : ℂ)).im| := by
            simp [abs_of_neg (by linarith : -δ₀ < 0)]
        _ ≤ ‖(x : ℂ) - (δ₀ : ℂ) * Complex.I - (y : ℂ)‖ := Complex.abs_im_le_norm _
    linarith

/-- Every point on the right quarter-circle arc of `η` lies in
`closure (complexNbhd a b δ₀) \ complexNbhd a b δ₀` with `Im ≤ 0`. -/
theorem rightQuarterArc_mem_closure_sdiff {a b δ₀ θ : ℝ} (hab : a < b) (hδ₀ : 0 < δ₀)
    (hθ : θ ∈ Icc (-Real.pi / 2) 0) :
    (b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ) ∈
      (closure (complexNbhd a b δ₀) \ complexNbhd a b δ₀) ∩ {z : ℂ | z.im ≤ 0} := by
  have hcl := rightQuarterSector_mem_closure hab hδ₀ (right_mem_Icc.mpr hδ₀.le) hθ
  refine ⟨⟨hcl.1, ?_⟩, hcl.2⟩
  rw [mem_complexNbhd_iff hab]
  rintro ⟨x, hx, hdist⟩
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
  have hre : b ≤ ((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    nlinarith
  have hnorm_b : ‖((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) - (b : ℂ)‖ = δ₀ := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ₀,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsq_b :
      Complex.normSq (((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) - (b : ℂ)) = δ₀ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, hnorm_b]
  rw [Complex.dist_eq, Complex.norm_def, Real.sqrt_lt' hδ₀] at hdist
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero] at hdist hsq_b
  have hsq : (((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)).re - b) ^ 2 <
      (((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)).re - x) ^ 2 := by
    nlinarith [hx.2]
  nlinarith

private lemma middleRect_cauchy {a b δ₀ : ℝ} (hab : a < b) (hδ₀ : 0 < δ₀) {g : ℂ → ℂ}
    (hholo : DifferentiableOn ℂ g (complexNbhd a b δ₀ ∩ {z : ℂ | z.im < 0}))
    (hcont : ContinuousOn g (closure (complexNbhd a b δ₀) ∩ {z : ℂ | z.im ≤ 0})) :
    (∫ x in a..b, g (x - (δ₀ : ℂ) * Complex.I)) - (∫ x in a..b, g x) +
      Complex.I * (∫ y in (-δ₀)..(0 : ℝ), g (b + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-δ₀)..(0 : ℝ), g (a + (y : ℂ) * Complex.I)) = 0 := by
  let z : ℂ := (a : ℂ) - (δ₀ : ℂ) * Complex.I
  let w : ℂ := (b : ℂ)
  have hzre : z.re = a := by simp [z]
  have hwre : w.re = b := by simp [w]
  have hzim : z.im = -δ₀ := by simp [z]
  have hwim : w.im = 0 := by simp [w]
  have hc : ContinuousOn g ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    refine hcont.mono fun p hp ↦ ?_
    rw [hzre, hwre, hzim, hwim, uIcc_of_le hab.le, uIcc_of_le (by linarith : -δ₀ ≤ 0),
      Complex.mem_reProdIm] at hp
    have hcl : Icc a b ×ˢ Icc (-δ₀) 0 = closure (Ioo a b ×ˢ Ioo (-δ₀) 0) := by
      rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo (by linarith : -δ₀ ≠ 0)]
    let φ : ℝ × ℝ → ℂ := fun q ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I
    have hp_eq : p = φ (p.re, p.im) := by
      apply Complex.ext <;> simp [φ]
    have hp_mem : (p.re, p.im) ∈ Icc a b ×ˢ Icc (-δ₀) 0 := ⟨hp.1, hp.2⟩
    rw [hcl] at hp_mem
    refine ⟨?_, hp.2.2⟩
    rw [hp_eq]
    refine image_closure_subset_closure_image (by fun_prop : Continuous φ)
      ⟨(p.re, p.im), hp_mem, rfl⟩ |> closure_mono ?_
    rintro _ ⟨⟨x', y'⟩, ⟨hx', hy'⟩, rfl⟩
    rw [mem_complexNbhd_iff hab]
    refine ⟨x', hx', ?_⟩
    simp only [φ, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_neg hy'.2]
    linarith [hy'.1]
  have hd : DifferentiableOn ℂ g
      (Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im)) := by
    refine hholo.mono fun p hp ↦ ?_
    rw [hzre, hwre, hzim, hwim, min_eq_left hab.le, max_eq_right hab.le,
      min_eq_left (by linarith : -δ₀ ≤ 0), max_eq_right (by linarith : -δ₀ ≤ 0),
      Complex.mem_reProdIm] at hp
    refine ⟨?_, hp.2.2⟩
    rw [mem_complexNbhd_iff hab]
    refine ⟨p.re, hp.1, ?_⟩
    rw [Complex.dist_eq, Complex.norm_def, Real.sqrt_lt' hδ₀]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, sub_self,
      Complex.sub_im, Complex.ofReal_im, sub_zero]
    nlinarith [hp.2.1, hp.2.2]
  have hrect :=
    Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g z w hc hd
  simpa [hzre, hwre, hzim, hwim, sub_eq_add_neg, smul_eq_mul] using hrect

private lemma quarterSector_cauchy {a b δ₀ θ₁ θ₂ : ℝ} (hab : a < b) (hδ₀ : 0 < δ₀)
    (hθlt : θ₁ < θ₂) {c : ℝ}
    (hsec_open : ∀ r ∈ Ioo 0 δ₀, ∀ θ ∈ Ioo θ₁ θ₂,
      (c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ) ∈ complexNbhd a b δ₀ ∩ {z : ℂ | z.im < 0})
    (hsec_cl : ∀ r ∈ Icc 0 δ₀, ∀ θ ∈ Icc θ₁ θ₂,
      (c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ) ∈
        closure (complexNbhd a b δ₀) ∩ {z : ℂ | z.im ≤ 0})
    {g : ℂ → ℂ}
    (hholo : DifferentiableOn ℂ g (complexNbhd a b δ₀ ∩ {z : ℂ | z.im < 0}))
    (hcont : ContinuousOn g (closure (complexNbhd a b δ₀) ∩ {z : ℂ | z.im ≤ 0})) :
    Complex.exp (Complex.I * θ₁) *
        (∫ r in (0 : ℝ)..δ₀, g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ₁))) -
      Complex.exp (Complex.I * θ₂) *
        (∫ r in (0 : ℝ)..δ₀, g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ₂))) +
      (∫ θ in θ₁..θ₂, (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
        g ((c : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ))) = 0 := by
  let h : ℂ → ℂ := fun w ↦ g ((c : ℂ) + Complex.exp w) * Complex.exp w
  have hexp_re_im (w : ℂ) :
      (c : ℂ) + Complex.exp w = (c : ℂ) + (Real.exp w.re : ℂ) * Complex.exp (Complex.I * w.im) := by
    conv_lhs => rw [← Complex.re_add_im w, Complex.exp_add, ← Complex.ofReal_exp,
      mul_comm (w.im : ℂ) Complex.I]
  have h_annulus {ε : ℝ} (hε : 0 < ε) (hεδ : ε < δ₀) :
      Complex.exp (Complex.I * θ₁) *
          (∫ r in ε..δ₀, g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ₁))) -
        Complex.exp (Complex.I * θ₂) *
          (∫ r in ε..δ₀, g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ₂))) +
        (∫ θ in θ₁..θ₂, (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
          g ((c : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ))) -
        (∫ θ in θ₁..θ₂, (ε : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
          g ((c : ℂ) + (ε : ℂ) * Complex.exp (Complex.I * θ))) = 0 := by
    let z : ℂ := (Real.log ε : ℂ) + (θ₁ : ℂ) * Complex.I
    let w : ℂ := (Real.log δ₀ : ℂ) + (θ₂ : ℂ) * Complex.I
    have hlog_le : Real.log ε ≤ Real.log δ₀ := Real.log_le_log hε hεδ.le
    have hzre : z.re = Real.log ε := by simp [z]
    have hwre : w.re = Real.log δ₀ := by simp [w]
    have hzim : z.im = θ₁ := by simp [z]
    have hwim : w.im = θ₂ := by simp [w]
    have hc : ContinuousOn h ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
      refine (hcont.comp
        (by fun_prop : Continuous fun p : ℂ ↦ (c : ℂ) + Complex.exp p).continuousOn
        fun p hp ↦ ?_).mul (by fun_prop : Continuous Complex.exp).continuousOn
      rw [hzre, hwre, hzim, hwim, uIcc_of_le hlog_le, uIcc_of_le hθlt.le,
        Complex.mem_reProdIm] at hp
      rw [hexp_re_im]
      refine hsec_cl (Real.exp p.re) ⟨(Real.exp_pos _).le, ?_⟩ p.im hp.2
      calc Real.exp p.re ≤ Real.exp (Real.log δ₀) := Real.exp_le_exp.mpr hp.1.2
        _ = δ₀ := Real.exp_log hδ₀
    have hd : DifferentiableOn ℂ h
        (Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im)) := by
      refine (hholo.comp
        (by fun_prop : Differentiable ℂ fun p : ℂ ↦ (c : ℂ) + Complex.exp p).differentiableOn
        fun p hp ↦ ?_).mul (Complex.differentiable_exp.differentiableOn)
      rw [hzre, hwre, hzim, hwim, min_eq_left hlog_le, max_eq_right hlog_le,
        min_eq_left hθlt.le, max_eq_right hθlt.le, Complex.mem_reProdIm] at hp
      rw [hexp_re_im]
      refine hsec_open (Real.exp p.re) ⟨Real.exp_pos _, ?_⟩ p.im hp.2
      calc Real.exp p.re < Real.exp (Real.log δ₀) := Real.exp_lt_exp.mpr hp.1.2
        _ = δ₀ := Real.exp_log hδ₀
    have hrect :=
      Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn h z w hc hd
    have hcov (θ : ℝ) (hθ : θ ∈ Icc θ₁ θ₂) :
        (∫ u in Real.log ε..Real.log δ₀, h ((u : ℂ) + (θ : ℂ) * Complex.I)) =
          Complex.exp (Complex.I * θ) *
            (∫ r in ε..δ₀, g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ))) := by
      have hsub : (∫ u in Real.log ε..Real.log δ₀,
          Real.exp u • g ((c : ℂ) + (Real.exp u : ℂ) * Complex.exp (Complex.I * θ))) =
          ∫ r in Real.exp (Real.log ε)..Real.exp (Real.log δ₀),
            g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ)) := by
        refine intervalIntegral.integral_deriv_smul_comp'
          (f := Real.exp) (f' := Real.exp)
          (g := fun r : ℝ ↦ g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ)))
          (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn ?_
        refine hcont.comp (by fun_prop : Continuous fun r : ℝ ↦
          (c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ)).continuousOn ?_
        rintro _ ⟨u, hu, rfl⟩
        rw [uIcc_of_le hlog_le] at hu
        refine hsec_cl (Real.exp u) ⟨(Real.exp_pos _).le, ?_⟩ θ hθ
        calc Real.exp u ≤ Real.exp (Real.log δ₀) := Real.exp_le_exp.mpr hu.2
          _ = δ₀ := Real.exp_log hδ₀
      rw [Real.exp_log hε, Real.exp_log hδ₀] at hsub
      rw [← hsub, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [h, Complex.real_smul, Complex.ofReal_exp]
      rw [show (u : ℂ) + (θ : ℂ) * Complex.I =
        Complex.ofReal u + Complex.ofReal θ * Complex.I from rfl,
        Complex.exp_add, ← Complex.ofReal_exp, mul_comm (θ : ℂ) Complex.I]
      ring
    have hθ_int (r : ℝ) (hr : 0 < r) :
        Complex.I • (∫ θ in θ₁..θ₂, h ((Real.log r : ℂ) + (θ : ℂ) * Complex.I)) =
          ∫ θ in θ₁..θ₂, (r : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
            g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ)) := by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [h]
      rw [show (Real.log r : ℂ) + (θ : ℂ) * Complex.I =
        Complex.ofReal (Real.log r) + Complex.ofReal θ * Complex.I from rfl,
        Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, mul_comm (θ : ℂ) Complex.I]
      ring
    rw [hzre, hwre, hzim, hwim, hcov θ₁ (left_mem_Icc.mpr hθlt.le),
      hcov θ₂ (right_mem_Icc.mpr hθlt.le), hθ_int δ₀ hδ₀, hθ_int ε hε] at hrect
    exact hrect
  have hM_exists : ∃ M : ℝ, 0 ≤ M ∧
      ∀ z ∈ closure (complexNbhd a b δ₀) ∩ {z : ℂ | z.im ≤ 0}, ‖g z‖ ≤ M := by
    have hcomp : IsCompact (closure (complexNbhd a b δ₀) ∩ {z : ℂ | z.im ≤ 0}) :=
      (isCompact_closure_complexNbhd hab).inter_right
        (isClosed_le Complex.continuous_im continuous_const)
    rcases hcomp.exists_bound_of_continuousOn hcont with ⟨C, hC⟩
    exact ⟨max C 0, le_max_right _ _, fun z hz ↦ (hC z hz).trans (le_max_left _ _)⟩
  rcases hM_exists with ⟨M, hM0, hM⟩
  have hlim_ray (θ : ℝ) (hθ : θ ∈ Icc θ₁ θ₂) :
      Filter.Tendsto (fun ε : ℝ ↦ ∫ r in ε..δ₀, g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ r in (0 : ℝ)..δ₀, g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ)))) := by
    have hint_on : IntegrableOn (fun r : ℝ ↦ g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ)))
        [[(0 : ℝ), δ₀]] MeasureTheory.volume := by
      rw [uIcc_of_le hδ₀.le]
      exact (hcont.comp (by fun_prop : Continuous fun r : ℝ ↦
        (c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ)).continuousOn
        fun r hr ↦ hsec_cl r hr θ hθ).integrableOn_Icc
    have hcont_at : ContinuousWithinAt
        (fun ε : ℝ ↦ ∫ r in ε..δ₀, g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ)))
        (Icc (0 : ℝ) δ₀) 0 := by
      simpa only [uIcc_of_le hδ₀.le] using
        intervalIntegral.continuousOn_primitive_interval_left hint_on 0 left_mem_uIcc
    exact hcont_at.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hδ₀)
  have hlim_arc :
      Filter.Tendsto (fun ε : ℝ ↦ ∫ θ in θ₁..θ₂, (ε : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
        g ((c : ℂ) + (ε : ℂ) * Complex.exp (Complex.I * θ)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim_upper : Filter.Tendsto (fun ε : ℝ ↦ ε * (M * (θ₂ - θ₁))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_id.tendsto (0 : ℝ)).mul_const (M * (θ₂ - θ₁))).mono_left
        nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper ?_ ?_
    · exact Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
    · filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
      calc ‖∫ θ in θ₁..θ₂, (ε : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
              g ((c : ℂ) + (ε : ℂ) * Complex.exp (Complex.I * θ))‖
          ≤ (ε * M) * |θ₂ - θ₁| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
            rw [uIoc_of_le hθlt.le] at hθ
            have hmem := hsec_cl ε ⟨hε.1.le, hε.2.le⟩ θ (Ioc_subset_Icc_self hθ)
            calc ‖(ε : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
                    g ((c : ℂ) + (ε : ℂ) * Complex.exp (Complex.I * θ))‖
                = ε * ‖g ((c : ℂ) + (ε : ℂ) * Complex.exp (Complex.I * θ))‖ := by
                  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε.1,
                    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
              _ ≤ ε * M := mul_le_mul_of_nonneg_left (hM _ hmem) hε.1.le
        _ = ε * (M * (θ₂ - θ₁)) := by
            rw [abs_of_pos (sub_pos.mpr hθlt)]
            ring
  have hlim_all :
      Filter.Tendsto (fun ε : ℝ ↦
        Complex.exp (Complex.I * θ₁) *
            (∫ r in ε..δ₀, g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ₁))) -
          Complex.exp (Complex.I * θ₂) *
            (∫ r in ε..δ₀, g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ₂))) +
          (∫ θ in θ₁..θ₂, (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
            g ((c : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ))) -
          (∫ θ in θ₁..θ₂, (ε : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
            g ((c : ℂ) + (ε : ℂ) * Complex.exp (Complex.I * θ))))
        (𝓝[>] (0 : ℝ))
        (𝓝 (Complex.exp (Complex.I * θ₁) *
            (∫ r in (0 : ℝ)..δ₀, g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ₁))) -
          Complex.exp (Complex.I * θ₂) *
            (∫ r in (0 : ℝ)..δ₀, g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ₂))) +
          (∫ θ in θ₁..θ₂, (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
            g ((c : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ))) - 0)) := by
    refine (((tendsto_const_nhds.mul (hlim_ray θ₁ (left_mem_Icc.mpr hθlt.le))).sub
      (tendsto_const_nhds.mul (hlim_ray θ₂ (right_mem_Icc.mpr hθlt.le)))).add
      tendsto_const_nhds).sub hlim_arc
  have hev_zero : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      Complex.exp (Complex.I * θ₁) *
          (∫ r in ε..δ₀, g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ₁))) -
        Complex.exp (Complex.I * θ₂) *
          (∫ r in ε..δ₀, g ((c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ₂))) +
        (∫ θ in θ₁..θ₂, (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
          g ((c : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ))) -
        (∫ θ in θ₁..θ₂, (ε : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
          g ((c : ℂ) + (ε : ℂ) * Complex.exp (Complex.I * θ))) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε using h_annulus hε.1 hε.2
  simpa using tendsto_nhds_unique (hlim_all.congr' hev_zero) tendsto_const_nhds

/-- Cauchy's theorem on the lower lens: for `g` holomorphic on `Ω_{δ₀}(I) ∩ {z | z.im < 0}` and
continuous on `closure (Ω_{δ₀}(I)) ∩ {z | z.im ≤ 0}`, the integral along `I♯ = (a - δ₀, b + δ₀)`
equals `lowerContourIntegral g a b δ₀`
(`BetheLatticeDSarXiv.tex`, Section 4). -/
theorem integral_Isharp_eq_lowerContourIntegral {a b δ₀ : ℝ} (hab : a < b) (hδ₀ : 0 < δ₀)
    {g : ℂ → ℂ}
    (hholo : DifferentiableOn ℂ g (complexNbhd a b δ₀ ∩ {z : ℂ | z.im < 0}))
    (hcont : ContinuousOn g (closure (complexNbhd a b δ₀) ∩ {z : ℂ | z.im ≤ 0})) :
    ∫ t in (a - δ₀)..(b + δ₀), g t = lowerContourIntegral g a b δ₀ := by
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ g t) MeasureTheory.volume (a - δ₀) (b + δ₀) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    refine hcont.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_
    exact ⟨image_Icc_subset_closure_complexNbhd hab hδ₀ (mem_image_of_mem _ ht), by simp⟩
  have hint_1 : IntervalIntegrable (fun t : ℝ ↦ g t) MeasureTheory.volume (a - δ₀) a :=
    hint_g.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc le_rfl (by linarith))
  have hint_2 : IntervalIntegrable (fun t : ℝ ↦ g t) MeasureTheory.volume a b :=
    hint_g.mono_set (by
      rw [uIcc_of_le hab.le, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc (by linarith) (by linarith))
  have hint_3 : IntervalIntegrable (fun t : ℝ ↦ g t) MeasureTheory.volume b (b + δ₀) :=
    hint_g.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc (by linarith) le_rfl)
  have hsplit1 : (∫ t in (a - δ₀)..b, g t) =
      (∫ t in (a - δ₀)..a, g t) + (∫ t in a..b, g t) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2).symm
  have hsplit : (∫ t in (a - δ₀)..(b + δ₀), g t) =
      (∫ t in (a - δ₀)..a, g t) + (∫ t in a..b, g t) + (∫ t in b..(b + δ₀), g t) := by
    rw [← hsplit1]
    exact (intervalIntegral.integral_add_adjacent_intervals (hint_1.trans hint_2) hint_3).symm
  have hleft := quarterSector_cauchy hab hδ₀ (by linarith [Real.pi_pos] : Real.pi < 3 * Real.pi / 2)
    (fun r hr θ hθ ↦ leftQuarterDisk_mem_nbhd hab hr hθ)
    (fun r hr θ hθ ↦ leftQuarterSector_mem_closure hab hδ₀ hr hθ) hholo hcont
  have hright := quarterSector_cauchy hab hδ₀ (by linarith [Real.pi_pos] : -Real.pi / 2 < 0)
    (fun r hr θ hθ ↦ rightQuarterDisk_mem_nbhd hab hr hθ)
    (fun r hr θ hθ ↦ rightQuarterSector_mem_closure hab hδ₀ hr hθ) hholo hcont
  have hmid := middleRect_cauchy hab hδ₀ hholo hcont
  have h_exp_pi : Complex.exp (Complex.I * Real.pi) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have h_exp_3pi2 : Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    simp [hcos, hsin]
  have h_exp_neg_pi2 : Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp [neg_div]
  have h_ray_left :
      (∫ r in (0 : ℝ)..δ₀, g ((a : ℂ) + (r : ℂ) * Complex.exp (Complex.I * Real.pi))) =
        ∫ t in (a - δ₀)..a, g t := by
    have h1 : (∫ r in (0 : ℝ)..δ₀, g ((a : ℂ) + (r : ℂ) * Complex.exp (Complex.I * Real.pi))) =
        ∫ r in (0 : ℝ)..δ₀, g (((a - r : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_congr fun r _ ↦ congrArg g ?_
      rw [h_exp_pi]
      push_cast
      ring
    rw [h1, intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ g t) a, sub_zero]
  have h_ray_right :
      (∫ r in (0 : ℝ)..δ₀, g ((b : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (0 : ℝ)))) =
        ∫ t in b..(b + δ₀), g t := by
    have h1 : (∫ r in (0 : ℝ)..δ₀, g ((b : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (0 : ℝ)))) =
        ∫ r in (0 : ℝ)..δ₀, g (((b + r : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_congr fun r _ ↦ congrArg g ?_
      simp
    rw [h1, intervalIntegral.integral_comp_add_left (fun t : ℝ ↦ g t) b, add_zero]
  have h_ray_vert (c : ℝ) :
      (∫ r in (0 : ℝ)..δ₀, g ((c : ℂ) + (r : ℂ) * (-Complex.I))) =
        ∫ y in (-δ₀)..(0 : ℝ), g ((c : ℂ) + (y : ℂ) * Complex.I) := by
    have h1 : (∫ r in (0 : ℝ)..δ₀, g ((c : ℂ) + (r : ℂ) * (-Complex.I))) =
        ∫ r in (0 : ℝ)..δ₀, g ((c : ℂ) + (((0 - r : ℝ) : ℂ)) * Complex.I) := by
      refine intervalIntegral.integral_congr fun r _ ↦ congrArg g ?_
      push_cast
      ring
    rw [h1, intervalIntegral.integral_comp_sub_left
      (fun y : ℝ ↦ g ((c : ℂ) + (y : ℂ) * Complex.I)) 0, sub_zero, zero_sub]
  rw [h_ray_left, h_exp_pi, h_exp_3pi2, h_ray_vert a] at hleft
  rw [h_ray_right, h_exp_neg_pi2, h_ray_vert b] at hright
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hright
  rw [hsplit, lowerContourIntegral_def]
  linear_combination -hleft - hmid - hright

/-! ### Holomorphic continuation and uniform bound for `s_k` -/

/-- Holomorphic continuation of the `k`-th single-site Stieltjes transform `s_k(ζ)` to `Ω_δ(I)`
for `0 < δ < δ₀` (`BetheLatticeDSarXiv.tex`, Section 4). -/
noncomputable def continuedSingleSiteTransform
    (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ) (k : ℕ) (ζ : ℂ) : ℂ :=
  (∫ t in (Ioo (a - δ₀) (b + δ₀))ᶜ, ((t : ℂ) - ζ)⁻¹ ^ k ∂μ) +
    lowerContourIntegral (fun w ↦ ρ w * ((w - ζ)⁻¹ ^ k)) a b δ₀

/-- Definitional unfolding of `continuedSingleSiteTransform`. -/
lemma continuedSingleSiteTransform_def
    (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ) (k : ℕ) (ζ : ℂ) :
    continuedSingleSiteTransform μ a b δ₀ ρ k ζ =
      (∫ t in (Ioo (a - δ₀) (b + δ₀))ᶜ, ((t : ℂ) - ζ)⁻¹ ^ k ∂μ) +
        lowerContourIntegral (fun w ↦ ρ w * ((w - ζ)⁻¹ ^ k)) a b δ₀ :=
  rfl

private lemma hasDerivAt_sub_inv_pow {w ζ : ℂ} (hne : w - ζ ≠ 0) (k : ℕ) :
    HasDerivAt (fun z : ℂ ↦ (w - z)⁻¹ ^ k) ((k : ℂ) * ((w - ζ)⁻¹ ^ (k + 1))) ζ := by
  have h1 : HasDerivAt (fun z : ℂ ↦ w - z) (-1) ζ := (hasDerivAt_id ζ).const_sub w
  have h2 : HasDerivAt (fun z : ℂ ↦ (w - z)⁻¹) ((w - ζ)⁻¹ ^ 2) ζ := by
    convert h1.inv hne using 1
    field_simp [hne]
  convert h2.pow k using 1
  rcases k with _ | k
  · simp
  · simp [pow_succ]
    ring

private lemma differentiableAt_intervalIntegral_kernel
    {a b δ₀ δ u v : ℝ} (hδlt : δ < δ₀) (huv : u ≤ v)
    {c γ : ℝ → ℂ} (hc : ContinuousOn c (Icc u v)) (hγ : ContinuousOn γ (Icc u v))
    (hγ_out : ∀ s ∈ Icc u v, γ s ∉ complexNbhd a b δ₀)
    {k : ℕ} {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ complexNbhd a b δ) :
    DifferentiableAt ℂ (fun ζ : ℂ ↦ ∫ s in u..v, c s * ((γ s - ζ)⁻¹ ^ k)) ζ₀ := by
  let r₀ := (δ₀ - δ) / 2
  have hr₀_def : r₀ = (δ₀ - δ) / 2 := rfl
  have hr₀ : 0 < r₀ := half_pos (sub_pos.mpr hδlt)
  let U := Metric.ball ζ₀ r₀
  let ν : Measure ℝ := MeasureTheory.volume.restrict (Ioc u v)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc u v, ‖c s‖ ≤ M := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hc with ⟨C, hC⟩
    exact ⟨max C 0, le_max_right _ _, fun s hs ↦ (hC s hs).trans (le_max_left _ _)⟩
  rcases hM_exists with ⟨M, hM0, hM⟩
  have hsep : ∀ s ∈ Icc u v, ∀ ζ ∈ U, r₀ ≤ ‖γ s - ζ‖ := by
    intro s hs ζ hζ
    have h0 : δ₀ - δ ≤ ‖γ s - ζ₀‖ :=
      norm_sub_ge_of_mem_complexNbhd_of_notMem hζ₀ (hγ_out s hs)
    have h1 : ‖ζ - ζ₀‖ < r₀ := by simpa [U, Metric.mem_ball, dist_eq_norm] using hζ
    have htri : ‖γ s - ζ₀‖ ≤ ‖γ s - ζ‖ + ‖ζ - ζ₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (γ s - ζ) (ζ - ζ₀)
    linarith
  let F : ℂ → ℝ → ℂ := fun ζ s ↦ c s * ((γ s - ζ)⁻¹ ^ k)
  let F' : ℂ → ℝ → ℂ := fun ζ s ↦ c s * ((k : ℂ) * ((γ s - ζ)⁻¹ ^ (k + 1)))
  have hF_meas : ∀ᶠ ζ in 𝓝 ζ₀, AEStronglyMeasurable (F ζ) ν := by
    filter_upwards [Metric.ball_mem_nhds ζ₀ hr₀] with ζ hζ
    have hcontF : ContinuousOn (F ζ) (Icc u v) := by
      refine hc.mul ((ContinuousOn.inv₀ (hγ.sub continuousOn_const) fun s hs ↦ ?_).pow k)
      exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hr₀ (hsep s hs ζ hζ)))
    exact (hcontF.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (F ζ₀) ν := by
    have hcontF : ContinuousOn (F ζ₀) (Icc u v) := by
      refine hc.mul ((ContinuousOn.inv₀ (hγ.sub continuousOn_const) fun s hs ↦ ?_).pow k)
      exact norm_ne_zero_iff.mp
        (ne_of_gt (lt_of_lt_of_le hr₀ (hsep s hs ζ₀ (Metric.mem_ball_self hr₀))))
    exact (hcontF.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hF'_meas : AEStronglyMeasurable (F' ζ₀) ν := by
    have hcontF' : ContinuousOn (F' ζ₀) (Icc u v) := by
      refine hc.mul (continuousOn_const.mul
        ((ContinuousOn.inv₀ (hγ.sub continuousOn_const) fun s hs ↦ ?_).pow (k + 1)))
      exact norm_ne_zero_iff.mp
        (ne_of_gt (lt_of_lt_of_le hr₀ (hsep s hs ζ₀ (Metric.mem_ball_self hr₀))))
    exact (hcontF'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ s ∂ν, ∀ ζ ∈ U, ‖F' ζ s‖ ≤ M * k * r₀⁻¹ ^ (k + 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs ζ hζ
    have hs' : s ∈ Icc u v := Ioc_subset_Icc_self hs
    have hne : r₀ ≤ ‖γ s - ζ‖ := hsep s hs' ζ hζ
    calc ‖F' ζ s‖ = ‖c s‖ * (k * ‖γ s - ζ‖⁻¹ ^ (k + 1)) := by
          simp [F', norm_pow, norm_inv]
      _ ≤ M * (k * r₀⁻¹ ^ (k + 1)) := by
          gcongr
          exact hM s hs'
      _ = M * k * r₀⁻¹ ^ (k + 1) := by ring
  have h_deriv : ∀ᵐ s ∂ν, ∀ ζ ∈ U, HasDerivAt (fun z ↦ F z s) (F' ζ s) ζ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs ζ hζ
    have hne : γ s - ζ ≠ 0 :=
      norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hr₀ (hsep s (Ioc_subset_Icc_self hs) ζ hζ)))
    exact (hasDerivAt_sub_inv_pow hne k).const_mul (c s)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ζ₀ hr₀)
    hF_meas hF_int hF'_meas h_bound (integrable_const _) h_deriv).2
  have heq : (fun ζ : ℂ ↦ ∫ s in u..v, c s * ((γ s - ζ)⁻¹ ^ k)) = fun ζ ↦ ∫ s, F ζ s ∂ν := by
    ext ζ
    rw [intervalIntegral.integral_of_le huv]
  rw [heq]
  exact hmain.differentiableAt

/-- On the upper half-plane `{ζ : ℂ | 0 < ζ.im}`, `continuedSingleSiteTransform` agrees with
`singleSiteTransform` (`eq:sk-continuation`). -/
theorem continuedSingleSiteTransform_eq_of_im_pos
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b δ₀ : ℝ} {ρ : ℂ → ℂ}
    (hρ : HasLocalAnalyticDensity μ a b δ₀ ρ) (k : ℕ)
    {ζ : ℂ} (hζim : 0 < ζ.im) :
    continuedSingleSiteTransform μ a b δ₀ ρ k ζ = singleSiteTransform μ k ζ := by
  let Isharp := Ioo (a - δ₀) (b + δ₀)
  have hIsharp_meas : MeasurableSet Isharp := measurableSet_Ioo
  have hint_all : Integrable (fun t : ℝ ↦ ((t : ℂ) - ζ)⁻¹ ^ k) μ := by
    refine Integrable.of_bound ?_ (ζ.im⁻¹ ^ k) (Filter.Eventually.of_forall fun t ↦ ?_)
    · exact ((Complex.continuous_ofReal.sub continuous_const).inv₀
        (fun t ↦ by intro h; have := congrArg Complex.im h; simp at this; linarith)).pow k
        |>.aestronglyMeasurable
    · rw [norm_pow, norm_inv]
      gcongr
      calc ζ.im = |((t : ℂ) - ζ).im| := by simp [abs_of_neg (by linarith : -ζ.im < 0)]
        _ ≤ ‖(t : ℂ) - ζ‖ := Complex.abs_im_le_norm _
  have hsplit_μ : singleSiteTransform μ k ζ =
      (∫ t in Isharpᶜ, ((t : ℂ) - ζ)⁻¹ ^ k ∂μ) + (∫ t in Isharp, ((t : ℂ) - ζ)⁻¹ ^ k ∂μ) := by
    rw [singleSiteTransform_def, ← integral_add_compl hIsharp_meas hint_all, add_comm]
  have hρ_cont_Isharp : ContinuousOn (fun t : ℝ ↦ ρ t) Isharp :=
    hρ.holo.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun t ht ↦ mem_complexNbhd_of_mem_Isharp hρ.hab hρ.hδ₀ ht
  have hdens_aemeas :
      AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (ρ t).re) (MeasureTheory.volume.restrict Isharp) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((Complex.continuous_re.comp_continuousOn hρ_cont_Isharp).aemeasurable hIsharp_meas)
  have hdens_int : (∫ t in Isharp, ((t : ℂ) - ζ)⁻¹ ^ k ∂μ) =
      ∫ t in (a - δ₀)..(b + δ₀), ρ t * ((t : ℂ) - ζ)⁻¹ ^ k := by
    rw [hρ.density_eq,
      integral_withDensity_eq_integral_toReal_smul₀
        hdens_aemeas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    symm
    rw [intervalIntegral.integral_of_le (by linarith [hρ.hab, hρ.hδ₀]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun hIsharp_meas fun t ht ↦ ?_
    rw [ENNReal.toReal_ofReal (hρ.nonneg_on_Isharp t ht), Complex.real_smul]
    congr 1
    apply Complex.ext
    · simp
    · simp [hρ.real_on_Isharp t ht]
  have hcauchy : (∫ t in (a - δ₀)..(b + δ₀), ρ t * ((t : ℂ) - ζ)⁻¹ ^ k) =
      lowerContourIntegral (fun w ↦ ρ w * ((w - ζ)⁻¹ ^ k)) a b δ₀ := by
    refine integral_Isharp_eq_lowerContourIntegral hρ.hab hρ.hδ₀
      (g := fun w ↦ ρ w * ((w - ζ)⁻¹ ^ k)) ?_ ?_
    · refine (hρ.holo.mono inter_subset_left).mul ?_
      refine DifferentiableOn.pow (DifferentiableOn.inv ?_ fun w hw ↦ ?_) k
      · exact differentiableOn_id.sub (differentiableOn_const ζ)
      · have hwim : w.im < 0 := hw.2
        intro h; have := congrArg Complex.im h; simp at this; linarith
    · refine (hρ.cont.mono inter_subset_left).mul ?_
      refine ContinuousOn.pow (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
        fun w hw ↦ ?_) k
      have hwim : w.im ≤ 0 := hw.2
      intro h; have := congrArg Complex.im h; simp at this; linarith
  rw [continuedSingleSiteTransform_def, hsplit_μ, hdens_int, hcauchy, add_comm]

/-- For `δ < δ₀` and any `k : ℕ`, `continuedSingleSiteTransform μ a b δ₀ ρ k` is holomorphic on
`Ω_δ(I)`. -/
theorem differentiableOn_continuedSingleSiteTransform
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b δ₀ δ : ℝ} {ρ : ℂ → ℂ}
    (hρ : HasLocalAnalyticDensity μ a b δ₀ ρ) (hδlt : δ < δ₀) (k : ℕ) :
    DifferentiableOn ℂ (continuedSingleSiteTransform μ a b δ₀ ρ k) (complexNbhd a b δ) := by
  intro ζ₀ hζ₀
  let r₀ := (δ₀ - δ) / 2
  have hr₀_def : r₀ = (δ₀ - δ) / 2 := rfl
  have hr₀ : 0 < r₀ := half_pos (sub_pos.mpr hδlt)
  let U := Metric.ball ζ₀ r₀
  let ν₀ : Measure ℝ := μ.restrict (Ioo (a - δ₀) (b + δ₀))ᶜ
  have hν₀_fin : IsFiniteMeasure ν₀ := inferInstance
  have hsep_real : ∀ t ∈ (Ioo (a - δ₀) (b + δ₀))ᶜ, ∀ ζ ∈ U, r₀ ≤ ‖(t : ℂ) - ζ‖ := by
    intro t ht ζ hζ
    have hnot : (t : ℂ) ∉ complexNbhd a b δ₀ :=
      fun hmem ↦ ht (mem_Isharp_of_mem_complexNbhd hρ.hab hmem)
    have h0 : δ₀ - δ ≤ ‖(t : ℂ) - ζ₀‖ :=
      norm_sub_ge_of_mem_complexNbhd_of_notMem hζ₀ hnot
    have h1 : ‖ζ - ζ₀‖ < r₀ := by simpa [U, Metric.mem_ball, dist_eq_norm] using hζ
    have htri : ‖(t : ℂ) - ζ₀‖ ≤ ‖(t : ℂ) - ζ‖ + ‖ζ - ζ₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le ((t : ℂ) - ζ) (ζ - ζ₀)
    linarith
  have hdiff₀ : DifferentiableAt ℂ
      (fun ζ : ℂ ↦ ∫ t in (Ioo (a - δ₀) (b + δ₀))ᶜ, ((t : ℂ) - ζ)⁻¹ ^ k ∂μ) ζ₀ := by
    let F : ℂ → ℝ → ℂ := fun ζ t ↦ ((t : ℂ) - ζ)⁻¹ ^ k
    let F' : ℂ → ℝ → ℂ := fun ζ t ↦ (k : ℂ) * (((t : ℂ) - ζ)⁻¹ ^ (k + 1))
    have hF_meas : ∀ᶠ ζ in 𝓝 ζ₀, AEStronglyMeasurable (F ζ) ν₀ := by
      filter_upwards with ζ
      exact (((Complex.continuous_ofReal.sub continuous_const).measurable.inv.pow_const k
        ).aestronglyMeasurable)
    have hF_int : Integrable (F ζ₀) ν₀ := by
      refine Integrable.of_bound
        (((Complex.continuous_ofReal.sub continuous_const).measurable.inv.pow_const k
          ).aestronglyMeasurable)
        (r₀⁻¹ ^ k) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with t ht
      rw [norm_pow, norm_inv]
      gcongr
      exact hsep_real t ht ζ₀ (Metric.mem_ball_self hr₀)
    have hF'_meas : AEStronglyMeasurable (F' ζ₀) ν₀ :=
      (measurable_const.mul
        ((Complex.continuous_ofReal.sub continuous_const).measurable.inv.pow_const (k + 1)
          )).aestronglyMeasurable
    have h_bound : ∀ᵐ t ∂ν₀, ∀ ζ ∈ U, ‖F' ζ t‖ ≤ k * r₀⁻¹ ^ (k + 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with t ht ζ hζ
      calc ‖F' ζ t‖ = k * ‖(t : ℂ) - ζ‖⁻¹ ^ (k + 1) := by
            simp [F', norm_pow, norm_inv]
        _ ≤ k * r₀⁻¹ ^ (k + 1) := by
            gcongr
            exact hsep_real t ht ζ hζ
    have h_deriv : ∀ᵐ t ∂ν₀, ∀ ζ ∈ U, HasDerivAt (fun z ↦ F z t) (F' ζ t) ζ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with t ht ζ hζ
      have hne : (t : ℂ) - ζ ≠ 0 :=
        norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hr₀ (hsep_real t ht ζ hζ)))
      exact hasDerivAt_sub_inv_pow hne k
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ζ₀ hr₀)
      hF_meas hF_int hF'_meas h_bound (integrable_const _) h_deriv).2.differentiableAt
  have hγ₁_cont : Continuous (fun θ : ℝ ↦ (a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) := by
    fun_prop
  have hγ₂_cont : Continuous (fun x : ℝ ↦ (x : ℂ) - (δ₀ : ℂ) * Complex.I) := by
    fun_prop
  have hγ₃_cont : Continuous (fun θ : ℝ ↦ (b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) := by
    fun_prop
  have hwt_cont : Continuous (fun θ : ℝ ↦ (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ)) := by
    fun_prop
  have hdiff₁ : DifferentiableAt ℂ (fun ζ : ℂ ↦
      ∫ θ in Real.pi..(3 * Real.pi / 2),
        (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
          ρ ((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) *
            (((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ) - ζ)⁻¹ ^ k)) ζ₀ := by
    refine differentiableAt_intervalIntegral_kernel hδlt (by linarith [Real.pi_pos])
      (hwt_cont.continuousOn.mul
        (hρ.cont.comp hγ₁_cont.continuousOn fun θ hθ ↦
          (leftQuarterArc_mem_closure_sdiff hρ.hab hρ.hδ₀ hθ).1.1))
      hγ₁_cont.continuousOn
      (fun θ hθ ↦ (leftQuarterArc_mem_closure_sdiff hρ.hab hρ.hδ₀ hθ).1.2) hζ₀
  have hdiff₂ : DifferentiableAt ℂ (fun ζ : ℂ ↦
      ∫ x in a..b, ρ ((x : ℂ) - (δ₀ : ℂ) * Complex.I) *
        (((x : ℂ) - (δ₀ : ℂ) * Complex.I - ζ)⁻¹ ^ k)) ζ₀ := by
    refine differentiableAt_intervalIntegral_kernel hδlt hρ.hab.le
      (hρ.cont.comp hγ₂_cont.continuousOn fun x hx ↦
        (bottomSegment_mem_closure_sdiff hρ.hab hρ.hδ₀ hx).1.1)
      hγ₂_cont.continuousOn
      (fun x hx ↦ (bottomSegment_mem_closure_sdiff hρ.hab hρ.hδ₀ hx).1.2) hζ₀
  have hdiff₃ : DifferentiableAt ℂ (fun ζ : ℂ ↦
      ∫ θ in (-Real.pi / 2)..(0 : ℝ),
        (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
          ρ ((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) *
            (((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ) - ζ)⁻¹ ^ k)) ζ₀ := by
    refine differentiableAt_intervalIntegral_kernel hδlt (by linarith [Real.pi_pos])
      (hwt_cont.continuousOn.mul
        (hρ.cont.comp hγ₃_cont.continuousOn fun θ hθ ↦
          (rightQuarterArc_mem_closure_sdiff hρ.hab hρ.hδ₀ hθ).1.1))
      hγ₃_cont.continuousOn
      (fun θ hθ ↦ (rightQuarterArc_mem_closure_sdiff hρ.hab hρ.hδ₀ hθ).1.2) hζ₀
  have heq : continuedSingleSiteTransform μ a b δ₀ ρ k = fun ζ ↦
      (∫ t in (Ioo (a - δ₀) (b + δ₀))ᶜ, ((t : ℂ) - ζ)⁻¹ ^ k ∂μ) +
        ((∫ θ in Real.pi..(3 * Real.pi / 2),
            (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
              ρ ((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) *
                (((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ) - ζ)⁻¹ ^ k)) +
          (∫ x in a..b, ρ ((x : ℂ) - (δ₀ : ℂ) * Complex.I) *
            (((x : ℂ) - (δ₀ : ℂ) * Complex.I - ζ)⁻¹ ^ k)) +
          (∫ θ in (-Real.pi / 2)..(0 : ℝ),
            (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
              ρ ((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) *
                (((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ) - ζ)⁻¹ ^ k))) := by
    ext ζ
    simp only [continuedSingleSiteTransform_def, lowerContourIntegral_def, mul_assoc]
  rw [heq]
  exact (hdiff₀.add ((hdiff₁.add hdiff₂).add hdiff₃)).differentiableWithinAt

/-- Uniform bound on `Ω_δ(I)` with constant `C_δ > 0` independent of `k`:
`‖continuedSingleSiteTransform μ a b δ₀ ρ k ζ‖ ≤ C_δ * (δ₀ - δ)⁻¹ ^ k` (`eq:sk-bound`). -/
theorem exists_bound_continuedSingleSiteTransform
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b δ₀ δ : ℝ} {ρ : ℂ → ℂ}
    (hρ : HasLocalAnalyticDensity μ a b δ₀ ρ) (hδlt : δ < δ₀) :
    ∃ C_δ : ℝ, 0 < C_δ ∧ ∀ (k : ℕ), 1 ≤ k → ∀ ζ ∈ complexNbhd a b δ,
      ‖continuedSingleSiteTransform μ a b δ₀ ρ k ζ‖ ≤ C_δ * (δ₀ - δ)⁻¹ ^ k := by
  have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ closure (complexNbhd a b δ₀), ‖ρ w‖ ≤ M := by
    rcases (isCompact_closure_complexNbhd hρ.hab).exists_bound_of_continuousOn hρ.cont with
      ⟨C, hC⟩
    exact ⟨max C 0, le_max_right _ _, fun w hw ↦ (hC w hw).trans (le_max_left _ _)⟩
  rcases hM_exists with ⟨M, hM0, hM⟩
  refine ⟨1 + M * (Real.pi * δ₀ + (b - a)), ?_, fun k _ ζ hζ ↦ ?_⟩
  · have : 0 ≤ M * (Real.pi * δ₀ + (b - a)) :=
      mul_nonneg hM0 (add_nonneg (mul_nonneg Real.pi_pos.le hρ.hδ₀.le) (sub_nonneg.mpr hρ.hab.le))
    linarith
  have hsub : 0 < δ₀ - δ := sub_pos.mpr hδlt
  have hterm0 : ‖∫ t in (Ioo (a - δ₀) (b + δ₀))ᶜ, ((t : ℂ) - ζ)⁻¹ ^ k ∂μ‖ ≤
      1 * (δ₀ - δ)⁻¹ ^ k := by
    calc ‖∫ t in (Ioo (a - δ₀) (b + δ₀))ᶜ, ((t : ℂ) - ζ)⁻¹ ^ k ∂μ‖
        ≤ (δ₀ - δ)⁻¹ ^ k * μ.real (Ioo (a - δ₀) (b + δ₀))ᶜ := by
          refine norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) fun t ht ↦ ?_
          have hnot : (t : ℂ) ∉ complexNbhd a b δ₀ :=
            fun hmem ↦ ht (mem_Isharp_of_mem_complexNbhd hρ.hab hmem)
          rw [norm_pow, norm_inv]
          gcongr
          exact norm_sub_ge_of_mem_complexNbhd_of_notMem hζ hnot
      _ ≤ (δ₀ - δ)⁻¹ ^ k * 1 := by
          gcongr
          exact (measureReal_mono (subset_univ _)).trans_eq (by simp)
      _ = 1 * (δ₀ - δ)⁻¹ ^ k := mul_comm _ 1
  have hterm1 : ‖∫ θ in Real.pi..(3 * Real.pi / 2),
      (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
        (ρ ((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) *
          (((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ) - ζ)⁻¹ ^ k))‖ ≤
      (δ₀ * M * (Real.pi / 2)) * (δ₀ - δ)⁻¹ ^ k := by
    calc ‖∫ θ in Real.pi..(3 * Real.pi / 2),
            (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
              (ρ ((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) *
                (((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ) - ζ)⁻¹ ^ k))‖
        ≤ (δ₀ * M * (δ₀ - δ)⁻¹ ^ k) * |3 * Real.pi / 2 - Real.pi| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
          rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
          have hmem := (leftQuarterArc_mem_closure_sdiff hρ.hab hρ.hδ₀ (Ioc_subset_Icc_self hθ)).1
          have hpre : ‖(δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ)‖ = δ₀ := by
            simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ.hδ₀,
              mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hpre, norm_mul, norm_pow, norm_inv, ← mul_assoc]
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hM _ hmem.1) hρ.hδ₀.le)
            (pow_le_pow_left₀ (by positivity)
              (inv_anti₀ hsub (norm_sub_ge_of_mem_complexNbhd_of_notMem hζ hmem.2)) k)
            (by positivity) (mul_nonneg hρ.hδ₀.le hM0)
      _ = (δ₀ * M * (Real.pi / 2)) * (δ₀ - δ)⁻¹ ^ k := by
          rw [abs_of_pos (by linarith [Real.pi_pos])]
          ring
  have hterm2 : ‖∫ x in a..b,
      ρ ((x : ℂ) - (δ₀ : ℂ) * Complex.I) *
        (((x : ℂ) - (δ₀ : ℂ) * Complex.I - ζ)⁻¹ ^ k)‖ ≤
      (M * (b - a)) * (δ₀ - δ)⁻¹ ^ k := by
    calc ‖∫ x in a..b,
            ρ ((x : ℂ) - (δ₀ : ℂ) * Complex.I) *
              (((x : ℂ) - (δ₀ : ℂ) * Complex.I - ζ)⁻¹ ^ k)‖
        ≤ (M * (δ₀ - δ)⁻¹ ^ k) * |b - a| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
          rw [uIoc_of_le hρ.hab.le] at hx
          have hmem := (bottomSegment_mem_closure_sdiff hρ.hab hρ.hδ₀ (Ioc_subset_Icc_self hx)).1
          simp only [norm_mul, norm_pow, norm_inv]
          exact mul_le_mul (hM _ hmem.1)
            (pow_le_pow_left₀ (by positivity)
              (inv_anti₀ hsub (norm_sub_ge_of_mem_complexNbhd_of_notMem hζ hmem.2)) k)
            (by positivity) hM0
      _ = (M * (b - a)) * (δ₀ - δ)⁻¹ ^ k := by
          rw [abs_of_pos (sub_pos.mpr hρ.hab)]
          ring
  have hterm3 : ‖∫ θ in (-Real.pi / 2)..(0 : ℝ),
      (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
        (ρ ((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) *
          (((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ) - ζ)⁻¹ ^ k))‖ ≤
      (δ₀ * M * (Real.pi / 2)) * (δ₀ - δ)⁻¹ ^ k := by
    calc ‖∫ θ in (-Real.pi / 2)..(0 : ℝ),
            (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
              (ρ ((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) *
                (((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ) - ζ)⁻¹ ^ k))‖
        ≤ (δ₀ * M * (δ₀ - δ)⁻¹ ^ k) * |0 - (-Real.pi / 2)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
          rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
          have hmem := (rightQuarterArc_mem_closure_sdiff hρ.hab hρ.hδ₀ (Ioc_subset_Icc_self hθ)).1
          have hpre : ‖(δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ)‖ = δ₀ := by
            simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ.hδ₀,
              mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hpre, norm_mul, norm_pow, norm_inv, ← mul_assoc]
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hM _ hmem.1) hρ.hδ₀.le)
            (pow_le_pow_left₀ (by positivity)
              (inv_anti₀ hsub (norm_sub_ge_of_mem_complexNbhd_of_notMem hζ hmem.2)) k)
            (by positivity) (mul_nonneg hρ.hδ₀.le hM0)
      _ = (δ₀ * M * (Real.pi / 2)) * (δ₀ - δ)⁻¹ ^ k := by
          rw [abs_of_pos (by linarith [Real.pi_pos])]
          ring
  rw [continuedSingleSiteTransform_def, lowerContourIntegral_def]
  calc ‖(∫ t in (Ioo (a - δ₀) (b + δ₀))ᶜ, ((t : ℂ) - ζ)⁻¹ ^ k ∂μ) +
          ((∫ θ in Real.pi..(3 * Real.pi / 2),
              (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
                (ρ ((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) *
                  (((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ) - ζ)⁻¹ ^ k))) +
            (∫ x in a..b, ρ ((x : ℂ) - (δ₀ : ℂ) * Complex.I) *
              (((x : ℂ) - (δ₀ : ℂ) * Complex.I - ζ)⁻¹ ^ k)) +
            (∫ θ in (-Real.pi / 2)..(0 : ℝ),
              (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
                (ρ ((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) *
                  (((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ) - ζ)⁻¹ ^ k))))‖
      ≤ ‖∫ t in (Ioo (a - δ₀) (b + δ₀))ᶜ, ((t : ℂ) - ζ)⁻¹ ^ k ∂μ‖ +
          (‖∫ θ in Real.pi..(3 * Real.pi / 2),
              (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
                (ρ ((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) *
                  (((a : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ) - ζ)⁻¹ ^ k))‖ +
            ‖∫ x in a..b, ρ ((x : ℂ) - (δ₀ : ℂ) * Complex.I) *
              (((x : ℂ) - (δ₀ : ℂ) * Complex.I - ζ)⁻¹ ^ k)‖ +
            ‖∫ θ in (-Real.pi / 2)..(0 : ℝ),
              (δ₀ : ℂ) * Complex.I * Complex.exp (Complex.I * θ) *
                (ρ ((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ)) *
                  (((b : ℂ) + (δ₀ : ℂ) * Complex.exp (Complex.I * θ) - ζ)⁻¹ ^ k))‖) := by
        refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ 1 * (δ₀ - δ)⁻¹ ^ k +
          ((δ₀ * M * (Real.pi / 2)) * (δ₀ - δ)⁻¹ ^ k +
            (M * (b - a)) * (δ₀ - δ)⁻¹ ^ k +
            (δ₀ * M * (Real.pi / 2)) * (δ₀ - δ)⁻¹ ^ k) := by
        gcongr
    _ = (1 + M * (Real.pi * δ₀ + (b - a))) * (δ₀ - δ)⁻¹ ^ k := by ring

end Papers.arxiv_2605_00478
