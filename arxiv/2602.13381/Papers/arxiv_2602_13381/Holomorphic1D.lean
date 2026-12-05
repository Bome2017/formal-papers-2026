/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Kostic, "Multidimensional
   vector-valued $Z$-transform and its applications", arXiv:2602.13381,
   https://arxiv.org/abs/2602.13381v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13381.Defs
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.LocallyConvex.StrongTopology

import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_3.Holomorphic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# One-Dimensional Vector-Valued Holomorphic Functions and Barrelled CLMs (`arXiv:2602.13381`)

This module formalizes sequential completeness of `E →L[ℂ] F` for barrelled `E` (Section 1,
L238) together with the one-dimensional Cauchy integral formula, derivative regularity, and
Taylor series expansion in sequentially complete Hausdorff locally convex complex spaces inside
`namespace Papers.arxiv_2602_13381`.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section BarrelledCLM

/-- Continuous linear maps into a Hausdorff space form a Hausdorff space under bounded
convergence. -/
theorem t2Space_clm {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [ContinuousSMul ℂ E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [T2Space F] : T2Space (E →L[ℂ] F) := inferInstance

/-- Continuous linear maps into a uniform additive group form a uniform additive group. -/
theorem isUniformAddGroup_clm {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F] :
    IsUniformAddGroup (E →L[ℂ] F) := inferInstance

/-- Continuous linear maps into a real locally convex space form a real locally convex space. -/
theorem locallyConvexSpace_clm {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousConstSMul ℝ F] [LocallyConvexSpace ℝ F] :
    LocallyConvexSpace ℝ (E →L[ℂ] F) := inferInstance

/-- Sequential completeness of `E →L[ℂ] F` when `E` is barrelled and `F` is a sequentially
complete Hausdorff locally convex complex space. -/
theorem seqCompleteSpace_clm_of_barrelled
    {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [BarrelledSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
    [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℂ F]
    [LocallyConvexSpace ℝ F] [T2Space F] [SeqCompleteSpace F] :
    SeqCompleteSpace (E →L[ℂ] F) := by
  refine ⟨fun u hu ↦ ?_⟩
  let 𝔖 : Set (Set E) := {S | Bornology.IsVonNBounded ℂ S}
  let φ : (E →L[ℂ] F) → UniformOnFun E F 𝔖 := fun T ↦ UniformOnFun.ofFun 𝔖 T
  have hφ : IsUniformEmbedding φ := ContinuousLinearMap.isUniformEmbedding_toUniformOnFun
  have hu_uof : CauchySeq (φ ∘ u) := hφ.uniformContinuous.comp_cauchySeq hu
  choose f hf using fun x : E ↦ SeqCompleteSpace.cauchySeq_tendsto _
    ((UniformOnFun.uniformContinuous_eval (Bornology.sUnion_isVonNBounded_eq_univ (𝕜 := ℂ))
      x).comp_cauchySeq hu_uof)
  let _ := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have _ : PolynormableSpace ℂ F := LocallyConvex.polynormableSpace_complex
  refine ⟨continuousLinearMapOfTendsto u (tendsto_pi_nhds.2 hf),
    hφ.isEmbedding.tendsto_nhds_iff.mpr (UniformOnFun.tendsto_iff_tendstoUniformlyOn.2
      fun S hS ↦ UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto (fun U hU ↦ ?_)
        fun x _ ↦ hf x)⟩
  obtain ⟨N, hN⟩ := cauchySeq_iff.1 hu_uof _ (UniformOnFun.gen_mem_uniformity F 𝔖 hS hU)
  exact ((eventually_atTop.2 ⟨N, fun _ h ↦ h⟩).prod_mk
    (eventually_atTop.2 ⟨N, fun _ h ↦ h⟩)).mono fun _ h x hx ↦ hN _ h.1 _ h.2 x hx

end BarrelledCLM

section Private1DHelpers

private lemma exists_seminorm_bound_on_compact {Y X : Type*} [TopologicalSpace Y]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] {K : Set Y} (hK : IsCompact K)
    {f : Y → X} (hf : ContinuousOn f K) (p : Seminorm ℂ X) (hp : Continuous p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, p (f y) ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
  · obtain ⟨y₀, _, hy₀⟩ := hK.exists_isMaxOn hne (hp.comp_continuousOn hf)
    exact ⟨max (p (f y₀)) 0, le_max_right _ _, fun y hy ↦ (hy₀ hy).trans (le_max_left _ _)⟩

private lemma sphere_dist_eq {c : ℂ} {r : ℝ} (hr : 0 < r) {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere c |r|) : ‖ζ - c‖ = r := by
  simpa [abs_of_pos hr, Metric.mem_sphere, dist_eq_norm] using hζ

private lemma sub_ne_zero_of_sphere {ζ c z : ℂ} {r : ℝ} (hζ : ‖ζ - c‖ = r) (hz : ‖z - c‖ < r) :
    ζ - z ≠ 0 :=
  norm_pos_iff.1 (by have := norm_add_le (ζ - z) (z - c); rw [sub_add_sub_cancel] at this; linarith)

private lemma exists_half_closedBall_sub {Ω : Set ℂ} (hΩ : IsOpen Ω) {c : ℂ} (hc : c ∈ Ω) :
    ∃ R, 0 < R ∧ Metric.closedBall c R ⊆ Ω :=
  let ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ c hc
  ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩

private lemma sphere_abs_subset_closedBall {c : ℂ} {R : ℝ} {Ω : Set ℂ} (hR : 0 < R)
    (hcb : Metric.closedBall c R ⊆ Ω) : Metric.sphere c |R| ⊆ Ω := by
  rw [abs_of_pos hR]; exact Metric.sphere_subset_closedBall.trans hcb

private lemma norm_two_pi_I_pow_inv (n : ℕ) :
    ‖((2 * (Real.pi : ℂ) * Complex.I) ^ n)⁻¹‖ = (2 * Real.pi)⁻¹ ^ n := by
  rw [norm_inv, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, inv_pow]

private lemma continuousOn_sphere_sub_inv_pow (m : ℕ) (y : ℂ) (S : Set ℂ)
    (hne : ∀ z ∈ S, z - y ≠ 0) : ContinuousOn (fun z : ℂ ↦ ((z - y) ^ m)⁻¹) S :=
  (by fun_prop : Continuous fun z : ℂ ↦ (z - y) ^ m).continuousOn.fun_inv₀
    fun z hz ↦ pow_ne_zero m (hne z hz)

private lemma image_circleMap_subset_sphere (c : ℂ) (r : ℝ) :
    circleMap c r '' uIcc 0 (2 * Real.pi) ⊆ Metric.sphere c |r| := by
  rintro _ ⟨θ, _, rfl⟩; exact circleMap_mem_sphere' c r θ

end Private1DHelpers

section Holomorphic1D

section TVSDerivBridge

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]

/-- In a complex TVS, `LocallyConvex.HasComplexDerivAt` coincides with `HasDerivAt`. -/
theorem hasComplexDerivAt_iff_hasDerivAt_tvs {f : ℂ → X} {f' : X} {z₀ : ℂ} :
    LocallyConvex.HasComplexDerivAt f f' z₀ ↔ HasDerivAt f f' z₀ :=
  LocallyConvex.hasDerivAt_iff_tendsto_slope.symm

/-- In a complex TVS, `LocallyConvex.ComplexDifferentiableAt` coincides with
`DifferentiableAt ℂ`. -/
theorem complexDifferentiableAt_iff_differentiableAt_tvs {f : ℂ → X} {z₀ : ℂ} :
    LocallyConvex.ComplexDifferentiableAt f z₀ ↔ DifferentiableAt ℂ f z₀ :=
  ⟨fun ⟨_, hf'⟩ ↦ (hasComplexDerivAt_iff_hasDerivAt_tvs.mp hf').hasFDerivAt.differentiableAt,
   fun hf ↦ ⟨deriv f z₀, hasComplexDerivAt_iff_hasDerivAt_tvs.mpr hf.hasFDerivAt.hasDerivAt⟩⟩

/-- In a Hausdorff complex TVS, `LocallyConvex.complexDeriv` agrees with Mathlib's `deriv`. -/
theorem complexDeriv_eq_deriv_tvs [T2Space X] (f : ℂ → X) (z₀ : ℂ) :
    LocallyConvex.complexDeriv f z₀ = deriv f z₀ := by
  by_cases hf : LocallyConvex.ComplexDifferentiableAt f z₀
  · exact (LocallyConvex.hasDerivAt_deriv_eq (hasComplexDerivAt_iff_hasDerivAt_tvs.mp
      (LocallyConvex.hasComplexDerivAt_complexDeriv hf))).symm
  · rw [LocallyConvex.complexDeriv_zero_of_not_complexDifferentiableAt hf,
      deriv_zero_of_not_differentiableAt
        (fun h ↦ hf (complexDifferentiableAt_iff_differentiableAt_tvs.mpr h))]

/-- In a Hausdorff complex TVS, `LocallyConvex.iteratedComplexDeriv k f` equals `deriv^[k] f`. -/
theorem iteratedComplexDeriv_eq_iterate_deriv [T2Space X] (k : ℕ) (f : ℂ → X) :
    LocallyConvex.iteratedComplexDeriv k f = deriv^[k] f := by
  induction k with
  | zero => rw [LocallyConvex.iteratedComplexDeriv_zero, Function.iterate_zero, id_def]
  | succ k ih =>
    ext z; rw [LocallyConvex.iteratedComplexDeriv_succ, Function.iterate_succ_apply', ih,
      complexDeriv_eq_deriv_tvs]

end TVSDerivBridge

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
  [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X]
  [T2Space X] [SeqCompleteSpace X]

private lemma lcsContourIntegral_sub_circleMap {f₁ f₂ : ℂ → X} {c : ℂ} {R : ℝ}
    (hf₁ : ContinuousOn f₁ (Metric.sphere c |R|))
    (hf₂ : ContinuousOn f₂ (Metric.sphere c |R|)) :
    LocallyConvex.lcsContourIntegral (fun z ↦ f₁ z - f₂ z) (circleMap c R) 0 (2 * Real.pi) =
      LocallyConvex.lcsContourIntegral f₁ (circleMap c R) 0 (2 * Real.pi) -
        LocallyConvex.lcsContourIntegral f₂ (circleMap c R) 0 (2 * Real.pi) := by
  have himg := image_circleMap_subset_sphere c R
  refine eq_sub_iff_add_eq.2 ?_
  rw [← LocallyConvex.lcsContourIntegral_add_of_seqComplete
    (LocallyConvex.isPiecewiseC1On_circleMap _ _) ((hf₁.fun_sub hf₂).mono himg) (hf₂.mono himg)]
  exact LocallyConvex.lcsContourIntegral_congr_of_seqComplete
    (LocallyConvex.isPiecewiseC1On_circleMap _ _) (((hf₁.fun_sub hf₂).mono himg).fun_add
      (hf₂.mono himg)) fun _ _ ↦ sub_add_cancel _ _

private lemma norm_inv_pow_sub_inv_pow_sub_deriv_le {A B h : ℂ} {C : ℝ} (k : ℕ)
    (hAB : A - B = h * A * B) (hA : ‖A‖ ≤ C) (hB : ‖B‖ ≤ C) :
    ‖A ^ (k + 1) - B ^ (k + 1) - ((k + 1 : ℕ) : ℂ) * h * B ^ (k + 2)‖ ≤
      ((k + 1 : ℝ) ^ 2) * ‖h‖ ^ 2 * C ^ (k + 3) := by
  have hC : 0 ≤ C := (norm_nonneg A).trans hA
  induction k with
  | zero =>
    rw [show A ^ 1 - B ^ 1 - ((1 : ℕ) : ℂ) * h * B ^ 2 = h ^ 2 * A * B ^ 2 by
      linear_combination (1 + h * B) * hAB]
    calc ‖h ^ 2 * A * B ^ 2‖ = ‖h‖ ^ 2 * ‖A‖ * ‖B‖ ^ 2 := by simp [norm_pow]
      _ ≤ ‖h‖ ^ 2 * C * C ^ 2 := by gcongr
      _ = (((0 : ℕ) + 1 : ℝ) ^ 2) * ‖h‖ ^ 2 * C ^ (0 + 3) := by norm_num; ring
  | succ k ih =>
    rw [show A ^ (k + 2) - B ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * h * B ^ (k + 3) =
        A * (A ^ (k + 1) - B ^ (k + 1) - ((k + 1 : ℕ) : ℂ) * h * B ^ (k + 2)) +
          ((k + 2 : ℕ) : ℂ) * h ^ 2 * A * B ^ (k + 3) by
      push_cast; linear_combination (((k : ℂ) + 2) * h * B ^ (k + 2) + B ^ (k + 1)) * hAB]
    have h1 := (norm_mul _ _).trans_le (mul_le_mul hA ih (norm_nonneg _) hC)
    have h2 : ‖((k + 2 : ℕ) : ℂ) * h ^ 2 * A * B ^ (k + 3)‖ ≤
        ((k + 2 : ℕ) : ℝ) * ‖h‖ ^ 2 * C * C ^ (k + 3) := by
      simp only [norm_mul, norm_pow, Complex.norm_natCast]; gcongr
    have hsum := (norm_add_le _ _).trans (add_le_add h1 h2)
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ C (k + 3)]; push_cast
    have hsq : ((k : ℝ) + 1) ^ 2 + (↑k + 2) ≤ (↑k + 1 + 1) ^ 2 := by nlinarith
    calc ‖_‖ ≤ C * ((↑k + 1) ^ 2 * ‖h‖ ^ 2 * C ^ (k + 3)) +
          (↑k + 2) * ‖h‖ ^ 2 * C * C ^ (k + 3) := by exact_mod_cast hsum
      _ = ((↑k + 1) ^ 2 + (↑k + 2)) * (‖h‖ ^ 2 * (C ^ (k + 3) * C)) := by ring
      _ ≤ (↑k + 1 + 1) ^ 2 * (‖h‖ ^ 2 * (C ^ (k + 3) * C)) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (↑k + 1 + 1) ^ 2 * ‖h‖ ^ 2 * (C ^ (k + 3) * C) := by ring

/-- One-dimensional Cauchy integral formula for weakly holomorphic functions into a
sequentially complete Hausdorff locally convex complex space. -/
theorem cauchyIntegralFormula_1d_of_seqComplete {f : ℂ → X} {Ω : Set ℂ}
    (hf : ∀ ℓ : StrongDual ℂ X, DifferentiableOn ℂ (fun z ↦ ℓ (f z)) Ω)
    {c w : ℂ} {R : ℝ} (hR : 0 < R) (hball : Metric.closedBall c R ⊆ Ω)
    (hw : w ∈ Metric.ball c R) :
    f w = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      LocallyConvex.lcsContourIntegral (fun z ↦ (z - w)⁻¹ • f z)
        (circleMap c R) 0 (2 * Real.pi) := by
  have hcont_int : ContinuousOn (fun z ↦ (z - w)⁻¹ • f z) (Metric.sphere c |R|) := by
    simpa only [pow_one] using (continuousOn_sphere_sub_inv_pow 1 w (Metric.sphere c |R|)
      fun z hz ↦ sub_ne_zero_of_sphere (sphere_dist_eq hR hz)
        (by simpa [Metric.mem_ball, dist_eq_norm] using hw)).fun_smul
      ((LocallyConvex.continuousOn_of_forall_strongDual_differentiableOn hf).mono
        (sphere_abs_subset_closedBall hR hball))
  rw [LocallyConvex.eq_iff_forall_strongDual]; intro ℓ
  rw [map_smul, LocallyConvex.map_lcsContourIntegral_circleMap_of_seqComplete hcont_int ℓ]
  have hdiff : DiffContOnCl ℂ (fun z ↦ ℓ (f z)) (Metric.ball c R) :=
    ⟨(hf ℓ).mono (Metric.ball_subset_closedBall.trans hball),
      (hf ℓ).continuousOn.mono (by rw [closure_ball c hR.ne']; exact hball)⟩
  simpa [map_smul, smul_eq_mul] using
    (hdiff.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw).symm

/-- Complex differentiability of `x ↦ ∮_{C(c, R)} (z - x)^(-(k+1)) • f z dz` off the circle
in a sequentially complete Hausdorff locally convex complex space. -/
theorem hasDerivAt_lcsContourIntegral_sub_pow_inv_smul_of_seqComplete {f : ℂ → X} {c w : ℂ}
    {R : ℝ} (k : ℕ) (hf : ContinuousOn f (Metric.sphere c |R|))
    (hw : w ∉ Metric.sphere c |R|) :
    HasDerivAt
      (fun x ↦ LocallyConvex.lcsContourIntegral (fun z ↦ ((z - x) ^ (k + 1))⁻¹ • f z)
        (circleMap c R) 0 (2 * Real.pi))
      ((k + 1 : ℂ) • LocallyConvex.lcsContourIntegral (fun z ↦ ((z - w) ^ (k + 2))⁻¹ • f z)
        (circleMap c R) 0 (2 * Real.pi)) w := by
  have _ : PolynormableSpace ℂ X := LocallyConvex.polynormableSpace_complex
  obtain ⟨δ, hδ, hball_disj⟩ := Metric.isOpen_iff.1 Metric.isClosed_sphere.isOpen_compl w hw
  have hdist_ge : ∀ x ∈ Metric.ball w (δ / 2), ∀ z ∈ Metric.sphere c |R|, δ / 2 ≤ ‖z - x‖ :=
    fun x hx z hz ↦ by
      have hzw : δ ≤ ‖z - w‖ :=
        not_lt.1 fun h ↦ hball_disj (Metric.mem_ball.2 (by rwa [dist_eq_norm])) hz
      have htri := norm_add_le (z - x) (x - w); rw [sub_add_sub_cancel] at htri
      rw [Metric.mem_ball, dist_eq_norm] at hx; linarith
  have hw2 : w ∈ Metric.ball w (δ / 2) := Metric.mem_ball_self (half_pos hδ)
  have hinv : ∀ (m : ℕ) (y : ℂ), y ∈ Metric.ball w (δ / 2) →
      ContinuousOn (fun z ↦ ((z - y) ^ m)⁻¹) (Metric.sphere c |R|) := fun m y hy ↦
    continuousOn_sphere_sub_inv_pow m y _ fun z hz ↦
      norm_pos_iff.1 (by linarith [hdist_ge y hy z hz])
  rw [LocallyConvex.hasDerivAt_iff_tendsto_slope,
    (PolynormableSpace.withSeminorms ℂ X).tendsto_nhds]; intro p ε hε
  obtain ⟨M, _, hpM⟩ := exists_seminorm_bound_on_compact (isCompact_sphere c |R|) hf p.1 p.2
  let φ : ℂ → ℂ → ℂ := fun z x ↦ (x - w)⁻¹ * (((z - x) ^ (k + 1))⁻¹ - ((z - w) ^ (k + 1))⁻¹) -
    (k + 1 : ℂ) * ((z - w) ^ (k + 2))⁻¹
  let CI : ℕ → ℂ → X := fun m y ↦ LocallyConvex.lcsContourIntegral
    (fun z ↦ ((z - y) ^ m)⁻¹ • f z) (circleMap c R) 0 (2 * Real.pi)
  let Ck : ℝ := (k + 1 : ℝ) ^ 2 * (δ / 2)⁻¹ ^ (k + 3)
  let η : ℝ := ε / (2 * Real.pi * |R| * Ck * M + 1)
  have hη : 0 < η := by positivity
  filter_upwards [mem_nhdsWithin.2 ⟨Metric.ball w (min (δ / 2) η), Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min (half_pos hδ) hη), Subset.rfl⟩] with x ⟨hxball, hxw⟩
  have hx_b2 : x ∈ Metric.ball w (δ / 2) := Metric.ball_subset_ball (min_le_left _ _) hxball
  have hx_lt : ‖x - w‖ < η :=
    lt_of_lt_of_le (by rwa [← dist_eq_norm, ← Metric.mem_ball]) (min_le_right _ _)
  have himg := image_circleMap_subset_sphere c R
  have hγ := LocallyConvex.isPiecewiseC1On_circleMap c R
  have hcx := (hinv (k + 1) x hx_b2).fun_smul hf
  have hcw := (hinv (k + 1) w hw2).fun_smul hf
  have hcw2 := (hinv (k + 2) w hw2).fun_smul hf
  have h1 : ContinuousOn (fun z ↦ (x - w)⁻¹ •
      (((z - x) ^ (k + 1))⁻¹ • f z - ((z - w) ^ (k + 1))⁻¹ • f z)) (Metric.sphere c |R|) :=
    continuousOn_const.fun_smul (hcx.fun_sub hcw)
  have h2 : ContinuousOn (fun z ↦ (k + 1 : ℂ) • ((z - w) ^ (k + 2))⁻¹ • f z)
      (Metric.sphere c |R|) :=
    continuousOn_const.fun_smul hcw2
  have hdiff_eq : (x - w)⁻¹ • (CI (k + 1) x - CI (k + 1) w) - (k + 1 : ℂ) • CI (k + 2) w =
      LocallyConvex.lcsContourIntegral (fun z ↦ φ z x • f z) (circleMap c R) 0 (2 * Real.pi) := by
    dsimp only [CI]
    rw [← lcsContourIntegral_sub_circleMap hcx hcw,
      ← LocallyConvex.lcsContourIntegral_const_smul_of_seqComplete (x - w)⁻¹ hγ
        ((hcx.fun_sub hcw).mono himg),
      ← LocallyConvex.lcsContourIntegral_const_smul_of_seqComplete (k + 1 : ℂ) hγ (hcw2.mono himg),
      ← lcsContourIntegral_sub_circleMap h1 h2]
    exact LocallyConvex.lcsContourIntegral_congr_of_seqComplete hγ ((h1.fun_sub h2).mono himg)
      fun z _ ↦ by simp only [φ, sub_smul, mul_sub, smul_sub, smul_smul]
  have hcont_φ : ContinuousOn (fun z ↦ φ z x • f z) (Metric.sphere c |R|) :=
    ((continuousOn_const.fun_mul ((hinv (k + 1) x hx_b2).fun_sub (hinv (k + 1) w hw2))).fun_sub
      (continuousOn_const.fun_mul (hinv (k + 2) w hw2))).fun_smul hf
  change p.1 ((x - w)⁻¹ • (CI (k + 1) x - CI (k + 1) w) - (k + 1 : ℂ) • CI (k + 2) w) < ε
  rw [hdiff_eq]
  have hbound : ∀ z ∈ Metric.sphere c |R|, p.1 (φ z x • f z) ≤ Ck * ‖x - w‖ * M := fun z hz ↦ by
    rw [map_smul_eq_mul]
    have hzx_ne : z - x ≠ 0 := norm_pos_iff.1 (by linarith [hdist_ge x hx_b2 z hz])
    have hzw_ne : z - w ≠ 0 := norm_pos_iff.1 (by linarith [hdist_ge w hw2 z hz])
    have hxw_sub : x - w ≠ 0 := sub_ne_zero.2 (Set.mem_singleton_iff.not.1 hxw)
    have hpow := norm_inv_pow_sub_inv_pow_sub_deriv_le (C := (δ / 2)⁻¹) k
      (by field_simp [hzx_ne, hzw_ne]; ring :
        (z - x)⁻¹ - (z - w)⁻¹ = (x - w) * (z - x)⁻¹ * (z - w)⁻¹)
      (by rw [norm_inv]; exact inv_anti₀ (half_pos hδ) (hdist_ge x hx_b2 z hz))
      (by rw [norm_inv]; exact inv_anti₀ (half_pos hδ) (hdist_ge w hw2 z hz))
    simp only [Nat.cast_add, Nat.cast_one, inv_pow] at hpow
    have hφ_eq : ‖φ z x‖ = ‖x - w‖⁻¹ * ‖((z - x) ^ (k + 1))⁻¹ - ((z - w) ^ (k + 1))⁻¹ -
        ((k : ℂ) + 1) * (x - w) * ((z - w) ^ (k + 2))⁻¹‖ := by
      dsimp [φ]; rw [← norm_inv, ← norm_mul]; congr 1; field_simp [hxw_sub]
    have hφ_norm : ‖φ z x‖ ≤ Ck * ‖x - w‖ := by
      calc ‖φ z x‖ ≤ ‖x - w‖⁻¹ * (((k + 1 : ℝ) ^ 2) * ‖x - w‖ ^ 2 * ((δ / 2) ^ (k + 3))⁻¹) :=
            hφ_eq ▸ mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = Ck * ‖x - w‖ := by
            dsimp [Ck]; rw [inv_pow]; have := (norm_pos_iff.2 hxw_sub).ne'; field_simp
    exact mul_le_mul hφ_norm (hpM z hz) (apply_nonneg p.1 _) (by positivity)
  calc p.1 _ ≤ 2 * Real.pi * |R| * (Ck * ‖x - w‖ * M) :=
        LocallyConvex.seminorm_lcsContourIntegral_circleMap_le_of_seqComplete hcont_φ p.1 p.2 hbound
    _ ≤ 2 * Real.pi * |R| * (Ck * η * M) := by gcongr
    _ < (2 * Real.pi * |R| * Ck * M + 1) * η := by nlinarith
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- Weak holomorphy equals strong holomorphy on open `Ω ⊆ ℂ` in a sequentially complete
Hausdorff locally convex complex space. -/
theorem differentiableOn_iff_forall_strongDual_of_seqComplete {f : ℂ → X} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) :
    DifferentiableOn ℂ f Ω ↔ ∀ ℓ : StrongDual ℂ X, DifferentiableOn ℂ (fun z ↦ ℓ (f z)) Ω := by
  refine ⟨fun hf ℓ ↦ LocallyConvex.differentiableOn_clm_comp_of_isOpen ℓ hΩ hf, fun hf z hz ↦ ?_⟩
  obtain ⟨R, hR, hcb⟩ := exists_half_closedBall_sub hΩ hz
  have hcont : ContinuousOn f (Metric.sphere z |R|) :=
    (LocallyConvex.continuousOn_of_forall_strongDual_differentiableOn hf).mono
      (sphere_abs_subset_closedBall hR hcb)
  have heq : f =ᶠ[𝓝 z] fun w ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      LocallyConvex.lcsContourIntegral (fun ζ ↦ (ζ - w)⁻¹ • f ζ)
        (circleMap z R) 0 (2 * Real.pi) := Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds z hR)
    fun _ hw ↦ cauchyIntegralFormula_1d_of_seqComplete hf hR hcb hw
  have hraw := hasDerivAt_lcsContourIntegral_sub_pow_inv_smul_of_seqComplete 0 hcont
    (by rw [Metric.mem_sphere, dist_self, abs_of_pos hR]; exact hR.ne)
  simp only [zero_add, pow_one] at hraw
  exact (LocallyConvex.hasDerivAt_congr_of_eventuallyEq
    (LocallyConvex.hasDerivAt_const_smul_tvs (2 * (Real.pi : ℂ) * Complex.I)⁻¹ hraw)
    heq).hasFDerivAt.differentiableAt.differentiableWithinAt

private theorem iterated_deriv_lcsContourIntegral_cauchy_of_seqComplete {f : ℂ → X} {c : ℂ}
    {R : ℝ} (hf : ContinuousOn f (Metric.sphere c |R|)) (k : ℕ) :
    EqOn (deriv^[k] (fun w ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        LocallyConvex.lcsContourIntegral (fun z ↦ (z - w)⁻¹ • f z)
          (circleMap c R) 0 (2 * Real.pi)))
      (fun w ↦ (k.factorial : ℂ) • (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        LocallyConvex.lcsContourIntegral (fun z ↦ ((z - w) ^ (k + 1))⁻¹ • f z)
          (circleMap c R) 0 (2 * Real.pi)) (Metric.ball c |R|) := by
  induction k with
  | zero => intro w _; simp
  | succ k ih =>
    intro w hw
    have hw_not : w ∉ Metric.sphere c |R| := fun h ↦ by
      rw [Metric.mem_ball] at hw; rw [Metric.mem_sphere] at h; linarith
    rw [Function.iterate_succ_apply', LocallyConvex.deriv_congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) ih),
      LocallyConvex.hasDerivAt_deriv_eq (LocallyConvex.hasDerivAt_const_smul_tvs (k.factorial : ℂ)
        (LocallyConvex.hasDerivAt_const_smul_tvs (2 * (Real.pi : ℂ) * Complex.I)⁻¹
          (hasDerivAt_lcsContourIntegral_sub_pow_inv_smul_of_seqComplete k hf hw_not))),
      smul_comm (2 * (Real.pi : ℂ) * Complex.I)⁻¹, smul_smul, Nat.factorial_succ,
      show k + 1 + 1 = k + 2 by omega]
    congr 2; push_cast; ring

/-- One-dimensional Cauchy integral formula for `LocallyConvex.iteratedComplexDeriv k f w`
in a sequentially complete Hausdorff locally convex complex space. -/
theorem iteratedComplexDeriv_eq_cauchy_1d_of_seqComplete {f : ℂ → X} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hball : Metric.closedBall c R ⊆ Ω) (hw : w ∈ Metric.ball c R) (k : ℕ) :
    LocallyConvex.iteratedComplexDeriv k f w =
      (k.factorial : ℂ) • (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        LocallyConvex.lcsContourIntegral (fun z ↦ ((z - w) ^ (k + 1))⁻¹ • f z)
          (circleMap c R) 0 (2 * Real.pi) := by
  rw [iteratedComplexDeriv_eq_iterate_deriv, LocallyConvex.iterated_deriv_congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) fun _ hx ↦
      cauchyIntegralFormula_1d_of_seqComplete
        ((differentiableOn_iff_forall_strongDual_of_seqComplete hΩ).1 hf) hR hball hx) k]
  exact iterated_deriv_lcsContourIntegral_cauchy_of_seqComplete
    (hf.continuousOn.mono (sphere_abs_subset_closedBall hR hball)) k
    (by simpa [abs_of_pos hR] using hw)

/-- All iterated complex derivatives of a holomorphic function on open `Ω ⊆ ℂ` are holomorphic
on `Ω`. -/
theorem differentiableOn_iteratedComplexDeriv_of_seqComplete {f : ℂ → X} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (k : ℕ) :
    DifferentiableOn ℂ (LocallyConvex.iteratedComplexDeriv k f) Ω := by
  intro c hc; obtain ⟨R, hR, hcb⟩ := exists_half_closedBall_sub hΩ hc
  have hd := LocallyConvex.hasDerivAt_const_smul_tvs (k.factorial : ℂ)
    (LocallyConvex.hasDerivAt_const_smul_tvs (2 * (Real.pi : ℂ) * Complex.I)⁻¹
      (hasDerivAt_lcsContourIntegral_sub_pow_inv_smul_of_seqComplete k
        (hf.continuousOn.mono (sphere_abs_subset_closedBall hR hcb))
        (by rw [Metric.mem_sphere, dist_self, abs_of_pos hR]; exact hR.ne)))
  exact (LocallyConvex.hasDerivAt_congr_of_eventuallyEq hd
    (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds c hR) fun _ hw ↦
      iteratedComplexDeriv_eq_cauchy_1d_of_seqComplete hΩ hf hR hcb hw
        k)).hasFDerivAt.differentiableAt.differentiableWithinAt

/-- Continuous `ℂ`-linear functionals commute with `LocallyConvex.iteratedComplexDeriv` in a
sequentially complete Hausdorff locally convex complex space. -/
theorem apply_iteratedComplexDeriv_of_seqComplete {f : ℂ → X} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) (ℓ : StrongDual ℂ X) (k : ℕ) {z : ℂ} (hz : z ∈ Ω) :
    ℓ (LocallyConvex.iteratedComplexDeriv k f z) = iteratedDeriv k (fun w ↦ ℓ (f w)) z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [LocallyConvex.iteratedComplexDeriv_succ, complexDeriv_eq_deriv_tvs, iteratedDeriv_succ,
      LocallyConvex.map_deriv_of_differentiableAt ℓ
        ((differentiableOn_iteratedComplexDeriv_of_seqComplete hΩ hf k).differentiableAt
          (hΩ.mem_nhds hz))]
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) fun _ hw ↦ ih hw)

/-- One-dimensional Taylor series expansion and absolute seminorm summability on
`Metric.ball c R ⊆ Ω` in a sequentially complete Hausdorff locally convex complex space. -/
theorem taylorSeries_1d_of_seqComplete {f : ℂ → X} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hball : Metric.ball c R ⊆ Ω) :
    (∀ p : Seminorm ℂ X, Continuous p → ∀ r ∈ Set.Ico (0 : ℝ) R,
      Summable fun k : ℕ ↦
        p ((k.factorial : ℂ)⁻¹ • LocallyConvex.iteratedComplexDeriv k f c) * r ^ k) ∧
    ∀ w ∈ Metric.ball c R,
      HasSum (fun k : ℕ ↦
        (k.factorial : ℂ)⁻¹ • (w - c) ^ k • LocallyConvex.iteratedComplexDeriv k f c) (f w) := by
  have hsumm : ∀ p : Seminorm ℂ X, Continuous p → ∀ r ∈ Set.Ico (0 : ℝ) R,
      Summable fun k : ℕ ↦
        p ((k.factorial : ℂ)⁻¹ • LocallyConvex.iteratedComplexDeriv k f c) * r ^ k := by
    intro p hp r ⟨hr₀, hrR⟩
    let r₁ : ℝ := (r + R) / 2
    have hrr₁ : r < r₁ := by dsimp [r₁]; linarith
    have hr₁_pos : 0 < r₁ := lt_of_le_of_lt hr₀ hrr₁
    have hcb : Metric.closedBall c r₁ ⊆ Ω :=
      (Metric.closedBall_subset_ball (by dsimp [r₁]; linarith)).trans hball
    have hcont : ContinuousOn f (Metric.sphere c |r₁|) :=
      hf.continuousOn.mono (sphere_abs_subset_closedBall hr₁_pos hcb)
    obtain ⟨M, _, hpM⟩ := exists_seminorm_bound_on_compact (isCompact_sphere c |r₁|) hcont p hp
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (apply_nonneg p _) (pow_nonneg hr₀ k))
      (fun k ↦ ?_) ((summable_geometric_of_lt_one (div_nonneg hr₀ hr₁_pos.le)
        ((div_lt_one hr₁_pos).2 hrr₁)).mul_left M)
    have hci := LocallyConvex.seminorm_lcsContourIntegral_circleMap_le_of_seqComplete
      ((continuousOn_sphere_sub_inv_pow (k + 1) c _ fun ζ hζ ↦
        norm_pos_iff.1 (by rw [sphere_dist_eq hr₁_pos hζ]; exact hr₁_pos)).fun_smul hcont)
      p hp (M := r₁⁻¹ ^ (k + 1) * M) fun ζ hζ ↦ by
        rw [map_smul_eq_mul, norm_inv, norm_pow, sphere_dist_eq hr₁_pos hζ, inv_pow]
        exact mul_le_mul_of_nonneg_left (hpM ζ hζ) (by positivity)
    rw [abs_of_pos hr₁_pos] at hci
    have hle1 :
        p ((k.factorial : ℂ)⁻¹ • LocallyConvex.iteratedComplexDeriv k f c) ≤ M * r₁⁻¹ ^ k := by
      rw [iteratedComplexDeriv_eq_cauchy_1d_of_seqComplete hΩ hf hr₁_pos hcb
          (Metric.mem_ball_self hr₁_pos) k, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)), one_smul, map_smul_eq_mul,
        ← pow_one (2 * (Real.pi : ℂ) * Complex.I), norm_two_pi_I_pow_inv 1, pow_one]
      calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r₁ * (r₁⁻¹ ^ (k + 1) * M)) :=
            mul_le_mul_of_nonneg_left hci (by positivity)
        _ = M * r₁⁻¹ ^ k := by
            rw [pow_succ']; have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
            have hr1 : r₁ ≠ 0 := hr₁_pos.ne'; field_simp
    calc p _ * r ^ k ≤ (M * r₁⁻¹ ^ k) * r ^ k := mul_le_mul_of_nonneg_right hle1 (pow_nonneg hr₀ k)
      _ = M * (r / r₁) ^ k := by rw [div_eq_mul_inv, mul_pow]; ring
  refine ⟨hsumm, fun w hw ↦ ?_⟩
  have hw_summ : Summable fun k : ℕ ↦
      (k.factorial : ℂ)⁻¹ • (w - c) ^ k • LocallyConvex.iteratedComplexDeriv k f c :=
    LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦ (hsumm p hp ‖w - c‖
      ⟨norm_nonneg _, by simpa [Metric.mem_ball, dist_eq_norm] using hw⟩).congr fun k ↦ by
        simp only [map_smul_eq_mul, norm_pow]; ring
  have heq : ∑' k : ℕ,
      (k.factorial : ℂ)⁻¹ • (w - c) ^ k • LocallyConvex.iteratedComplexDeriv k f c = f w := by
    rw [LocallyConvex.eq_iff_forall_strongDual]; intro ℓ
    have hmap := (hw_summ.hasSum.map ℓ ℓ.continuous).tsum_eq
    have hts := Complex.hasSum_taylorSeries_on_ball
      (((differentiableOn_iff_forall_strongDual_of_seqComplete hΩ).1 hf ℓ).mono hball) hw
    rw [← hmap, ← hts.tsum_eq]; refine tsum_congr fun k ↦ ?_
    simp only [Function.comp_apply, map_smul,
      apply_iteratedComplexDeriv_of_seqComplete hΩ hf ℓ k (hball (Metric.mem_ball_self hR))]
  exact heq ▸ hw_summ.hasSum

end Holomorphic1D

end Papers.arxiv_2602_13381
