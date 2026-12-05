module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov,
   "Threshold Decomposition of Vorticity Stretching and Palinstrophy",
   arXiv:2605.01873 (arXiv:2605.01873v3), https://arxiv.org/abs/2605.01873v3.
   Original paper copyright (c) 2026 Rishad Shahmurov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import Papers.arxiv_2605_01873.BeltramiWitness
public import Papers.arxiv_2605_01873.Defs
public import Papers.arxiv_2605_01873.LocalizedThreshold
public import Papers.arxiv_2605_01873.SmoothTruncation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Endpoint-Corrected Finite-Interval Threshold Identity and Flow Benchmarks

Establishes the global smooth-truncation vorticity-magnitude rate and slab balance, the global
endpoint-corrected finite-interval threshold identity under uniform spatial decay of vorticity,
and concrete non-vacuity instantiations on the Chandrasekhar–Kendall and
Arnold–Beltrami–Childress Navier–Stokes benchmark flows for `arXiv:2605.01873v3`.

## Main declarations
* `ae_smooth_threshold_eq`
* `ae_thresholdFunctional_eq`
* `ae_thresholdFunctional_ckVel`, `ae_localizedThresholdFunctional_abcVel`

## Source correspondence
* `\label{eq:smooth-threshold}` — `ae_smooth_threshold_eq`
* `\label{thm:threshold}` — `ae_thresholdFunctional_eq`, `ae_thresholdFunctional_ckVel`
* `\label{thm:localized-threshold}` — `ae_localizedThresholdFunctional_abcVel`

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2605_01873

open EuclideanSpace InnerProductSpace IncompressibleNavierStokes MeasureTheory Metric
open Set Filter ContinuousLinearMap
open scoped ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace Topology

/-! ### 1. Smooth-truncation rate and finite-interval identity -/

private lemma smooth_threshold_slab_eq {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    {p : Spacetime3 → ℝ} {a ε : ℝ} (hns : IsSmoothNavierStokesOn ν t₀ t₁ u p) (ht : t₀ ≤ t₁)
    (hdec : HasUniformVorticityDecayOn t₀ t₁ u) (ha : 0 < a) (hε : 0 < ε) (hεa : ε < a / 2) :
    (∫ x : Vec3, smoothPosPart a ε (vorticityMag u (x, t₁))) -
        (∫ x : Vec3, smoothPosPart a ε (vorticityMag u (x, t₀))) =
      (∫ z in spacetimeSlab t₀ t₁, smoothStep ε (vorticityMag u z - a) *
          stretchingRate u z * vorticityMag u z) -
        ν * (∫ z in spacetimeSlab t₀ t₁, smoothStep ε (vorticityMag u z - a) *
          vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) -
        ν * ∫ z in spacetimeSlab t₀ t₁, scaledMollifier ε (vorticityMag u z - a) *
          ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · have hnull : volume (spacetimeSlab t₀ t₀) = 0 := by
      rw [spacetimeSlab_def, Measure.volume_eq_prod, Measure.prod_prod, Icc_self,
        Real.volume_singleton, mul_zero]
    rw [sub_self, Measure.restrict_eq_zero.mpr hnull]; simp
  obtain ⟨R, _, hR_dec⟩ := hasUniformVorticityDecayOn_iff.mp hdec (a / 4) (by positivity)
  let F : Spacetime3 → ℝ := fun z ↦ smoothPosPart a ε (vorticityMag u z)
  let χ : ContDiffBump (0 : Vec3) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let φ : Spacetime3 → ℝ := fun z ↦ χ z.1
  have hφ_cd : ContDiff ℝ ∞ φ := χ.contDiff.comp contDiff_fst
  have hφ_cs : HasCompactSpatialSupportOn t₀ t₁ φ :=
    ⟨R + 2, by linarith, fun z _ hz ↦ χ.zero_of_le_dist (by simpa [dist_zero_right] using hz)⟩
  have hlow_outside : ∀ x : Vec3, R ≤ ‖x‖ → ∀ t ∈ Icc t₀ t₁, vorticityMag u (x, t) < a / 2 :=
    fun x hx t ht_m ↦ (hR_dec x hx t ht_m).trans_lt (by linarith)
  have hF_zero : ∀ x : Vec3, R ≤ ‖x‖ → ∀ t ∈ Icc t₀ t₁, F (x, t) = 0 := fun x hx t ht_m ↦
    smoothPosPart_eq_zero_of_le hε hεa (hlow_outside x hx t ht_m).le
  have hφ_one_on_ball : ∀ x : Vec3, ‖x‖ < R + 1 → χ x = 1 := fun x hx ↦
    χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx.le)
  have hm_slab : MeasurableSet (spacetimeSlab t₀ t₁) :=
    by rw [spacetimeSlab_def]; exact MeasurableSet.univ.prod measurableSet_Icc
  have hloc := localized_smooth_threshold_slab_eq hns ht_lt hφ_cd hφ_cs hε hεa
  have hend : ∀ t ∈ Icc t₀ t₁, (∫ x : Vec3, φ (x, t) * F (x, t)) = ∫ x : Vec3, F (x, t) :=
    fun t ht_m ↦ integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      by_cases hx : R ≤ ‖x‖
      · rw [hF_zero x hx t ht_m, mul_zero]
      · dsimp only [φ]; rw [hφ_one_on_ball x (by linarith), one_mul])
  have hcut0 : (∫ z in spacetimeSlab t₀ t₁, F z *
      (deriv (fun s ↦ φ (z.1, s)) z.2 + ⟪u z, ∇ (fun y ↦ φ (y, z.2)) z.1⟫ +
        ν * Δ (fun y ↦ φ (y, z.2)) z.1)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    have ht_m := mem_spacetimeSlab_iff.mp hz
    by_cases hx : R ≤ ‖z.1‖
    · rw [hF_zero z.1 hx z.2 ht_m, zero_mul]
    · have hx1 : ‖z.1‖ < R + 1 := by linarith
      have hev_x : (fun y : Vec3 ↦ φ (y, z.2)) =ᶠ[𝓝 z.1] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx1] with y hy
        exact hφ_one_on_ball y hy
      rw [deriv_const z.2 (χ z.1), gradient_eq_zero_of_eventuallyEq_const hev_x,
        laplacian_eq_zero_of_eventuallyEq_const hev_x]; simp
  have hdrop_φ : ∀ {G : Spacetime3 → ℝ},
      (∀ z ∈ spacetimeSlab t₀ t₁, R ≤ ‖z.1‖ → G z = 0) →
      (∫ z in spacetimeSlab t₀ t₁, φ z * G z) = ∫ z in spacetimeSlab t₀ t₁, G z :=
    fun {G} hG0 ↦ setIntegral_congr_fun hm_slab fun z hz ↦ by
      by_cases hx : R ≤ ‖z.1‖
      · rw [hG0 z hz hx, mul_zero]
      · dsimp only [φ]; rw [hφ_one_on_ball z.1 (by linarith), one_mul]
  have hstr_eq : (∫ z in spacetimeSlab t₀ t₁,
      φ z * smoothStep ε (vorticityMag u z - a) * stretchingRate u z * vorticityMag u z) =
      ∫ z in spacetimeSlab t₀ t₁,
        smoothStep ε (vorticityMag u z - a) * stretchingRate u z * vorticityMag u z := by
    simpa only [mul_assoc] using hdrop_φ fun z hz hx ↦ by
      rw [smoothStep_eq_zero_of_le hε
        (by have := hlow_outside z.1 hx z.2 (mem_spacetimeSlab_iff.mp hz); linarith)]; simp
  have hbulk_eq : (∫ z in spacetimeSlab t₀ t₁,
      φ z * smoothStep ε (vorticityMag u z - a) * vorticityMag u z *
        velGradNormSq (spatialVelGrad (vorticityDir u) z)) =
      ∫ z in spacetimeSlab t₀ t₁,
        smoothStep ε (vorticityMag u z - a) * vorticityMag u z *
          velGradNormSq (spatialVelGrad (vorticityDir u) z) := by
    simpa only [mul_assoc] using hdrop_φ fun z hz hx ↦ by
      rw [smoothStep_eq_zero_of_le hε
        (by have := hlow_outside z.1 hx z.2 (mem_spacetimeSlab_iff.mp hz); linarith)]; simp
  have hmoll_eq : (∫ z in spacetimeSlab t₀ t₁,
      φ z * scaledMollifier ε (vorticityMag u z - a) *
        ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) =
      ∫ z in spacetimeSlab t₀ t₁,
        scaledMollifier ε (vorticityMag u z - a) *
          ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 := by
    simpa only [mul_assoc] using hdrop_φ fun z hz hx ↦ by
      rw [scaledMollifier_eq_zero_of_le hε (by
        have := hlow_outside z.1 hx z.2 (mem_spacetimeSlab_iff.mp hz)
        rw [abs_of_neg (by linarith)]; linarith)]; simp
  rw [hend t₁ ⟨ht_lt.le, le_rfl⟩, hend t₀ ⟨le_rfl, ht_lt.le⟩, hcut0, hstr_eq, hbulk_eq,
    hmoll_eq] at hloc
  dsimp only [F] at hloc
  linarith

/-- Smooth-truncation vorticity-magnitude balance at threshold $a > 0$ and smoothing scale
$0 < \varepsilon < a / 2$, giving both the instantaneous rate identity for almost every
$t \in [t_0, t_1]$ and the integrated identity over $[t_0, t_1]$. -/
theorem ae_smooth_threshold_eq {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3} {p : Spacetime3 → ℝ}
    {a ε : ℝ} (hns : IsSmoothNavierStokesOn ν t₀ t₁ u p) (ht : t₀ ≤ t₁)
    (hdec : HasUniformVorticityDecayOn t₀ t₁ u) (ha : 0 < a) (hε : 0 < ε) (hεa : ε < a / 2) :
    (∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      deriv (fun s ↦ ∫ x : Vec3, smoothPosPart a ε (vorticityMag u (x, s))) t =
        (∫ x : Vec3, smoothStep ε (vorticityMag u (x, t) - a) *
            stretchingRate u (x, t) * vorticityMag u (x, t)) -
          ν * (∫ x : Vec3, smoothStep ε (vorticityMag u (x, t) - a) *
            vorticityMag u (x, t) * velGradNormSq (spatialVelGrad (vorticityDir u) (x, t))) -
          ν * ∫ x : Vec3, scaledMollifier ε (vorticityMag u (x, t) - a) *
            ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) ∧
    (∫ x : Vec3, smoothPosPart a ε (vorticityMag u (x, t₁))) -
        (∫ x : Vec3, smoothPosPart a ε (vorticityMag u (x, t₀))) =
      (∫ z in spacetimeSlab t₀ t₁, smoothStep ε (vorticityMag u z - a) *
          stretchingRate u z * vorticityMag u z) -
        ν * (∫ z in spacetimeSlab t₀ t₁, smoothStep ε (vorticityMag u z - a) *
          vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) -
        ν * ∫ z in spacetimeSlab t₀ t₁, scaledMollifier ε (vorticityMag u z - a) *
          ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 := by
  refine ⟨?_, smooth_threshold_slab_eq hns ht hdec ha hε hεa⟩
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · have h0 : volume (Icc t₀ t₀) = 0 := by rw [Icc_self, Real.volume_singleton]
    rw [Measure.restrict_eq_zero.mpr h0]; simp
  · obtain ⟨R, _, hR_dec⟩ := hasUniformVorticityDecayOn_iff.mp hdec (a / 4) (by positivity)
    have hu : ContDiff ℝ ∞ u := (isSmoothNavierStokesOn_iff.mp hns).1
    have hdiv : ∀ z : Spacetime3, z.2 ∈ Icc t₀ t₁ → spatialDiv (fun x ↦ u (x, z.2)) z.1 = 0 :=
      (isSmoothNavierStokesOn_iff.mp hns).2.2.1
    let F : Spacetime3 → ℝ := fun z ↦ smoothPosPart a ε (vorticityMag u z)
    have hF_cd : ContDiff ℝ ∞ F := contDiff_smoothPosPart_vorticityMag hu hε hεa
    obtain ⟨hstretch_cont, hbulk_cont, hmoll_cont⟩ := continuous_smoothStep_stretching hu hε hεa
    obtain ⟨hdt_F, hgx_F, hlx_F⟩ := continuous_spacetime_partials hF_cd
    have hlow_outside : ∀ x : Vec3, R ≤ ‖x‖ → ∀ t ∈ Icc t₀ t₁, vorticityMag u (x, t) < a / 2 :=
      fun x hx t ht_m ↦ (hR_dec x hx t ht_m).trans_lt (by linarith)
    have hF_zero : ∀ x : Vec3, R ≤ ‖x‖ → ∀ t ∈ Icc t₀ t₁, F (x, t) = 0 := fun x hx t ht_m ↦
      smoothPosPart_eq_zero_of_le hε hεa (hlow_outside x hx t ht_m).le
    have hae_Ioo : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), t ∈ Ioo t₀ t₁ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [volume.ae_ne t₀, volume.ae_ne t₁] with t ht0 ht1 ht_m
      exact ⟨ht_m.1.lt_of_ne' ht0, ht_m.2.lt_of_ne ht1⟩
    filter_upwards [hae_Ioo] with t ht_in
    have ht_m : t ∈ Icc t₀ t₁ := Ioo_subset_Icc_self ht_in
    let K : Set Spacetime3 := closedBall (0 : Vec3) R ×ˢ Icc t₀ t₁
    have hK_comp : IsCompact K := (isCompact_closedBall 0 R).prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hdt_F.continuousOn
    let bound : Vec3 → ℝ := (closedBall (0 : Vec3) R).indicator (fun _ ↦ max M 0)
    have hbound_int : Integrable bound volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)
        (hC := ENNReal.coe_ne_top)).integrable_indicator measurableSet_closedBall
    have mk_slice_int : ∀ (q : Spacetime3 → ℝ), Continuous q →
        (∀ x, R ≤ ‖x‖ → q (x, t) = 0) → Integrable (fun x ↦ q (x, t)) volume :=
      fun q hqc hqz ↦
        (hqc.comp (continuous_id'.prodMk continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ by
            rw [mem_closedBall_zero_iff]; by_contra hlt
            exact hx (hqz x (lt_of_not_ge hlt).le))
    have hd_int : HasDerivAt (fun s ↦ ∫ x : Vec3, F (x, s))
        (∫ x : Vec3, deriv (fun s ↦ F (x, s)) t) t := by
      have hc_s : ∀ s : ℝ, Continuous (fun x : Vec3 ↦ F (x, s)) :=
        fun s ↦ hF_cd.continuous.comp (continuous_id'.prodMk (continuous_const (y := s)))
      have hc_dt_t : Continuous (fun x : Vec3 ↦ deriv (fun s ↦ F (x, s)) t) := by
        have aux : ∀ (q : Spacetime3 → ℝ), Continuous q → Continuous (fun x : Vec3 ↦ q (x, t)) :=
          fun _ hq ↦ hq.comp (continuous_id'.prodMk continuous_const)
        exact aux _ hdt_F
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun s x ↦ F (x, s))
        (F' := fun s x ↦ deriv (fun τ ↦ F (x, τ)) s)
        (s := Ioo t₀ t₁) (isOpen_Ioo.mem_nhds ht_in)
        (Eventually.of_forall fun s ↦ (hc_s s).aestronglyMeasurable)
        (mk_slice_int F hF_cd.continuous fun x hx ↦ hF_zero x hx t ht_m)
        hc_dt_t.aestronglyMeasurable
        (Eventually.of_forall fun x s hs ↦ ?_)
        hbound_int
        (Eventually.of_forall fun x s _ ↦
          (((hF_cd.comp ((contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ x).prodMk
            contDiff_id)).differentiable (by simp) s).hasDerivAt))).2
      dsimp only [bound]
      by_cases hx : x ∈ closedBall (0 : Vec3) R
      · rw [indicator_of_mem hx]
        exact (hM (x, s) ⟨hx, Ioo_subset_Icc_self hs⟩).trans (le_max_left M 0)
      · have hxR : R < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
        have hev_s : (fun τ : ℝ ↦ F (x, τ)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
          exact hF_zero x hxR.le τ (Ioo_subset_Icc_self hτ)
        rw [indicator_of_notMem hx, hev_s.deriv_eq, deriv_const, norm_zero]
    rw [hd_int.deriv]
    have hFt_cs : HasCompactSupport (fun x : Vec3 ↦ F (x, t)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ by
        rw [mem_closedBall_zero_iff]; by_contra hlt
        exact hx (hF_zero x (lt_of_not_ge hlt).le t ht_m)
    have hu_t : ContDiff ℝ 1 (fun x : Vec3 ↦ u (x, t)) :=
      (hu.comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ fun _ : Vec3 ↦ t))).of_le
        (by simp)
    have hF_t1 : ContDiff ℝ 1 (fun x : Vec3 ↦ F (x, t)) :=
      (hF_cd.comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ fun _ : Vec3 ↦ t))).of_le
        (by simp)
    have hF_t3 : ContDiff ℝ 3 (fun x : Vec3 ↦ F (x, t)) :=
      (hF_cd.comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ fun _ : Vec3 ↦ t))).of_le
        (by simp)
    have hconv0 : ∫ x : Vec3, ⟪u (x, t), ∇ (fun y ↦ F (y, t)) x⟫ = 0 := by
      have h1 := integral_mul_convection_eq_neg
        (u_s := fun x ↦ u (x, t)) (g := fun x ↦ F (x, t)) (h := fun _ ↦ (1 : ℝ))
        hu_t (fun x ↦ hdiv (x, t) ht_m) hF_t1 hFt_cs contDiff_const
      have h1_lhs : (∫ x : Vec3, F (x, t) * ⟪u (x, t), ∇ (fun _ : Vec3 ↦ (1 : ℝ)) x⟫) = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
        change F (x, t) * ⟪u (x, t), ∇ (fun _ : Vec3 ↦ (1 : ℝ)) x⟫ = 0
        rw [gradient_eq_zero_of_eventuallyEq_const (Eventually.of_forall fun _ ↦ rfl),
          inner_zero_right, mul_zero]
      simp only [one_mul] at h1
      linarith
    have hlap0 : ∫ x : Vec3, Δ (fun y ↦ F (y, t)) x = 0 := by
      have h1 := integral_mul_laplacian_eq
        (g := fun x ↦ F (x, t)) (h := fun _ ↦ (1 : ℝ)) hF_t3 hFt_cs contDiff_const
      have h1_lhs : (∫ x : Vec3, F (x, t) * Δ (fun _ : Vec3 ↦ (1 : ℝ)) x) = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
        change F (x, t) * Δ (fun _ : Vec3 ↦ (1 : ℝ)) x = 0
        rw [laplacian_eq_zero_of_eventuallyEq_const (Eventually.of_forall fun _ ↦ rfl), mul_zero]
      simp only [one_mul] at h1
      linarith
    have hpde_slice : ∀ x : Vec3,
        (deriv (fun s ↦ F (x, s)) t + ⟪u (x, t), ∇ (fun y ↦ F (y, t)) x⟫) -
          ν * Δ (fun y ↦ F (y, t)) x =
        (smoothStep ε (vorticityMag u (x, t) - a) * stretchingRate u (x, t) *
            vorticityMag u (x, t) -
          ν * (smoothStep ε (vorticityMag u (x, t) - a) * vorticityMag u (x, t) *
            velGradNormSq (spatialVelGrad (vorticityDir u) (x, t)))) -
          ν * (scaledMollifier ε (vorticityMag u (x, t) - a) *
            ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) := fun x ↦ by
      have hp := smoothPosPart_vorticityMag_evolution_eq hns (z := (x, t)) ht_m hε hεa
      dsimp only [F]; linear_combination hp
    have hev_Fx : ∀ x : Vec3, R ≤ ‖x‖ → (fun y : Vec3 ↦ F (y, t)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      fun x hx ↦ by
        filter_upwards [((isOpen_lt (continuous_vorticityMag hu) continuous_const).preimage
          (continuous_id'.prodMk continuous_const)).mem_nhds (hlow_outside x hx t ht_m)] with y hy
        exact smoothPosPart_eq_zero_of_le hε hεa hy.le
    have hi_dt := mk_slice_int (fun z ↦ deriv (fun s ↦ F (z.1, s)) z.2) hdt_F fun x hx ↦ by
      have hev : (fun τ : ℝ ↦ F (x, τ)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [((isOpen_lt (continuous_vorticityMag hu) continuous_const).preimage
          (continuous_const.prodMk continuous_id')).mem_nhds (hlow_outside x hx t ht_m)] with τ hτ
        exact smoothPosPart_eq_zero_of_le hε hεa hτ.le
      rw [hev.deriv_eq, deriv_const]
    have hi_cv := mk_slice_int (fun z ↦ ⟪u z, ∇ (fun y ↦ F (y, z.2)) z.1⟫)
      (hu.continuous.inner hgx_F) fun x hx ↦ by
        rw [gradient_eq_zero_of_eventuallyEq_const (hev_Fx x hx), inner_zero_right]
    have hi_lp := mk_slice_int (fun z ↦ Δ (fun y ↦ F (y, z.2)) z.1) hlx_F fun x hx ↦
      laplacian_eq_zero_of_eventuallyEq_const (hev_Fx x hx)
    have hslice_str_int := mk_slice_int
      (fun z ↦ smoothStep ε (vorticityMag u z - a) * stretchingRate u z * vorticityMag u z)
      hstretch_cont fun x hx ↦ by
        rw [smoothStep_eq_zero_of_le hε (by have := hlow_outside x hx t ht_m; linarith)]; ring
    have hslice_bulk_int := mk_slice_int
      (fun z ↦ smoothStep ε (vorticityMag u z - a) * vorticityMag u z *
        velGradNormSq (spatialVelGrad (vorticityDir u) z))
      hbulk_cont fun x hx ↦ by
        rw [smoothStep_eq_zero_of_le hε (by have := hlow_outside x hx t ht_m; linarith)]; ring
    have hslice_moll_int := mk_slice_int
      (fun z ↦ scaledMollifier ε (vorticityMag u z - a) *
        ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2)
      hmoll_cont fun x hx ↦ by
        rw [scaledMollifier_eq_zero_of_le hε (by
          have := hlow_outside x hx t ht_m; rw [abs_of_neg (by linarith)]; linarith)]; ring
    have hi_dt_cv : Integrable (fun x : Vec3 ↦
        deriv (fun s ↦ F (x, s)) t + ⟪u (x, t), ∇ (fun y ↦ F (y, t)) x⟫) volume :=
      hi_dt.add hi_cv
    have hi_νlp : Integrable (fun x : Vec3 ↦ ν * Δ (fun y ↦ F (y, t)) x) volume :=
      hi_lp.const_mul ν
    have hi_νbulk : Integrable (fun x : Vec3 ↦ ν *
        (smoothStep ε (vorticityMag u (x, t) - a) * vorticityMag u (x, t) *
          velGradNormSq (spatialVelGrad (vorticityDir u) (x, t)))) volume :=
      hslice_bulk_int.const_mul ν
    have hi_sb : Integrable (fun x : Vec3 ↦
        smoothStep ε (vorticityMag u (x, t) - a) * stretchingRate u (x, t) *
          vorticityMag u (x, t) -
          ν * (smoothStep ε (vorticityMag u (x, t) - a) * vorticityMag u (x, t) *
            velGradNormSq (spatialVelGrad (vorticityDir u) (x, t)))) volume :=
      hslice_str_int.sub hi_νbulk
    have hi_νmoll : Integrable (fun x : Vec3 ↦ ν *
        (scaledMollifier ε (vorticityMag u (x, t) - a) *
          ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2)) volume :=
      hslice_moll_int.const_mul ν
    have hint_eq := congr_arg (fun g : Vec3 → ℝ ↦ ∫ x : Vec3, g x) (funext hpde_slice)
    rw [integral_sub hi_dt_cv hi_νlp, integral_add hi_dt hi_cv,
      integral_const_mul, hconv0, hlap0,
      integral_sub hi_sb hi_νmoll, integral_sub hslice_str_int hi_νbulk,
      integral_const_mul, integral_const_mul] at hint_eq
    dsimp only [F] at hint_eq
    linarith

/-! ### 2. Global endpoint-corrected finite-interval threshold identity -/

/-- Global endpoint-corrected finite-interval threshold identity on $\mathbb{R}^3 \times [t_0, t_1]$
under uniform spatial decay of vorticity: for almost every threshold $a > 0$,
$\widehat{Q}_I(a)$ equals the sum of bulk directional dissipation above $a$ and the coarea
level-set surface dissipation. -/
theorem ae_thresholdFunctional_eq {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3} {p : Spacetime3 → ℝ}
    (hns : IsSmoothNavierStokesOn ν t₀ t₁ u p) (ht : t₀ ≤ t₁)
    (hdec : HasUniformVorticityDecayOn t₀ t₁ u) :
    ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)),
      thresholdFunctional u t₀ t₁ a = thresholdDissipation ν u t₀ t₁ a := by
  have hcov : Ioi (0 : ℝ) = ⋃ m : ℕ, Ioi (((m : ℝ) + 1)⁻¹) := by
    ext a; simp only [mem_Ioi, mem_iUnion]
    refine ⟨fun ha ↦ ?_, fun ⟨m, hm⟩ ↦ lt_trans (by positivity) hm⟩
    obtain ⟨m, hm⟩ := exists_nat_gt a⁻¹
    exact ⟨m, (inv_lt_comm₀ ha (by positivity)).mp (hm.trans (by linarith))⟩
  suffices h_each : ∀ m : ℕ, ∀ᵐ a ∂volume, ((m : ℝ) + 1)⁻¹ < a →
      thresholdFunctional u t₀ t₁ a = thresholdDissipation ν u t₀ t₁ a by
    rw [ae_restrict_iff' measurableSet_Ioi, hcov]
    filter_upwards [ae_all_iff.mpr h_each] with a ha hm_in
    obtain ⟨m, hm⟩ := mem_iUnion.mp hm_in
    exact ha m hm
  intro m
  let b : ℝ := ((m : ℝ) + 1)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨R, _, hR_dec⟩ := hasUniformVorticityDecayOn_iff.mp hdec (b / 2) (half_pos hb)
  let χ : ContDiffBump (0 : Vec3) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let φ : Spacetime3 → ℝ := fun z ↦ χ z.1
  have hφ_cd : ContDiff ℝ ∞ φ := χ.contDiff.comp contDiff_fst
  have hφ_cs : HasCompactSpatialSupportOn t₀ t₁ φ :=
    ⟨R + 2, by linarith, fun z _ hz ↦ χ.zero_of_le_dist (by simpa [dist_zero_right] using hz)⟩
  have hφ_one : ∀ x : Vec3, ‖x‖ < R + 1 → χ x = 1 := fun x hx ↦
    χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx.le)
  have hu : ContDiff ℝ ∞ u := (isSmoothNavierStokesOn_iff.mp hns).1
  have hm_slab : MeasurableSet (spacetimeSlab t₀ t₁) :=
    by rw [spacetimeSlab_def]; exact MeasurableSet.univ.prod measurableSet_Icc
  have hae := ae_localizedThresholdFunctional_eq hns ht hφ_cd hφ_cs
  rw [ae_restrict_iff' measurableSet_Ioi] at hae
  filter_upwards [hae] with a ha hab
  have ha_pos : 0 < a := hb.trans hab
  have hloc := ha ha_pos
  rw [localizedThresholdFunctional_def, localizedThresholdDissipation_def] at hloc
  have h_in_ball : ∀ x : Vec3, ∀ t ∈ Icc t₀ t₁, b < vorticityMag u (x, t) → ‖x‖ < R :=
    fun x t ht_m hgt ↦ by
      by_contra hge
      have hle := hR_dec x (not_lt.mp hge) t ht_m
      linarith
  have hm_sup : MeasurableSet (superlevelSlab u t₀ t₁ a) := by
    have heq : superlevelSlab u t₀ t₁ a = spacetimeSlab t₀ t₁ ∩ {z | a < vorticityMag u z} := by
      ext z; simp [superlevelSlab_def, spacetimeSlab_def]
    rw [heq]
    exact hm_slab.inter (isOpen_lt continuous_const (continuous_vorticityMag hu)).measurableSet
  have hsup_eq : ∀ {Q : Spacetime3 → ℝ},
      (∫ z in superlevelSlab u t₀ t₁ a, φ z * Q z) =
        ∫ z in superlevelSlab u t₀ t₁ a, Q z := fun {Q} ↦
    setIntegral_congr_fun hm_sup fun z hz ↦ by
      have hz' := mem_superlevelSlab_iff.mp hz
      have hltR := h_in_ball z.1 z.2 hz'.1 (hab.trans hz'.2)
      dsimp only [φ]; rw [hφ_one z.1 (by linarith), one_mul]
  have hend_eq : ∀ t ∈ Icc t₀ t₁,
      (∫ x : Vec3, φ (x, t) * posPart (vorticityMag u (x, t) - a)) =
        ∫ x : Vec3, posPart (vorticityMag u (x, t) - a) := fun t ht_m ↦
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rcases le_or_gt (vorticityMag u (x, t)) a with hle | hgt
      · rw [posPart_of_nonpos (by linarith), mul_zero]
      · have hltR := h_in_ball x t ht_m (hab.trans hgt)
        dsimp only [φ]; rw [hφ_one x (by linarith), one_mul])
  have hcut0 : (∫ z in spacetimeSlab t₀ t₁, posPart (vorticityMag u z - a) *
      (deriv (fun s ↦ φ (z.1, s)) z.2 + ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ +
        ν * Δ (fun x ↦ φ (x, z.2)) z.1)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      rcases le_or_gt (vorticityMag u z) a with hle | hgt
      · rw [posPart_of_nonpos (by linarith), zero_mul]
      · have hx1 : ‖z.1‖ < R + 1 :=
          (h_in_ball z.1 z.2 (mem_spacetimeSlab_iff.mp hz) (hab.trans hgt)).trans (by linarith)
        have hev_x : (fun y : Vec3 ↦ φ (y, z.2)) =ᶠ[𝓝 z.1] fun _ ↦ (1 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx1] with y hy
          exact hφ_one y hy
        rw [deriv_const z.2 (χ z.1), gradient_eq_zero_of_eventuallyEq_const hev_x,
          laplacian_eq_zero_of_eventuallyEq_const hev_x]; simp
  have hdef_eq : (∫ t in Icc t₀ t₁, ∫ x in {x : Vec3 | vorticityMag u (x, t) = a},
      φ (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
      ∫ t in Icc t₀ t₁, ∫ x in {x : Vec3 | vorticityMag u (x, t) = a},
        ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] :=
    setIntegral_congr_fun measurableSet_Icc fun t ht_m ↦
      setIntegral_congr_fun (isClosed_singleton.preimage
        ((continuous_vorticityMag hu).comp (continuous_id.prodMk continuous_const))).measurableSet
        fun x (hx : vorticityMag u (x, t) = a) ↦ by
          have hltR := h_in_ball x t ht_m (hx ▸ hab)
          dsimp only [φ]; rw [hφ_one x (by linarith), one_mul]
  have hstr_eq : (∫ z in superlevelSlab u t₀ t₁ a,
      φ z * stretchingRate u z * vorticityMag u z) =
      ∫ z in superlevelSlab u t₀ t₁ a, stretchingRate u z * vorticityMag u z := by
    simpa only [mul_assoc] using hsup_eq
  have hbulk_eq : (∫ z in superlevelSlab u t₀ t₁ a,
      φ z * vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) =
      ∫ z in superlevelSlab u t₀ t₁ a,
        vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z) := by
    simpa only [mul_assoc] using hsup_eq
  rw [hstr_eq, hend_eq t₁ ⟨ht, le_rfl⟩, hend_eq t₀ ⟨le_rfl, ht⟩, hcut0, add_zero,
    hbulk_eq, hdef_eq] at hloc
  rw [thresholdFunctional_def, thresholdDissipation_def]
  exact hloc

/-! ### 3. Intended-domain non-vacuity benchmarks -/

private lemma continuous_posPart_aux : Continuous posPart :=
  continuous_id.max continuous_const

/-- Non-vacuous global threshold identity on the decaying Chandrasekhar–Kendall Navier–Stokes
solution `(ckVel ν, ckPress ν)` over `[0, t₁]` (`0 ≤ t₁`): the global finite-interval threshold
identity holds for almost every $a > 0$, and there exists a threshold $a > 0$ at which both the
identity holds and the initial threshold excess integral $\int_{\mathbb{R}^3} (f(x, 0) - a)_+\,dx$
is strictly positive. -/
theorem ae_thresholdFunctional_ckVel (ν : ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    (∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)),
      thresholdFunctional (ckVel ν) 0 t₁ a = thresholdDissipation ν (ckVel ν) 0 t₁ a) ∧
    ∃ a > 0, (0 < ∫ x : Vec3, posPart (vorticityMag (ckVel ν) (x, 0) - a)) ∧
      thresholdFunctional (ckVel ν) 0 t₁ a = thresholdDissipation ν (ckVel ν) 0 t₁ a := by
  have hns := isSmoothNavierStokesOn_ckVel ν 0 t₁
  have hdec := hasUniformVorticityDecayOn_ckVel ν 0 t₁
  have hae := ae_thresholdFunctional_eq hns ht₁ hdec
  refine ⟨hae, ?_⟩
  have hf0_pos : 0 < vorticityMag (ckVel ν) (0, 0) := by
    rw [vorticityMag_def, norm_pos_iff]
    exact vorticity_ckVel_zero_ne_zero ν
  let a_max : ℝ := vorticityMag (ckVel ν) (0, 0) / 3
  have ha_max_pos : 0 < a_max := div_pos hf0_pos (by norm_num)
  have hpos_on : ∀ a ∈ Ioo (0 : ℝ) a_max,
      0 < ∫ x : Vec3, posPart (vorticityMag (ckVel ν) (x, 0) - a) := fun a ha_in ↦ by
    have hu : ContDiff ℝ ∞ (ckVel ν) := (isSmoothNavierStokesOn_iff.mp hns).1
    have hcont0 : Continuous (fun x : Vec3 ↦ vorticityMag (ckVel ν) (x, 0)) :=
      (continuous_vorticityMag hu).comp (continuous_id'.prodMk continuous_const)
    have hgt0 : 2 * a_max < vorticityMag (ckVel ν) (0, 0) := by
      dsimp only [a_max]; linarith
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
      (isOpen_lt continuous_const hcont0) 0 hgt0
    obtain ⟨R, _, hR_dec⟩ := hasUniformVorticityDecayOn_iff.mp hdec (a / 2) (half_pos ha_in.1)
    have hint : Integrable (fun x : Vec3 ↦ posPart (vorticityMag (ckVel ν) (x, 0) - a)) volume := by
      refine (continuous_posPart_aux.comp (hcont0.sub continuous_const))
        |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ ?_)
      rw [mem_closedBall_zero_iff]; by_contra hlt
      have hle := hR_dec x (lt_of_not_ge hlt).le 0 ⟨le_rfl, ht₁⟩
      have h0 : posPart (vorticityMag (ckVel ν) (x, 0) - a) = 0 :=
        posPart_of_nonpos (by linarith [ha_in.1])
      exact hx h0
    have hge_ball : (∫ _ in ball (0 : Vec3) r, a_max) ≤
        ∫ x in ball (0 : Vec3) r, posPart (vorticityMag (ckVel ν) (x, 0) - a) :=
      setIntegral_mono_on
        (integrableOn_const (hs := measure_ball_lt_top.ne) (hC := ENNReal.coe_ne_top))
        hint.integrableOn measurableSet_ball fun x hx ↦ by
          have hfx : 2 * a_max < vorticityMag (ckVel ν) (x, 0) := hr_sub hx
          rw [posPart_def]
          exact le_max_of_le_left (by linarith [ha_in.2])
    have hball_le_all :=
      setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ posPart_nonneg _) (s := ball 0 r)
    have hball_pos : 0 < ∫ _ in ball (0 : Vec3) r, a_max := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_pos (ENNReal.toReal_pos (measure_ball_pos volume (0 : Vec3) hr_pos).ne'
        measure_ball_lt_top.ne) ha_max_pos
    linarith
  have hae' : ∀ᵐ a ∂volume.restrict (Ioo (0 : ℝ) a_max),
      a ∈ Ioo (0 : ℝ) a_max ∧
        thresholdFunctional (ckVel ν) 0 t₁ a = thresholdDissipation ν (ckVel ν) 0 t₁ a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hae] with a ha1 ha2
    exact ⟨ha1, ha2⟩
  have hmeas_ne : volume.restrict (Ioo (0 : ℝ) a_max) univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr ha_max_pos).ne'
  obtain ⟨a, ha_prop⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hmeas_ne (ae_restrict_of_ae hae')
  exact ⟨a, ha_prop.2.1.1, hpos_on a ha_prop.2.1, ha_prop.2.2⟩

/-- Non-vacuous localized threshold identity on the spatially periodic Arnold–Beltrami–Childress
Navier–Stokes solution `(abcVel ν, abcPress ν)` over `[0, t₁]` (`0 ≤ t₁`), showing there exists a
smooth compactly supported cutoff $\varphi$ and a threshold $a > 0$ at which both the localized
threshold identity holds and the localized initial excess $\int_{\mathbb{R}^3} \varphi(x, 0)
(f(x, 0) - a)_+\,dx$ is strictly positive. -/
theorem ae_localizedThresholdFunctional_abcVel (ν : ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    ∃ φ : Spacetime3 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSpatialSupportOn 0 t₁ φ ∧
      ∃ a > 0, (0 < ∫ x : Vec3, φ (x, 0) * posPart (vorticityMag (abcVel ν) (x, 0) - a)) ∧
        localizedThresholdFunctional ν (abcVel ν) φ 0 t₁ a =
          localizedThresholdDissipation ν (abcVel ν) φ 0 t₁ a := by
  let χ : ContDiffBump (0 : Vec3) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ : Spacetime3 → ℝ := fun z ↦ χ z.1
  have hφ_cd : ContDiff ℝ ∞ φ := χ.contDiff.comp contDiff_fst
  have hφ_cs : HasCompactSpatialSupportOn 0 t₁ φ :=
    ⟨2, by norm_num, fun z _ hz ↦ χ.zero_of_le_dist (by simpa [dist_zero_right] using hz)⟩
  have hns := isSmoothNavierStokesOn_abcVel ν 0 t₁
  have hae := ae_localizedThresholdFunctional_eq hns ht₁ hφ_cd hφ_cs
  refine ⟨φ, hφ_cd, hφ_cs, ?_⟩
  have hf0_pos : 0 < vorticityMag (abcVel ν) (0, 0) := vorticityMag_abcVel_zero_pos ν
  let a_max : ℝ := vorticityMag (abcVel ν) (0, 0) / 3
  have ha_max_pos : 0 < a_max := div_pos hf0_pos (by norm_num)
  have hpos_on : ∀ a ∈ Ioo (0 : ℝ) a_max,
      0 < ∫ x : Vec3, φ (x, 0) * posPart (vorticityMag (abcVel ν) (x, 0) - a) :=
    fun a ha_in ↦ by
      have hu : ContDiff ℝ ∞ (abcVel ν) := (isSmoothNavierStokesOn_iff.mp hns).1
      have hcont0 : Continuous (fun x : Vec3 ↦ vorticityMag (abcVel ν) (x, 0)) :=
        (continuous_vorticityMag hu).comp (continuous_id'.prodMk continuous_const)
      have hgt0 : 2 * a_max < vorticityMag (abcVel ν) (0, 0) := by
        dsimp only [a_max]; linarith
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
        (isOpen_lt continuous_const hcont0) 0 hgt0
      let r₁ : ℝ := min r 1
      have hr₁_pos : 0 < r₁ := lt_min hr_pos zero_lt_one
      have hint : Integrable
          (fun x : Vec3 ↦ φ (x, 0) * posPart (vorticityMag (abcVel ν) (x, 0) - a)) volume := by
        refine ((hφ_cd.continuous.comp (continuous_id'.prodMk continuous_const)).mul
          (continuous_posPart_aux.comp (hcont0.sub continuous_const)))
          |>.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx ↦ ?_)
        rw [mem_closedBall_zero_iff]; by_contra hlt
        have hφ0 : φ (x, 0) = 0 :=
          χ.zero_of_le_dist (by simpa [dist_zero_right] using (lt_of_not_ge hlt).le)
        exact hx (by dsimp only [Pi.mul_apply, Function.comp_apply]; rw [hφ0, zero_mul])
      have hge_ball : (∫ _ in ball (0 : Vec3) r₁, a_max) ≤
          ∫ x in ball (0 : Vec3) r₁, φ (x, 0) * posPart (vorticityMag (abcVel ν) (x, 0) - a) :=
        setIntegral_mono_on
          (integrableOn_const (hs := measure_ball_lt_top.ne) (hC := ENNReal.coe_ne_top))
          hint.integrableOn measurableSet_ball fun x hx ↦ by
            have hx_r : x ∈ ball (0 : Vec3) r :=
              mem_ball.mpr ((mem_ball.mp hx).trans_le (min_le_left r 1))
            have hx_1 : x ∈ closedBall (0 : Vec3) 1 :=
              mem_closedBall.mpr ((mem_ball.mp hx).le.trans (min_le_right r 1))
            have hφ1 : φ (x, 0) = 1 := χ.one_of_mem_closedBall hx_1
            have hfx : 2 * a_max < vorticityMag (abcVel ν) (x, 0) := hr_sub hx_r
            rw [hφ1, one_mul, posPart_def]
            exact le_max_of_le_left (by linarith [ha_in.2])
      have hball_le_all :=
        setIntegral_le_integral hint
          (Eventually.of_forall fun _ ↦ mul_nonneg χ.nonneg (posPart_nonneg _))
          (s := ball 0 r₁)
      have hball_pos : 0 < ∫ _ in ball (0 : Vec3) r₁, a_max := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_pos (ENNReal.toReal_pos (measure_ball_pos volume (0 : Vec3) hr₁_pos).ne'
          measure_ball_lt_top.ne) ha_max_pos
      linarith
  have hae' : ∀ᵐ a ∂volume.restrict (Ioo (0 : ℝ) a_max),
      a ∈ Ioo (0 : ℝ) a_max ∧
        localizedThresholdFunctional ν (abcVel ν) φ 0 t₁ a =
          localizedThresholdDissipation ν (abcVel ν) φ 0 t₁ a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hae] with a ha1 ha2
    exact ⟨ha1, ha2⟩
  have hmeas_ne : volume.restrict (Ioo (0 : ℝ) a_max) univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr ha_max_pos).ne'
  obtain ⟨a, ha_prop⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hmeas_ne (ae_restrict_of_ae hae')
  exact ⟨a, ha_prop.2.1.1, hpos_on a ha_prop.2.1, ha_prop.2.2⟩

end Papers.arxiv_2605_01873
