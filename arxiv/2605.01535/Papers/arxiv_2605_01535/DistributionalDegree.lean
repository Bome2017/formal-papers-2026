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

public import Papers.arxiv_2605_01535.PositiveJacobian

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Distributional Jacobian Positivity on Nonnegative `C¹_c` Test Functions

This module proves that if `f ∈ W^{1,p}_loc(Ω; E) ∩ L^∞_loc(Ω; E)` (`2 ≤ finrank ℝ E`,
`finrank ℝ E - 1 < p`) weakly preserves orientation on balls
(`IsWeaklyOrientationPreservingOnBalls`), then its distributional Jacobian pairing `⟨𝒥_f, φ⟩` is
nonnegative for every nonnegative `C¹` test function `φ` compactly supported in `Ω`.

## Main declarations

* `Papers.«arxiv-2605.01535».distributionalJacobian_nonneg_of_isWeaklyOrientationPreservingOnBalls`.

## Source correspondence

* `arXiv:2605.01535`:
  * Lines 323–326 (`\label{positive part}`, positivity of `𝒥_f` as a distribution):
    `distributionalJacobian_nonneg_of_isWeaklyOrientationPreservingOnBalls`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Sobolev TauCeti TopologicalSpace
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace MeasureTheory NNReal Pointwise
  RealInnerProductSpace Topology

namespace Papers.arxiv_2605_01535

section DistributionalJacobianNonneg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma radialCutoff_sub_eq (y : E) (r R : ℝ) (x : E) :
    radialCutoff 0 r R (x - y) = radialCutoff y r R x := by
  simp [radialCutoff_def]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma tsupport_convolution_subset_add {G G' G'' : Type*} [NormedAddCommGroup G]
    [MeasurableSpace G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [NormedAddCommGroup G''] [NormedSpace ℝ G''] (L : G' →L[ℝ] G'' →L[ℝ] G'')
    {μ : Measure G} {φ : G → G'} {ρ : G → G''}
    (hφ : HasCompactSupport φ) (hρ : HasCompactSupport ρ) :
    tsupport (φ ⋆[L, μ] ρ) ⊆ tsupport φ + tsupport ρ :=
  closure_minimal
    ((support_convolution_subset L).trans (add_subset_add subset_closure subset_closure))
    (hφ.isCompact.add hρ.isCompact).isClosed

private def mollifierRadius (δ : ℝ) (k : ℕ) : ℝ :=
  δ / (4 * ((k : ℝ) + 2))

private def mollifierNormConst (r : ℝ) : ℝ :=
  ∫ z : E, radialCutoff (0 : E) (r / 2) r z

private def mollifierKernel (r : ℝ) (z : E) : ℝ :=
  (mollifierNormConst (E := E) r)⁻¹ * radialCutoff (0 : E) (r / 2) r z

private lemma distributionalJacobian_conv_nonneg
    (hdim : 2 ≤ finrank ℝ E) {p : ℝ} (hp : (finrank ℝ E : ℝ) - 1 < p) {Ω : Opens E} {f : E → E}
    (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f)
    (hf_bdd : ∀ K ⊆ (Ω : Set E), IsCompact K → MemLp f ⊤ (volume.restrict K))
    (hwop : IsWeaklyOrientationPreservingOnBalls Ω f) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_nn : ∀ x : E, 0 ≤ φ x) (hφ_cpt : HasCompactSupport φ)
    {K₀ : Set E} (hK₀_cpt : IsCompact K₀) (hK₀_sub : K₀ ⊆ (Ω : Set E))
    (hpair_K₀ : MemLp (fun x ↦ (weakFDeriv Ω f x).adjugate (f x)) 1 (volume.restrict K₀))
    {R : ℝ} (hR_pos : 0 < R)
    (hball_K₀ : ∀ y ∈ tsupport φ, closedBall y R ⊆ K₀) :
    0 ≤ distributionalJacobian Ω f
      (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollifierKernel R) := by
  let c : ℝ := mollifierNormConst (E := E) R
  let ρ : E → ℝ := mollifierKernel R
  change 0 ≤ distributionalJacobian Ω f (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  let S : Set E := tsupport φ
  have hS_cpt : IsCompact S := hφ_cpt.isCompact
  have hc_pos : 0 < c := by
    have hball_pos : 0 < volume.real (ball (0 : E) (R / 2)) :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : E) (by linarith)).ne' measure_ball_lt_top.ne
    have hle : volume.real (ball (0 : E) (R / 2)) ≤ c := by
      have hint_rc : Integrable (radialCutoff (0 : E) (R / 2) R) :=
        (radialCutoff_contDiff (0 : E) (by linarith)
          (by linarith)).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_radialCutoff (0 : E) (by linarith))
      have h1 : ∫ _ in ball (0 : E) (R / 2), (1 : ℝ) ≤
          ∫ z : E, radialCutoff (0 : E) (R / 2) R z := by
        calc ∫ _ in ball (0 : E) (R / 2), (1 : ℝ)
            ≤ ∫ z in ball (0 : E) (R / 2), radialCutoff (0 : E) (R / 2) R z :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
                hint_rc.integrableOn measurableSet_ball fun z hz ↦ by
                  rw [radialCutoff_eq_one_of_mem_closedBall (by linarith)
                    (ball_subset_closedBall hz)]
          _ ≤ ∫ z : E, radialCutoff (0 : E) (R / 2) R z :=
              setIntegral_le_integral hint_rc (ae_of_all _ fun z ↦ radialCutoff_nonneg _ _ _ z)
      simpa [c, mollifierNormConst, measureReal_def] using h1
    linarith
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    contDiff_const.mul (radialCutoff_contDiff (0 : E) (by linarith) (by linarith))
  have hρ_supp : tsupport ρ ⊆ closedBall (0 : E) R :=
    (tsupport_mul_subset_right (f := fun _ : E ↦ c⁻¹)
      (g := radialCutoff (0 : E) (R / 2) R)).trans
      (tsupport_radialCutoff_subset (0 : E) (by linarith))
  have hρ_cpt : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R)
      (subset_closure.trans hρ_supp)
  let ψ : E → ℝ := φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ
  have hψ_supp : tsupport ψ ⊆ K₀ := by
    refine (tsupport_convolution_subset_add (ContinuousLinearMap.mul ℝ ℝ) hφ_cpt hρ_cpt).trans ?_
    rintro x ⟨y, hy, z, hz, rfl⟩
    apply hball_K₀ y hy
    have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hρ_supp hz
    simpa [mem_closedBall, dist_eq_norm] using hzR
  have hgrad_k : ∀ x : E, gradient ψ x =
      ∫ y in S, (c⁻¹ * φ y) • gradient (radialCutoff y (R / 2) R) x := fun x ↦ by
    have hfd := hρ_cpt.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      (hφ.continuous.locallyIntegrable (μ := volume)) (hρ_cd.of_le (by simp)) x
    have hgrad_pt : gradient ψ x =
        (InnerProductSpace.toDual ℝ E).symm ((φ ⋆[(ContinuousLinearMap.mul ℝ ℝ).precompR E,
          volume] fderiv ℝ ρ) x) := by
      dsimp only [gradient, ψ]
      rw [hfd.fderiv]
    have hcomm1 : (InnerProductSpace.toDual ℝ E).symm
        (∫ t : E, ((ContinuousLinearMap.mul ℝ ℝ).precompR E) (φ t) (fderiv ℝ ρ (x - t))) =
        ∫ t : E, (InnerProductSpace.toDual ℝ E).symm
          (((ContinuousLinearMap.mul ℝ ℝ).precompR E) (φ t) (fderiv ℝ ρ (x - t))) :=
      ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.integral_comp_comm _).symm
    rw [hgrad_pt, convolution_def, hcomm1,
      ← integral_indicator hS_cpt.isClosed.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      dsimp only
      have hcut_eq : (fun z ↦ ρ (z - y)) = fun z ↦ c⁻¹ * radialCutoff y (R / 2) R z := by
        funext z; dsimp [ρ, mollifierKernel]; rw [radialCutoff_sub_eq]
      have hfd_shift : fderiv ℝ (fun z ↦ ρ (z - y)) x = fderiv ℝ ρ (x - y) := by
        have h1 : HasFDerivAt (fun z ↦ z - y) (ContinuousLinearMap.id ℝ E) x :=
          (hasFDerivAt_id x).sub_const y
        have h2 :=
          ((hρ_cd.of_le (by simp)).differentiable one_ne_zero (x - y)).hasFDerivAt.comp x h1
        have h3 : fderiv ℝ (ρ ∘ fun z ↦ z - y) x = fderiv ℝ ρ (x - y) := by
          simpa using h2.fderiv
        exact h3
      have h1 : ((InnerProductSpace.toDual ℝ E).symm
          (((ContinuousLinearMap.mul ℝ ℝ).precompR E) (φ y) (fderiv ℝ ρ (x - y)))) =
          φ y • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ρ (x - y)) := by
        apply (InnerProductSpace.toDual ℝ E).injective
        ext w
        simp [ContinuousLinearMap.precompR_apply]
      rw [h1, ← hfd_shift]
      have h2 : (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z ↦ ρ (z - y)) x) =
          c⁻¹ • gradient (radialCutoff y (R / 2) R) x := by
        have hcd_y := radialCutoff_contDiff y (half_pos hR_pos) (half_lt_self hR_pos)
        have hfd_smul : fderiv ℝ (fun z ↦ c⁻¹ * radialCutoff y (R / 2) R z) x =
            c⁻¹ • fderiv ℝ (radialCutoff y (R / 2) R) x := by
          have h1' :=
            ((hcd_y.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) x).hasFDerivAt).const_smul c⁻¹
          have h2' : fderiv ℝ (c⁻¹ • radialCutoff y (R / 2) R) x =
              c⁻¹ • fderiv ℝ (radialCutoff y (R / 2) R) x := by
            simpa using h1'.fderiv
          exact h2'
        rw [hcut_eq, hfd_smul, map_smul]; simp only [gradient]
      rw [h2, smul_smul, mul_comm]
    · rw [indicator_of_notMem hy]
      have hφy0 : φ y = 0 := notMem_tsupport_iff_eventuallyEq.1 hy |>.eq_of_nhds
      simp [hφy0]
  have hdj_K₀ : distributionalJacobian Ω f ψ = -(1 / (finrank ℝ E : ℝ)) *
      ∫ x in K₀, ⟪(weakFDeriv Ω f x).adjugate (f x), gradient ψ x⟫_ℝ := by
    rw [distributionalJacobian_def]; congr 1
    rw [← integral_indicator Ω.isOpen.measurableSet,
      ← integral_indicator hK₀_cpt.isClosed.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ K₀
    · simp [indicator_of_mem hx, indicator_of_mem (hK₀_sub hx)]
    · have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun ht ↦ hx (hψ_supp ht)
      simp [indicator_of_notMem hx, hev.fderiv_eq]
  have hdj_y : ∀ y ∈ S, distributionalJacobian Ω f (radialCutoff y (R / 2) R) =
      -(1 / (finrank ℝ E : ℝ)) * ∫ x in K₀,
        ⟪(weakFDeriv Ω f x).adjugate (f x), gradient (radialCutoff y (R / 2) R) x⟫_ℝ :=
    fun y hy ↦ by
      rw [distributionalJacobian_def]; congr 1
      rw [← integral_indicator Ω.isOpen.measurableSet,
        ← integral_indicator hK₀_cpt.isClosed.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ K₀
      · simp [indicator_of_mem hx, indicator_of_mem (hK₀_sub hx)]
      · have hx_not_ball : x ∉ closedBall y R := fun hmem ↦ hx (hball_K₀ y hy hmem)
        have hev : radialCutoff y (R / 2) R =ᶠ[𝓝 x] 0 :=
          notMem_tsupport_iff_eventuallyEq.1 fun ht ↦
            hx_not_ball (tsupport_radialCutoff_subset y (by linarith) ht)
        simp [indicator_of_notMem hx, hev.fderiv_eq]
  have hnn_y : ∀ y ∈ S, 0 ≤ (c⁻¹ * φ y) *
      distributionalJacobian Ω f (radialCutoff y (R / 2) R) := fun y hy ↦
    mul_nonneg (mul_nonneg (inv_nonneg.2 hc_pos.le) (hφ_nn y))
      (distributionalJacobian_radialCutoff_nonneg hdim hp hf hf_bdd hwop
        (by linarith) (by linarith) ((hball_K₀ y hy).trans hK₀_sub))
  let F : E × E → ℝ := fun p ↦ (c⁻¹ * φ p.2) *
    ⟪(weakFDeriv Ω f p.1).adjugate (f p.1), gradient (radialCutoff p.2 (R / 2) R) p.1⟫_ℝ
  have : IsFiniteMeasure (volume.restrict K₀) := ⟨by simpa using hK₀_cpt.measure_lt_top⟩
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS_cpt.measure_lt_top⟩
  obtain ⟨Mφ, hMφ⟩ := hS_cpt.exists_bound_of_continuousOn hφ.continuous.norm.continuousOn
  have hgrad_cont : Continuous (fun p : E × E ↦ gradient (radialCutoff p.2 (R / 2) R) p.1) := by
    have hsub_eq : (fun p : E × E ↦ gradient (radialCutoff p.2 (R / 2) R) p.1) =
        fun p : E × E ↦ gradient (radialCutoff (0 : E) (R / 2) R) (p.1 - p.2) := by
      funext p
      have h1 : radialCutoff p.2 (R / 2) R =
          fun x ↦ radialCutoff (0 : E) (R / 2) R (x - p.2) :=
        funext fun x ↦ (radialCutoff_sub_eq p.2 (R / 2) R x).symm
      have hfd : fderiv ℝ (radialCutoff p.2 (R / 2) R) p.1 =
          fderiv ℝ (radialCutoff (0 : E) (R / 2) R) (p.1 - p.2) := by
        rw [h1]
        have h2 := (((radialCutoff_contDiff (0 : E) (r := R / 2) (R := R) (by linarith)
          (by linarith)).differentiable
          (by simp : (∞ : WithTop ℕ∞) ≠ 0) (p.1 - p.2)).hasFDerivAt).comp p.1
          ((hasFDerivAt_id p.1).sub_const p.2)
        have h3 : fderiv ℝ (radialCutoff (0 : E) (R / 2) R ∘ fun x ↦ x - p.2) p.1 =
            fderiv ℝ (radialCutoff (0 : E) (R / 2) R) (p.1 - p.2) := by
          simpa using h2.fderiv
        exact h3
      simp only [gradient, hfd]
    rw [hsub_eq]
    exact ((radialCutoff_contDiff (0 : E) (r := R / 2) (R := R) (by linarith)
      (by linarith)).continuous_gradient (by simp)).comp (continuous_fst.sub continuous_snd)
  obtain ⟨Mg, hMg⟩ := (hK₀_cpt.prod hS_cpt).exists_bound_of_continuousOn
    hgrad_cont.norm.continuousOn
  let B₀ : ℝ := (c⁻¹ * max Mφ 0) * max Mg 0
  have hF_int : Integrable F ((volume.restrict K₀).prod (volume.restrict S)) := by
    have hdom : Integrable (fun p : E × E ↦ B₀ * ‖(weakFDeriv Ω f p.1).adjugate (f p.1)‖)
        ((volume.restrict K₀).prod (volume.restrict S)) :=
      Integrable.const_mul ((hpair_K₀.integrable le_rfl).norm.comp_fst (volume.restrict S)) B₀
    have hF_meas : AEStronglyMeasurable F ((volume.restrict K₀).prod (volume.restrict S)) := by
      have hsc_c : Continuous (fun p : E × E ↦ c⁻¹ * φ p.2) :=
        continuous_const.mul (hφ.continuous.comp continuous_snd)
      exact hsc_c.aestronglyMeasurable.mul (continuous_inner.comp_aestronglyMeasurable
        (hpair_K₀.aestronglyMeasurable.comp_fst.prodMk hgrad_cont.aestronglyMeasurable))
    refine hdom.mono' hF_meas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hK₀_cpt.isClosed.measurableSet.prod
      hS_cpt.isClosed.measurableSet)] with p hp
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (inv_nonneg.2 hc_pos.le) (hφ_nn p.2))]
    have hφ_le : c⁻¹ * φ p.2 ≤ c⁻¹ * max Mφ 0 :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((show ‖φ p.2‖ ≤ Mφ by
        simpa only [norm_norm] using hMφ p.2 hp.2).trans (le_max_left Mφ 0)))
        (inv_nonneg.2 hc_pos.le)
    have hg_le : ‖gradient (radialCutoff p.2 (R / 2) R) p.1‖ ≤ max Mg 0 :=
      (show ‖gradient (radialCutoff p.2 (R / 2) R) p.1‖ ≤ Mg by
        simpa only [norm_norm] using hMg p hp).trans (le_max_left Mg 0)
    calc (c⁻¹ * φ p.2) *
            |⟪(weakFDeriv Ω f p.1).adjugate (f p.1),
              gradient (radialCutoff p.2 (R / 2) R) p.1⟫_ℝ|
        ≤ (c⁻¹ * max Mφ 0) * (‖(weakFDeriv Ω f p.1).adjugate (f p.1)‖ * max Mg 0) :=
          mul_le_mul hφ_le ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left hg_le (norm_nonneg _))) (abs_nonneg _) (by positivity)
      _ = B₀ * ‖(weakFDeriv Ω f p.1).adjugate (f p.1)‖ := by dsimp [B₀]; ring
  have hinner_swap : ∫ x in K₀, ⟪(weakFDeriv Ω f x).adjugate (f x), gradient ψ x⟫_ℝ =
      ∫ y in S, (c⁻¹ * φ y) * ∫ x in K₀,
        ⟪(weakFDeriv Ω f x).adjugate (f x), gradient (radialCutoff y (R / 2) R) x⟫_ℝ := by
    have hpt : ∀ x ∈ K₀, ⟪(weakFDeriv Ω f x).adjugate (f x), gradient ψ x⟫_ℝ =
        ∫ y in S, F (x, y) := fun x _ ↦ by
      rw [hgrad_k x]
      have hint_x : IntegrableOn
          (fun y ↦ (c⁻¹ * φ y) • gradient (radialCutoff y (R / 2) R) x) S :=
        ((continuous_const.mul hφ.continuous).smul
          (hgrad_cont.comp
            (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact
          hS_cpt
      rw [← innerSL_apply_apply ℝ,
        ← ((innerSL ℝ ((weakFDeriv Ω f x).adjugate (f x))).integral_comp_comm hint_x)]
      refine setIntegral_congr_fun hS_cpt.isClosed.measurableSet fun y _ ↦ ?_
      simp [F, innerSL_apply_apply, mul_assoc]
    rw [setIntegral_congr_fun hK₀_cpt.isClosed.measurableSet hpt,
      MeasureTheory.integral_integral_swap hF_int]
    refine setIntegral_congr_fun hS_cpt.isClosed.measurableSet fun y _ ↦ ?_
    dsimp only [F]; rw [integral_const_mul]
  rw [hdj_K₀, hinner_swap, ← integral_const_mul]
  have hrewrite : ∫ y in S, (c⁻¹ * φ y) *
        distributionalJacobian Ω f (radialCutoff y (R / 2) R) =
      ∫ y in S, -(1 / (finrank ℝ E : ℝ)) * ((c⁻¹ * φ y) * ∫ x in K₀,
        ⟪(weakFDeriv Ω f x).adjugate (f x), gradient (radialCutoff y (R / 2) R) x⟫_ℝ) :=
    setIntegral_congr_fun hS_cpt.isClosed.measurableSet fun y hy ↦ by
      rw [hdj_y y hy]; ring
  rw [← hrewrite]
  exact setIntegral_nonneg_of_ae_restrict
    ((ae_restrict_mem hS_cpt.isClosed.measurableSet).mono hnn_y)

private lemma tendsto_distributionalJacobian_conv
    (hdim : 0 < finrank ℝ E)
    {Ω : Opens E} {f : E → E} {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_cpt : HasCompactSupport φ)
    {δ : ℝ} (hδ : 0 < δ)
    {K₀ : Set E} (hK₀_def : K₀ = cthickening (δ / 2) (tsupport φ))
    (hK₀_cpt : IsCompact K₀) (hK₀_sub : K₀ ⊆ (Ω : Set E))
    (hpair_K₀ : MemLp (fun x ↦ (weakFDeriv Ω f x).adjugate (f x)) 1 (volume.restrict K₀)) :
    Tendsto (fun k ↦ distributionalJacobian Ω f
        (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollifierKernel (mollifierRadius δ k)))
      atTop (𝓝 (distributionalJacobian Ω f φ)) := by
  let R : ℕ → ℝ := mollifierRadius δ
  let c : ℕ → ℝ := fun k ↦ mollifierNormConst (E := E) (R k)
  let ρ : ℕ → E → ℝ := fun k ↦ mollifierKernel (R k)
  change Tendsto (fun k ↦ distributionalJacobian Ω f
    (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ k)) atTop (𝓝 (distributionalJacobian Ω f φ))
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  have : IsFiniteMeasure (volume.restrict K₀) := ⟨by simpa using hK₀_cpt.measure_lt_top⟩
  let S : Set E := tsupport φ
  have hS_cpt : IsCompact S := hφ_cpt.isCompact
  let K₁ : Set E := cthickening δ S
  have hK₁_cpt : IsCompact K₁ := hS_cpt.cthickening
  have hR_pos : ∀ k, 0 < R k := fun k ↦ by dsimp [R, mollifierRadius]; positivity
  have hR_lt : ∀ k, R k < δ / 2 := fun k ↦ by
    dsimp [R, mollifierRadius]; rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by
    have hball_pos : 0 < volume.real (ball (0 : E) (R k / 2)) :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : E) (by linarith [hR_pos k])).ne'
        measure_ball_lt_top.ne
    have hle : volume.real (ball (0 : E) (R k / 2)) ≤ c k := by
      have hint_rc : Integrable (radialCutoff (0 : E) (R k / 2) (R k)) :=
        (radialCutoff_contDiff (0 : E) (r := R k / 2) (R := R k) (by linarith [hR_pos k])
          (by linarith [hR_pos k])).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_radialCutoff (0 : E) (by linarith [hR_pos k]))
      have h1 : ∫ _ in ball (0 : E) (R k / 2), (1 : ℝ) ≤
          ∫ z : E, radialCutoff (0 : E) (R k / 2) (R k) z := by
        calc ∫ _ in ball (0 : E) (R k / 2), (1 : ℝ)
            ≤ ∫ z in ball (0 : E) (R k / 2), radialCutoff (0 : E) (R k / 2) (R k) z :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
                hint_rc.integrableOn measurableSet_ball fun z hz ↦ by
                  rw [radialCutoff_eq_one_of_mem_closedBall (by linarith [hR_pos k])
                    (ball_subset_closedBall hz)]
          _ ≤ ∫ z : E, radialCutoff (0 : E) (R k / 2) (R k) z :=
              setIntegral_le_integral hint_rc (ae_of_all _ fun z ↦ radialCutoff_nonneg _ _ _ z)
      simpa [c, mollifierNormConst, measureReal_def] using h1
    linarith
  have hρ_cd : ∀ k, ContDiff ℝ ∞ (ρ k) := fun k ↦
    contDiff_const.mul
      (radialCutoff_contDiff (0 : E) (by linarith [hR_pos k]) (by linarith [hR_pos k]))
  have hρ_nn : ∀ k z, 0 ≤ ρ k z := fun k z ↦
    mul_nonneg (inv_nonneg.2 (hc_pos k).le) (radialCutoff_nonneg _ _ _ _)
  have hρ_supp : ∀ k, tsupport (ρ k) ⊆ closedBall (0 : E) (R k) := fun k ↦
    (tsupport_mul_subset_right (f := fun _ : E ↦ (c k)⁻¹)
      (g := radialCutoff (0 : E) (R k / 2) (R k))).trans
      (tsupport_radialCutoff_subset (0 : E) (by linarith [hR_pos k]))
  have hρ_cpt : ∀ k, HasCompactSupport (ρ k) := fun k ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (R k))
      (subset_closure.trans (hρ_supp k))
  have hρ_int1 : ∀ k, ∫ z : E, ρ k z = 1 := fun k ↦ by
    dsimp [ρ, mollifierKernel]; rw [integral_const_mul]; exact inv_mul_cancel₀ (hc_pos k).ne'
  let φk : ℕ → E → ℝ := fun k ↦ φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ k
  have hφk_supp : ∀ k, tsupport (φk k) ⊆ K₀ := fun k ↦ by
    refine (tsupport_convolution_subset_add (ContinuousLinearMap.mul ℝ ℝ)
      hφ_cpt (hρ_cpt k)).trans ?_
    rintro x ⟨y, hy, z, hz, rfl⟩
    rw [hK₀_def]
    have hzR : ‖z‖ ≤ R k := by simpa [mem_closedBall, dist_eq_norm] using hρ_supp k hz
    refine mem_cthickening_of_dist_le (y + z) y (δ / 2) (tsupport φ) hy ?_
    simpa [dist_eq_norm] using hzR.trans (hR_lt k).le
  have hunif : UniformContinuousOn (gradient φ) K₁ :=
    hK₁_cpt.uniformContinuousOn_of_continuous (hφ.continuous_gradient one_ne_zero).continuousOn
  have hgrad_unif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x ∈ K₀,
      ‖gradient (φk k) x - gradient φ x‖ ≤ ε := fun ε hε ↦ by
    obtain ⟨ηu, hηu_pos, hηu⟩ := Metric.uniformContinuousOn_iff.1 hunif ε hε
    have hR_lim : Tendsto R atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 4 * ((k : ℝ) + 2)) atTop atTop :=
        Tendsto.const_mul_atTop zero_lt_four
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      exact (tendsto_const_nhds.div_atTop h1 :
        Tendsto (fun k : ℕ ↦ δ / (4 * ((k : ℝ) + 2))) atTop (𝓝 0))
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hR_lim.eventually (gt_mem_nhds (lt_min hηu_pos (half_pos hδ))))
    refine ⟨N, fun k hk x hx ↦ ?_⟩
    have hRk_lt := hN k hk
    have hfd_left := (hφ_cpt.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hφ
      ((hρ_cd k).continuous.locallyIntegrable (μ := volume)) x).fderiv
    have hgrad_left : gradient (φk k) x = ∫ z : E, ρ k z • gradient φ (x - z) := by
      have hcomm2 : (InnerProductSpace.toDual ℝ E).symm
          (∫ t : E, ((ContinuousLinearMap.mul ℝ ℝ).precompL E) (fderiv ℝ φ t) (ρ k (x - t))) =
          ∫ t : E, (InnerProductSpace.toDual ℝ E).symm
            (((ContinuousLinearMap.mul ℝ ℝ).precompL E) (fderiv ℝ φ t) (ρ k (x - t))) :=
        ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.integral_comp_comm _).symm
      have hmp : ∫ z : E, (ρ k z • gradient φ (x - z)) =
          ∫ t : E, (ρ k (x - t) • gradient φ (x - (x - t))) := by
        calc ∫ z : E, (ρ k z • gradient φ (x - z))
            = ∫ z : E, (ρ k z • gradient φ (x - z)) ∂(volume.map (fun t ↦ x - t)) := by
                rw [(volume.measurePreserving_sub_left x).map_eq]
          _ = ∫ t : E, (ρ k (x - t) • gradient φ (x - (x - t))) :=
                (MeasurableEquiv.subLeft x).measurableEmbedding.integral_map _
      rw [show gradient (φk k) x = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (φk k) x) from rfl,
        hfd_left, convolution_def, hcomm2, hmp]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [sub_sub_cancel]
      apply (InnerProductSpace.toDual ℝ E).injective
      ext w
      simp [ContinuousLinearMap.precompL_apply, gradient, mul_comm]
    have hgrad_sub : gradient (φk k) x - gradient φ x =
        ∫ z : E, ρ k z • (gradient φ (x - z) - gradient φ x) := by
      have hint1 : Integrable (fun z ↦ ρ k z • gradient φ (x - z)) :=
        ((hρ_cd k).continuous.smul ((hφ.continuous_gradient one_ne_zero).comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (hρ_cpt k).smul_right
      have hint2 : Integrable (fun z ↦ ρ k z • gradient φ x) :=
        ((hρ_cd k).continuous.integrable_of_hasCompactSupport (hρ_cpt k)).smul_const _
      have hconst : ∫ z : E, ρ k z • gradient φ x = gradient φ x := by
        rw [integral_smul_const, hρ_int1 k, one_smul]
      calc gradient (φk k) x - gradient φ x
          = (∫ z : E, ρ k z • gradient φ (x - z)) - ∫ z : E, ρ k z • gradient φ x := by
              rw [hgrad_left, hconst]
        _ = ∫ z : E, (ρ k z • gradient φ (x - z) - ρ k z • gradient φ x) :=
              (integral_sub hint1 hint2).symm
        _ = ∫ z : E, ρ k z • (gradient φ (x - z) - gradient φ x) :=
              integral_congr_ae (ae_of_all _ fun z ↦ (smul_sub _ _ _).symm)
    rw [hgrad_sub]
    have hint_bd : Integrable (fun z : E ↦ ρ k z * ε) :=
      ((hρ_cd k).continuous.integrable_of_hasCompactSupport (hρ_cpt k)).mul_const ε
    calc ‖∫ z : E, ρ k z • (gradient φ (x - z) - gradient φ x)‖
        ≤ ∫ z : E, ρ k z * ε := norm_integral_le_of_norm_le hint_bd (ae_of_all _ fun z ↦ ?_)
      _ = ε := by rw [integral_mul_const, hρ_int1 k, one_mul]
    rw [norm_smul, Real.norm_of_nonneg (hρ_nn k z)]
    by_cases hz : z ∈ closedBall (0 : E) (R k)
    · have hzR : ‖z‖ ≤ R k := by simpa [mem_closedBall, dist_eq_norm] using hz
      have hxK₁ : x ∈ K₁ := by rw [hK₀_def] at hx; exact cthickening_mono (by linarith) S hx
      have hxzK₁ : x - z ∈ K₁ := by
        rw [hK₀_def, mem_cthickening_iff] at hx
        rw [mem_cthickening_iff]
        calc infEDist (x - z) S ≤ edist (x - z) x + infEDist x S :=
              infEDist_le_edist_add_infEDist
          _ = ENNReal.ofReal ‖z‖ + infEDist x S := by simp [edist_dist]
          _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
              add_le_add (ENNReal.ofReal_le_ofReal (hzR.trans (hR_lt k).le)) hx
          _ = ENNReal.ofReal δ := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      have hdist : dist (x - z) x < ηu := by
        simpa [dist_eq_norm] using hzR.trans_lt (hRk_lt.trans_le (min_le_left _ _))
      have hdiff_le : ‖gradient φ (x - z) - gradient φ x‖ ≤ ε :=
        (dist_eq_norm _ _).symm.trans_le (hηu (x - z) hxzK₁ x hxK₁ hdist).le
      exact mul_le_mul_of_nonneg_left hdiff_le (hρ_nn k z)
    · have hρ0 : ρ k z = 0 := notMem_tsupport_iff_eventuallyEq.1
        (fun ht ↦ hz (hρ_supp k ht)) |>.eq_of_nhds
      simp [hρ0]
  have hdj_φ : distributionalJacobian Ω f φ = -(1 / (finrank ℝ E : ℝ)) *
      ∫ x in K₀, ⟪(weakFDeriv Ω f x).adjugate (f x), gradient φ x⟫_ℝ := by
    rw [distributionalJacobian_def]; congr 1
    rw [← integral_indicator Ω.isOpen.measurableSet,
      ← integral_indicator hK₀_cpt.isClosed.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ K₀
    · simp [indicator_of_mem hx, indicator_of_mem (hK₀_sub hx)]
    · have hxS : x ∉ S := fun hxs ↦ hx (by rw [hK₀_def]; exact self_subset_cthickening S hxs)
      have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hxS
      simp [indicator_of_notMem hx, hev.fderiv_eq]
  have hdj_φk : ∀ k, distributionalJacobian Ω f (φk k) = -(1 / (finrank ℝ E : ℝ)) *
      ∫ x in K₀, ⟪(weakFDeriv Ω f x).adjugate (f x), gradient (φk k) x⟫_ℝ := fun k ↦ by
    rw [distributionalJacobian_def]; congr 1
    rw [← integral_indicator Ω.isOpen.measurableSet,
      ← integral_indicator hK₀_cpt.isClosed.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ K₀
    · simp [indicator_of_mem hx, indicator_of_mem (hK₀_sub hx)]
    · have hev : φk k =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun ht ↦ hx (hφk_supp k ht)
      simp [indicator_of_notMem hx, hev.fderiv_eq]
  change Tendsto (fun k ↦ distributionalJacobian Ω f (φk k)) atTop
    (𝓝 (distributionalJacobian Ω f φ))
  simp_rw [hdj_φk]
  rw [hdj_φ]
  refine tendsto_const_nhds.mul ?_
  rw [Metric.tendsto_atTop]
  intro ηe hηe
  let M : ℝ := ∫ x in K₀, ‖(weakFDeriv Ω f x).adjugate (f x)‖
  have hM : 0 ≤ M := setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
  let ε : ℝ := ηe / (M + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := hgrad_unif ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨Mφg, hMφg⟩ := hK₀_cpt.exists_bound_of_continuousOn
    (hφ.continuous_gradient one_ne_zero).norm.continuousOn
  have hint1 : IntegrableOn
      (fun x ↦ ⟪(weakFDeriv Ω f x).adjugate (f x), gradient (φk k) x⟫_ℝ) K₀ := by
    let B : ℝ := max Mφg 0 + ε
    have hφk_cd : ContDiff ℝ 1 (φk k) :=
      (hρ_cpt k).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
        hφ.continuous.locallyIntegrable ((hρ_cd k).of_le (by simp))
    refine ((hpair_K₀.integrable le_rfl).norm.const_mul B).mono'
      (continuous_inner.comp_aestronglyMeasurable
        (hpair_K₀.aestronglyMeasurable.prodMk
          ((hφk_cd.continuous_gradient one_ne_zero).aestronglyMeasurable.mono_measure
            Measure.restrict_le_self))) ?_
    filter_upwards [ae_restrict_mem hK₀_cpt.isClosed.measurableSet] with x hx
    rw [Real.norm_eq_abs, mul_comm B]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h1 : ‖gradient φ x‖ ≤ max Mφg 0 :=
      (show ‖gradient φ x‖ ≤ Mφg by simpa only [norm_norm] using hMφg x hx).trans
        (le_max_left Mφg 0)
    have h2 : ‖gradient (φk k) x‖ ≤ ‖gradient φ x‖ + ε := by
      calc ‖gradient (φk k) x‖ ≤ ‖gradient φ x‖ + ‖gradient (φk k) x - gradient φ x‖ :=
            norm_le_insert' _ _
        _ ≤ ‖gradient φ x‖ + ε := add_le_add_right (hN k hk x hx) _
    linarith
  have hint2 : IntegrableOn
      (fun x ↦ ⟪(weakFDeriv Ω f x).adjugate (f x), gradient φ x⟫_ℝ) K₀ := by
    refine ((hpair_K₀.integrable le_rfl).norm.const_mul (max Mφg 0)).mono'
      (continuous_inner.comp_aestronglyMeasurable
        (hpair_K₀.aestronglyMeasurable.prodMk
          ((hφ.continuous_gradient one_ne_zero).aestronglyMeasurable.mono_measure
            Measure.restrict_le_self))) ?_
    filter_upwards [ae_restrict_mem hK₀_cpt.isClosed.measurableSet] with x hx
    rw [Real.norm_eq_abs, mul_comm (max Mφg 0)]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((show ‖gradient φ x‖ ≤ Mφg by simpa only [norm_norm] using hMφg x hx).trans
        (le_max_left Mφg 0)) (norm_nonneg _))
  rw [Real.dist_eq, ← integral_sub hint1 hint2]
  calc ‖∫ x in K₀, (⟪(weakFDeriv Ω f x).adjugate (f x), gradient (φk k) x⟫_ℝ -
          ⟪(weakFDeriv Ω f x).adjugate (f x), gradient φ x⟫_ℝ)‖
      ≤ ∫ x in K₀, ‖(weakFDeriv Ω f x).adjugate (f x)‖ * ε := by
        refine norm_integral_le_of_norm_le ((hpair_K₀.integrable le_rfl).norm.mul_const ε) ?_
        filter_upwards [ae_restrict_mem hK₀_cpt.isClosed.measurableSet] with x hx
        rw [← inner_sub_right, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hN k hk x hx) (norm_nonneg _))
    _ = M * ε := by rw [integral_mul_const]
    _ < (M + 1) * ε := mul_lt_mul_of_pos_right (by linarith) hε
    _ = ηe := mul_div_cancel₀ ηe (by positivity)

private lemma memLp_one_adjugate_apply_of_isCompact (hdim : 2 ≤ finrank ℝ E) {p : ℝ}
    (hp : (finrank ℝ E : ℝ) - 1 < p) {Ω : Opens E} {f : E → E}
    (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f)
    (hf_bdd : ∀ K ⊆ (Ω : Set E), IsCompact K → MemLp f ⊤ (volume.restrict K))
    {K₀ : Set E} (hK₀_cpt : IsCompact K₀) (hK₀_sub : K₀ ⊆ (Ω : Set E)) :
    MemLp (fun x ↦ (weakFDeriv Ω f x).adjugate (f x)) 1 (volume.restrict K₀) := by
  have hf_Lp : MemLp f (ENNReal.ofReal p) (volume.restrict K₀) :=
    memW1pLoc_memLp_on_compact hf hK₀_sub hK₀_cpt
  have hadj_f := (memW1pLoc_adjugate_weakFDeriv_memLpLoc hf (by
    rw [← ENNReal.ofReal_natCast, Nat.cast_sub (by omega : 1 ≤ finrank ℝ E), Nat.cast_one]
    exact ENNReal.ofReal_le_ofReal hp.le) hK₀_sub hK₀_cpt).2
  let C₀ : ℝ := (eLpNormEssSup f (volume.restrict K₀)).toReal
  have hfC₀ : ∀ᵐ x ∂volume.restrict K₀, ‖f x‖ ≤ C₀ :=
    ae_le_eLpNormEssSup.mono fun x hx ↦
      ENNReal.toReal_mono
        (eLpNormEssSup_le_eLpNorm_top.trans_lt (hf_bdd K₀ hK₀_sub hK₀_cpt).eLpNorm_lt_top).ne hx
  refine (hadj_f.norm.const_mul C₀).mono'
    ((ContinuousLinearMap.apply ℝ E
      (E' := E)).isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      (hf_Lp.aestronglyMeasurable.prodMk hadj_f.aestronglyMeasurable)) ?_
  filter_upwards [hfC₀] with x hx
  rw [mul_comm C₀]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

private lemma distributionalJacobian_nonneg_of_cthickening
    (hdim : 2 ≤ finrank ℝ E) {p : ℝ} (hp : (finrank ℝ E : ℝ) - 1 < p) {Ω : Opens E} {f : E → E}
    (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f)
    (hf_bdd : ∀ K ⊆ (Ω : Set E), IsCompact K → MemLp f ⊤ (volume.restrict K))
    (hwop : IsWeaklyOrientationPreservingOnBalls Ω f) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_nn : ∀ x : E, 0 ≤ φ x) (hφ_cpt : HasCompactSupport φ)
    {δ : ℝ} (hδ : 0 < δ)
    {K₀ : Set E} (hK₀_def : K₀ = cthickening (δ / 2) (tsupport φ))
    (hK₀_cpt : IsCompact K₀) (hK₀_sub : K₀ ⊆ (Ω : Set E))
    (hpair_K₀ : MemLp (fun x ↦ (weakFDeriv Ω f x).adjugate (f x)) 1 (volume.restrict K₀)) :
    0 ≤ distributionalJacobian Ω f φ := by
  have hpos_k : ∀ k, 0 ≤ distributionalJacobian Ω f
      (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollifierKernel (mollifierRadius δ k)) :=
    fun k ↦ distributionalJacobian_conv_nonneg hdim hp hf hf_bdd hwop hφ hφ_nn hφ_cpt
      hK₀_cpt hK₀_sub hpair_K₀ (by dsimp [mollifierRadius]; positivity) fun y hy x hx ↦ by
        rw [hK₀_def]
        have hxy : dist x y ≤ mollifierRadius δ k := by simpa [mem_closedBall] using hx
        have hRk : mollifierRadius δ k ≤ δ / 2 := by
          dsimp [mollifierRadius]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith
        exact mem_cthickening_of_dist_le x y (δ / 2) (tsupport φ) hy (hxy.trans hRk)
  exact ge_of_tendsto'
    (tendsto_distributionalJacobian_conv (by omega) hφ hφ_cpt hδ hK₀_def hK₀_cpt hK₀_sub hpair_K₀)
    hpos_k

/-- **Positivity of the distributional Jacobian on `C¹_c(Ω)`:** if `2 ≤ finrank ℝ E`,
`finrank ℝ E - 1 < p`, and `f ∈ W^{1,p}_loc(Ω; E) ∩ L^∞_loc(Ω; E)` weakly preserves orientation on
balls, then `⟨𝒥_f, φ⟩ ≥ 0` for every nonnegative `C¹` function `φ` compactly supported in `Ω`. -/
theorem distributionalJacobian_nonneg_of_isWeaklyOrientationPreservingOnBalls
    (hdim : 2 ≤ finrank ℝ E) {p : ℝ} (hp : (finrank ℝ E : ℝ) - 1 < p) {Ω : Opens E} {f : E → E}
    (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f)
    (hf_bdd : ∀ K ⊆ (Ω : Set E), IsCompact K → MemLp f ⊤ (volume.restrict K))
    (hwop : IsWeaklyOrientationPreservingOnBalls Ω f) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_nn : ∀ x : E, 0 ≤ φ x) (hφ_cpt : HasCompactSupport φ)
    (hφ_supp : tsupport φ ⊆ (Ω : Set E)) :
    0 ≤ distributionalJacobian Ω f φ := by
  obtain ⟨δ, hδ, hthick⟩ := hφ_cpt.isCompact.exists_thickening_subset_open Ω.isOpen hφ_supp
  have hS_cpt : IsCompact (tsupport φ) := hφ_cpt.isCompact
  have hK₀_cpt : IsCompact (cthickening (δ / 2) (tsupport φ)) := hS_cpt.cthickening
  have hK₀_sub : cthickening (δ / 2) (tsupport φ) ⊆ (Ω : Set E) :=
    (cthickening_subset_thickening' hδ (by linarith) _).trans hthick
  exact distributionalJacobian_nonneg_of_cthickening hdim hp hf hf_bdd hwop hφ hφ_nn hφ_cpt
    hδ rfl hK₀_cpt hK₀_sub
    (memLp_one_adjugate_apply_of_isCompact hdim hp hf hf_bdd hK₀_cpt hK₀_sub)

end DistributionalJacobianNonneg

end Papers.arxiv_2605_01535
