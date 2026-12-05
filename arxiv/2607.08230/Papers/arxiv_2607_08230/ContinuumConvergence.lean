module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent P. Grande, Marina Meila, "Selecting
   Interpretable Circular Coordinates from Data", arXiv:2607.08230v1,
   https://arxiv.org/abs/2607.08230. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08230.ContinuousHodge
public import Papers.arxiv_2607_08230.NormalTaylor
public import Papers.arxiv_2607_08230.SamplingError

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Continuum Convergence and Density Normalization

This module formalizes the continuum asymptotic analysis of the density-corrected $1$-cochain
inner product on a smooth compact boundaryless Riemannian manifold $(\mathcal{M}, g)$:

* **Part 1 (Bandwidth kernel & Lemma A.2)**: `bandwidthKernel`, measurability/bounds, and
  `shortRange_kernel_localization`.
* **Part 2 (Corollary A.3)**: `continuum_pairwise_uniform_expansion` and
  `continuum_pairwise_formula_uniform`.
* **Part 3 (Lemma A.4)**: `densityMeasure`, `kernelDensity`, `kernel_mass_expansion`,
  `exists_bounds_kernelDensity`, and `density_ratio_expansion`.
* **Part 4 (Corollary A.5 & Proposition A.6)**: `continuumInnerFunctional`,
  `deterministic_bias_bound`, `deterministic_bias`, and
  `density_corrected_continuum_pairwise_formula`.
* **Part 5 (Appendix B)**: `generalizedExponentFunctional`,
  `generalizedExponentFunctional_asymptotic`, and `generalizedExponent_unique_one`.

## Source correspondence

Formalized from `arXiv:2607.08230v1`, `circular-convergence.tex` (lines 58–292, 330–377) and
`appendix.tex` (lines 3–32).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_08230

open Bundle Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

/-! ### 1. Bandwidth Kernel -/

section BandwidthKernel

variable {M : Type*} [PseudoMetricSpace M]

/-- The bandwidth-$h$ radial kernel `K_h(x, y) = h⁻ᵈ κ(dist x y / h)` (`circular-convergence.tex`,
eq. (66)). -/
noncomputable def bandwidthKernel (d : ℕ) (κ : ℝ → ℝ) (h : ℝ) (x y : M) : ℝ :=
  (h ^ d)⁻¹ * κ (dist x y / h)

theorem bandwidthKernel_def (d : ℕ) (κ : ℝ → ℝ) (h : ℝ) :
    bandwidthKernel (M := M) d κ h = fun x y ↦ (h ^ d)⁻¹ * κ (dist x y / h) := by rfl

@[simp]
theorem bandwidthKernel_apply (d : ℕ) (κ : ℝ → ℝ) (h : ℝ) (x y : M) :
    bandwidthKernel d κ h x y = (h ^ d)⁻¹ * κ (dist x y / h) := by rfl

theorem bandwidthKernel_symm (d : ℕ) (κ : ℝ → ℝ) (h : ℝ) (x y : M) :
    bandwidthKernel d κ h y x = bandwidthKernel d κ h x y := by
  simp [bandwidthKernel_apply, dist_comm]

theorem bandwidthKernel_nonneg (d : ℕ) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ) {h : ℝ} (hh : 0 < h)
    (x y : M) : 0 ≤ bandwidthKernel d κ h x y :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hh.le d)) (hκ.nonneg (div_nonneg dist_nonneg hh.le))

theorem bandwidthKernel_le_of_bound (d : ℕ) {κ : ℝ → ℝ} {B : ℝ}
    (hB : ∀ ρ, 0 ≤ ρ → κ ρ ≤ B) {h : ℝ} (hh : 0 < h) (x y : M) :
    bandwidthKernel d κ h x y ≤ B * (h ^ d)⁻¹ := by
  rw [bandwidthKernel_apply, mul_comm]
  exact mul_le_mul_of_nonneg_right (hB _ (div_nonneg dist_nonneg hh.le))
    (inv_nonneg.mpr (pow_nonneg hh.le d))

theorem bandwidthKernel_eq_zero_of_le_dist (d : ℕ) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    {h : ℝ} (hh : 0 < h) {x y : M} (hdist : h ≤ dist x y) :
    bandwidthKernel d κ h x y = 0 := by
  rw [bandwidthKernel_apply, hκ.eq_zero_of_one_le ((one_le_div hh).mpr hdist), mul_zero]

theorem measurable_bandwidthKernel [MeasurableSpace M] [OpensMeasurableSpace M]
    [SecondCountableTopology M] (d : ℕ) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ) (h : ℝ) :
    Measurable (Function.uncurry (bandwidthKernel (M := M) d κ h)) :=
  measurable_const.mul (hκ.measurable.comp (continuous_dist.measurable.div_const h))

end BandwidthKernel

/-! ### 2. Shared Private Helpers -/

section Helpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

private theorem abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]

private theorem abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add3_le a b c]

private theorem oneForm_eval_eq_toCLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (η : V [⋀^Fin 1]→L[ℝ] ℝ) (v : V) : η ![v] = η.toContinuousLinearMap ![0] 0 v := by
  change η ![v] = η (Function.update ![0] 0 v); congr 1; ext i; fin_cases i; simp

private theorem continuous_oneForm_eval_euclid {d : ℕ}
    (η : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ) :
    Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ η ![u]) :=
  (funext (oneForm_eval_eq_toCLM η)).symm ▸ (η.toContinuousLinearMap ![0] 0).continuous

private theorem oneForm_eval_neg {d : ℕ} (η : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : η ![-u] = -η ![u] := by
  rw [oneForm_eval_eq_toCLM, oneForm_eval_eq_toCLM, map_neg]

private theorem exists_pos_radius_twice_lt_inj [I.Boundaryless] [MetricSpace M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal (2 * r₀) < TauCeti.Manifold.injectivityRadius I M := by
  have hinj := TauCeti.Manifold.injectivityRadius_pos_of_compactSpace (I := I) (M := M)
  by_cases htop : TauCeti.Manifold.injectivityRadius I M = ⊤
  · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
  · have hpos := ENNReal.toReal_pos hinj.ne' htop
    refine ⟨(TauCeti.Manifold.injectivityRadius I M).toReal / 4, by linarith, ?_⟩
    have h1 := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr
      (show 2 * ((TauCeti.Manifold.injectivityRadius I M).toReal / 4) < _ by linarith)
    rwa [ENNReal.ofReal_toReal htop] at h1

private theorem ofReal_lt_inj_of_le [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {r₀ h : ℝ}
    (hr₀_inj : ENNReal.ofReal (2 * r₀) < TauCeti.Manifold.injectivityRadius I M)
    (hr₀ : 0 < r₀) (hh_le : h ≤ r₀) :
    ENNReal.ofReal h < TauCeti.Manifold.injectivityRadius I M :=
  lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hr₀_inj

private noncomputable def tangentOrthonormalBasis [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (x : M) :
    OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
  (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
    (finCongr (TauCeti.finrank_tangentSpace (I := I) x))

private theorem continuous_alternatingFormInner_apply_local [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (α β : TauCeti.SmoothForm I M ℝ 1) :
    Continuous (fun x : M ↦
      TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x)) := by
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact (α.isSmoothForm.contMDiff_alternatingFormInner β.isSmoothForm).continuous

private theorem alternatingFormInner_comp_orthonormalBasis [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {x : M}
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (α β : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    TauCeti.alternatingFormInner (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1
        (α.compContinuousLinearMap b.repr.symm.toContinuousLinearMap)
        (β.compContinuousLinearMap b.repr.symm.toContinuousLinearMap) =
      TauCeti.alternatingFormInner (TangentSpace I x) 1 α β := by
  let d := Module.finrank ℝ E
  rw [alternatingFormInner_one_eq_sum (EuclideanSpace.basisFun (Fin d) ℝ),
    alternatingFormInner_one_eq_sum b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : b.repr.symm (EuclideanSpace.basisFun (Fin d) ℝ i) = b i := by
    apply b.repr.injective; simp only [LinearIsometryEquiv.apply_symm_apply]; ext j
    simp [EuclideanSpace.basisFun_apply, OrthonormalBasis.repr_self, PiLp.single_apply]
  have hfn : (fun k : Fin 1 ↦ b.repr.symm (![EuclideanSpace.basisFun (Fin d) ℝ i] k)) = ![b i] := by
    ext k; fin_cases k; exact hb
  change α (fun k ↦ b.repr.symm (![EuclideanSpace.basisFun (Fin d) ℝ i] k)) *
      β (fun k ↦ b.repr.symm (![EuclideanSpace.basisFun (Fin d) ℝ i] k)) = α ![b i] * β ![b i]
  rw [hfn]

private theorem exists_uniform_oneForm_eval_bound [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (α : TauCeti.SmoothForm I M ℝ 1) :
    ∃ M_α : ℝ, 0 ≤ M_α ∧ ∀ (x : M)
      (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
      (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      |α.1 x ![b.repr.symm u]| ≤ M_α * ‖u‖ := by
  have hcont : Continuous (fun x : M ↦
      Real.sqrt (TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (α.1 x))) :=
    Real.continuous_sqrt.comp (continuous_alternatingFormInner_apply_local (I := I) α α)
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun x b u ↦ ?_⟩
  let f : TangentSpace I x →L[ℝ] ℝ := (α.1 x).toContinuousLinearMap ![0] 0
  have hnorm : ‖(InnerProductSpace.toDual ℝ (TangentSpace I x)).symm f‖ =
      Real.sqrt (TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (α.1 x)) := by
    rw [alternatingFormInner_one_eq_inner_toDual (α.1 x) (α.1 x), real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have hcs := abs_real_inner_le_norm
    ((InnerProductSpace.toDual ℝ (TangentSpace I x)).symm f) (b.repr.symm u)
  rw [InnerProductSpace.toDual_symm_apply, b.repr.symm.norm_map, hnorm] at hcs
  have hbd := hM₀ x (mem_univ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hbd
  rw [oneForm_eval_eq_toCLM]
  exact hcs.trans (mul_le_mul_of_nonneg_right (hbd.trans (le_max_left _ _)) (norm_nonneg u))

private theorem contMDiff_normalExp [I.Boundaryless] [MetricSpace M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞ (normalExp I x b) := by
  rw [normalExp_def]
  have hexp : ContMDiff 𝓘(ℝ, TangentSpace I x) I ∞ (TauCeti.Manifold.riemannianExp I M x) := by
    rw [← contMDiffOn_univ, ← TauCeti.Manifold.expDomain_eq_univ_of_compactSpace (I := I) x]
    exact TauCeti.Manifold.contMDiffOn_riemannianExp x
  exact hexp.comp b.repr.symm.toContinuousLinearMap.contMDiff

private theorem continuousOn_normalJacobian_ball [I.Boundaryless] [MetricSpace M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)) (h : ℝ) :
    ContinuousOn (normalJacobian I x b)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) h) := by
  have heq : normalJacobian I x b =
      TauCeti.riemannianJacobian (I := I)
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis (normalExp I x b) :=
    funext fun u ↦ normalJacobian_def I x b u
  rw [heq]
  exact TauCeti.continuousOn_riemannianJacobian
    (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
    ((contMDiff_normalExp (I := I) x b).of_le (by simp)).contMDiffOn isOpen_ball

private theorem dist_normalExp_of_le [I.Boundaryless] [MetricSpace M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀_inj : ENNReal.ofReal (2 * r₀) < TauCeti.Manifold.injectivityRadius I M) (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    {u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hu : ‖u‖ ≤ r₀) :
    dist x (normalExp I x b u) = ‖u‖ := by
  have hmem : b.repr.symm u ∈ injBall I M x := by
    rw [mem_injBall, ← ofReal_norm, b.repr.symm.norm_map]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hr₀_inj
  rw [normalExp_apply, dist_riemannianExp_injBall (I := I) hmem, b.repr.symm.norm_map]

private theorem integrableOn_ball_kernel_mul_bound {d : ℕ} (hd : 1 ≤ d) {κ : ℝ → ℝ}
    (hκ : IsKernelProfile κ) {h : ℝ} (hh : 0 < h) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Metric.ball 0 h))) {C : ℝ} (k : ℕ)
    (hg_bd : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) h, |g u| ≤ C * ‖u‖ ^ k) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ((h ^ d)⁻¹ * κ (‖u‖ / h)) * g u)
      (Metric.ball 0 h) volume := by
  have hK_meas : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ (h ^ d)⁻¹ * κ (‖u‖ / h)) :=
    measurable_const.mul (hκ.measurable.comp (continuous_norm.measurable.div_const h))
  refine ((integrableOn_ball_radial_pow hd hh hκ k).const_mul C).mono'
    (hK_meas.aestronglyMeasurable.mul hg_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
  have hK_nn : 0 ≤ (h ^ d)⁻¹ * κ (‖u‖ / h) :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hh.le d)) (hκ.nonneg (div_nonneg (norm_nonneg u) hh.le))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
  calc _ ≤ ((h ^ d)⁻¹ * κ (‖u‖ / h)) * (C * ‖u‖ ^ k) := mul_le_mul_of_nonneg_left (hg_bd u hu) hK_nn
    _ = C * (((h ^ d)⁻¹ * κ (‖u‖ / h)) * ‖u‖ ^ k) := by ring

private theorem abs_integral_ball_kernel_mul_le {d : ℕ} (hd : 1 ≤ d) {κ : ℝ → ℝ}
    (hκ : IsKernelProfile κ) {h : ℝ} (hh : 0 < h) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_int : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ((h ^ d)⁻¹ * κ (‖u‖ / h)) * g u)
      (Metric.ball 0 h) volume) {C : ℝ} (k : ℕ)
    (hg_bd : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) h, |g u| ≤ C * ‖u‖ ^ k) :
    |∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) h,
        ((h ^ d)⁻¹ * κ (‖u‖ / h)) * g u ∂volume| ≤ C * kernelMoment d k κ * h ^ k := by
  calc _ ≤ ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) h,
          |((h ^ d)⁻¹ * κ (‖u‖ / h)) * g u| ∂volume := abs_integral_le_integral_abs
    _ ≤ ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) h,
          C * (((h ^ d)⁻¹ * κ (‖u‖ / h)) * ‖u‖ ^ k) ∂volume := by
        refine setIntegral_mono_on hg_int.abs
          ((integrableOn_ball_radial_pow hd hh hκ k).const_mul C) measurableSet_ball fun u hu ↦ ?_
        have hK_nn : 0 ≤ (h ^ d)⁻¹ * κ (‖u‖ / h) :=
          mul_nonneg (inv_nonneg.mpr (pow_nonneg hh.le d))
            (hκ.nonneg (div_nonneg (norm_nonneg u) hh.le))
        rw [abs_mul, abs_of_nonneg hK_nn]
        calc _ ≤ ((h ^ d)⁻¹ * κ (‖u‖ / h)) * (C * ‖u‖ ^ k) :=
              mul_le_mul_of_nonneg_left (hg_bd u hu) hK_nn
          _ = C * (((h ^ d)⁻¹ * κ (‖u‖ / h)) * ‖u‖ ^ k) := by ring
    _ = C * (h ^ k * kernelMoment d k κ) := by
        rw [integral_const_mul, setIntegral_ball_radial_pow hd hh hκ k]
    _ = C * kernelMoment d k κ * h ^ k := by ring

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_rpow_const_of_pos [TopologicalSpace M] [ChartedSpace H M] {«π» : M → ℝ}
    (hπ : ContMDiff I 𝓘(ℝ, ℝ) 2 «π») (hπ_pos : ∀ x, 0 < «π» x) (p : ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (fun x ↦ («π» x) ^ p) := fun x ↦
  (contMDiffAt_iff_contDiffAt.mpr
    (Real.contDiffAt_rpow_const_of_ne (hπ_pos x).ne')).comp x (hπ x)

private theorem tendsto_const_mul_sq_nhdsGT (C : ℝ) :
    Tendsto (fun h : ℝ ↦ C * h ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun h : ℝ ↦ C * h ^ 2) := continuous_const.mul (continuous_pow 2)
  simpa using (hc.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds

private theorem abs_prod_sub_one_le {a b C h : ℝ} (hC : 0 ≤ C) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (ha : |a - 1| ≤ C * h ^ 2) (hb : |b - 1| ≤ C * h ^ 2) :
    |a * b - 1| ≤ (2 * C + C ^ 2) * h ^ 2 := by
  have hsp : a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) := by ring
  have hh2 : h ^ 2 ≤ 1 := by nlinarith
  rw [hsp]
  calc _ ≤ |a - 1| + |b - 1| + |a - 1| * |b - 1| := by rw [← abs_mul]; exact abs_add3_le _ _ _
    _ ≤ C * h ^ 2 + C * h ^ 2 + (C * h ^ 2) * (C * h ^ 2) := by gcongr
    _ = (2 * C + C ^ 2 * h ^ 2) * h ^ 2 := by ring
    _ ≤ (2 * C + C ^ 2 * 1) * h ^ 2 := by gcongr
    _ = (2 * C + C ^ 2) * h ^ 2 := by ring

private theorem abs_rpow_sub_one_le_near_one (a : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, (1 / 2 : ℝ) ≤ t → t ≤ 2 → |t ^ a - 1| ≤ K * |t - 1| := by
  let K : ℝ := |a| * max ((1 / 2 : ℝ) ^ (a - 1)) ((2 : ℝ) ^ (a - 1))
  have hK_nn : 0 ≤ K :=
    mul_nonneg (abs_nonneg a) (le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _))
  refine ⟨K, hK_nn, fun t ht1 ht2 ↦ ?_⟩
  have hf : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 2,
      HasDerivWithinAt (fun u : ℝ ↦ u ^ a) (a * s ^ (a - 1)) (Set.Icc (1 / 2 : ℝ) 2) s :=
    fun s hs ↦ (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hs.1]))).hasDerivWithinAt
  have hbd : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 2, ‖a * s ^ (a - 1)‖ ≤ K := fun s hs ↦ by
    have hs_pos : 0 < s := by linarith [hs.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
    by_cases ha : 0 ≤ a - 1
    · exact (Real.rpow_le_rpow hs_pos.le hs.2 ha).trans (le_max_right _ _)
    · push Not at ha
      exact (Real.rpow_le_rpow_of_nonpos (by positivity) hs.1 ha.le).trans (le_max_left _ _)
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hbd
    (convex_Icc _ _) (show (1 : ℝ) ∈ Set.Icc (1 / 2) 2 by norm_num) ⟨ht1, ht2⟩

private theorem weighted_taylor_rem_le
    {t r₀ Mw ML Cw Mα Cα Cβ Bα Bβ CJ wx wu Lu a b Aα Aβ Fα Fβ J : ℝ}
    (ht : 0 ≤ t) (ht_le : t ≤ r₀) (hMw : 0 ≤ Mw) (hML : 0 ≤ ML) (hCw : 0 ≤ Cw)
    (hMα : 0 ≤ Mα) (hCα : 0 ≤ Cα) (hCβ : 0 ≤ Cβ) (hBα : 0 ≤ Bα) (hBβ : 0 ≤ Bβ) (hCJ : 0 ≤ CJ)
    (hwx : |wx| ≤ Mw) (hLu : |Lu| ≤ ML * t) (hwu : |wu - wx - Lu| ≤ Cw * t ^ 2)
    (ha : |a| ≤ Mα * t) (hAα : |Aα| ≤ Cα * t ^ 2) (hAβ : |Aβ| ≤ Cβ * t ^ 2)
    (hrα : |Fα - a - Aα| ≤ Cα * t ^ 3) (hrβ : |Fβ - b - Aβ| ≤ Cβ * t ^ 3)
    (hFα : |Fα| ≤ Bα * t) (hFβ : |Fβ| ≤ Bβ * t) (hJ : |J - 1| ≤ CJ * t ^ 2) :
    |wu * Fα * Fβ * J - wx * (a * b) - (wx * (a * Aβ + Aα * b) + Lu * (a * b))| ≤
      (Mw * (Mα * Cβ + Cα * Cβ * (1 + r₀) + Cα * Bβ + Bα * Bβ * CJ) +
        ML * (Mα * Cβ * (1 + r₀) + Cα * (1 + r₀) * Bβ + Bα * Bβ * CJ * r₀) +
        Cw * Bα * Bβ * (1 + CJ * r₀ ^ 2)) * t ^ 4 := by
  have hr₀ : 0 ≤ r₀ := ht.trans ht_le
  have hJ_le : |J| ≤ 1 + CJ * r₀ ^ 2 := by
    rw [show J = 1 + (J - 1) by ring]
    calc |1 + (J - 1)| ≤ 1 + |J - 1| := by simpa using abs_add_le (1 : ℝ) (J - 1)
      _ ≤ 1 + CJ * t ^ 2 := by linarith
      _ ≤ 1 + CJ * r₀ ^ 2 := by gcongr
  have hdα : |Fα - a| ≤ Cα * (1 + r₀) * t ^ 2 := by
    rw [show Fα - a = Aα + (Fα - a - Aα) by ring]
    calc _ ≤ Cα * t ^ 2 + Cα * t ^ 3 := (abs_add_le _ _).trans (add_le_add hAα hrα)
      _ = Cα * (1 + t) * t ^ 2 := by ring
      _ ≤ Cα * (1 + r₀) * t ^ 2 := by gcongr
  have hdβ : |Fβ - b| ≤ Cβ * (1 + r₀) * t ^ 2 := by
    rw [show Fβ - b = Aβ + (Fβ - b - Aβ) by ring]
    calc _ ≤ Cβ * t ^ 2 + Cβ * t ^ 3 := (abs_add_le _ _).trans (add_le_add hAβ hrβ)
      _ = Cβ * (1 + t) * t ^ 2 := by ring
      _ ≤ Cβ * (1 + r₀) * t ^ 2 := by gcongr
  have hFFJ : |Fα| * |Fβ| * |J - 1| ≤ Bα * Bβ * CJ * t ^ 4 := by
    calc _ ≤ (Bα * t) * (Bβ * t) * (CJ * t ^ 2) :=
          mul_le_mul (mul_le_mul hFα hFβ (abs_nonneg _) (by positivity)) hJ (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  have hRF : |Fα * Fβ * J - a * b - (a * Aβ + Aα * b)| ≤
      (Mα * Cβ + Cα * Cβ * (1 + r₀) + Cα * Bβ + Bα * Bβ * CJ) * t ^ 4 := by
    rw [show Fα * Fβ * J - a * b - (a * Aβ + Aα * b) =
        a * (Fβ - b - Aβ) + Aα * (Fβ - b) + (Fα - a - Aα) * Fβ + Fα * Fβ * (J - 1) by ring]
    have htri := abs_add4_le (a * (Fβ - b - Aβ)) (Aα * (Fβ - b)) ((Fα - a - Aα) * Fβ)
      (Fα * Fβ * (J - 1))
    simp only [abs_mul] at htri
    linarith [mul_le_mul ha hrβ (abs_nonneg _) (by positivity),
      mul_le_mul hAα hdβ (abs_nonneg _) (by positivity),
      mul_le_mul hrα hFβ (abs_nonneg _) (by positivity)]
  have hF3 : |Fα * Fβ * J - a * b| ≤
      (Mα * Cβ * (1 + r₀) + Cα * (1 + r₀) * Bβ + Bα * Bβ * CJ * r₀) * t ^ 3 := by
    rw [show Fα * Fβ * J - a * b = a * (Fβ - b) + (Fα - a) * Fβ + Fα * Fβ * (J - 1) by ring]
    have htri := abs_add3_le (a * (Fβ - b)) ((Fα - a) * Fβ) (Fα * Fβ * (J - 1))
    simp only [abs_mul] at htri
    have t3 : Bα * Bβ * CJ * t ^ 4 ≤ Bα * Bβ * CJ * r₀ * t ^ 3 := by
      rw [show Bα * Bβ * CJ * t ^ 4 = Bα * Bβ * CJ * t * t ^ 3 by ring]; gcongr
    linarith [mul_le_mul ha hdβ (abs_nonneg _) (by positivity),
      mul_le_mul hdα hFβ (abs_nonneg _) (by positivity)]
  rw [show wu * Fα * Fβ * J - wx * (a * b) - (wx * (a * Aβ + Aα * b) + Lu * (a * b)) =
      wx * (Fα * Fβ * J - a * b - (a * Aβ + Aα * b)) + Lu * (Fα * Fβ * J - a * b) +
        (wu - wx - Lu) * (Fα * Fβ * J) by ring]
  have htri := abs_add3_le (wx * (Fα * Fβ * J - a * b - (a * Aβ + Aα * b)))
    (Lu * (Fα * Fβ * J - a * b)) ((wu - wx - Lu) * (Fα * Fβ * J))
  simp only [abs_mul] at htri
  linarith [mul_le_mul hwx hRF (abs_nonneg _) hMw,
    mul_le_mul hLu hF3 (abs_nonneg _) (by positivity),
    mul_le_mul hwu (mul_le_mul (mul_le_mul hFα hFβ (abs_nonneg _) (by positivity)) hJ_le
      (abs_nonneg _) (by positivity)) (by positivity) (by positivity)]

private theorem exists_smooth_oneForm_supported_in_nhds [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hd : 1 ≤ Module.finrank ℝ E) {x₀ : M} {U : Set M} (hU_open : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ α : TauCeti.SmoothForm I M ℝ 1,
      (∀ x ∉ U, α.1 x = 0) ∧
      0 < TauCeti.alternatingFormInner (TangentSpace I x₀) 1 (α.1 x₀) (α.1 x₀) := by
  have hE_nt : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (Nat.pos_of_ne_zero (by omega))
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  obtain ⟨ℓ, -, hℓ_eval⟩ := exists_dual_vector' ℝ e₀
  obtain ⟨f_fun, hf_smooth, -, hf_supp, -, hf_deriv⟩ :=
    TauCeti.exists_contMDiff_hasCompactSupport_mvfderiv_eq (I := I) x₀ (0 : ℝ) ℓ
      (hU_open.mem_nhds hx₀)
  let f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f_fun, hf_smooth⟩
  let α : TauCeti.SmoothForm I M ℝ 1 := TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction f)
  refine ⟨α, ?_, ?_⟩
  · intro x hx
    have hzero : f_fun =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hf_supp h)
    ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv]
    change (TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction f)).1 x ![v 0] = 0
    rw [TauCeti.mextDerivₗ_zero_apply, TauCeti.SmoothForm.ofFunction_apply_zero]
    change mvfderiv I f_fun x (v 0) = 0
    rw [hzero.mvfderiv_eq]; simp only [mvfderiv_const, zero_apply]
  · refine lt_of_le_of_ne (TauCeti.alternatingFormInner_self_nonneg (α.1 x₀)) ?_
    intro h0
    have hα0 : α.1 x₀ = 0 := (TauCeti.alternatingFormInner_self_eq_zero).mp h0.symm
    let v₀ : TangentSpace I x₀ := e₀
    have h2 : α.1 x₀ ![v₀] = 0 := by rw [hα0]; rfl
    change (TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction f)).1 x₀ ![v₀] = 0 at h2
    rw [TauCeti.mextDerivₗ_zero_apply, TauCeti.SmoothForm.ofFunction_apply_zero] at h2
    change mvfderiv I f_fun x₀ v₀ = 0 at h2
    rw [hf_deriv] at h2; change ℓ e₀ = 0 at h2; rw [hℓ_eval] at h2
    exact he₀ (norm_eq_zero.mp h2)

end Helpers

/-! ### 3. Weighted Short-Range Kernel Localization (Lemma A.2 & Appendix B Core) -/

section ContinuumMain

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

omit [I.Boundaryless] [CompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] in
private theorem abs_kernel_mul_W_geodesic_le {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (α β : TauCeti.SmoothForm I M ℝ 1) {r₀ h B_α B_β C_W : ℝ}
    (hh : 0 < h) (hh_le : h ≤ r₀)
    (hBα_nn : 0 ≤ B_α) (hBα : ∀ x y, dist x y ≤ r₀ → |geodesicIntegral I α x y| ≤ B_α * dist x y)
    (hBβ_nn : 0 ≤ B_β) (hBβ : ∀ x y, dist x y ≤ r₀ → |geodesicIntegral I β x y| ≤ B_β * dist x y)
    {W : M → M → ℝ} (hCW_nn : 0 ≤ C_W) (hW_bd : ∀ x y, |W x y| ≤ C_W) (x y : M) :
    |bandwidthKernel (Module.finrank ℝ E) κ h x y * W x y *
      (geodesicIntegral I α x y * geodesicIntegral I β x y)| ≤
      (C_W * B_α * B_β * h ^ 2) * bandwidthKernel (Module.finrank ℝ E) κ h x y := by
  let d := Module.finrank ℝ E
  rw [abs_mul, abs_mul, abs_mul]
  by_cases hdist : dist x y ≤ h
  · have hK_nn := bandwidthKernel_nonneg d hκ hh x y
    rw [abs_of_nonneg hK_nn]
    have hαy := (hBα x y (hdist.trans hh_le)).trans (mul_le_mul_of_nonneg_left hdist hBα_nn)
    have hβy := (hBβ x y (hdist.trans hh_le)).trans (mul_le_mul_of_nonneg_left hdist hBβ_nn)
    calc _ ≤ bandwidthKernel d κ h x y * C_W * ((B_α * h) * (B_β * h)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hW_bd x y) hK_nn)
            (mul_le_mul hαy hβy (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = (C_W * B_α * B_β * h ^ 2) * bandwidthKernel d κ h x y := by ring
  · push Not at hdist
    rw [bandwidthKernel_eq_zero_of_le_dist _ hκ hh hdist.le, abs_zero, zero_mul, zero_mul, mul_zero]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private theorem integrable_bandwidthKernel_right {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    {h : ℝ} (hh : 0 < h) (x : M) :
    Integrable (fun y : M ↦ bandwidthKernel (Module.finrank ℝ E) κ h x y)
      (TauCeti.riemannianVolume I M) := by
  let d := Module.finrank ℝ E
  obtain ⟨B, hB⟩ := hκ.exists_bound
  refine Integrable.of_bound
    ((measurable_bandwidthKernel (M := M) d hκ h).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (max B 0 * (h ^ d)⁻¹) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (bandwidthKernel_nonneg _ hκ hh x y)]
  exact bandwidthKernel_le_of_bound d (fun r hr ↦ (hB r hr).trans (le_max_left B 0)) hh x y

private theorem integrable_kernel_mul_bounded_geodesic {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (α β : TauCeti.SmoothForm I M ℝ 1) {h : ℝ} (hh : 0 < h)
    (hh_inj : ENNReal.ofReal h < TauCeti.Manifold.injectivityRadius I M)
    {W : M → M → ℝ} (hW_meas : Measurable (Function.uncurry W))
    {C_W : ℝ} (hCW_nn : 0 ≤ C_W) (hW_bd : ∀ x y, |W x y| ≤ C_W) (x : M) :
    Integrable (fun y : M ↦ bandwidthKernel (Module.finrank ℝ E) κ h x y * W x y *
      (geodesicIntegral I α x y * geodesicIntegral I β x y))
      (TauCeti.riemannianVolume I M) := by
  let d := Module.finrank ℝ E
  obtain ⟨Cα, hCα_nn, hCα⟩ := exists_bound_geodesicIntegral (I := I) α hh hh_inj
  obtain ⟨Cβ, hCβ_nn, hCβ⟩ := exists_bound_geodesicIntegral (I := I) β hh hh_inj
  have hmeas : Measurable (fun y : M ↦ bandwidthKernel d κ h x y * W x y *
      (geodesicIntegral I α x y * geodesicIntegral I β x y)) :=
    (((measurable_bandwidthKernel (M := M) d hκ h).comp (measurable_const.prodMk measurable_id)).mul
      (hW_meas.comp (measurable_const.prodMk measurable_id))).mul
      (((measurable_geodesicIntegral (I := I) α).comp (measurable_const.prodMk measurable_id)).mul
        ((measurable_geodesicIntegral (I := I) β).comp (measurable_const.prodMk measurable_id)))
  refine ((integrable_bandwidthKernel_right (I := I) hκ hh x).const_mul
    (C_W * Cα * Cβ * h ^ 2)).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_kernel_mul_W_geodesic_le (I := I) hκ α β hh le_rfl hCα_nn hCα hCβ_nn hCβ hCW_nn hW_bd
    x y

private theorem integrable_outer_kernel_mul_bounded_geodesic {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (α β : TauCeti.SmoothForm I M ℝ 1) {h : ℝ} (hh : 0 < h)
    (hh_inj : ENNReal.ofReal h < TauCeti.Manifold.injectivityRadius I M)
    {W : M → M → ℝ} (hW_meas : Measurable (Function.uncurry W))
    {C_W : ℝ} (hCW_nn : 0 ≤ C_W) (hW_bd : ∀ x y, |W x y| ≤ C_W) :
    Integrable (fun x : M ↦ ∫ y, bandwidthKernel (Module.finrank ℝ E) κ h x y * W x y *
      (geodesicIntegral I α x y * geodesicIntegral I β x y) ∂(TauCeti.riemannianVolume I M))
      (TauCeti.riemannianVolume I M) := by
  let d := Module.finrank ℝ E
  let μ := TauCeti.riemannianVolume I M
  have hμ_fin : IsFiniteMeasure μ := CompactSpace.isFiniteMeasure
  obtain ⟨B, hB⟩ := hκ.exists_bound
  obtain ⟨Cα, hCα_nn, hCα⟩ := exists_bound_geodesicIntegral (I := I) α hh hh_inj
  obtain ⟨Cβ, hCβ_nn, hCβ⟩ := exists_bound_geodesicIntegral (I := I) β hh hh_inj
  have hjoint : Measurable (fun p : M × M ↦ bandwidthKernel d κ h p.1 p.2 * W p.1 p.2 *
      (geodesicIntegral I α p.1 p.2 * geodesicIntegral I β p.1 p.2)) :=
    ((measurable_bandwidthKernel (M := M) d hκ h).mul hW_meas).mul
      ((measurable_geodesicIntegral (I := I) α).mul (measurable_geodesicIntegral (I := I) β))
  let M_bd : ℝ := (C_W * Cα * Cβ * h ^ 2) * (max B 0 * (h ^ d)⁻¹)
  refine Integrable.of_bound hjoint.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    (M_bd * μ.real Set.univ) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have hint_x := integrable_kernel_mul_bounded_geodesic (I := I) hκ α β hh hh_inj
    hW_meas hCW_nn hW_bd x
  calc _ ≤ ∫ y, |bandwidthKernel d κ h x y * W x y *
          (geodesicIntegral I α x y * geodesicIntegral I β x y)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _y : M, M_bd ∂μ := by
        refine integral_mono hint_x.abs (integrable_const _) fun y ↦ ?_
        exact (abs_kernel_mul_W_geodesic_le (I := I) hκ α β hh le_rfl hCα_nn hCα hCβ_nn hCβ hCW_nn
          hW_bd x y).trans (mul_le_mul_of_nonneg_left
            (bandwidthKernel_le_of_bound d (fun ρ hρ ↦ (hB ρ hρ).trans (le_max_left B 0)) hh x y)
            (by positivity))
    _ = M_bd * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- Integrability of the bandwidth-weighted geodesic integral product over `M`. -/
theorem integrable_bandwidthKernel_mul_geodesicIntegral {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (α β : TauCeti.SmoothForm I M ℝ 1) {h : ℝ} (hh : 0 < h)
    (hh_inj : ENNReal.ofReal h < TauCeti.Manifold.injectivityRadius I M) (x : M) :
    Integrable (fun y : M ↦ bandwidthKernel (Module.finrank ℝ E) κ h x y *
      (geodesicIntegral I α x y * geodesicIntegral I β x y))
      (TauCeti.riemannianVolume I M) := by
  simpa [mul_one] using integrable_kernel_mul_bounded_geodesic (I := I) hκ α β hh hh_inj
    (W := fun _ _ ↦ (1 : ℝ)) measurable_const zero_le_one (fun _ _ ↦ by simp) x

private theorem shortRange_weighted_kernel_localization
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ, ℝ) 2 w) (α β : TauCeti.SmoothForm I M ℝ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ x : M,
      |∫ y, bandwidthKernel (Module.finrank ℝ E) κ h x y * w y *
          (geodesicIntegral I α x y * geodesicIntegral I β x y)
          ∂(TauCeti.riemannianVolume I M) -
        h ^ 2 * (kernelMomentTwo (Module.finrank ℝ E) κ / (Module.finrank ℝ E : ℝ)) *
          (w x * TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x))| ≤
        C * h ^ 4 := by
  let d := Module.finrank ℝ E
  let V := EuclideanSpace ℝ (Fin d)
  obtain ⟨r₀, hr₀, hr₀_inj⟩ := exists_pos_radius_twice_lt_inj (I := I) (M := M)
  have hr₀_lt_inj := ofReal_lt_inj_of_le (I := I) hr₀_inj hr₀ le_rfl
  obtain ⟨C_w, hCw_nn, hCw⟩ := exists_uniform_density_taylor (I := I) hw hr₀ hr₀_inj
  obtain ⟨C_α, hCα_nn, hCα⟩ := exists_uniform_geodesicIntegral_taylor (I := I) α hr₀ hr₀_inj
  obtain ⟨C_β, hCβ_nn, hCβ⟩ := exists_uniform_geodesicIntegral_taylor (I := I) β hr₀ hr₀_inj
  obtain ⟨C_J, hCJ_nn, hCJ⟩ := exists_uniform_normalJacobian_bound (I := I) (M := M) hr₀ hr₀_inj
  obtain ⟨B_α, hBα_nn, hBα⟩ := exists_bound_geodesicIntegral (I := I) α hr₀ hr₀_lt_inj
  obtain ⟨B_β, hBβ_nn, hBβ⟩ := exists_bound_geodesicIntegral (I := I) β hr₀ hr₀_lt_inj
  obtain ⟨M_α, hMα_nn, hα_lin⟩ := exists_uniform_oneForm_eval_bound (I := I) α
  obtain ⟨M_β, hMβ_nn, hβ_lin⟩ := exists_uniform_oneForm_eval_bound (I := I) β
  obtain ⟨M_w0, hMw0⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuous.continuousOn
  let M_w : ℝ := max M_w0 0
  have hMw_nn : 0 ≤ M_w := le_max_right _ _
  have hw_bd : ∀ x : M, |w x| ≤ M_w := fun x ↦ by
    have := hMw0 x (mem_univ _); rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  let M_L : ℝ := 2 * M_w / r₀ + C_w * r₀
  have hML_nn : 0 ≤ M_L := by positivity
  let C₁ : ℝ :=
    M_w * (M_α * C_β + C_α * C_β * (1 + r₀) + C_α * B_β + B_α * B_β * C_J) +
      M_L * (M_α * C_β * (1 + r₀) + C_α * (1 + r₀) * B_β + B_α * B_β * C_J * r₀) +
      C_w * B_α * B_β * (1 + C_J * r₀ ^ 2)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  refine ⟨C₁ * kernelMoment d 4 κ, mul_nonneg hC₁_nn (kernelMoment_nonneg hκ), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr₀] with h hh_mem x
  have hh : 0 < h := hh_mem.1
  have hh_le : h ≤ r₀ := hh_mem.2.le
  have hh_inj := ofReal_lt_inj_of_le (I := I) hr₀_inj hr₀ hh_le
  let b := tangentOrthonormalBasis (I := I) x
  obtain ⟨L, hL⟩ := hCw x b
  obtain ⟨Aα, hAα_hom, hAα_cont, hAα_bd, hAα_tay⟩ := hCα x b
  obtain ⟨Aβ, hAβ_hom, hAβ_cont, hAβ_bd, hAβ_tay⟩ := hCβ x b
  have hL_bd : ‖L‖ ≤ M_L := ContinuousLinearMap.opNorm_le_bound L hML_nn fun u ↦ by
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let v : V := (r₀ / ‖u‖) • u
      have hvn : ‖v‖ = r₀ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hun.ne']
      have hLv : |L v| ≤ 2 * M_w + C_w * r₀ ^ 2 := by
        have ht := hL v hvn.le; rw [hvn] at ht
        have h1 : |w (normalExp I x b v) - w x| ≤ 2 * M_w :=
          (abs_sub _ _).trans (by linarith [hw_bd (normalExp I x b v), hw_bd x])
        have h2 : L v = (w (normalExp I x b v) - w x) - (w (normalExp I x b v) - w x - L v) := by
          ring
        rw [h2]; exact (abs_sub _ _).trans (add_le_add h1 ht)
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity)] at hLv
      rw [Real.norm_eq_abs]
      have hmul := mul_le_mul_of_nonneg_left hLv (show 0 ≤ ‖u‖ / r₀ by positivity)
      have hlhs : (‖u‖ / r₀) * ((r₀ / ‖u‖) * |L u|) = |L u| := by field_simp [hun.ne', hr₀.ne']
      have hrhs : (‖u‖ / r₀) * (2 * M_w + C_w * r₀ ^ 2) = M_L * ‖u‖ := by
        dsimp only [M_L]; field_simp [hr₀.ne']
      linarith
  have hL_abs : ∀ u : V, |L u| ≤ M_L * ‖u‖ := fun u ↦
    (Real.norm_eq_abs _ ▸ L.le_opNorm u).trans (mul_le_mul_of_nonneg_right hL_bd (norm_nonneg u))
  let α_b : V [⋀^Fin 1]→L[ℝ] ℝ :=
    (α.1 x).compContinuousLinearMap b.repr.symm.toContinuousLinearMap
  let β_b : V [⋀^Fin 1]→L[ℝ] ℝ :=
    (β.1 x).compContinuousLinearMap b.repr.symm.toContinuousLinearMap
  have hα_eq : ∀ u : V, α_b ![u] = α.1 x ![b.repr.symm u] := fun u ↦ by
    change α.1 x (fun i ↦ b.repr.symm (![u] i)) = _; congr 1; ext i; fin_cases i; rfl
  have hβ_eq : ∀ u : V, β_b ![u] = β.1 x ![b.repr.symm u] := fun u ↦ by
    change β.1 x (fun i ↦ b.repr.symm (![u] i)) = _; congr 1; ext i; fin_cases i; rfl
  let Fα : V → ℝ := fun u ↦ geodesicIntegral I α x (normalExp I x b u)
  let Fβ : V → ℝ := fun u ↦ geodesicIntegral I β x (normalExp I x b u)
  let J : V → ℝ := fun u ↦ normalJacobian I x b u
  let Q : V → ℝ := fun u ↦ w x * (α_b ![u] * β_b ![u])
  let P₃ : V → ℝ := fun u ↦
    w x * (α_b ![u] * Aβ u + Aα u * β_b ![u]) + L u * (α_b ![u] * β_b ![u])
  let R : V → ℝ := fun u ↦ w (normalExp I x b u) * Fα u * Fβ u * J u - Q u - P₃ u
  have hR_bd : ∀ u : V, ‖u‖ ≤ r₀ → |R u| ≤ C₁ * ‖u‖ ^ 4 := fun u hu ↦ by
    have hdist_u := dist_normalExp_of_le (I := I) hr₀ hr₀_inj x b hu
    have hFα_u : |Fα u| ≤ B_α * ‖u‖ := by
      have := hBα x (normalExp I x b u) (hdist_u.symm ▸ hu); rwa [hdist_u] at this
    have hFβ_u : |Fβ u| ≤ B_β * ‖u‖ := by
      have := hBβ x (normalExp I x b u) (hdist_u.symm ▸ hu); rwa [hdist_u] at this
    exact weighted_taylor_rem_le (norm_nonneg u) hu hMw_nn hML_nn hCw_nn hMα_nn hCα_nn hCβ_nn
      hBα_nn hBβ_nn hCJ_nn (hw_bd x) (hL_abs u) (hL u hu) (hα_eq u ▸ hα_lin x b u)
      (hAα_bd u hu) (hAβ_bd u hu) (by simpa [Fα, hα_eq] using hAα_tay u hu)
      (by simpa [Fβ, hβ_eq] using hAβ_tay u hu) hFα_u hFβ_u (hCJ x b u hu)
  have hLHS : ∫ y, bandwidthKernel d κ h x y * w y *
        (geodesicIntegral I α x y * geodesicIntegral I β x y)
        ∂(TauCeti.riemannianVolume I M) =
      ∫ u in Metric.ball (0 : V) h,
        ((h ^ d)⁻¹ * κ (‖u‖ / h)) * (w (normalExp I x b u) * Fα u * Fβ u * J u) ∂volume := by
    have hrew : (fun y : M ↦ bandwidthKernel d κ h x y * w y *
          (geodesicIntegral I α x y * geodesicIntegral I β x y)) =
        fun y ↦ ((h ^ d)⁻¹ * κ (dist x y / h)) *
          (w y * (geodesicIntegral I α x y * geodesicIntegral I β x y)) := by
      ext y; simp [bandwidthKernel_apply, mul_assoc]
    rw [hrew, integral_kernel_mul_eq_normalCoords (I := I) hκ x b hh hh_inj]
    refine setIntegral_congr_fun measurableSet_ball fun u _ ↦ by dsimp only [Fα, Fβ, J]; ring
  have hexp_cont : Continuous (normalExp I x b) := (contMDiff_normalExp (I := I) x b).continuous
  have hQ_cont : Continuous Q :=
    continuous_const.mul ((continuous_oneForm_eval_euclid α_b).mul
      (continuous_oneForm_eval_euclid β_b))
  have hP₃_cont : Continuous P₃ :=
    (continuous_const.mul (((continuous_oneForm_eval_euclid α_b).mul hAβ_cont).add
      (hAα_cont.mul (continuous_oneForm_eval_euclid β_b)))).add
      (L.continuous.mul ((continuous_oneForm_eval_euclid α_b).mul
        (continuous_oneForm_eval_euclid β_b)))
  have hF_meas : AEStronglyMeasurable (fun u : V ↦ w (normalExp I x b u) * Fα u * Fβ u * J u)
      (volume.restrict (Metric.ball 0 h)) :=
    (((((hw.continuous.comp hexp_cont).measurable.mul
      ((measurable_geodesicIntegral (I := I) α).comp
        (measurable_const.prodMk hexp_cont.measurable))).mul
      ((measurable_geodesicIntegral (I := I) β).comp
        (measurable_const.prodMk hexp_cont.measurable))).aestronglyMeasurable).mul
      ((continuousOn_normalJacobian_ball (I := I) x b h).aestronglyMeasurable measurableSet_ball))
  let fQ : V → ℝ := fun u ↦ ((h ^ d)⁻¹ * κ (‖u‖ / h)) * Q u
  let fP : V → ℝ := fun u ↦ ((h ^ d)⁻¹ * κ (‖u‖ / h)) * P₃ u
  let fR : V → ℝ := fun u ↦ ((h ^ d)⁻¹ * κ (‖u‖ / h)) * R u
  have hint_Q : IntegrableOn fQ (Metric.ball 0 h) volume := by
    have heq : fQ = fun u ↦ w x * (((h ^ d)⁻¹ * κ (‖u‖ / h)) * (α_b ![u] * β_b ![u])) := by
      ext u; dsimp only [fQ, Q]; ring
    rw [heq]; exact (integrableOn_ball_radial_quad hd hh hκ α_b β_b).const_mul (w x)
  have hint_P₃ : IntegrableOn fP (Metric.ball 0 h) volume := by
    refine integrableOn_ball_kernel_mul_bound hd hκ hh hP₃_cont.aestronglyMeasurable
      (C := M_w * (M_α * C_β + C_α * M_β) + M_L * M_α * M_β) 3 fun u hu ↦ ?_
    have hu_le : ‖u‖ ≤ r₀ := (mem_ball_zero_iff.mp hu).le.trans hh_le
    have hαu : |α_b ![u]| ≤ M_α * ‖u‖ := hα_eq u ▸ hα_lin x b u
    have hβu : |β_b ![u]| ≤ M_β * ‖u‖ := hβ_eq u ▸ hβ_lin x b u
    have hsp : P₃ u = w x * (α_b ![u] * Aβ u) + w x * (Aα u * β_b ![u]) +
        L u * (α_b ![u] * β_b ![u]) := by dsimp only [P₃]; ring
    rw [hsp]
    have htri := abs_add3_le (w x * (α_b ![u] * Aβ u)) (w x * (Aα u * β_b ![u]))
      (L u * (α_b ![u] * β_b ![u]))
    simp only [abs_mul] at htri
    have t1 := mul_le_mul (hw_bd x) (mul_le_mul hαu (hAβ_bd u hu_le) (abs_nonneg _) (by positivity))
      (by positivity) hMw_nn
    have t2 := mul_le_mul (hw_bd x) (mul_le_mul (hAα_bd u hu_le) hβu (abs_nonneg _) (by positivity))
      (by positivity) hMw_nn
    have t3 := mul_le_mul (hL_abs u) (mul_le_mul hαu hβu (abs_nonneg _) (by positivity))
      (by positivity) (by positivity)
    linarith
  have hint_R : IntegrableOn fR (Metric.ball 0 h) volume :=
    integrableOn_ball_kernel_mul_bound hd hκ hh
      ((hF_meas.sub hQ_cont.aestronglyMeasurable).sub hP₃_cont.aestronglyMeasurable)
      (C := C₁) 4 fun u hu ↦ hR_bd u ((mem_ball_zero_iff.mp hu).le.trans hh_le)
  have hP₃_odd : ∀ u : V, P₃ (-u) = -P₃ u := fun u ↦ by
    have hAα_e : Aα (-u) = Aα u := by simpa using hAα_hom (-1) u
    have hAβ_e : Aβ (-u) = Aβ u := by simpa using hAβ_hom (-1) u
    dsimp only [P₃]; rw [oneForm_eval_neg, oneForm_eval_neg, hAα_e, hAβ_e, map_neg]; ring
  have hQ_eval : ∫ u in Metric.ball (0 : V) h, fQ u ∂volume =
      h ^ 2 * (kernelMomentTwo d κ / (d : ℝ)) *
        (w x * TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x)) := by
    have heq : fQ = fun u ↦ w x * (((h ^ d)⁻¹ * κ (‖u‖ / h)) * (α_b ![u] * β_b ![u])) := by
      ext u; dsimp only [fQ, Q]; ring
    rw [heq, integral_const_mul, setIntegral_ball_radial_quad hd hh hκ α_b β_b,
      alternatingFormInner_comp_orthonormalBasis b (α.1 x) (β.1 x)]; ring
  have hsplit : (fun u : V ↦
        ((h ^ d)⁻¹ * κ (‖u‖ / h)) * (w (normalExp I x b u) * Fα u * Fβ u * J u)) =
      fun u ↦ (fQ u + fP u) + fR u := by ext u; dsimp only [fQ, fP, fR, R]; ring
  have hQP : IntegrableOn (fun u ↦ fQ u + fP u) (Metric.ball 0 h) volume := hint_Q.add hint_P₃
  have hint_split : ∫ u in Metric.ball (0 : V) h, ((fQ u + fP u) + fR u) ∂volume =
      (∫ u in Metric.ball (0 : V) h, fQ u ∂volume) +
      (∫ u in Metric.ball (0 : V) h, fP u ∂volume) +
      (∫ u in Metric.ball (0 : V) h, fR u ∂volume) := by
    rw [integral_add hQP hint_R, integral_add hint_Q hint_P₃]
  rw [hLHS, hsplit, hint_split, hQ_eval, setIntegral_ball_radial_odd_eq_zero h κ hP₃_odd,
    add_zero, add_sub_cancel_left]
  exact abs_integral_ball_kernel_mul_le hd hκ hh hint_R 4
    fun u hu ↦ hR_bd u ((mem_ball_zero_iff.mp hu).le.trans hh_le)

/-- **Lemma A.2 (Short-range kernel localization)** (`circular-convergence.tex`, lines 70–169). -/
theorem shortRange_kernel_localization
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (α β : TauCeti.SmoothForm I M ℝ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ x : M,
      |∫ y, bandwidthKernel (Module.finrank ℝ E) κ h x y *
          (geodesicIntegral I α x y * geodesicIntegral I β x y)
          ∂(TauCeti.riemannianVolume I M) -
        h ^ 2 * (kernelMomentTwo (Module.finrank ℝ E) κ / (Module.finrank ℝ E : ℝ)) *
          TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x)| ≤
        C * h ^ 4 := by
  have hw : ContMDiff I 𝓘(ℝ, ℝ) 2 (fun _ : M ↦ (1 : ℝ)) := contMDiff_const
  obtain ⟨C, hC_nn, hloc⟩ := shortRange_weighted_kernel_localization (I := I) hd hκ hw α β
  exact ⟨C, hC_nn, hloc.mono fun h hh x ↦ by simpa [mul_one, one_mul] using hh x⟩

/-! ### 4. Uniform Continuum Pairwise Formula (Corollary A.3) -/

/-- Global $O(h^4)$ asymptotic expansion of the uniform continuum pairwise integral
(`circular-convergence.tex`, eq. (188)–(192)). -/
theorem continuum_pairwise_uniform_expansion
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (α β : TauCeti.SmoothForm I M ℝ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      |∫ x, ∫ y, bandwidthKernel (Module.finrank ℝ E) κ h x y *
          (geodesicIntegral I α x y * geodesicIntegral I β x y)
          ∂(TauCeti.riemannianVolume I M) ∂(TauCeti.riemannianVolume I M) -
        h ^ 2 * (kernelMomentTwo (Module.finrank ℝ E) κ / (Module.finrank ℝ E : ℝ)) *
          formL2Inner I α β| ≤
        C * h ^ 4 := by
  let d := Module.finrank ℝ E
  let μ := TauCeti.riemannianVolume I M
  obtain ⟨r₀, hr₀, hr₀_inj⟩ := exists_pos_radius_twice_lt_inj (I := I) (M := M)
  obtain ⟨C₀, hC₀_nn, hloc⟩ := shortRange_kernel_localization (I := I) hd hκ α β
  have hμ_fin : IsFiniteMeasure μ := CompactSpace.isFiniteMeasure
  refine ⟨C₀ * μ.real Set.univ, mul_nonneg hC₀_nn measureReal_nonneg, ?_⟩
  filter_upwards [hloc, Ioo_mem_nhdsGT hr₀] with h hloc_h hh_mem
  have hh_inj := ofReal_lt_inj_of_le (I := I) hr₀_inj hr₀ hh_mem.2.le
  have hg_int : Integrable (fun x : M ↦ ∫ y, bandwidthKernel d κ h x y *
      (geodesicIntegral I α x y * geodesicIntegral I β x y) ∂μ) μ := by
    simpa [mul_one] using integrable_outer_kernel_mul_bounded_geodesic (I := I) hκ α β
      hh_mem.1 hh_inj (W := fun _ _ ↦ (1 : ℝ)) measurable_const zero_le_one (fun _ _ ↦ by simp)
  have hf_int : Integrable (fun x : M ↦ h ^ 2 * (kernelMomentTwo d κ / (d : ℝ)) *
      TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x)) μ :=
    ((continuous_alternatingFormInner_apply_local (I := I) α β).const_mul
      _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [formL2Inner_def, ← integral_const_mul, ← integral_sub hg_int hf_int]
  calc _ ≤ ∫ x, |(∫ y, bandwidthKernel d κ h x y *
          (geodesicIntegral I α x y * geodesicIntegral I β x y) ∂μ) -
          h ^ 2 * (kernelMomentTwo d κ / (d : ℝ)) *
            TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _x : M, C₀ * h ^ 4 ∂μ :=
        integral_mono (hg_int.sub hf_int).abs (integrable_const _) (fun x ↦ hloc_h x)
    _ = C₀ * μ.real Set.univ * h ^ 4 := by rw [integral_const, smul_eq_mul]; ring

/-- **Corollary A.3 (Continuum pairwise formula under uniform sampling)**
(`circular-convergence.tex`, lines 174–194). -/
theorem continuum_pairwise_formula_uniform
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (hm₂ : 0 < kernelMomentTwo (Module.finrank ℝ E) κ)
    (α β : TauCeti.SmoothForm I M ℝ 1) :
    Tendsto
      (fun h : ℝ ↦
        ((Module.finrank ℝ E : ℝ) / (kernelMomentTwo (Module.finrank ℝ E) κ * h ^ 2)) *
          ∫ x, ∫ y, bandwidthKernel (Module.finrank ℝ E) κ h x y *
            (geodesicIntegral I α x y * geodesicIntegral I β x y)
            ∂(TauCeti.riemannianVolume I M) ∂(TauCeti.riemannianVolume I M))
      (𝓝[>] (0 : ℝ)) (𝓝 (formL2Inner I α β)) := by
  let d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  obtain ⟨C, _, hexp⟩ := continuum_pairwise_uniform_expansion (I := I) hd hκ α β
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hexp, self_mem_nhdsWithin,
    (tendsto_const_mul_sq_nhdsGT ((d : ℝ) / kernelMomentTwo d κ * C)).eventually
      (gt_mem_nhds hε)] with h hexp_h (hh : 0 < h) hlt
  rw [Real.dist_eq]
  have hdiff : ((d : ℝ) / (kernelMomentTwo d κ * h ^ 2)) *
        (∫ x, ∫ y, bandwidthKernel d κ h x y *
          (geodesicIntegral I α x y * geodesicIntegral I β x y)
          ∂(TauCeti.riemannianVolume I M) ∂(TauCeti.riemannianVolume I M)) -
        formL2Inner I α β =
      ((d : ℝ) / (kernelMomentTwo d κ * h ^ 2)) *
        ((∫ x, ∫ y, bandwidthKernel d κ h x y *
          (geodesicIntegral I α x y * geodesicIntegral I β x y)
          ∂(TauCeti.riemannianVolume I M) ∂(TauCeti.riemannianVolume I M)) -
          h ^ 2 * (kernelMomentTwo d κ / (d : ℝ)) * formL2Inner I α β) := by
    dsimp only [d]; field_simp [hm₂.ne', hd_pos.ne', (pow_pos hh 2).ne']
  rw [hdiff, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ ((d : ℝ) / (kernelMomentTwo d κ * h ^ 2)) * (C * h ^ 4) :=
        mul_le_mul_of_nonneg_left hexp_h (by positivity)
    _ = ((d : ℝ) / kernelMomentTwo d κ * C) * h ^ 2 := by
        field_simp [hm₂.ne', hd_pos.ne', (pow_pos hh 2).ne']
    _ < ε := hlt

/-! ### 5. Sampling Density Measure, Kernel-Mass Expansion (Lemma A.4) & Density Ratio -/

variable (I) in
/-- The sampling measure `dν = π dμ` with density `π` relative to `TauCeti.riemannianVolume I M`
(`circular-convergence.tex`, eq. (198)). -/
noncomputable def densityMeasure («π» : M → ℝ) : Measure M :=
  (TauCeti.riemannianVolume I M).withDensity (fun z ↦ ENNReal.ofReal («π» z))

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem densityMeasure_def («π» : M → ℝ) :
    densityMeasure I «π» =
      (TauCeti.riemannianVolume I M).withDensity (fun z ↦ ENNReal.ofReal («π» z)) := by rfl

variable (I) in
/-- The continuum kernel density `q_h(x) = ∫ K_h(x, z) dν(z)` (`circular-convergence.tex`,
eq. (202)). -/
noncomputable def kernelDensity (κ : ℝ → ℝ) («π» : M → ℝ) (h : ℝ) (x : M) : ℝ :=
  contKernelMass (densityMeasure I «π») (bandwidthKernel (Module.finrank ℝ E) κ h) x

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem kernelDensity_def (κ : ℝ → ℝ) («π» : M → ℝ) (h : ℝ) :
    kernelDensity I κ «π» h =
      contKernelMass (densityMeasure I «π») (bandwidthKernel (Module.finrank ℝ E) κ h) := by rfl

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
@[simp]
theorem kernelDensity_apply (κ : ℝ → ℝ) («π» : M → ℝ) (h : ℝ) (x : M) :
    kernelDensity I κ «π» h x =
      ∫ z, bandwidthKernel (Module.finrank ℝ E) κ h x z ∂(densityMeasure I «π») := by
  rw [kernelDensity_def, contKernelMass_apply]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem integral_densityMeasure_eq {«π» : M → ℝ} (hπ_cont : Continuous «π»)
    (hπ_nn : ∀ x, 0 ≤ «π» x) (f : M → ℝ) :
    ∫ z, f z ∂(densityMeasure I «π») =
      ∫ z, «π» z * f z ∂(TauCeti.riemannianVolume I M) := by
  have hm : Measurable (fun z : M ↦ ENNReal.ofReal («π» z)) :=
    ENNReal.continuous_ofReal.measurable.comp hπ_cont.measurable
  rw [densityMeasure_def, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hπ_nn z), smul_eq_mul]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem kernelDensity_eq_integral_riemannianVolume {κ : ℝ → ℝ} {«π» : M → ℝ}
    (hπ_cont : Continuous «π») (hπ_nn : ∀ x, 0 ≤ «π» x) (h : ℝ) (x : M) :
    kernelDensity I κ «π» h x =
      ∫ z, bandwidthKernel (Module.finrank ℝ E) κ h x z * «π» z
        ∂(TauCeti.riemannianVolume I M) := by
  rw [kernelDensity_apply, integral_densityMeasure_eq (I := I) hπ_cont hπ_nn]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)

/-- **Lemma A.4 (Kernel-mass expansion)** (`circular-convergence.tex`, lines 204–240). -/
theorem kernel_mass_expansion
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    {«π» : M → ℝ} (hπ : ContMDiff I 𝓘(ℝ, ℝ) 2 «π») (hπ_nn : ∀ x, 0 ≤ «π» x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ x : M,
      |kernelDensity I κ «π» h x - kernelMomentZero (Module.finrank ℝ E) κ * «π» x| ≤
        C * h ^ 2 := by
  let d := Module.finrank ℝ E
  let V := EuclideanSpace ℝ (Fin d)
  obtain ⟨r₀, hr₀, hr₀_inj⟩ := exists_pos_radius_twice_lt_inj (I := I) (M := M)
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    exists_uniform_density_mul_normalJacobian_taylor (I := I) hπ hr₀ hr₀_inj
  refine ⟨C₁ * kernelMoment d 2 κ, mul_nonneg hC₁_nn (kernelMoment_nonneg hκ), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr₀] with h hh_mem x
  have hh : 0 < h := hh_mem.1
  have hh_le : h ≤ r₀ := hh_mem.2.le
  have hh_inj := ofReal_lt_inj_of_le (I := I) hr₀_inj hr₀ hh_le
  let b := tangentOrthonormalBasis (I := I) x
  obtain ⟨L, hL⟩ := hC₁ x b
  let R : V → ℝ := fun u ↦ «π» (normalExp I x b u) * normalJacobian I x b u - «π» x - L u
  have hLHS : kernelDensity I κ «π» h x =
      ∫ u in Metric.ball (0 : V) h,
        ((h ^ d)⁻¹ * κ (‖u‖ / h)) * («π» (normalExp I x b u) * normalJacobian I x b u) ∂volume := by
    rw [kernelDensity_eq_integral_riemannianVolume (I := I) hπ.continuous hπ_nn]
    simp only [bandwidthKernel_apply]
    rw [integral_kernel_mul_eq_normalCoords (I := I) hκ x b hh hh_inj «π»]
    exact setIntegral_congr_fun measurableSet_ball fun u _ ↦ by ring
  have hR_cont : ContinuousOn R (Metric.ball 0 h) :=
    (((hπ.continuous.comp (contMDiff_normalExp (I := I) x b).continuous).continuousOn.mul
      (continuousOn_normalJacobian_ball (I := I) x b h)).sub continuousOn_const).sub
      L.continuous.continuousOn
  let fc : V → ℝ := fun u ↦ ((h ^ d)⁻¹ * κ (‖u‖ / h)) * «π» x
  let fL : V → ℝ := fun u ↦ ((h ^ d)⁻¹ * κ (‖u‖ / h)) * L u
  let fR : V → ℝ := fun u ↦ ((h ^ d)⁻¹ * κ (‖u‖ / h)) * R u
  have hint_c : IntegrableOn fc (Metric.ball 0 h) volume := by
    have heq : fc = fun u ↦ (((h ^ d)⁻¹ * κ (‖u‖ / h)) * ‖u‖ ^ 0) * «π» x := by ext u; simp [fc]
    rw [heq]; exact (integrableOn_ball_radial_pow hd hh hκ 0).mul_const («π» x)
  have hint_L : IntegrableOn fL (Metric.ball 0 h) volume :=
    integrableOn_ball_kernel_mul_bound hd hκ hh L.continuous.aestronglyMeasurable (C := ‖L‖) 1
      fun u _ ↦ by simpa [pow_one] using L.le_opNorm u
  have hint_R : IntegrableOn fR (Metric.ball 0 h) volume :=
    integrableOn_ball_kernel_mul_bound hd hκ hh (hR_cont.aestronglyMeasurable measurableSet_ball)
      (C := C₁) 2 fun u hu ↦ hL u ((mem_ball_zero_iff.mp hu).le.trans hh_le)
  have hsplit : (fun u : V ↦
        ((h ^ d)⁻¹ * κ (‖u‖ / h)) * («π» (normalExp I x b u) * normalJacobian I x b u)) =
      fun u ↦ (fc u + fL u) + fR u := by ext u; dsimp only [fc, fL, fR, R]; ring
  have hcL : IntegrableOn (fun u ↦ fc u + fL u) (Metric.ball 0 h) volume := hint_c.add hint_L
  have hint_split : ∫ u in Metric.ball (0 : V) h, ((fc u + fL u) + fR u) ∂volume =
      (∫ u in Metric.ball (0 : V) h, fc u ∂volume) +
      (∫ u in Metric.ball (0 : V) h, fL u ∂volume) +
      (∫ u in Metric.ball (0 : V) h, fR u ∂volume) := by
    rw [integral_add hcL hint_R, integral_add hint_c hint_L]
  have hc_eval : ∫ u in Metric.ball (0 : V) h, fc u ∂volume = kernelMomentZero d κ * «π» x := by
    dsimp only [fc]; rw [integral_mul_const, setIntegral_ball_radial_zero hd hh hκ]
  rw [hLHS, hsplit, hint_split, hc_eval,
    setIntegral_ball_radial_odd_eq_zero h κ (fun u ↦ map_neg L u), add_zero, add_sub_cancel_left]
  exact abs_integral_ball_kernel_mul_le hd hκ hh hint_R 2
    fun u hu ↦ hL u ((mem_ball_zero_iff.mp hu).le.trans hh_le)

/-- Uniform positive lower and finite upper bounds for `q_h(x)` as `h → 0⁺` when `π > 0`
(`circular-convergence.tex`, line 242). -/
theorem exists_bounds_kernelDensity
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (hm₂ : 0 < kernelMomentTwo (Module.finrank ℝ E) κ)
    {«π» : M → ℝ} (hπ : ContMDiff I 𝓘(ℝ, ℝ) 2 «π») (hπ_pos : ∀ x, 0 < «π» x) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧ ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ x : M,
      c₀ ≤ kernelDensity I κ «π» h x ∧ kernelDensity I κ «π» h x ≤ C₀ := by
  let d := Module.finrank ℝ E
  have hm₀ : 0 < kernelMomentZero d κ := kernelMomentZero_pos_of_two_pos hd hκ hm₂
  obtain ⟨C, _, hexp⟩ := kernel_mass_expansion (I := I) hd hκ hπ (fun x ↦ (hπ_pos x).le)
  by_cases hne : Nonempty M
  · obtain ⟨xmin, -, hmin⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hπ.continuous.continuousOn
    obtain ⟨xmax, -, hmax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hπ.continuous.continuousOn
    let c₀ : ℝ := kernelMomentZero d κ * «π» xmin / 2
    let C₀ : ℝ := kernelMomentZero d κ * «π» xmax + c₀
    have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; have := hπ_pos xmin; positivity
    refine ⟨c₀, C₀, hc₀_pos, by dsimp only [C₀]; linarith [mul_nonneg hm₀.le (hπ_pos xmax).le], ?_⟩
    filter_upwards [hexp,
      ((tendsto_const_mul_sq_nhdsGT C).eventually (gt_mem_nhds hc₀_pos)).mono
        fun _ hlt ↦ hlt.le] with h hexp_h hsmall_h x
    have habs := abs_le.mp ((hexp_h x).trans hsmall_h)
    have hlo := mul_le_mul_of_nonneg_left (hmin (mem_univ x)) hm₀.le
    have hhi := mul_le_mul_of_nonneg_left (hmax (mem_univ x)) hm₀.le
    have hc₀_def : 2 * c₀ = kernelMomentZero d κ * «π» xmin := by dsimp only [c₀]; ring
    have hC₀_def : C₀ = kernelMomentZero d κ * «π» xmax + c₀ := rfl
    constructor <;> linarith
  · exact ⟨1, 1, zero_lt_one, le_rfl, Eventually.of_forall fun _ x ↦ False.elim (hne ⟨x⟩)⟩

/-- Uniform $O(h^2)$ expansion of the density correction ratio `m₀ π(x) / q_h(x)`
(`circular-convergence.tex`, eq. `eq:density-ratio-expansion`, lines 242–247). -/
theorem density_ratio_expansion
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (hm₂ : 0 < kernelMomentTwo (Module.finrank ℝ E) κ)
    {«π» : M → ℝ} (hπ : ContMDiff I 𝓘(ℝ, ℝ) 2 «π») (hπ_pos : ∀ x, 0 < «π» x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ x : M,
      |(kernelMomentZero (Module.finrank ℝ E) κ * «π» x) / kernelDensity I κ «π» h x - 1| ≤
        C * h ^ 2 := by
  let d := Module.finrank ℝ E
  obtain ⟨C₁, hC₁_nn, hexp⟩ := kernel_mass_expansion (I := I) hd hκ hπ (fun x ↦ (hπ_pos x).le)
  obtain ⟨c₀, _, hc₀_pos, _, hbd⟩ := exists_bounds_kernelDensity (I := I) hd hκ hm₂ hπ hπ_pos
  refine ⟨C₁ / c₀, div_nonneg hC₁_nn hc₀_pos.le, ?_⟩
  filter_upwards [hexp, hbd] with h hexp_h hbd_h x
  have hq_pos : 0 < kernelDensity I κ «π» h x := lt_of_lt_of_le hc₀_pos (hbd_h x).1
  have hsub : (kernelMomentZero d κ * «π» x) / kernelDensity I κ «π» h x - 1 =
      -(kernelDensity I κ «π» h x - kernelMomentZero d κ * «π» x) /
        kernelDensity I κ «π» h x := by field_simp [hq_pos.ne']; ring
  rw [hsub, abs_div, abs_neg, abs_of_pos hq_pos]
  calc _ ≤ (C₁ * h ^ 2) / c₀ := div_le_div₀ (by positivity) (hexp_h x) hc₀_pos (hbd_h x).1
    _ = (C₁ / c₀) * h ^ 2 := by ring

/-! ### 6. Density-Corrected Continuum Formula & Deterministic Bias (Cor. A.5, Prop. A.6) -/

variable (I) in
/-- The density-corrected continuum comparison functional $I_h(\alpha, \beta)$
(`circular-convergence.tex`, eq. (332)–(338)). -/
noncomputable def continuumInnerFunctional (κ : ℝ → ℝ) («π» : M → ℝ) (h : ℝ)
    (α β : TauCeti.SmoothForm I M ℝ 1) : ℝ :=
  contFunctional (densityMeasure I «π»)
    ((Module.finrank ℝ E : ℝ) * (kernelMomentZero (Module.finrank ℝ E) κ) ^ 2 /
      (kernelMomentTwo (Module.finrank ℝ E) κ * h ^ 2))
    (bandwidthKernel (Module.finrank ℝ E) κ h)
    (geodesicIntegral I α) (geodesicIntegral I β)

omit [I.Boundaryless] [IsRiemannianManifold I M] in
theorem continuumInnerFunctional_def (κ : ℝ → ℝ) («π» : M → ℝ) (h : ℝ)
    (α β : TauCeti.SmoothForm I M ℝ 1) :
    continuumInnerFunctional I κ «π» h α β =
      contFunctional (densityMeasure I «π»)
        ((Module.finrank ℝ E : ℝ) * (kernelMomentZero (Module.finrank ℝ E) κ) ^ 2 /
          (kernelMomentTwo (Module.finrank ℝ E) κ * h ^ 2))
        (bandwidthKernel (Module.finrank ℝ E) κ h)
        (geodesicIntegral I α) (geodesicIntegral I β) := by rfl

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Rewrite $I_h(\alpha, \beta)$ against Riemannian volume bringing out the density ratios
$(m_0 \pi(x) / q_h(x))(m_0 \pi(y) / q_h(y))$ (`circular-convergence.tex`, eq. (266)–(272)). -/
theorem continuumInnerFunctional_eq_riemannianVolume {κ : ℝ → ℝ} {«π» : M → ℝ}
    (hπ_cont : Continuous «π») (hπ_nn : ∀ x, 0 ≤ «π» x) (h : ℝ)
    (α β : TauCeti.SmoothForm I M ℝ 1) :
    continuumInnerFunctional I κ «π» h α β =
      ((Module.finrank ℝ E : ℝ) / (kernelMomentTwo (Module.finrank ℝ E) κ * h ^ 2)) *
        ∫ x, ∫ y, bandwidthKernel (Module.finrank ℝ E) κ h x y *
          (((kernelMomentZero (Module.finrank ℝ E) κ * «π» x) / kernelDensity I κ «π» h x) *
            ((kernelMomentZero (Module.finrank ℝ E) κ * «π» y) / kernelDensity I κ «π» h y)) *
          (geodesicIntegral I α x y * geodesicIntegral I β x y)
          ∂(TauCeti.riemannianVolume I M) ∂(TauCeti.riemannianVolume I M) := by
  let d := Module.finrank ℝ E
  let m₀ := kernelMomentZero d κ
  let m₂ := kernelMomentTwo d κ
  rw [continuumInnerFunctional_def, contFunctional_def]
  simp only [uKernel_apply]
  rw [integral_densityMeasure_eq (I := I) hπ_cont hπ_nn, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [integral_densityMeasure_eq (I := I) hπ_cont hπ_nn, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change «π» x * («π» y * (((d : ℝ) * m₀ ^ 2 / (m₂ * h ^ 2)) *
      (bandwidthKernel d κ h x y / (kernelDensity I κ «π» h x * kernelDensity I κ «π» h y)) *
      (geodesicIntegral I α x y * geodesicIntegral I β x y))) =
    ((d : ℝ) / (m₂ * h ^ 2)) * (bandwidthKernel d κ h x y *
      (m₀ * «π» x / kernelDensity I κ «π» h x * (m₀ * «π» y / kernelDensity I κ «π» h y)) *
      (geodesicIntegral I α x y * geodesicIntegral I β x y))
  ring

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private theorem measurable_kernelDensity {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    {«π» : M → ℝ} (hπ_cont : Continuous «π») (hπ_nn : ∀ x, 0 ≤ «π» x) (h : ℝ) :
    Measurable (kernelDensity I κ «π» h) := by
  have heq : kernelDensity I κ «π» h = fun x ↦
      ∫ z, bandwidthKernel (Module.finrank ℝ E) κ h x z * «π» z
        ∂(TauCeti.riemannianVolume I M) :=
    funext fun x ↦ kernelDensity_eq_integral_riemannianVolume (I := I) hπ_cont hπ_nn h x
  rw [heq]
  exact ((measurable_bandwidthKernel (M := M) (Module.finrank ℝ E) hκ h).mul
    (hπ_cont.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable

private theorem exists_uniform_kernel_integral_bound
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ x : M,
      ∫ y, bandwidthKernel (Module.finrank ℝ E) κ h x y ∂(TauCeti.riemannianVolume I M) ≤ C_K := by
  have h1 : ContMDiff I 𝓘(ℝ, ℝ) 2 (fun _ : M ↦ (1 : ℝ)) := contMDiff_const
  obtain ⟨C, hC_nn, hexp⟩ := kernel_mass_expansion (I := I) hd hκ h1 (fun _ ↦ zero_le_one)
  refine ⟨kernelMomentZero (Module.finrank ℝ E) κ + C,
    add_nonneg (by rw [kernelMomentZero_eq_kernelMoment]; exact kernelMoment_nonneg hκ) hC_nn, ?_⟩
  filter_upwards [hexp, Ioo_mem_nhdsGT zero_lt_one] with h hexp_h hh_mem x
  have hq : kernelDensity I κ (fun _ : M ↦ (1 : ℝ)) h x =
      ∫ y, bandwidthKernel (Module.finrank ℝ E) κ h x y ∂(TauCeti.riemannianVolume I M) := by
    rw [kernelDensity_eq_integral_riemannianVolume (I := I) continuous_const (fun _ ↦ zero_le_one)]
    simp
  have habs := hexp_h x; rw [hq, mul_one, abs_le] at habs
  have hh2 : h ^ 2 ≤ 1 := by nlinarith [hh_mem.1, hh_mem.2]
  nlinarith [habs.2]

private theorem abs_double_integral_kernel_err_le {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (α β : TauCeti.SmoothForm I M ℝ 1) {r₀ h B_α B_β C_K C_W : ℝ}
    (hh : 0 < h) (hh_le : h ≤ r₀)
    (hh_inj : ENNReal.ofReal h < TauCeti.Manifold.injectivityRadius I M)
    (hBα_nn : 0 ≤ B_α) (hBα : ∀ x y, dist x y ≤ r₀ → |geodesicIntegral I α x y| ≤ B_α * dist x y)
    (hBβ_nn : 0 ≤ B_β) (hBβ : ∀ x y, dist x y ≤ r₀ → |geodesicIntegral I β x y| ≤ B_β * dist x y)
    (hKbd : ∀ x, ∫ y, bandwidthKernel (Module.finrank ℝ E) κ h x y
      ∂(TauCeti.riemannianVolume I M) ≤ C_K)
    {W : M → M → ℝ} (hW_meas : Measurable (Function.uncurry W)) (hCW_nn : 0 ≤ C_W)
    (hW_bd : ∀ x y, |W x y| ≤ C_W * h ^ 2) :
    |∫ x, ∫ y, bandwidthKernel (Module.finrank ℝ E) κ h x y * W x y *
        (geodesicIntegral I α x y * geodesicIntegral I β x y)
        ∂(TauCeti.riemannianVolume I M) ∂(TauCeti.riemannianVolume I M)| ≤
      C_W * B_α * B_β * C_K * (TauCeti.riemannianVolume I M).real Set.univ * h ^ 4 := by
  let d := Module.finrank ℝ E
  let μ := TauCeti.riemannianVolume I M
  have hμ_fin : IsFiniteMeasure μ := CompactSpace.isFiniteMeasure
  have hint_o := integrable_outer_kernel_mul_bounded_geodesic (I := I) hκ α β hh hh_inj hW_meas
    (by positivity) hW_bd
  calc _ ≤ ∫ x, |∫ y, bandwidthKernel d κ h x y * W x y *
          (geodesicIntegral I α x y * geodesicIntegral I β x y) ∂μ| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _x : M, C_W * B_α * B_β * C_K * h ^ 4 ∂μ := by
        refine integral_mono hint_o.abs (integrable_const _) fun x ↦ ?_
        have hint_y := integrable_kernel_mul_bounded_geodesic (I := I) hκ α β hh hh_inj hW_meas
          (by positivity) hW_bd x
        calc _ ≤ ∫ y, |bandwidthKernel d κ h x y * W x y *
                (geodesicIntegral I α x y * geodesicIntegral I β x y)| ∂μ :=
              abs_integral_le_integral_abs
          _ ≤ ∫ y, (C_W * B_α * B_β * h ^ 4) * bandwidthKernel d κ h x y ∂μ := by
              refine integral_mono hint_y.abs
                ((integrable_bandwidthKernel_right (I := I) hκ hh x).const_mul _) fun y ↦ ?_
              have hle := abs_kernel_mul_W_geodesic_le (I := I) hκ α β hh hh_le hBα_nn hBα hBβ_nn
                hBβ (by positivity) hW_bd x y
              have heq : C_W * h ^ 2 * B_α * B_β * h ^ 2 = C_W * B_α * B_β * h ^ 4 := by ring
              rwa [heq] at hle
          _ = (C_W * B_α * B_β * h ^ 4) * ∫ y, bandwidthKernel d κ h x y ∂μ :=
              integral_const_mul _ _
          _ ≤ (C_W * B_α * B_β * h ^ 4) * C_K := mul_le_mul_of_nonneg_left (hKbd x) (by positivity)
          _ = C_W * B_α * B_β * C_K * h ^ 4 := by ring
    _ = C_W * B_α * B_β * C_K * μ.real Set.univ * h ^ 4 := by
        rw [integral_const, smul_eq_mul]; ring

/-! ### 7. Appendix B: Generalized Density Exponent `a ∈ ℝ` and Uniqueness of `a = 1` -/

variable (I) in
/-- The generalized density-exponent continuum functional $I_h^{(a)}(\alpha, \beta)$
(`appendix.tex`, eq. (17)–(22)). -/
noncomputable def generalizedExponentFunctional (κ : ℝ → ℝ) («π» : M → ℝ) (a h : ℝ)
    (α β : TauCeti.SmoothForm I M ℝ 1) : ℝ :=
  ((Module.finrank ℝ E : ℝ) * (kernelMomentZero (Module.finrank ℝ E) κ) ^ (2 * a) /
    (kernelMomentTwo (Module.finrank ℝ E) κ * h ^ 2)) *
    ∫ x, ∫ y, (bandwidthKernel (Module.finrank ℝ E) κ h x y /
        ((kernelDensity I κ «π» h x) ^ a * (kernelDensity I κ «π» h y) ^ a)) *
      (geodesicIntegral I α x y * geodesicIntegral I β x y)
      ∂(densityMeasure I «π») ∂(densityMeasure I «π»)

omit [I.Boundaryless] [IsRiemannianManifold I M] in
theorem generalizedExponentFunctional_def (κ : ℝ → ℝ) («π» : M → ℝ) (a h : ℝ)
    (α β : TauCeti.SmoothForm I M ℝ 1) :
    generalizedExponentFunctional I κ «π» a h α β =
      ((Module.finrank ℝ E : ℝ) * (kernelMomentZero (Module.finrank ℝ E) κ) ^ (2 * a) /
        (kernelMomentTwo (Module.finrank ℝ E) κ * h ^ 2)) *
        ∫ x, ∫ y, (bandwidthKernel (Module.finrank ℝ E) κ h x y /
            ((kernelDensity I κ «π» h x) ^ a * (kernelDensity I κ «π» h y) ^ a)) *
          (geodesicIntegral I α x y * geodesicIntegral I β x y)
          ∂(densityMeasure I «π») ∂(densityMeasure I «π») := by rfl

omit [I.Boundaryless] [IsRiemannianManifold I M] in
theorem generalizedExponentFunctional_one (κ : ℝ → ℝ) («π» : M → ℝ) (h : ℝ)
    (α β : TauCeti.SmoothForm I M ℝ 1) :
    generalizedExponentFunctional I κ «π» 1 h α β =
      continuumInnerFunctional I κ «π» h α β := by
  rw [generalizedExponentFunctional_def, continuumInnerFunctional_def, contFunctional_def]
  simp only [uKernel_apply, mul_one, Real.rpow_one, Real.rpow_two]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change _ = _ * (bandwidthKernel _ κ h x y / (kernelDensity I κ «π» h x *
    kernelDensity I κ «π» h y)) * _
  ring

private theorem generalizedExponentFunctional_bound
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (hm₂ : 0 < kernelMomentTwo (Module.finrank ℝ E) κ)
    {«π» : M → ℝ} (hπ : ContMDiff I 𝓘(ℝ, ℝ) 2 «π») (hπ_pos : ∀ x, 0 < «π» x)
    (a : ℝ) (α β : TauCeti.SmoothForm I M ℝ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      |generalizedExponentFunctional I κ «π» a h α β -
        ∫ x, («π» x) ^ (2 - 2 * a) *
          TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x)
          ∂(TauCeti.riemannianVolume I M)| ≤ C * h ^ 2 := by
  let d := Module.finrank ℝ E
  let μ := TauCeti.riemannianVolume I M
  let m₀ := kernelMomentZero d κ
  let m₂ := kernelMomentTwo d κ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hm₀_pos : 0 < m₀ := kernelMomentZero_pos_of_two_pos hd hκ hm₂
  have hμ_fin : IsFiniteMeasure μ := CompactSpace.isFiniteMeasure
  let w : M → ℝ := fun x ↦ («π» x) ^ (1 - a)
  have hw : ContMDiff I 𝓘(ℝ, ℝ) 2 w := contMDiff_rpow_const_of_pos (I := I) hπ hπ_pos (1 - a)
  obtain ⟨M_w0, hMw0⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuous.continuousOn
  let M_w : ℝ := max M_w0 0
  have hMw_nn : 0 ≤ M_w := le_max_right _ _
  have hw_bd : ∀ x, |w x| ≤ M_w := fun x ↦ by
    have := hMw0 x (mem_univ _); rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  obtain ⟨r₀, hr₀, hr₀_inj⟩ := exists_pos_radius_twice_lt_inj (I := I) (M := M)
  have hr₀_lt_inj := ofReal_lt_inj_of_le (I := I) hr₀_inj hr₀ le_rfl
  obtain ⟨C_wloc, hCwloc_nn, hwloc⟩ := shortRange_weighted_kernel_localization (I := I) hd hκ hw α β
  obtain ⟨C_r, hCr_nn, hrat⟩ := density_ratio_expansion (I := I) hd hκ hm₂ hπ hπ_pos
  obtain ⟨c₀, _, hc₀_pos, _, hqbd⟩ := exists_bounds_kernelDensity (I := I) hd hκ hm₂ hπ hπ_pos
  obtain ⟨C_K, hCK_nn, hKbd⟩ := exists_uniform_kernel_integral_bound (I := I) (M := M) hd hκ
  obtain ⟨B_α, hBα_nn, hBα⟩ := exists_bound_geodesicIntegral (I := I) α hr₀ hr₀_lt_inj
  obtain ⟨B_β, hBβ_nn, hBβ⟩ := exists_bound_geodesicIntegral (I := I) β hr₀ hr₀_lt_inj
  obtain ⟨K_a, hKa_nn, hKa⟩ := abs_rpow_sub_one_le_near_one a
  let C_ra : ℝ := K_a * C_r
  let C_ε : ℝ := 2 * C_ra + C_ra ^ 2
  let C_tot : ℝ := ((d : ℝ) / m₂) *
    (M_w * C_wloc * μ.real Set.univ + C_ε * M_w ^ 2 * B_α * B_β * C_K * μ.real Set.univ)
  refine ⟨C_tot, by positivity, ?_⟩
  have hsmall_r : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), C_r * h ^ 2 ≤ 1 / 2 :=
    ((tendsto_const_mul_sq_nhdsGT C_r).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hlt ↦ hlt.le
  filter_upwards [hwloc, hrat, hqbd, hKbd, hsmall_r,
    Ioo_mem_nhdsGT (lt_min hr₀ zero_lt_one)] with
      h hwloc_h hrat_h hqbd_h hKbd_h hsmall_h hh_mem
  have hh : 0 < h := hh_mem.1
  have hh_le_r₀ : h ≤ r₀ := hh_mem.2.le.trans (min_le_left _ _)
  have hh_le_1 : h ≤ 1 := hh_mem.2.le.trans (min_le_right _ _)
  have hh_inj := ofReal_lt_inj_of_le (I := I) hr₀_inj hr₀ hh_le_r₀
  let ρ : M → ℝ := fun x ↦ (m₀ * «π» x) / kernelDensity I κ «π» h x
  let ρa : M → ℝ := fun x ↦ (ρ x) ^ a
  let ε : M → M → ℝ := fun x y ↦ ρa x * ρa y - 1
  have hρa_bd : ∀ x : M, |ρa x - 1| ≤ C_ra * h ^ 2 := fun x ↦ by
    have h1 := abs_le.mp ((hrat_h x).trans hsmall_h)
    calc |ρa x - 1| ≤ K_a * |ρ x - 1| := hKa (ρ x) (by linarith) (by linarith)
      _ ≤ K_a * (C_r * h ^ 2) := mul_le_mul_of_nonneg_left (hrat_h x) hKa_nn
      _ = C_ra * h ^ 2 := by dsimp only [C_ra]; ring
  have hε_bd : ∀ x y : M, |ε x y| ≤ C_ε * h ^ 2 := fun x y ↦
    abs_prod_sub_one_le (by positivity) hh.le hh_le_1 (hρa_bd x) (hρa_bd y)
  have hrew : generalizedExponentFunctional I κ «π» a h α β =
      ((d : ℝ) / (m₂ * h ^ 2)) *
        ∫ x, ∫ y, bandwidthKernel d κ h x y * (w x * w y * (ρa x * ρa y)) *
          (geodesicIntegral I α x y * geodesicIntegral I β x y) ∂μ ∂μ := by
    have hfac : ∀ z : M, w z * ρa z = m₀ ^ a * «π» z / (kernelDensity I κ «π» h z) ^ a := fun z ↦ by
      have hqz := lt_of_lt_of_le hc₀_pos (hqbd_h z).1
      dsimp only [ρa, ρ, w]
      rw [Real.div_rpow (mul_nonneg hm₀_pos.le (hπ_pos z).le) hqz.le,
        Real.mul_rpow hm₀_pos.le (hπ_pos z).le, mul_div_assoc', ← mul_assoc,
        mul_comm ((«π» z) ^ (1 - a)), mul_assoc, ← Real.rpow_add (hπ_pos z), sub_add_cancel,
        Real.rpow_one]
    have hm₀2a : m₀ ^ (2 * a) = m₀ ^ a * m₀ ^ a := by rw [← Real.rpow_add hm₀_pos, two_mul]
    rw [generalizedExponentFunctional_def, integral_densityMeasure_eq (I := I) hπ.continuous
      (fun x ↦ (hπ_pos x).le), ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [integral_densityMeasure_eq (I := I) hπ.continuous (fun x ↦ (hπ_pos x).le),
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
    have hprod : w x * w y * (ρa x * ρa y) = m₀ ^ (2 * a) * «π» x * «π» y /
        ((kernelDensity I κ «π» h x) ^ a * (kernelDensity I κ «π» h y) ^ a) := by
      have : w x * w y * (ρa x * ρa y) = (w x * ρa x) * (w y * ρa y) := by ring
      rw [this, hfac x, hfac y, div_mul_div_comm, hm₀2a]; ring
    rw [hprod]
    change ((d : ℝ) * m₀ ^ (2 * a) / (m₂ * h ^ 2)) * («π» x * («π» y *
        (bandwidthKernel d κ h x y /
          ((kernelDensity I κ «π» h x) ^ a * (kernelDensity I κ «π» h y) ^ a) *
          (geodesicIntegral I α x y * geodesicIntegral I β x y)))) = _
    ring
  have hρa_meas : Measurable ρa :=
    ((measurable_const.mul hπ.continuous.measurable).div
      (measurable_kernelDensity (I := I) hκ hπ.continuous (fun x ↦ (hπ_pos x).le) h)).pow_const a
  have hWm_meas : Measurable (Function.uncurry fun x y : M ↦ w x * w y) :=
    (hw.continuous.measurable.comp measurable_fst).mul
      (hw.continuous.measurable.comp measurable_snd)
  have hWe_meas : Measurable (Function.uncurry fun x y : M ↦ w x * w y * ε x y) :=
    hWm_meas.mul
      (((hρa_meas.comp measurable_fst).mul (hρa_meas.comp measurable_snd)).sub measurable_const)
  have hWm_bd : ∀ x y : M, |w x * w y| ≤ M_w ^ 2 := fun x y ↦ by
    rw [abs_mul, sq]; exact mul_le_mul (hw_bd x) (hw_bd y) (abs_nonneg _) hMw_nn
  have hWe_bd : ∀ x y : M, |w x * w y * ε x y| ≤ (C_ε * M_w ^ 2) * h ^ 2 := fun x y ↦ by
    rw [abs_mul]
    calc _ ≤ M_w ^ 2 * (C_ε * h ^ 2) :=
          mul_le_mul (hWm_bd x y) (hε_bd x y) (abs_nonneg _) (by positivity)
      _ = (C_ε * M_w ^ 2) * h ^ 2 := by ring
  let I_main : ℝ := ∫ x, ∫ y, bandwidthKernel d κ h x y * (w x * w y) *
      (geodesicIntegral I α x y * geodesicIntegral I β x y) ∂μ ∂μ
  let I_err : ℝ := ∫ x, ∫ y, bandwidthKernel d κ h x y * (w x * w y * ε x y) *
      (geodesicIntegral I α x y * geodesicIntegral I β x y) ∂μ ∂μ
  have ho1 := integrable_outer_kernel_mul_bounded_geodesic (I := I) hκ α β hh hh_inj
    hWm_meas (by positivity) hWm_bd
  have ho2 := integrable_outer_kernel_mul_bounded_geodesic (I := I) hκ α β hh hh_inj
    hWe_meas (by positivity) hWe_bd
  have hsplit : ∫ x, ∫ y, bandwidthKernel d κ h x y * (w x * w y * (ρa x * ρa y)) *
        (geodesicIntegral I α x y * geodesicIntegral I β x y) ∂μ ∂μ = I_main + I_err := by
    rw [← integral_add ho1 ho2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [← integral_add
      (integrable_kernel_mul_bounded_geodesic (I := I) hκ α β hh hh_inj hWm_meas
        (by positivity) hWm_bd x)
      (integrable_kernel_mul_bounded_geodesic (I := I) hκ α β hh hh_inj hWe_meas
        (by positivity) hWe_bd x)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only [ε]; ring)
  let L_target : ℝ := ∫ x, («π» x) ^ (2 - 2 * a) *
      TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x) ∂μ
  have hImain_bd : |I_main - h ^ 2 * (m₂ / (d : ℝ)) * L_target| ≤
      M_w * C_wloc * μ.real Set.univ * h ^ 4 := by
    have hint_t : Integrable (fun x : M ↦ h ^ 2 * (m₂ / (d : ℝ)) * ((«π» x) ^ (2 - 2 * a) *
        TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x))) μ :=
      (((contMDiff_rpow_const_of_pos (I := I) hπ hπ_pos (2 - 2 * a)).continuous.mul
        (continuous_alternatingFormInner_apply_local (I := I) α β)).const_mul
          _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [show h ^ 2 * (m₂ / (d : ℝ)) * L_target = ∫ x, h ^ 2 * (m₂ / (d : ℝ)) *
        ((«π» x) ^ (2 - 2 * a) *
          TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x)) ∂μ from
        (integral_const_mul _ _).symm, ← integral_sub ho1 hint_t]
    calc _ ≤ ∫ x, |(∫ y, bandwidthKernel d κ h x y * (w x * w y) *
            (geodesicIntegral I α x y * geodesicIntegral I β x y) ∂μ) -
            h ^ 2 * (m₂ / (d : ℝ)) * ((«π» x) ^ (2 - 2 * a) *
              TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x))| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _x : M, M_w * C_wloc * h ^ 4 ∂μ := by
          refine integral_mono (ho1.sub hint_t).abs (integrable_const _) fun x ↦ ?_
          have hw2 : («π» x) ^ (2 - 2 * a) = w x * w x := by
            dsimp only [w]; rw [← Real.rpow_add (hπ_pos x)]; congr 1; ring
          have hin : ∫ y, bandwidthKernel d κ h x y * (w x * w y) *
                (geodesicIntegral I α x y * geodesicIntegral I β x y) ∂μ =
              w x * ∫ y, bandwidthKernel d κ h x y * w y *
                (geodesicIntegral I α x y * geodesicIntegral I β x y) ∂μ := by
            rw [← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
          rw [hin, hw2, show w x * (∫ y, bandwidthKernel d κ h x y * w y *
                (geodesicIntegral I α x y * geodesicIntegral I β x y) ∂μ) -
              h ^ 2 * (m₂ / (d : ℝ)) * (w x * w x *
                TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x)) =
              w x * ((∫ y, bandwidthKernel d κ h x y * w y *
                (geodesicIntegral I α x y * geodesicIntegral I β x y) ∂μ) -
                h ^ 2 * (m₂ / (d : ℝ)) * (w x *
                  TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x))) by ring,
            abs_mul]
          calc |w x| * _ ≤ M_w * (C_wloc * h ^ 4) :=
                mul_le_mul (hw_bd x) (hwloc_h x) (abs_nonneg _) hMw_nn
            _ = M_w * C_wloc * h ^ 4 := by ring
      _ = M_w * C_wloc * μ.real Set.univ * h ^ 4 := by rw [integral_const, smul_eq_mul]; ring
  have hIerr_bd := abs_double_integral_kernel_err_le (I := I) hκ α β hh hh_le_r₀ hh_inj
    hBα_nn hBα hBβ_nn hBβ hKbd_h hWe_meas (by positivity) hWe_bd
  rw [hrew, hsplit]
  have hdiff : ((d : ℝ) / (m₂ * h ^ 2)) * (I_main + I_err) - L_target =
      ((d : ℝ) / (m₂ * h ^ 2)) * ((I_main - h ^ 2 * (m₂ / (d : ℝ)) * L_target) + I_err) := by
    dsimp only [m₂, d]; field_simp [hm₂.ne', hd_pos.ne', (pow_pos hh 2).ne']; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ ((d : ℝ) / (m₂ * h ^ 2)) *
          (|I_main - h ^ 2 * (m₂ / (d : ℝ)) * L_target| + |I_err|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ ((d : ℝ) / (m₂ * h ^ 2)) *
          (M_w * C_wloc * μ.real Set.univ * h ^ 4 +
            C_ε * M_w ^ 2 * B_α * B_β * C_K * μ.real Set.univ * h ^ 4) :=
        mul_le_mul_of_nonneg_left (add_le_add hImain_bd hIerr_bd) (by positivity)
    _ = C_tot * h ^ 2 := by
        dsimp only [C_tot, m₂, d]; field_simp [hm₂.ne', hd_pos.ne', (pow_pos hh 2).ne']

/-- Explicit $O(h^2)$ bound for the deterministic bias $|I_h(\alpha, \beta) -
\langle \alpha, \beta \rangle_{L_2(\mu)}|$ (`circular-convergence.tex`, lines 274–289, 360–377). -/
theorem deterministic_bias_bound
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (hm₂ : 0 < kernelMomentTwo (Module.finrank ℝ E) κ)
    {«π» : M → ℝ} (hπ : ContMDiff I 𝓘(ℝ, ℝ) 2 «π») (hπ_pos : ∀ x, 0 < «π» x)
    (α β : TauCeti.SmoothForm I M ℝ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      |continuumInnerFunctional I κ «π» h α β - formL2Inner I α β| ≤ C * h ^ 2 := by
  obtain ⟨C, hC_nn, hbd⟩ := generalizedExponentFunctional_bound (I := I) hd hκ hm₂ hπ hπ_pos 1 α β
  refine ⟨C, hC_nn, hbd.mono fun h hh ↦ ?_⟩
  rw [generalizedExponentFunctional_one (I := I) κ «π» h α β] at hh
  have h2 : ∫ x, («π» x) ^ (2 - 2 * (1 : ℝ)) *
        TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x)
        ∂(TauCeti.riemannianVolume I M) = formL2Inner I α β := by simp [formL2Inner_def]
  rwa [h2] at hh

/-- **Proposition A.6 (Deterministic bias)** (`circular-convergence.tex`, lines 360–377):
$I_h(\alpha, \beta) - \langle \alpha, \beta \rangle_{L_2(\mu)} = O(h^2)$ as $h \to 0^+$. -/
theorem deterministic_bias
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (hm₂ : 0 < kernelMomentTwo (Module.finrank ℝ E) κ)
    {«π» : M → ℝ} (hπ : ContMDiff I 𝓘(ℝ, ℝ) 2 «π») (hπ_pos : ∀ x, 0 < «π» x)
    (α β : TauCeti.SmoothForm I M ℝ 1) :
    (fun h : ℝ ↦ continuumInnerFunctional I κ «π» h α β - formL2Inner I α β)
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  obtain ⟨C, _, hbd⟩ := deterministic_bias_bound (I := I) hd hκ hm₂ hπ hπ_pos α β
  rw [Asymptotics.isBigO_iff]
  exact ⟨C, hbd.mono fun h hh ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)] using hh⟩

/-- **Corollary A.5 (Density-corrected continuum pairwise formula)**
(`circular-convergence.tex`, lines 250–291). -/
theorem density_corrected_continuum_pairwise_formula
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (hm₂ : 0 < kernelMomentTwo (Module.finrank ℝ E) κ)
    {«π» : M → ℝ} (hπ : ContMDiff I 𝓘(ℝ, ℝ) 2 «π») (hπ_pos : ∀ x, 0 < «π» x)
    (α β : TauCeti.SmoothForm I M ℝ 1) :
    Tendsto (fun h : ℝ ↦ continuumInnerFunctional I κ «π» h α β)
      (𝓝[>] (0 : ℝ)) (𝓝 (formL2Inner I α β)) := by
  have hO := deterministic_bias (I := I) hd hκ hm₂ hπ hπ_pos α β
  have hsq : Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_const_mul_sq_nhdsGT 1
  simpa using (hO.trans_tendsto hsq).add_const (formL2Inner I α β)

/-- **Appendix B asymptotic expansion** (`appendix.tex`, eq. (25)–(29)):
$$I_h^{(a)}(\alpha, \beta) = \int_{\mathcal{M}} \pi(x)^{2 - 2a}
  \langle \alpha_x, \beta_x \rangle_g \, d\mu(x) + O(h^2)$$
as $h \to 0^+$. -/
theorem generalizedExponentFunctional_asymptotic
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (hm₂ : 0 < kernelMomentTwo (Module.finrank ℝ E) κ)
    {«π» : M → ℝ} (hπ : ContMDiff I 𝓘(ℝ, ℝ) 2 «π») (hπ_pos : ∀ x, 0 < «π» x)
    (a : ℝ) (α β : TauCeti.SmoothForm I M ℝ 1) :
    (fun h : ℝ ↦ generalizedExponentFunctional I κ «π» a h α β -
      ∫ x, («π» x) ^ (2 - 2 * a) *
        TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x)
        ∂(TauCeti.riemannianVolume I M))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  obtain ⟨C, _, hbd⟩ := generalizedExponentFunctional_bound (I := I) hd hκ hm₂ hπ hπ_pos a α β
  rw [Asymptotics.isBigO_iff]
  exact ⟨C, hbd.mono fun h hh ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)] using hh⟩

/-- **Appendix B uniqueness of `a = 1`** (`appendix.tex`, line 31):
If the sampling density `π` is not identically `1`, then `a = 1` is the unique real exponent for
which $I_h^{(a)}(\alpha, \alpha) \to \langle \alpha, \alpha \rangle_{L_2(\mu)}$ for every smooth
$1$-form $\alpha$. -/
theorem generalizedExponent_unique_one
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (hm₂ : 0 < kernelMomentTwo (Module.finrank ℝ E) κ)
    {«π» : M → ℝ} (hπ : ContMDiff I 𝓘(ℝ, ℝ) 2 «π») (hπ_pos : ∀ x, 0 < «π» x)
    (hπ_ne_one : ∃ x₀ : M, «π» x₀ ≠ 1) {a : ℝ}
    (hconv : ∀ α : TauCeti.SmoothForm I M ℝ 1,
      Tendsto (fun h : ℝ ↦ generalizedExponentFunctional I κ «π» a h α α)
        (𝓝[>] (0 : ℝ)) (𝓝 (formL2Inner I α α))) :
    a = 1 := by
  by_contra ha_ne
  obtain ⟨x₀, hx₀_ne⟩ := hπ_ne_one
  let μ := TauCeti.riemannianVolume I M
  have hμ_fin : IsFiniteMeasure μ := CompactSpace.isFiniteMeasure
  have hsq : Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_const_mul_sq_nhdsGT 1
  let ψ : M → ℝ := fun x ↦ («π» x) ^ (2 - 2 * a) - 1
  have hψ_cont : Continuous ψ :=
    (contMDiff_rpow_const_of_pos (I := I) hπ hπ_pos (2 - 2 * a)).continuous.sub continuous_const
  have hψ_ne : ψ x₀ ≠ 0 := fun h0 ↦ by
    have hlog : (2 - 2 * a) * Real.log («π» x₀) = 0 := by
      have := congrArg Real.log (sub_eq_zero.mp h0)
      rw [Real.log_rpow (hπ_pos x₀), Real.log_one] at this; linarith
    rcases mul_eq_zero.mp hlog with h2a | hlog0
    · exact ha_ne (by linarith)
    · have := congrArg Real.exp hlog0
      rw [Real.exp_log (hπ_pos x₀), Real.exp_zero] at this; exact hx₀_ne this
  let s : ℝ := if 0 < ψ x₀ then 1 else -1
  have hs_pos : 0 < s * ψ x₀ := by
    dsimp only [s]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) hψ_ne]
  let U : Set M := {x : M | 0 < s * ψ x}
  obtain ⟨α, hα_supp, hα_pos⟩ := exists_smooth_oneForm_supported_in_nhds (I := I) hd
    (isOpen_lt continuous_const (continuous_const.mul hψ_cont)) hs_pos
  let L_a : ℝ := ∫ x, («π» x) ^ (2 - 2 * a) *
      TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (α.1 x) ∂μ
  have hlim2 : Tendsto (fun h : ℝ ↦ generalizedExponentFunctional I κ «π» a h α α)
      (𝓝[>] (0 : ℝ)) (𝓝 L_a) := by
    have hO := generalizedExponentFunctional_asymptotic (I := I) hd hκ hm₂ hπ hπ_pos a α α
    have hadd := (hO.trans_tendsto hsq).add_const L_a
    rw [zero_add] at hadd; exact hadd.congr fun h ↦ sub_add_cancel _ _
  have heq_lim : formL2Inner I α α = L_a := tendsto_nhds_unique (hconv α) hlim2
  let Φ : M → ℝ := fun x ↦ s * ψ x *
      TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (α.1 x)
  have hΦ_cont : Continuous Φ :=
    (continuous_const.mul hψ_cont).mul (continuous_alternatingFormInner_apply_local (I := I) α α)
  have hΦ_zero : ∫ x, Φ x ∂μ = 0 := by
    have hcont_inn := continuous_alternatingFormInner_apply_local (I := I) α α
    have hint1 : Integrable (fun x : M ↦ («π» x) ^ (2 - 2 * a) *
        TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (α.1 x)) μ :=
      ((contMDiff_rpow_const_of_pos (I := I) hπ hπ_pos (2 - 2 * a)).continuous.mul
        hcont_inn).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x : M ↦
        TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (α.1 x)) μ :=
      hcont_inn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [show (fun x : M ↦ Φ x) = fun x ↦ s * ((«π» x) ^ (2 - 2 * a) *
          TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (α.1 x) -
          TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (α.1 x)) by
        ext x; dsimp only [Φ, ψ]; ring,
      integral_const_mul, integral_sub hint1 hint2, ← formL2Inner_def (I := I) α α, heq_lim,
      sub_self, mul_zero]
  have hΦ_nn : 0 ≤ Φ := fun x ↦ by
    change 0 ≤ s * ψ x * TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (α.1 x)
    by_cases hx : x ∈ U
    · exact mul_nonneg (le_of_lt hx) (TauCeti.alternatingFormInner_self_nonneg (α.1 x))
    · rw [hα_supp x hx, map_zero, mul_zero]
  have hsupp_pos : 0 < μ (Function.support Φ) :=
    (isOpen_ne_fun hΦ_cont continuous_const).measure_pos μ ⟨x₀, (mul_pos hs_pos hα_pos).ne'⟩
  linarith [(integral_pos_iff_support_of_nonneg hΦ_nn
    (hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr hsupp_pos]

end ContinuumMain

end Papers.arxiv_2607_08230
