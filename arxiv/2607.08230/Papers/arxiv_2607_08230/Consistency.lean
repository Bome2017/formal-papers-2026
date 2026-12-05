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

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2607_08230.ContinuumConvergence

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Sphere.Connected

/-!
# Manifold Specialization, Consistency Theorem, and Balanced Bandwidth Rate

This module completes the convergence theory of the density-corrected empirical $1$-cochain
inner product on a smooth compact boundaryless Riemannian manifold $(\mathcal{M}, g)$:

* **Definitions**: `sampledCochain` ($c_\alpha(e) = \alpha(x_i, x_j)$) and
  `manifoldCochainInner` ($\langle c, c' \rangle_M$).
* **Proposition A.7 (`sampling_error_manifold`)**: specialization of the general U-statistic
  and conditional Bernstein sampling bound (`isBigOInProbAtTop_samplingError_general`) to the
  manifold kernel $K_{h_N}$ and geodesic-integral cochains $c_\alpha, c_\beta$, yielding
  $\langle c_\alpha, c_\beta \rangle_M - I_{h_N}(\alpha, \beta) =
  O_{\mathbb{P}}(\sqrt{\log N / (N h_N^d)})$.
* **Theorem A.8 / Theorem 3.1 (`discrete_inner_product_consistency`,
  `discrete_inner_product_tendstoInMeasure`)**: combining Proposition A.6 (`deterministic_bias`)
  with Proposition A.7 gives
  $\langle c_\alpha, c_\beta \rangle_M = \langle \alpha, \beta \rangle_{L_2(\mu)} +
  O(h_N^2) + O_{\mathbb{P}}(\sqrt{\log N / (N h_N^d)})$ and convergence in probability to
  $\langle \alpha, \beta \rangle_{L_2(\mu)}$.
* **Corollary A.9 (`balanced_bandwidth_rate`)**: for $h_N \asymp (\log N / N)^{1 / (d + 4)}$,
  $\langle c_\alpha, c_\beta \rangle_M - \langle \alpha, \beta \rangle_{L_2(\mu)} =
  O_{\mathbb{P}}((\log N / N)^{2 / (d + 4)})$.
* **Joint non-vacuity (`exists_consistency_joint_witness`)**: explicit realization of all
  hypotheses simultaneously on the Riemannian unit circle `S¹` with a nontrivial smooth $1$-form
  ($0 < \langle \alpha, \alpha \rangle_{L_2(\mu)}$), Vietoris–Rips kernel, complete-graph
  orientation, and balanced bandwidth sequence.

All declarations live under standard Lean axioms only.

## Source correspondence

Formalized from `arXiv:2607.08230v1`, `circular-discrete.tex` (lines 35–97) and
`circular-convergence.tex` (lines 293–359, 385–745).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_08230

open Asymptotics Bundle Filter Function Manifold MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

/-! ### 1. Cochain Definitions and Asymptotic Preliminaries -/

section Defs

/-- Sampled $1$-cochain $c_\alpha(e) = \alpha(x_i, x_j)$ along a directed edge $e = (i, j)$ of a
point cloud $x : \mathrm{Fin}\,N \to \mathcal{M}$ (`circular-convergence.tex`,
eq. (325)–(328)). -/
noncomputable def sampledCochain {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {N : ℕ}
    (α : TauCeti.SmoothForm I M ℝ 1) (x : Fin N → M) (e : Fin N × Fin N) : ℝ :=
  geodesicIntegral I α (x e.1) (x e.2)

/-- Unapplied definitional equation for `sampledCochain`. -/
theorem sampledCochain_def {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {N : ℕ}
    (α : TauCeti.SmoothForm I M ℝ 1) (x : Fin N → M) :
    sampledCochain I α x = fun e ↦ geodesicIntegral I α (x e.1) (x e.2) := by rfl

/-- Pointwise evaluation of `sampledCochain`. -/
@[simp]
theorem sampledCochain_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {N : ℕ}
    (α : TauCeti.SmoothForm I M ℝ 1) (x : Fin N → M) (e : Fin N × Fin N) :
    sampledCochain I α x e = geodesicIntegral I α (x e.1) (x e.2) := by rfl

/-- Normalized density-corrected discrete $1$-cochain inner product $\langle c, c' \rangle_M$
on an oriented 1-skeleton (`circular-convergence.tex`, eq. (295)–(314);
`circular-discrete.tex`, eq. (57)–(75)). -/
noncomputable def manifoldCochainInner (d : ℕ) (κ : ℝ → ℝ) (h : ℝ) {M : Type*}
    [PseudoMetricSpace M] {N : ℕ} (x : Fin N → M) (E₁ : Finset (Fin N × Fin N))
    (c c' : Fin N × Fin N → ℝ) : ℝ :=
  discreteCochainInner
    ((d : ℝ) * (kernelMomentZero d κ) ^ 2 / (kernelMomentTwo d κ * h ^ 2))
    (bandwidthKernel d κ h) x E₁ c c'

/-- Unapplied definitional equation for `manifoldCochainInner`. -/
theorem manifoldCochainInner_def (d : ℕ) (κ : ℝ → ℝ) (h : ℝ) {M : Type*}
    [PseudoMetricSpace M] {N : ℕ} (x : Fin N → M) (E₁ : Finset (Fin N × Fin N)) :
    manifoldCochainInner d κ h x E₁ =
      discreteCochainInner
        ((d : ℝ) * (kernelMomentZero d κ) ^ 2 / (kernelMomentTwo d κ * h ^ 2))
        (bandwidthKernel d κ h) x E₁ := by rfl

/-- Pointwise evaluation of `manifoldCochainInner`. -/
@[simp]
theorem manifoldCochainInner_apply (d : ℕ) (κ : ℝ → ℝ) (h : ℝ) {M : Type*}
    [PseudoMetricSpace M] {N : ℕ} (x : Fin N → M) (E₁ : Finset (Fin N × Fin N))
    (c c' : Fin N × Fin N → ℝ) :
    manifoldCochainInner d κ h x E₁ c c' =
      discreteCochainInner
        ((d : ℝ) * (kernelMomentZero d κ) ^ 2 / (kernelMomentTwo d κ * h ^ 2))
        (bandwidthKernel d κ h) x E₁ c c' := by rfl

end Defs

section FilterHelpers

/-- A positive bandwidth sequence converging to `0` tends to `𝓝[>] 0`. -/
theorem tendsto_nhdsGT_atTop {h : ℕ → ℝ} (hh_pos : ∀ᶠ N in Filter.atTop, 0 < h N)
    (hh_zero : Tendsto h Filter.atTop (𝓝 0)) :
    Tendsto h Filter.atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h hh_zero hh_pos

/-- On a compact smooth boundaryless Riemannian manifold, any bandwidth sequence `h N → 0`
eventually satisfies `ENNReal.ofReal (h N) < injectivityRadius I M`. -/
theorem eventually_ofReal_lt_injectivityRadius {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] {h : ℕ → ℝ} (hh_zero : Tendsto h Filter.atTop (𝓝 0)) :
    ∀ᶠ N in Filter.atTop, ENNReal.ofReal (h N) < TauCeti.Manifold.injectivityRadius I M := by
  have hinj : 0 < TauCeti.Manifold.injectivityRadius I M :=
    TauCeti.Manifold.injectivityRadius_pos_of_compactSpace (I := I) (M := M)
  rcases eq_or_ne (TauCeti.Manifold.injectivityRadius I M) ⊤ with htop | hne
  · exact Filter.Eventually.of_forall fun _ ↦ htop ▸ ENNReal.ofReal_lt_top
  · have hpos : 0 < (TauCeti.Manifold.injectivityRadius I M).toReal :=
      ENNReal.toReal_pos hinj.ne' hne
    have hlt : ∀ᶠ N in Filter.atTop, h N < (TauCeti.Manifold.injectivityRadius I M).toReal := by
      refine (Metric.tendsto_nhds.mp hh_zero _ hpos).mono fun N hN ↦ ?_
      rw [Real.dist_eq, sub_zero] at hN
      exact (le_abs_self (h N)).trans_lt hN
    refine hlt.mono fun N hN ↦ ?_
    have hle :
        ENNReal.ofReal (h N) < ENNReal.ofReal (TauCeti.Manifold.injectivityRadius I M).toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hN
    rwa [ENNReal.ofReal_toReal hne] at hle

end FilterHelpers

/-! ### 2. Manifold Sampling Error (Proposition A.7) and Consistency (Theorem A.8 / 3.1) -/

section MainConsistency

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

omit [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [BorelSpace M] in
private theorem isProbabilityMeasure_of_law {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N : ℕ, Measure (Ω N)} {ν : Measure M} {X : ∀ N, Fin N → Ω N → M}
    (hX_indep : ∀ N, ProbabilityTheory.iIndepFun (X N) (P N))
    (hX_meas : ∀ N j, Measurable (X N j))
    (hX_law : ∀ N j, (P N).map (X N j) = ν) :
    IsProbabilityMeasure ν := by
  have hP1 : IsProbabilityMeasure (P 1) := (hX_indep 1).isProbabilityMeasure
  exact ⟨by
    rw [← hX_law 1 0, Measure.map_apply (hX_meas 1 0) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- **Proposition A.7 (Sampling error on a Riemannian manifold)**
(`circular-convergence.tex`, lines 385–401):
$\langle c_\alpha, c_\beta \rangle_M - I_{h_N}(\alpha, \beta) =
O_{\mathbb{P}}(\sqrt{\log N / (N h_N^d)})$. -/
theorem sampling_error_manifold
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (hm₂ : 0 < kernelMomentTwo (Module.finrank ℝ E) κ)
    {«π» : M → ℝ} (hπ : ContMDiff I 𝓘(ℝ, ℝ) 2 «π») (hπ_pos : ∀ x, 0 < «π» x)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N : ℕ, Measure (Ω N)}
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ N in Filter.atTop, 0 < h N)
    (hh_zero : Tendsto h Filter.atTop (𝓝 0))
    (hh_rate : Tendsto
      (fun N : ℕ ↦ (N : ℝ) * h N ^ Module.finrank ℝ E / Real.log (N : ℝ))
      Filter.atTop Filter.atTop)
    {X : ∀ N, Fin N → Ω N → M}
    (hX_indep : ∀ N, ProbabilityTheory.iIndepFun (X N) (P N))
    (hX_meas : ∀ N j, Measurable (X N j))
    (hX_law : ∀ N j, (P N).map (X N j) = densityMeasure I «π»)
    {G : ∀ N, Ω N → SimpleGraph (Fin N)}
    {E₁ : ∀ N, Ω N → Finset (Fin N × Fin N)}
    (hE : ∀ᶠ N in Filter.atTop, ∀ ω₀, IsEdgeOrientation (G N ω₀) (E₁ N ω₀))
    (hcov : ∀ᶠ N in Filter.atTop, ∀ ω₀,
      CoversKernelSupport (bandwidthKernel (Module.finrank ℝ E) κ (h N))
        (fun j ↦ X N j ω₀) (G N ω₀))
    (α β : TauCeti.SmoothForm I M ℝ 1) :
    IsBigOInProbAtTop P
      (fun N ω₀ ↦
        manifoldCochainInner (Module.finrank ℝ E) κ (h N) (fun j ↦ X N j ω₀) (E₁ N ω₀)
            (sampledCochain I α (fun j ↦ X N j ω₀))
            (sampledCochain I β (fun j ↦ X N j ω₀)) -
          continuumInnerFunctional I κ «π» (h N) α β)
      (fun N ↦ Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ Module.finrank ℝ E))) := by
  let d : ℕ := Module.finrank ℝ E
  let ν : Measure M := densityMeasure I «π»
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_of_law hX_indep hX_meas hX_law
  have hh_gt : Tendsto h Filter.atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsGT_atTop hh_pos hh_zero
  obtain ⟨B₀, hB₀⟩ := hκ.exists_bound
  let B : ℝ := max B₀ 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  have hK_meas : ∀ᶠ N in Filter.atTop,
      Measurable (Function.uncurry (bandwidthKernel (M := M) d κ (h N))) :=
    Filter.Eventually.of_forall fun N ↦ measurable_bandwidthKernel d hκ (h N)
  have hK_symm : ∀ᶠ N in Filter.atTop,
      ∀ x y : M, bandwidthKernel d κ (h N) y x = bandwidthKernel d κ (h N) x y :=
    Filter.Eventually.of_forall fun N x y ↦ bandwidthKernel_symm d κ (h N) x y
  have hK_nonneg : ∀ᶠ N in Filter.atTop,
      ∀ x y : M, 0 ≤ bandwidthKernel d κ (h N) x y :=
    hh_pos.mono fun N hhN x y ↦ bandwidthKernel_nonneg d hκ hhN x y
  have hK_le : ∀ᶠ N in Filter.atTop,
      ∀ x y : M, bandwidthKernel d κ (h N) x y ≤ B * (h N ^ d)⁻¹ :=
    hh_pos.mono fun N hhN x y ↦
      bandwidthKernel_le_of_bound d (fun ρ hρ ↦ (hB₀ ρ hρ).trans (le_max_left B₀ 1)) hhN x y
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hq_nhds⟩ :=
    exists_bounds_kernelDensity (I := I) hd hκ hm₂ hπ hπ_pos
  have hq_bounds : ∀ᶠ N in Filter.atTop,
      ∀ x : M, c₀ ≤ contKernelMass ν (bandwidthKernel d κ (h N)) x ∧
        contKernelMass ν (bandwidthKernel d κ (h N)) x ≤ C₀ := by
    refine (hh_gt.eventually hq_nhds).mono fun N hN x ↦ ?_
    simpa only [kernelDensity_def] using hN x
  have hinj_pos : 0 < TauCeti.Manifold.injectivityRadius I M :=
    TauCeti.Manifold.injectivityRadius_pos_of_compactSpace (I := I) (M := M)
  obtain ⟨r₀, hr₀, hr₀_inj⟩ :
      ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ < TauCeti.Manifold.injectivityRadius I M := by
    rcases eq_or_ne (TauCeti.Manifold.injectivityRadius I M) ⊤ with htop | hne
    · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hpos := ENNReal.toReal_pos hinj_pos.ne' hne
      refine ⟨(TauCeti.Manifold.injectivityRadius I M).toReal / 2, half_pos hpos, ?_⟩
      have hlt := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr
        (half_lt_self hpos : (TauCeti.Manifold.injectivityRadius I M).toReal / 2 < _)
      rwa [ENNReal.ofReal_toReal hne] at hlt
  obtain ⟨B_α, hBα_nn, hBα⟩ := exists_bound_geodesicIntegral (I := I) α hr₀ hr₀_inj
  obtain ⟨B_β, hBβ_nn, hBβ⟩ := exists_bound_geodesicIntegral (I := I) β hr₀ hr₀_inj
  let C_ab : ℝ := max B_α B_β
  have hC_ab : 0 ≤ C_ab := le_trans hBα_nn (le_max_left B_α B_β)
  have hh_le_r₀ : ∀ᶠ N in Filter.atTop, h N ≤ r₀ := by
    refine (Metric.tendsto_nhds.mp hh_zero r₀ hr₀).mono fun N hN ↦ ?_
    rw [Real.dist_eq, sub_zero] at hN
    exact (le_abs_self (h N)).trans hN.le
  have hab_le : ∀ᶠ N in Filter.atTop, ∀ x y : M,
      0 < bandwidthKernel d κ (h N) x y →
      |geodesicIntegral I α x y| ≤ C_ab * h N ∧ |geodesicIntegral I β x y| ≤ C_ab * h N := by
    refine (hh_pos.and hh_le_r₀).mono fun N ⟨hhN, hleN⟩ x y hposK ↦ ?_
    have hdist_lt : dist x y < h N := by
      by_contra hnot
      rw [bandwidthKernel_eq_zero_of_le_dist d hκ hhN (not_lt.mp hnot)] at hposK
      exact lt_irrefl 0 hposK
    have hdist_r₀ : dist x y ≤ r₀ := hdist_lt.le.trans hleN
    refine ⟨?_, ?_⟩
    · calc |geodesicIntegral I α x y| ≤ B_α * dist x y := hBα x y hdist_r₀
        _ ≤ C_ab * h N := mul_le_mul (le_max_left B_α B_β) hdist_lt.le dist_nonneg hC_ab
    · calc |geodesicIntegral I β x y| ≤ B_β * dist x y := hBβ x y hdist_r₀
        _ ≤ C_ab * h N := mul_le_mul (le_max_right B_α B_β) hdist_lt.le dist_nonneg hC_ab
  let normConst : ℕ → ℝ := fun N ↦
    (d : ℝ) * (kernelMomentZero d κ) ^ 2 / (kernelMomentTwo d κ * (h N) ^ 2)
  let C_norm : ℝ := (d : ℝ) * (kernelMomentZero d κ) ^ 2 / kernelMomentTwo d κ
  have hC_norm : 0 ≤ C_norm := by dsimp only [C_norm]; positivity
  have hnorm_le : ∀ᶠ N in Filter.atTop, |normConst N| ≤ C_norm / (h N) ^ 2 := by
    refine Filter.Eventually.of_forall fun N ↦ ?_
    have hnn : 0 ≤ normConst N := by dsimp only [normConst]; positivity
    rw [abs_of_nonneg hnn]
    dsimp only [normConst, C_norm]
    rw [div_div, mul_comm (kernelMomentTwo d κ) ((h N) ^ 2)]
  simpa only [manifoldCochainInner_apply, sampledCochain_def, continuumInnerFunctional_def] using
    isBigOInProbAtTop_samplingError_general
      hh_pos hh_zero hh_rate hK_meas hK_symm hK_nonneg hB hK_le hc₀ hc₀C₀ hq_bounds
      (measurable_geodesicIntegral (I := I) α) (measurable_geodesicIntegral (I := I) β)
      (geodesicIntegral_symm (I := I) α) (geodesicIntegral_symm (I := I) β)
      hC_ab hab_le hC_norm hnorm_le hX_indep hX_meas hX_law hE hcov

/-- Deterministic bias along a positive sequence `h N → 0`:
$I_{h_N}(\alpha, \beta) - \langle \alpha, \beta \rangle_{L_2(\mu)} = O(h_N^2)$. -/
theorem deterministic_bias_along
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (hm₂ : 0 < kernelMomentTwo (Module.finrank ℝ E) κ)
    {«π» : M → ℝ} (hπ : ContMDiff I 𝓘(ℝ, ℝ) 2 «π») (hπ_pos : ∀ x, 0 < «π» x)
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ N in Filter.atTop, 0 < h N)
    (hh_zero : Tendsto h Filter.atTop (𝓝 0))
    (α β : TauCeti.SmoothForm I M ℝ 1) :
    (fun N : ℕ ↦ continuumInnerFunctional I κ «π» (h N) α β - formL2Inner I α β)
      =O[Filter.atTop] (fun N : ℕ ↦ h N ^ 2) :=
  (deterministic_bias (I := I) hd hκ hm₂ hπ hπ_pos α β).comp_tendsto
    (tendsto_nhdsGT_atTop hh_pos hh_zero)

private theorem tendsto_sqrt_log_div_zero
    {d : ℕ} {h : ℕ → ℝ}
    (hh_rate :
      Tendsto (fun N : ℕ ↦ (N : ℝ) * h N ^ d / Real.log (N : ℝ)) Filter.atTop Filter.atTop) :
    Tendsto (fun N : ℕ ↦ Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d)))
      Filter.atTop (𝓝 0) := by
  have heq : (fun N : ℕ ↦ ((N : ℝ) * h N ^ d / Real.log (N : ℝ))⁻¹) =
      fun N : ℕ ↦ Real.log (N : ℝ) / ((N : ℝ) * h N ^ d) :=
    funext fun N ↦ inv_div _ _
  have hinv : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / ((N : ℝ) * h N ^ d))
      Filter.atTop (𝓝 0) := by
    rw [← heq]
    exact Filter.Tendsto.inv_tendsto_atTop hh_rate
  have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hinv
  rw [Real.sqrt_zero] at hcomp
  exact hcomp

/-- **Theorem A.8 / Theorem 3.1 (Consistency of the discrete inner product)**
(`circular-convergence.tex`, lines 665–691; `circular-discrete.tex`, lines 83–97):
1. $I_{h_N}(\alpha, \beta) - \langle \alpha, \beta \rangle_{L_2(\mu)} = O(h_N^2)$;
2. $\langle c_\alpha, c_\beta \rangle_M - I_{h_N}(\alpha, \beta) =
   O_{\mathbb{P}}(\sqrt{\log N / (N h_N^d)})$;
3. $\langle c_\alpha, c_\beta \rangle_M - \langle \alpha, \beta \rangle_{L_2(\mu)} =
   O_{\mathbb{P}}(h_N^2 + \sqrt{\log N / (N h_N^d)})$;
4. $\langle c_\alpha, c_\beta \rangle_M \to \langle \alpha, \beta \rangle_{L_2(\mu)}$
   in probability. -/
theorem discrete_inner_product_consistency
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (hm₂ : 0 < kernelMomentTwo (Module.finrank ℝ E) κ)
    {«π» : M → ℝ} (hπ : ContMDiff I 𝓘(ℝ, ℝ) 2 «π») (hπ_pos : ∀ x, 0 < «π» x)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N : ℕ, Measure (Ω N)}
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ N in Filter.atTop, 0 < h N)
    (hh_zero : Tendsto h Filter.atTop (𝓝 0))
    (hh_rate : Tendsto
      (fun N : ℕ ↦ (N : ℝ) * h N ^ Module.finrank ℝ E / Real.log (N : ℝ))
      Filter.atTop Filter.atTop)
    {X : ∀ N, Fin N → Ω N → M}
    (hX_indep : ∀ N, ProbabilityTheory.iIndepFun (X N) (P N))
    (hX_meas : ∀ N j, Measurable (X N j))
    (hX_law : ∀ N j, (P N).map (X N j) = densityMeasure I «π»)
    {G : ∀ N, Ω N → SimpleGraph (Fin N)}
    {E₁ : ∀ N, Ω N → Finset (Fin N × Fin N)}
    (hE : ∀ᶠ N in Filter.atTop, ∀ ω₀, IsEdgeOrientation (G N ω₀) (E₁ N ω₀))
    (hcov : ∀ᶠ N in Filter.atTop, ∀ ω₀,
      CoversKernelSupport (bandwidthKernel (Module.finrank ℝ E) κ (h N))
        (fun j ↦ X N j ω₀) (G N ω₀))
    (α β : TauCeti.SmoothForm I M ℝ 1) :
    ((fun N : ℕ ↦ continuumInnerFunctional I κ «π» (h N) α β - formL2Inner I α β)
      =O[Filter.atTop] (fun N : ℕ ↦ h N ^ 2)) ∧
    IsBigOInProbAtTop P
      (fun N ω₀ ↦
        manifoldCochainInner (Module.finrank ℝ E) κ (h N) (fun j ↦ X N j ω₀) (E₁ N ω₀)
            (sampledCochain I α (fun j ↦ X N j ω₀))
            (sampledCochain I β (fun j ↦ X N j ω₀)) -
          continuumInnerFunctional I κ «π» (h N) α β)
      (fun N ↦ Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ Module.finrank ℝ E))) ∧
    IsBigOInProbAtTop P
      (fun N ω₀ ↦
        manifoldCochainInner (Module.finrank ℝ E) κ (h N) (fun j ↦ X N j ω₀) (E₁ N ω₀)
            (sampledCochain I α (fun j ↦ X N j ω₀))
            (sampledCochain I β (fun j ↦ X N j ω₀)) -
          formL2Inner I α β)
      (fun N ↦
        h N ^ 2 + Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ Module.finrank ℝ E))) ∧
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N ↦ (P N).real {ω₀ |
        δ ≤ |manifoldCochainInner (Module.finrank ℝ E) κ (h N) (fun j ↦ X N j ω₀) (E₁ N ω₀)
            (sampledCochain I α (fun j ↦ X N j ω₀))
            (sampledCochain I β (fun j ↦ X N j ω₀)) -
          formL2Inner I α β|})
        Filter.atTop (𝓝 0) := by
  have : ∀ N, IsProbabilityMeasure (P N) := fun N ↦ (hX_indep N).isProbabilityMeasure
  let d : ℕ := Module.finrank ℝ E
  let r_tot : ℕ → ℝ := fun N ↦
    h N ^ 2 + Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d))
  have hbias := deterministic_bias_along (I := I) hd hκ hm₂ hπ hπ_pos hh_pos hh_zero α β
  have hsamp := sampling_error_manifold (I := I) hd hκ hm₂ hπ hπ_pos hh_pos hh_zero hh_rate
    hX_indep hX_meas hX_law hE hcov α β
  have hbias_prob : IsBigOInProbAtTop P
      (fun N _ ↦ continuumInnerFunctional I κ «π» (h N) α β - formL2Inner I α β)
      r_tot := by
    refine (isBigOInProbAtTop_of_isBigO (P := P) hbias).mono
      ⟨1, Filter.Eventually.of_forall fun N ↦ ?_⟩
    have hr1 : 0 ≤ h N ^ 2 := sq_nonneg (h N)
    have hr2 : 0 ≤ Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d)) := Real.sqrt_nonneg _
    rw [one_mul, abs_of_nonneg hr1, abs_of_nonneg (add_nonneg hr1 hr2)]
    linarith
  have hsamp_prob : IsBigOInProbAtTop P
      (fun N ω₀ ↦
        manifoldCochainInner d κ (h N) (fun j ↦ X N j ω₀) (E₁ N ω₀)
            (sampledCochain I α (fun j ↦ X N j ω₀))
            (sampledCochain I β (fun j ↦ X N j ω₀)) -
          continuumInnerFunctional I κ «π» (h N) α β)
      r_tot := by
    refine hsamp.mono ⟨1, Filter.Eventually.of_forall fun N ↦ ?_⟩
    have hr1 : 0 ≤ h N ^ 2 := sq_nonneg (h N)
    have hr2 : 0 ≤ Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d)) := Real.sqrt_nonneg _
    rw [one_mul, abs_of_nonneg hr2, abs_of_nonneg (add_nonneg hr1 hr2)]
    linarith
  have hcomb : IsBigOInProbAtTop P
      (fun N ω₀ ↦
        manifoldCochainInner d κ (h N) (fun j ↦ X N j ω₀) (E₁ N ω₀)
            (sampledCochain I α (fun j ↦ X N j ω₀))
            (sampledCochain I β (fun j ↦ X N j ω₀)) -
          formL2Inner I α β)
      r_tot :=
    (isBigOInProbAtTop_congr (Filter.Eventually.of_forall fun N ω₀ ↦ by ring)
      (Filter.Eventually.of_forall fun _ ↦ rfl)).mpr (hsamp_prob.add hbias_prob)
  have hr_zero : Tendsto r_tot Filter.atTop (𝓝 0) := by
    have hsq : Tendsto (fun N : ℕ ↦ h N ^ 2) Filter.atTop (𝓝 0) := by
      simpa using hh_zero.pow 2
    simpa [r_tot] using hsq.add (tendsto_sqrt_log_div_zero hh_rate)
  exact ⟨hbias, hsamp, hcomb, fun δ hδ ↦ hcomb.tendsto_measureReal_zero hr_zero hδ⟩

/-- **Theorem A.8 / Theorem 3.1 (Measure-theoretic `TendstoInMeasure` version)**:
when all point clouds are defined on a common probability space `(Ω₀, P₀)`, the discrete
cochain inner product converges in measure to the $L_2(\mu)$ inner product. -/
theorem discrete_inner_product_tendstoInMeasure
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (hm₂ : 0 < kernelMomentTwo (Module.finrank ℝ E) κ)
    {«π» : M → ℝ} (hπ : ContMDiff I 𝓘(ℝ, ℝ) 2 «π») (hπ_pos : ∀ x, 0 < «π» x)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ N in Filter.atTop, 0 < h N)
    (hh_zero : Tendsto h Filter.atTop (𝓝 0))
    (hh_rate : Tendsto
      (fun N : ℕ ↦ (N : ℝ) * h N ^ Module.finrank ℝ E / Real.log (N : ℝ))
      Filter.atTop Filter.atTop)
    {X : ∀ N, Fin N → Ω₀ → M}
    (hX_indep : ∀ N, ProbabilityTheory.iIndepFun (X N) P₀)
    (hX_meas : ∀ N j, Measurable (X N j))
    (hX_law : ∀ N j, P₀.map (X N j) = densityMeasure I «π»)
    {G : ∀ N, Ω₀ → SimpleGraph (Fin N)}
    {E₁ : ∀ N, Ω₀ → Finset (Fin N × Fin N)}
    (hE : ∀ᶠ N in Filter.atTop, ∀ ω₀, IsEdgeOrientation (G N ω₀) (E₁ N ω₀))
    (hcov : ∀ᶠ N in Filter.atTop, ∀ ω₀,
      CoversKernelSupport (bandwidthKernel (Module.finrank ℝ E) κ (h N))
        (fun j ↦ X N j ω₀) (G N ω₀))
    (α β : TauCeti.SmoothForm I M ℝ 1) :
    MeasureTheory.TendstoInMeasure P₀
      (fun N ω₀ ↦
        manifoldCochainInner (Module.finrank ℝ E) κ (h N) (fun j ↦ X N j ω₀) (E₁ N ω₀)
          (sampledCochain I α (fun j ↦ X N j ω₀))
          (sampledCochain I β (fun j ↦ X N j ω₀)))
      Filter.atTop (fun _ ↦ formL2Inner I α β) := by
  have hP₀ : IsProbabilityMeasure P₀ := (hX_indep 1).isProbabilityMeasure
  have hcons := discrete_inner_product_consistency (I := I) hd hκ hm₂ hπ hπ_pos
    hh_pos hh_zero hh_rate hX_indep hX_meas hX_law hE hcov α β
  have hr_zero : Tendsto
      (fun N : ℕ ↦
        h N ^ 2 + Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ Module.finrank ℝ E)))
      Filter.atTop (𝓝 0) := by
    have hsq : Tendsto (fun N : ℕ ↦ h N ^ 2) Filter.atTop (𝓝 0) := by
      simpa using hh_zero.pow 2
    simpa using hsq.add (tendsto_sqrt_log_div_zero hh_rate)
  exact hcons.2.2.1.tendstoInMeasure hr_zero

/-! ### 3. Balanced Bandwidth Corollary (Corollary A.9) -/

private theorem tendsto_log_div_natCast_nhdsGT_zero :
    Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) Filter.atTop (𝓝[>] (0 : ℝ)) := by
  have hlog : (fun N : ℕ ↦ Real.log (N : ℝ)) =o[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) Filter.atTop (𝓝 0) :=
    hlog.tendsto_div_nhds_zero
  have hpos : ∀ᶠ N : ℕ in Filter.atTop, 0 < Real.log (N : ℝ) / (N : ℝ) := by
    refine (Filter.eventually_ge_atTop 2).mono fun N hN ↦ ?_
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    exact div_pos (Real.log_pos hN1) (zero_lt_one.trans hN1)
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero hpos

/-- Any positive bandwidth sequence satisfying $h_N \asymp (\log N / N)^{1 / (d + 4)}$ converges
to `0` (`circular-convergence.tex`, lines 715–745). -/
theorem tendsto_zero_of_isTheta_balanced (d : ℕ) {h : ℕ → ℝ}
    (hh_theta : h =Θ[Filter.atTop]
      fun N : ℕ ↦ (Real.log (N : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) + 4))) :
    Tendsto h Filter.atTop (𝓝 0) := by
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / ((d : ℝ) + 4) := by positivity
  have hzero : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) Filter.atTop (𝓝 0) :=
    (tendsto_nhdsWithin_iff.mp tendsto_log_div_natCast_nhdsGT_zero).1
  have hcont : ContinuousAt (fun t : ℝ ↦ t ^ ((1 : ℝ) / ((d : ℝ) + 4))) 0 :=
    (Real.continuous_rpow_const hexp_pos.le).continuousAt
  have hcomp : Tendsto
      (fun N : ℕ ↦ (Real.log (N : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) + 4)))
      Filter.atTop (𝓝 0) := by
    have hr := hcont.tendsto.comp hzero
    rw [Real.zero_rpow hexp_pos.ne'] at hr
    exact hr
  exact hh_theta.isBigO.trans_tendsto hcomp

/-- Any positive bandwidth sequence satisfying $h_N \asymp (\log N / N)^{1 / (d + 4)}$ satisfies
$N h_N^d / \log N \to \infty$ (`circular-convergence.tex`, lines 715–745). -/
theorem tendsto_rate_of_isTheta_balanced (d : ℕ) {h : ℕ → ℝ}
    (hh_pos : ∀ᶠ N in Filter.atTop, 0 < h N)
    (hh_theta : h =Θ[Filter.atTop]
      fun N : ℕ ↦ (Real.log (N : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) + 4))) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * h N ^ d / Real.log (N : ℝ)) Filter.atTop Filter.atTop := by
  let b : ℕ → ℝ := fun N ↦ Real.log (N : ℝ) / (N : ℝ)
  let r₀ : ℕ → ℝ := fun N ↦ (b N) ^ ((1 : ℝ) / ((d : ℝ) + 4))
  obtain ⟨C, hC_pos, hC⟩ := hh_theta.isBigO_symm.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  let c : ℝ := C⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hC_pos
  have hb_gt := tendsto_log_div_natCast_nhdsGT_zero
  have hb_pos : ∀ᶠ N in Filter.atTop, 0 < b N := (tendsto_nhdsWithin_iff.mp hb_gt).2
  have hlower : ∀ᶠ N in Filter.atTop, c * r₀ N ≤ h N := by
    refine (hC.and (hh_pos.and hb_pos)).mono fun N ⟨hCN, hhN, hbN⟩ ↦ ?_
    have hr0_pos : 0 < r₀ N := Real.rpow_pos_of_pos hbN _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr0_pos, abs_of_pos hhN] at hCN
    exact (inv_mul_le_iff₀ hC_pos).mpr hCN
  have hcomp : ∀ᶠ N in Filter.atTop,
      c ^ d * (b N)⁻¹ ^ ((4 : ℝ) / ((d : ℝ) + 4)) ≤
        (N : ℝ) * h N ^ d / Real.log (N : ℝ) := by
    refine (hlower.and (hb_pos.and (Filter.eventually_ge_atTop 2))).mono
      fun N ⟨hl, hbN, hN2⟩ ↦ ?_
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN1
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have hpow : (c * r₀ N) ^ d ≤ h N ^ d := pow_le_pow_left₀ (by positivity) hl d
    have hdiv_eq : (N : ℝ) * h N ^ d / Real.log (N : ℝ) = (b N)⁻¹ * h N ^ d := by
      dsimp only [b]; field_simp [hN_pos.ne', hlog_pos.ne']
    have hrpow_id : (b N)⁻¹ * (r₀ N) ^ d = (b N)⁻¹ ^ ((4 : ℝ) / ((d : ℝ) + 4)) := by
      dsimp only [r₀]
      rw [← Real.rpow_natCast (b N ^ ((1 : ℝ) / ((d : ℝ) + 4))) d,
        ← Real.rpow_mul hbN.le, Real.inv_rpow hbN.le, ← Real.rpow_neg hbN.le]
      have hsub : -(1 : ℝ) + (1 : ℝ) / ((d : ℝ) + 4) * (d : ℝ) = -((4 : ℝ) / ((d : ℝ) + 4)) := by
        have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
        field_simp; ring
      rw [show (b N)⁻¹ = (b N) ^ (-1 : ℝ) from (Real.rpow_neg_one (b N)).symm,
        ← Real.rpow_add hbN, hsub]
    rw [hdiv_eq]
    calc c ^ d * (b N)⁻¹ ^ ((4 : ℝ) / ((d : ℝ) + 4))
        = (b N)⁻¹ * (c ^ d * (r₀ N) ^ d) := by rw [← hrpow_id]; ring
      _ = (b N)⁻¹ * (c * r₀ N) ^ d := by rw [mul_pow]
      _ ≤ (b N)⁻¹ * h N ^ d := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hbN.le)
  have hinv_top : Tendsto (fun N : ℕ ↦ (b N)⁻¹) Filter.atTop Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hb_gt
  have hrpow_top : Tendsto (fun N : ℕ ↦ (b N)⁻¹ ^ ((4 : ℝ) / ((d : ℝ) + 4)))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < (4 : ℝ) / ((d : ℝ) + 4))).comp hinv_top
  have hconst_top : Tendsto (fun N : ℕ ↦ c ^ d * (b N)⁻¹ ^ ((4 : ℝ) / ((d : ℝ) + 4)))
      Filter.atTop Filter.atTop :=
    hrpow_top.const_mul_atTop (pow_pos hc_pos d)
  exact tendsto_atTop_mono' Filter.atTop hcomp hconst_top

/-- **Corollary A.9 (Balanced bandwidth)** (`circular-convergence.tex`, lines 715–727):
under the hypotheses of Theorem A.8, if $h_N \asymp (\log N / N)^{1 / (d + 4)}$, then
$\langle c_\alpha, c_\beta \rangle_M - \langle \alpha, \beta \rangle_{L_2(\mu)} =
O_{\mathbb{P}}((\log N / N)^{2 / (d + 4)})$. -/
theorem balanced_bandwidth_rate
    (hd : 1 ≤ Module.finrank ℝ E) {κ : ℝ → ℝ} (hκ : IsKernelProfile κ)
    (hm₂ : 0 < kernelMomentTwo (Module.finrank ℝ E) κ)
    {«π» : M → ℝ} (hπ : ContMDiff I 𝓘(ℝ, ℝ) 2 «π») (hπ_pos : ∀ x, 0 < «π» x)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N : ℕ, Measure (Ω N)}
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ N in Filter.atTop, 0 < h N)
    (hh_theta : h =Θ[Filter.atTop]
      fun N : ℕ ↦ (Real.log (N : ℝ) / (N : ℝ)) ^
        ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) + 4)))
    {X : ∀ N, Fin N → Ω N → M}
    (hX_indep : ∀ N, ProbabilityTheory.iIndepFun (X N) (P N))
    (hX_meas : ∀ N j, Measurable (X N j))
    (hX_law : ∀ N j, (P N).map (X N j) = densityMeasure I «π»)
    {G : ∀ N, Ω N → SimpleGraph (Fin N)}
    {E₁ : ∀ N, Ω N → Finset (Fin N × Fin N)}
    (hE : ∀ᶠ N in Filter.atTop, ∀ ω₀, IsEdgeOrientation (G N ω₀) (E₁ N ω₀))
    (hcov : ∀ᶠ N in Filter.atTop, ∀ ω₀,
      CoversKernelSupport (bandwidthKernel (Module.finrank ℝ E) κ (h N))
        (fun j ↦ X N j ω₀) (G N ω₀))
    (α β : TauCeti.SmoothForm I M ℝ 1) :
    IsBigOInProbAtTop P
      (fun N ω₀ ↦
        manifoldCochainInner (Module.finrank ℝ E) κ (h N) (fun j ↦ X N j ω₀) (E₁ N ω₀)
            (sampledCochain I α (fun j ↦ X N j ω₀))
            (sampledCochain I β (fun j ↦ X N j ω₀)) -
          formL2Inner I α β)
      (fun N : ℕ ↦ (Real.log (N : ℝ) / (N : ℝ)) ^
        ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) + 4))) := by
  have : ∀ N, IsProbabilityMeasure (P N) := fun N ↦ (hX_indep N).isProbabilityMeasure
  let d : ℕ := Module.finrank ℝ E
  let b : ℕ → ℝ := fun N ↦ Real.log (N : ℝ) / (N : ℝ)
  let r₀ : ℕ → ℝ := fun N ↦ (b N) ^ ((1 : ℝ) / ((d : ℝ) + 4))
  let r_bal : ℕ → ℝ := fun N ↦ (b N) ^ ((2 : ℝ) / ((d : ℝ) + 4))
  have hh_zero : Tendsto h Filter.atTop (𝓝 0) :=
    tendsto_zero_of_isTheta_balanced d hh_theta
  have hh_rate : Tendsto (fun N : ℕ ↦ (N : ℝ) * h N ^ d / Real.log (N : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_rate_of_isTheta_balanced d hh_pos hh_theta
  have hcons := discrete_inner_product_consistency (I := I) hd hκ hm₂ hπ hπ_pos
    hh_pos hh_zero hh_rate hX_indep hX_meas hX_law hE hcov α β
  have hb_pos : ∀ᶠ N in Filter.atTop, 0 < b N :=
    (tendsto_nhdsWithin_iff.mp tendsto_log_div_natCast_nhdsGT_zero).2
  have h_sq_O : (fun N : ℕ ↦ h N ^ 2) =O[Filter.atTop] r_bal := by
    have hpow2 : (fun N : ℕ ↦ h N ^ 2) =O[Filter.atTop] (fun N : ℕ ↦ (r₀ N) ^ 2) :=
      hh_theta.isBigO.pow 2
    refine hpow2.congr' (Eventually.of_forall fun _ ↦ rfl) (hb_pos.mono fun N hbN ↦ ?_)
    dsimp only [r₀, r_bal]
    rw [← Real.rpow_natCast (b N ^ ((1 : ℝ) / ((d : ℝ) + 4))) 2, ← Real.rpow_mul hbN.le]
    ring_nf
  have h_sto_O :
      (fun N : ℕ ↦ Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d))) =O[Filter.atTop] r_bal := by
    obtain ⟨C, hC_pos, hC⟩ := hh_theta.isBigO_symm.exists_pos
    rw [Asymptotics.isBigOWith_iff] at hC
    let c : ℝ := C⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hC_pos
    refine Asymptotics.isBigO_iff.mpr ⟨Real.sqrt ((c ^ d)⁻¹), ?_⟩
    refine (hC.and (hh_pos.and hb_pos)).mono fun N ⟨hCN, hhN, hbN⟩ ↦ ?_
    have hr0_pos : 0 < r₀ N := Real.rpow_pos_of_pos hbN _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr0_pos, abs_of_pos hhN] at hCN
    have hlo : c * r₀ N ≤ h N := (inv_mul_le_iff₀ hC_pos).mpr hCN
    have hpow : (c * r₀ N) ^ d ≤ h N ^ d := pow_le_pow_left₀ (by positivity) hlo d
    have hdiv_le : Real.log (N : ℝ) / ((N : ℝ) * h N ^ d) ≤
        (c ^ d)⁻¹ * (b N) ^ ((4 : ℝ) / ((d : ℝ) + 4)) := by
      have hcd_pos : 0 < c ^ d := pow_pos hc_pos d
      have hrpow_eq : b N / (r₀ N) ^ d = (b N) ^ ((4 : ℝ) / ((d : ℝ) + 4)) := by
        calc b N / (r₀ N) ^ d
            = (b N) ^ (1 : ℝ) * ((b N) ^ ((1 : ℝ) / ((d : ℝ) + 4) * (d : ℝ)))⁻¹ := by
                dsimp only [r₀]
                rw [Real.rpow_one, div_eq_mul_inv,
                  ← Real.rpow_natCast (b N ^ ((1 : ℝ) / ((d : ℝ) + 4))) d,
                  ← Real.rpow_mul hbN.le]
          _ = (b N) ^ ((1 : ℝ) + -((1 : ℝ) / ((d : ℝ) + 4) * (d : ℝ))) := by
                rw [← Real.rpow_neg hbN.le, ← Real.rpow_add hbN]
          _ = (b N) ^ ((4 : ℝ) / ((d : ℝ) + 4)) := by
                congr 1; have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
                field_simp; ring
      calc Real.log (N : ℝ) / ((N : ℝ) * h N ^ d)
          = b N / h N ^ d := by dsimp only [b]; rw [div_div, mul_comm (N : ℝ) (h N ^ d)]
        _ ≤ b N / (c ^ d * (r₀ N) ^ d) := by
            rw [← mul_pow]
            exact div_le_div_of_nonneg_left hbN.le (by positivity) hpow
        _ = (c ^ d)⁻¹ * (b N / (r₀ N) ^ d) := by field_simp
        _ = (c ^ d)⁻¹ * (b N) ^ ((4 : ℝ) / ((d : ℝ) + 4)) := by rw [hrpow_eq]
    have hsqrt_le : Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d)) ≤
        Real.sqrt ((c ^ d)⁻¹) * r_bal N := by
      calc Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d))
          ≤ Real.sqrt ((c ^ d)⁻¹ * (b N) ^ ((4 : ℝ) / ((d : ℝ) + 4))) :=
            Real.sqrt_le_sqrt hdiv_le
        _ = Real.sqrt ((c ^ d)⁻¹) * Real.sqrt ((b N) ^ ((4 : ℝ) / ((d : ℝ) + 4))) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt ((c ^ d)⁻¹) * r_bal N := by
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hbN.le]
            dsimp only [r_bal]
            congr 1; ring
    have hr_nn : 0 ≤ r_bal N := Real.rpow_nonneg hbN.le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hr_nn]
    exact hsqrt_le
  exact hcons.2.2.1.mono_isBigO (h_sq_O.add h_sto_O)

end MainConsistency

/-! ### 4. Joint Non-Vacuity Witness on the Riemannian Circle -/

section NonVacuityWitness

local instance instFactFinrankRealComplexConsistency : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨by simp⟩

private abbrev WitnessManifold : Type :=
  TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius (E := ℂ) (n := 1) 1 zero_lt_one)

private theorem exists_smooth_oneForm_pos_L2_on_witness
    {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 1) x)]
    [IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : M ↦ TangentSpace (𝓡 1) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
      (fun x : M ↦ TangentSpace (𝓡 1) x)]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] :
    ∃ α : TauCeti.SmoothForm (𝓡 1) M ℝ 1,
      0 < formL2Inner (𝓡 1) α α := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hE_nt : Nontrivial (EuclideanSpace ℝ (Fin 1)) := by
    have : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by simp
    exact Module.nontrivial_of_finrank_pos (R := ℝ) this
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 1))
  obtain ⟨ℓ, -, hℓ_eval⟩ := exists_dual_vector' ℝ e₀
  obtain ⟨f_fun, hf_smooth, -, -, -, hf_deriv⟩ :=
    TauCeti.exists_contMDiff_hasCompactSupport_mvfderiv_eq (I := 𝓡 1) x₀ (0 : ℝ) ℓ
      (Filter.univ_mem)
  let f : C^∞⟮(𝓡 1), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f_fun, hf_smooth⟩
  let α : TauCeti.SmoothForm (𝓡 1) M ℝ 1 :=
    TauCeti.mextDerivₗ (𝓡 1) 0 (TauCeti.SmoothForm.ofFunction f)
  refine ⟨α, ?_⟩
  have hα_pos : 0 < TauCeti.alternatingFormInner (TangentSpace (𝓡 1) x₀) 1 (α.1 x₀) (α.1 x₀) := by
    refine lt_of_le_of_ne (TauCeti.alternatingFormInner_self_nonneg (α.1 x₀)) fun h0 ↦ ?_
    have hα0 : α.1 x₀ = 0 := TauCeti.alternatingFormInner_self_eq_zero.mp h0.symm
    let v₀ : TangentSpace (𝓡 1) x₀ := e₀
    have h2 : α.1 x₀ ![v₀] = 0 := by rw [hα0]; rfl
    change (TauCeti.mextDerivₗ (𝓡 1) 0 (TauCeti.SmoothForm.ofFunction f)).1 x₀ ![v₀] = 0 at h2
    rw [TauCeti.mextDerivₗ_zero_apply, TauCeti.SmoothForm.ofFunction_apply_zero] at h2
    change mvfderiv (𝓡 1) f_fun x₀ v₀ = 0 at h2
    rw [hf_deriv] at h2; change ℓ e₀ = 0 at h2; rw [hℓ_eval] at h2
    exact he₀ (norm_eq_zero.mp h2)
  have hcont : Continuous (fun x : M ↦
      TauCeti.alternatingFormInner (TangentSpace (𝓡 1) x) 1 (α.1 x) (α.1 x)) := by
    have : IsManifold (𝓡 1) ((∞ : ℕ∞ω) + 1) M := by
      simpa using (inferInstance : IsManifold (𝓡 1) ∞ M)
    exact (α.isSmoothForm.contMDiff_alternatingFormInner α.isSmoothForm).continuous
  let μ := TauCeti.riemannianVolume (𝓡 1) M
  have hμ_fin : IsFiniteMeasure μ := CompactSpace.isFiniteMeasure
  have hint : Integrable (fun x : M ↦
      TauCeti.alternatingFormInner (TangentSpace (𝓡 1) x) 1 (α.1 x) (α.1 x)) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsupp : 0 < μ (Function.support (fun x : M ↦
      TauCeti.alternatingFormInner (TangentSpace (𝓡 1) x) 1 (α.1 x) (α.1 x))) :=
    (isOpen_ne_fun hcont continuous_const).measure_pos μ ⟨x₀, hα_pos.ne'⟩
  rw [formL2Inner_def]
  exact (integral_pos_iff_support_of_nonneg
    (fun x ↦ TauCeti.alternatingFormInner_self_nonneg (α.1 x)) hint).mpr hsupp

/-- **Joint non-vacuity witness**: all hypotheses of `discrete_inner_product_consistency` and
`balanced_bandwidth_rate` hold simultaneously on the compact connected Riemannian circle `S¹`
with a strictly positive smooth density `π`, a nontrivial smooth $1$-form `α` satisfying
`0 < formL2Inner (𝓡 1) α α`, the Vietoris–Rips kernel `vrKernel`, complete-graph orientation,
i.i.d. sampling, and balanced bandwidth $h_N = (\log N / N)^{1 / (1 + 4)}$. -/
theorem exists_consistency_joint_witness :
    ∃ (M : Type) (_ : MetricSpace M) (_ : CompactSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M) (_ : IsManifold (𝓡 1) ∞ M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 1) x))
      (_ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : M ↦ TangentSpace (𝓡 1) x))
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
        (fun x : M ↦ TangentSpace (𝓡 1) x))
      (_ : IsRiemannianManifold (𝓡 1) M)
      (_ : MeasurableSpace M) (_ : BorelSpace M)
      (κ : ℝ → ℝ) («π» : M → ℝ) (Ω : ℕ → Type) (_ : ∀ N, MeasurableSpace (Ω N))
      (P : ∀ N : ℕ, Measure (Ω N)) (h : ℕ → ℝ) (X : ∀ N, Fin N → Ω N → M)
      (G : ∀ N, Ω N → SimpleGraph (Fin N)) (E₁ : ∀ N, Ω N → Finset (Fin N × Fin N))
      (α : TauCeti.SmoothForm (𝓡 1) M ℝ 1),
      1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) ∧
      IsKernelProfile κ ∧
      0 < kernelMomentTwo (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) κ ∧
      ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) 2 «π» ∧
      (∀ x, 0 < «π» x) ∧
      (∀ᶠ N in Filter.atTop, 0 < h N) ∧
      Tendsto h Filter.atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦
        (N : ℝ) * h N ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) / Real.log (N : ℝ))
        Filter.atTop Filter.atTop ∧
      (h =Θ[Filter.atTop] fun N : ℕ ↦
        (Real.log (N : ℝ) / (N : ℝ)) ^
          ((1 : ℝ) / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) + 4))) ∧
      (∀ N, ProbabilityTheory.iIndepFun (X N) (P N)) ∧
      (∀ N j, Measurable (X N j)) ∧
      (∀ N j, (P N).map (X N j) = densityMeasure (𝓡 1) «π») ∧
      (∀ᶠ N in Filter.atTop, ∀ ω₀, IsEdgeOrientation (G N ω₀) (E₁ N ω₀)) ∧
      (∀ᶠ N in Filter.atTop, ∀ ω₀,
        CoversKernelSupport
          (bandwidthKernel (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) κ (h N))
          (fun j ↦ X N j ω₀) (G N ω₀)) ∧
      0 < formL2Inner (𝓡 1) α α := by
  let _ : Nonempty WitnessManifold := ⟨TauCeti.WithMetric.toWithMetric _ ⟨(1 : ℂ), by simp⟩⟩
  let _ : T2Space WitnessManifold :=
    (TauCeti.WithMetric.homeomorph _).symm.t2Space
  let _ : ConnectedSpace WitnessManifold :=
    (TauCeti.WithMetric.homeomorph _).symm.connectedSpace_iff.mp
      (TauCeti.connectedSpace_sphere (E := ℂ) 1)
  let instM : MetricSpace WitnessManifold := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) _
  let μ := TauCeti.riemannianVolume (𝓡 1) WitnessManifold
  have hμ_fin : IsFiniteMeasure μ := CompactSpace.isFiniteMeasure
  have hμ_lt : μ Set.univ < ⊤ := measure_lt_top μ Set.univ
  have hμ_pos : 0 < μ Set.univ := isOpen_univ.measure_pos μ
    ⟨TauCeti.WithMetric.toWithMetric _ ⟨(1 : ℂ), by simp⟩, mem_univ _⟩
  let V : ℝ := (μ Set.univ).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos hμ_pos.ne' hμ_lt.ne
  let «π» : WitnessManifold → ℝ := fun _ ↦ V⁻¹
  have hπ_pos : ∀ x, 0 < «π» x := fun _ ↦ inv_pos.mpr hV_pos
  let ν : Measure WitnessManifold := densityMeasure (𝓡 1) «π»
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    dsimp only [ν]
    rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    change ∫⁻ _, ENNReal.ofReal V⁻¹ ∂μ = 1
    rw [lintegral_const, ← ENNReal.ofReal_toReal hμ_lt.ne]
    change ENNReal.ofReal V⁻¹ * ENNReal.ofReal V = 1
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hV_pos).le, inv_mul_cancel₀ hV_pos.ne',
      ENNReal.ofReal_one]
  let Ω : ℕ → Type := fun N ↦ Fin N → WitnessManifold
  let P : ∀ N : ℕ, Measure (Ω N) := fun N ↦ Measure.pi (fun _ : Fin N ↦ ν)
  let X : ∀ N, Fin N → Ω N → WitnessManifold := fun _ j ω₀ ↦ ω₀ j
  let G : ∀ N, Ω N → SimpleGraph (Fin N) := fun _ _ ↦ ⊤
  let E₁ : ∀ N, Ω N → Finset (Fin N × Fin N) :=
    fun N _ ↦ (Finset.univ : Finset (Fin N × Fin N)).filter (fun e ↦ e.1 < e.2)
  have hd : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by simp
  let h : ℕ → ℝ := fun N ↦
    (Real.log (N : ℝ) / (N : ℝ)) ^
      ((1 : ℝ) / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) + 4))
  have hh_pos : ∀ᶠ N in Filter.atTop, 0 < h N :=
    (tendsto_nhdsWithin_iff.mp tendsto_log_div_natCast_nhdsGT_zero).2.mono fun N hbN ↦
      Real.rpow_pos_of_pos hbN _
  have hh_theta : h =Θ[Filter.atTop] fun N : ℕ ↦
      (Real.log (N : ℝ) / (N : ℝ)) ^
        ((1 : ℝ) / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) + 4)) :=
    Asymptotics.isTheta_refl _ _
  have hh_zero : Tendsto h Filter.atTop (𝓝 0) :=
    tendsto_zero_of_isTheta_balanced (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) hh_theta
  have hh_rate : Tendsto (fun N : ℕ ↦
      (N : ℝ) * h N ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) / Real.log (N : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_rate_of_isTheta_balanced (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) hh_pos hh_theta
  obtain ⟨α, hα_pos⟩ := exists_smooth_oneForm_pos_L2_on_witness (M := WitnessManifold)
  refine ⟨WitnessManifold, instM, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    vrKernel, «π», Ω, inferInstance, P, h, X, G, E₁, α,
    hd, isKernelProfile_vrKernel, kernelMomentTwo_vrKernel_pos hd, contMDiff_const, hπ_pos,
    hh_pos, hh_zero, hh_rate, hh_theta, ?_, ?_, ?_, ?_, ?_, hα_pos⟩
  · intro N
    exact ProbabilityTheory.iIndepFun_pi (fun j ↦ measurable_id.aemeasurable)
  · intro N j
    exact measurable_pi_apply j
  · intro N j
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ ν) j).map_eq
  · refine Filter.Eventually.of_forall fun N _ ↦ ?_
    rw [isEdgeOrientation_def]
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact he.ne
    · intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · left; exact ⟨by simp [E₁, hlt], by simp [E₁, hlt.asymm]⟩
      · right; exact ⟨by simp [E₁, hgt], by simp [E₁, hgt.asymm]⟩
  · refine Filter.Eventually.of_forall fun N _ ↦ ?_
    rw [coversKernelSupport_def]
    intro i j hij _
    exact hij

end NonVacuityWitness

end Papers.arxiv_2607_08230
