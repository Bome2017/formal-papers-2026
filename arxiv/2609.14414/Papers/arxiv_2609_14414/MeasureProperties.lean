module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reznichenko E. A., Sadovnichiy Yu., "A New
   Approach to Universal Measurability", arXiv:2609.14414, https://arxiv.org/abs/2609.14414.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14414.Defs
public import Papers.arxiv_2609_14414.CompactRiesz
public import PaperLib.MeasureTheory.Measure.ThickSubset
public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Topology.Cardinal.CompactWeight
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

import PaperLib.Topology.Cardinal.ProductWeightCellularity
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-!
# Measure Properties, Functorial Pushforwards, and Banakh Embeddings

Formalizes the foundational measure-theoretic properties of $M(K)$, $M_k(X)$, and $Q_k(X)$ from
§1.1, §1.3, §1.4, and §2 of `gums-en-corrected.tex` (`arXiv:2609.14414v2`):

1. **Jordan decomposition and weak* compactness**: total variation $|\mu| = \mu^+ + \mu^-$,
   finiteness and regularity of Jordan parts, $\|\mu\| = |\mu|(K)$, characterization of $M^+(K)$,
   Dirac measures $\delta_x$ and $K \hookrightarrow M(K)$, and weak* compactness of $U(K), P(K)$.
2. **Measure class algebra, cones, and weak* density**: inclusions $M_d, M_\beta \subseteq M_R
   \subseteq M_\tau \subseteq M_\sigma \subseteq M_a = M(\beta X)$, submodule structure on
   $M_k(X)$, closure under Jordan parts, weak* density of finite discrete measures, and cone /
   convex descriptions of $M_k(X)$, $M_k^+(X)$, and $U_k(X)$.
3. **Functorial pushforwards**: variation contraction $|M(f)(\mu)|(B) \le |\mu|(f^{-1}(B))$,
   preservation of $M^+(K)$, $P(K)$, unit-ball bounds, and invariance of $Q_k$ under $M(\beta f)$.
4. **Banakh's embedding and weight theorem (Proposition `p:defs:2`)**: inner measure $\mu_*$,
   embeddings $P_\tau(X), P_R(X) \hookrightarrow P(Y)$ for $X \subseteq Y$ compact Hausdorff with
   exact outer/inner measure images, and $w_{\aleph_0}(P_R(Z)) = w_{\aleph_0}(P_\tau(Z)) =
   w_{\aleph_0}(Z)$ for Tychonoff $Z$ (plus `topologicalWeight` equality when $Z$ is infinite).

All results depend only on standard Lean axioms.

## Source correspondence

- `gums-en-corrected.tex`: §1.1 (`L536-563`), §1.4 (`L716-727`),
  §2 (`L813-863`), Proposition `p:defs:2` (`L840-849`, `arXiv:2609.14414v2`).
-/

public section

namespace Papers.arxiv_2609_14414

open Cardinal Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Jordan decomposition, positivity, Diracs, and compactness on compact $T_2$ `K` -/

section CompactMeasures
section CompactT2

private lemma regular_jordanParts_measureDual {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (μ : MeasureDual K) : let _ : MeasurableSpace K := borel K
    (measureDualPosPart K μ).Regular ∧ (measureDualNegPart K μ).Regular := by
  let : MeasurableSpace K := borel K; have : BorelSpace K := ⟨rfl⟩
  rw [measureDualPosPart_def, measureDualNegPart_def]
  exact (variation_regular_iff_jordanParts_regular _).mp
    (regular_variation_measureDualToSignedMeasure K μ)
private lemma measureDualToSignedMeasure_eq_of_regular {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {μ : MeasureDual K} {σ : @SignedMeasure K (borel K)}
    (hσ : let _ : MeasurableSpace K := borel K; σ.variation.Regular)
    (heq : ∀ f : C(K, ℝ), μ f = let _ : MeasurableSpace K := borel K
      let _ : BorelSpace K := ⟨rfl⟩; VectorMeasure.integralContinuousMap σ f) :
    measureDualToSignedMeasure K μ = σ := by
  let : MeasurableSpace K := borel K; have : BorelSpace K := ⟨rfl⟩
  have := regular_variation_measureDualToSignedMeasure K μ
  have := hσ
  refine integralContinuousMap_injective (ContinuousLinearMap.ext fun f ↦ ?_)
  rw [integralContinuousMap_measureDualToSignedMeasure, measureDualToStrong_apply]
  exact heq f
/-- Total variation $|\mu|$ equals the sum $\mu^+ + \mu^-$ of the Jordan parts. -/
theorem measureDualVariation_eq_posPart_add_negPart (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (μ : MeasureDual K) :
    measureDualVariation K μ = measureDualPosPart K μ + measureDualNegPart K μ := by
  rw [measureDualVariation_def, measureDualPosPart_def, measureDualNegPart_def]
  exact (SignedMeasure.totalVariation_eq_variation (measureDualToSignedMeasure K μ)).symm
/-- The positive Jordan part `measureDualPosPart K μ` is a finite Borel measure. -/
theorem isFiniteMeasure_measureDualPosPart (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (μ : MeasureDual K) :
    let _ : MeasurableSpace K := borel K; IsFiniteMeasure (measureDualPosPart K μ) := by
  let : MeasurableSpace K := borel K; rw [measureDualPosPart_def]; infer_instance
/-- The negative Jordan part `measureDualNegPart K μ` is a finite Borel measure. -/
theorem isFiniteMeasure_measureDualNegPart (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (μ : MeasureDual K) :
    let _ : MeasurableSpace K := borel K; IsFiniteMeasure (measureDualNegPart K μ) := by
  let : MeasurableSpace K := borel K; rw [measureDualNegPart_def]; infer_instance
/-- The total variation `measureDualVariation K μ` is a finite Borel measure. -/
theorem isFiniteMeasure_measureDualVariation (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (μ : MeasureDual K) :
    let _ : MeasurableSpace K := borel K; IsFiniteMeasure (measureDualVariation K μ) := by
  let : MeasurableSpace K := borel K; have := isFiniteMeasure_measureDualPosPart K μ
  have := isFiniteMeasure_measureDualNegPart K μ
  rw [measureDualVariation_eq_posPart_add_negPart]; infer_instance
/-- The positive Jordan part `measureDualPosPart K μ` is a regular Borel measure. -/
theorem regular_measureDualPosPart (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (μ : MeasureDual K) :
    let _ : MeasurableSpace K := borel K; (measureDualPosPart K μ).Regular :=
  (regular_jordanParts_measureDual μ).1
/-- The negative Jordan part `measureDualNegPart K μ` is a regular Borel measure. -/
theorem regular_measureDualNegPart (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (μ : MeasureDual K) :
    let _ : MeasurableSpace K := borel K; (measureDualNegPart K μ).Regular :=
  (regular_jordanParts_measureDual μ).2
/-- The operator norm of `measureDualToStrong K μ` equals $|\mu|(K)$. -/
theorem norm_measureDualToStrong_eq_variation (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (μ : MeasureDual K) :
    ‖measureDualToStrong K μ‖ = (measureDualVariation K μ Set.univ).toReal := by
  let : MeasurableSpace K := borel K; have : BorelSpace K := ⟨rfl⟩
  rw [← LinearIsometryEquiv.norm_map ((signedRieszCompactEquiv (K := K)).symm)
      (measureDualToStrong K μ),
    VectorMeasure.regularSubmodule.norm_def, measureDualVariation_def,
    measureDualToSignedMeasure_def, measureReal_def]
/-- A functional `μ : MeasureDual K` is nonnegative iff its negative Jordan part vanishes. -/
theorem mem_nonnegMeasures_iff_negPart_eq_zero (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {μ : MeasureDual K} :
    μ ∈ nonnegMeasures K ↔ measureDualNegPart K μ = 0 := by
  let : MeasurableSpace K := borel K; have : BorelSpace K := ⟨rfl⟩
  let σ := measureDualToSignedMeasure K μ
  have hjp := (variation_regular_iff_jordanParts_regular σ).mp
    (regular_variation_measureDualToSignedMeasure K μ)
  have := hjp.1; have := hjp.2
  refine ⟨fun hμ ↦ ?_, fun hneg0 ↦ (mem_nonnegMeasures_iff K).mpr fun f hf ↦ by
    rw [measureDual_apply_eq_integral K μ f, hneg0, integral_zero_measure, sub_zero]
    exact integral_nonneg fun x ↦ hf x⟩
  have h0le := (regular_signedMeasure_nonneg_iff σ).mpr fun f hf ↦ by
    rw [integralContinuousMap_measureDualToSignedMeasure, measureDualToStrong_apply]
    exact (mem_nonnegMeasures_iff K).mp hμ f hf
  obtain ⟨S, hS, hSpos, hSneg⟩ := σ.toJordanDecomposition.mutuallySingular
  rw [measureDualNegPart_def]; ext s hs
  have hμs := VectorMeasure.le_iff.mp h0le (s ∩ S) (hs.inter hS)
  rw [← σ.toSignedMeasure_toJordanDecomposition] at hμs
  dsimp only [JordanDecomposition.toSignedMeasure] at hμs
  rw [_root_.sub_apply, Measure.toSignedMeasure_apply_measurable (hs.inter hS),
    Measure.toSignedMeasure_apply_measurable (hs.inter hS), measureReal_def, measureReal_def,
    measure_mono_null inter_subset_right hSpos, ENNReal.toReal_zero, zero_sub] at hμs
  have hn0 : σ.toJordanDecomposition.negPart (s ∩ S) = 0 := ((ENNReal.toReal_eq_zero_iff _).mp
    (le_antisymm (neg_nonneg.mp hμs) ENNReal.toReal_nonneg)).resolve_right (measure_ne_top _ _)
  rw [← measure_inter_add_sdiff s hS, hn0, measure_mono_null (sdiff_subset_compl s S) hSneg]; simp
/-- For a nonnegative functional `μ`, `measureDualVariation K μ = measureDualPosPart K μ`. -/
theorem measureDualVariation_eq_posPart_of_mem_nonnegMeasures {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {μ : MeasureDual K} (hμ : μ ∈ nonnegMeasures K) :
    measureDualVariation K μ = measureDualPosPart K μ := by
  rw [measureDualVariation_eq_posPart_add_negPart,
    (mem_nonnegMeasures_iff_negPart_eq_zero K).mp hμ, add_zero]
/-- Integral representation `μ f = ∫ x, f x ∂|μ|` for `μ ∈ nonnegMeasures K`. -/
theorem measureDual_apply_eq_integral_of_mem_nonnegMeasures {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {μ : MeasureDual K} (hμ : μ ∈ nonnegMeasures K) (f : C(K, ℝ)) :
    let _ : MeasurableSpace K := borel K; μ f = ∫ x, f x ∂(measureDualVariation K μ) := by
  let : MeasurableSpace K := borel K
  rw [measureDual_apply_eq_integral K μ f, (mem_nonnegMeasures_iff_negPart_eq_zero K).mp hμ,
    integral_zero_measure, sub_zero, measureDualVariation_eq_posPart_of_mem_nonnegMeasures hμ]
/-- For `μ ∈ nonnegMeasures K`, the operator norm equals `μ 1`. -/
theorem norm_eq_apply_one_of_mem_nonnegMeasures {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {μ : MeasureDual K} (hμ : μ ∈ nonnegMeasures K) :
    ‖measureDualToStrong K μ‖ = μ 1 := by
  let : MeasurableSpace K := borel K; have := isFiniteMeasure_measureDualVariation K μ
  rw [norm_measureDualToStrong_eq_variation,
    measureDual_apply_eq_integral_of_mem_nonnegMeasures hμ 1]; simp [measureReal_def]
/-- If `‖measureDualToStrong K μ‖ = μ 1`, then `μ ∈ nonnegMeasures K`. -/
theorem mem_nonnegMeasures_of_apply_one_eq_norm {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {μ : MeasureDual K} (h : ‖measureDualToStrong K μ‖ = μ 1) :
    μ ∈ nonnegMeasures K := by
  let : MeasurableSpace K := borel K
  have := isFiniteMeasure_measureDualPosPart K μ; have := isFiniteMeasure_measureDualNegPart K μ
  have h1 : μ 1 = (measureDualPosPart K μ Set.univ).toReal -
      (measureDualNegPart K μ Set.univ).toReal := by
    simpa [measureReal_def] using measureDual_apply_eq_integral K μ 1
  have hnorm : ‖measureDualToStrong K μ‖ = (measureDualPosPart K μ Set.univ).toReal +
      (measureDualNegPart K μ Set.univ).toReal := by
    rw [norm_measureDualToStrong_eq_variation, measureDualVariation_eq_posPart_add_negPart,
      add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact (mem_nonnegMeasures_iff_negPart_eq_zero K).mpr <| Measure.measure_univ_eq_zero.mp <|
    (ENNReal.toReal_eq_zero_iff _).mp (by linarith) |>.resolve_right (measure_ne_top _ _)
private lemma measureDualToSignedMeasure_diracDual {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (x : K) : let _ : MeasurableSpace K := borel K
    measureDualToSignedMeasure K (diracDual K x) =
      (@Measure.dirac K (borel K) x).toSignedMeasure := by
  let : MeasurableSpace K := borel K; have : BorelSpace K := ⟨rfl⟩
  have : (@Measure.dirac K (borel K) x).InnerRegularCompactLTTop := ⟨fun s hs r hr ↦ by
    by_cases hx : x ∈ s
    · exact ⟨{x}, singleton_subset_iff.mpr hx, isCompact_singleton,
        by simpa [Measure.dirac_apply' x hs.1, hx] using hr⟩
    · simp [Measure.dirac_apply' x hs.1, hx] at hr⟩
  refine measureDualToSignedMeasure_eq_of_regular
    (by rw [Measure.variation_toSignedMeasure]; infer_instance) fun f ↦ ?_
  rw [diracDual_apply, integralContinuousMap_toSignedMeasure]; simp
private lemma toJordanDecomposition_dirac {K : Type*} [TopologicalSpace K] (x : K) :
    let _ : MeasurableSpace K := borel K
    (@Measure.dirac K (borel K) x).toSignedMeasure.toJordanDecomposition =
      ⟨@Measure.dirac K (borel K) x, 0, Measure.MutuallySingular.zero_right⟩ :=
  let : MeasurableSpace K := borel K
  SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
/-- Positive Jordan part of `diracDual K x` is `Measure.dirac x`. -/
theorem measureDualPosPart_diracDual (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (x : K) :
    measureDualPosPart K (diracDual K x) = @Measure.dirac K (borel K) x := by
  let : MeasurableSpace K := borel K
  rw [measureDualPosPart_def, measureDualToSignedMeasure_diracDual, toJordanDecomposition_dirac]
/-- Negative Jordan part of `diracDual K x` is `0`. -/
theorem measureDualNegPart_diracDual (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (x : K) : measureDualNegPart K (diracDual K x) = 0 := by
  let : MeasurableSpace K := borel K
  rw [measureDualNegPart_def, measureDualToSignedMeasure_diracDual, toJordanDecomposition_dirac]
/-- Total variation of `diracDual K x` is `Measure.dirac x`. -/
theorem measureDualVariation_diracDual (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (x : K) :
    measureDualVariation K (diracDual K x) = @Measure.dirac K (borel K) x := by
  rw [measureDualVariation_eq_posPart_add_negPart, measureDualPosPart_diracDual,
    measureDualNegPart_diracDual, add_zero]
end CompactT2
/-- Every Dirac functional `diracDual K x` belongs to `probMeasures K`. -/
theorem diracDual_mem_probMeasures (K : Type*) [TopologicalSpace K] (x : K) :
    diracDual K x ∈ probMeasures K :=
  (mem_probMeasures_iff K).mpr ⟨(mem_nonnegMeasures_iff K).mpr fun f hf ↦ by simpa using hf x,
    by simp⟩
/-- The Dirac map `x ↦ diracDual K x` is a topological embedding on any Tychonoff space `K`. -/
theorem isEmbedding_diracDual (K : Type*) [TopologicalSpace K] [T35Space K] :
    Topology.IsEmbedding (diracDual K) := by
  have hcont : Continuous (diracDual K) :=
    WeakDual.continuous_of_continuous_eval fun f ↦ by simpa using f.continuous
  refine ⟨Topology.isInducing_iff_nhds.mpr fun x ↦ le_antisymm
    (hcont.continuousAt (x := x)).tendsto.le_comap fun U hxU ↦ ?_,
    fun x y hxy ↦ by_contra fun hne ↦ by
      obtain ⟨f, hfc, hfx, hfy⟩ :=
        CompletelyRegularSpace.completely_regular x {y} isClosed_singleton hne
      have hgx := DFunLike.congr_fun hxy ⟨fun z ↦ (f z : ℝ), continuous_subtype_val.comp hfc⟩
      simp only [diracDual_apply, ContinuousMap.coe_mk, hfx, hfy rfl] at hgx; norm_num at hgx⟩
  obtain ⟨V, hVU, hVo, hVx⟩ := mem_nhds_iff.mp hxU
  obtain ⟨f, hfc, hfx, hfVc⟩ := CompletelyRegularSpace.completely_regular_isOpen x V hVo hVx
  refine mem_comap.mpr ⟨{μ : MeasureDual K | μ ⟨_, continuous_subtype_val.comp hfc⟩ < 1},
    (isOpen_lt (WeakDual.eval_continuous _) continuous_const).mem_nhds
      (by change diracDual K x _ < 1; simp [hfx]), fun y hy ↦ hVU (by_contra fun hyV ↦ ?_)⟩
  simp [diracDual_apply, hfVc hyV] at hy
/-- `nonnegMeasures K` is weak*-closed in `MeasureDual K`. -/
theorem isClosed_nonnegMeasures (K : Type*) [TopologicalSpace K] :
    IsClosed (nonnegMeasures K) := by
  rw [(by ext μ; simp :
    nonnegMeasures K = ⋂ f ∈ {f : C(K, ℝ) | 0 ≤ f}, {μ : MeasureDual K | 0 ≤ μ f})]
  exact isClosed_biInter fun f _ ↦ isClosed_le continuous_const (WeakDual.eval_continuous f)
/-- `probMeasures K` is weak*-closed in `MeasureDual K`. -/
theorem isClosed_probMeasures (K : Type*) [TopologicalSpace K] : IsClosed (probMeasures K) := by
  rw [(by ext μ; simp : probMeasures K = nonnegMeasures K ∩ {μ : MeasureDual K | μ 1 = 1})]
  exact (isClosed_nonnegMeasures K).inter
    (isClosed_eq (WeakDual.eval_continuous 1) continuous_const)
/-- On compact `K`, the unit ball `unitBallMeasures K` is weak*-compact (Banach--Alaoglu). -/
theorem isCompact_unitBallMeasures (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    IsCompact (unitBallMeasures K) := by
  have heq : unitBallMeasures K =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) 1 := by
    ext μ; have hnorm : ‖measureDualToStrong K μ‖ = ‖WeakDual.toStrongDual μ‖ :=
      congrArg (‖·‖) (ContinuousLinearMap.ext fun f ↦ measureDualToStrong_apply K μ f)
    simp only [mem_unitBallMeasures_iff, mem_preimage, Metric.mem_closedBall,
      dist_zero_right, hnorm]
  rw [heq]; exact WeakDual.isCompact_closedBall 0 1
/-- On compact `K`, `probMeasures K` is weak*-compact. -/
theorem isCompact_probMeasures (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    IsCompact (probMeasures K) := by
  refine (isCompact_unitBallMeasures K).of_isClosed_subset (isClosed_probMeasures K) fun μ hμ ↦ ?_
  rw [mem_probMeasures_iff] at hμ; rw [mem_unitBallMeasures_iff]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, measureDualToStrong_apply, Real.norm_eq_abs, abs_le]
  have hc : μ (‖f‖ • 1) = ‖f‖ := by rw [map_smul, hμ.2, smul_eq_mul, mul_one]
  have h1 := (mem_nonnegMeasures_iff K).mp hμ.1 (‖f‖ • 1 - f) fun x ↦ sub_nonneg.mpr
    ((le_abs_self _).trans <| by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x)
  have h2 := (mem_nonnegMeasures_iff K).mp hμ.1 (f + ‖f‖ • 1) fun x ↦ by
    have hnx := (abs_le.mp (ContinuousMap.norm_coe_le_norm f x)).1
    change (0 : ℝ) ≤ f x + ‖f‖ * 1; linarith
  rw [map_sub, hc, sub_nonneg] at h1; rw [map_add, hc] at h2; exact ⟨by linarith, h1⟩
end CompactMeasures

/-! ### 2. Measure class algebra, cones, submodules, and weak* density -/
section MeasureClassAlgebra
private lemma measureDualVariation_zero (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] : measureDualVariation K 0 = 0 := by
  let : MeasurableSpace K := borel K; have : BorelSpace K := ⟨rfl⟩
  rw [measureDualVariation_def, measureDualToSignedMeasure_eq_of_regular (μ := 0) (σ := 0)
    (by rw [VectorMeasure.variation_zero]; infer_instance) fun _ ↦ by
      dsimp only; rw [VectorMeasure.integralContinuousMap_zero]; rfl,
    VectorMeasure.variation_zero]
private lemma measureDualVariation_add_le {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (μ ν : MeasureDual K) :
    measureDualVariation K (μ + ν) ≤ measureDualVariation K μ + measureDualVariation K ν := by
  let : MeasurableSpace K := borel K; have : BorelSpace K := ⟨rfl⟩
  have hreg := regular_variation_measureDualToSignedMeasure K; have := hreg μ; have := hreg ν
  rw [measureDualVariation_def, measureDualVariation_def, measureDualVariation_def,
    measureDualToSignedMeasure_eq_of_regular (μ := μ + ν) VectorMeasure.regular_variation_add
      fun f ↦ by
        dsimp only
        rw [VectorMeasure.integralContinuousMap_add]
        change μ f + ν f =
          VectorMeasure.integralContinuousMap (measureDualToSignedMeasure K μ) f +
          VectorMeasure.integralContinuousMap (measureDualToSignedMeasure K ν) f
        rw [integralContinuousMap_measureDualToSignedMeasure,
          integralContinuousMap_measureDualToSignedMeasure,
          measureDualToStrong_apply, measureDualToStrong_apply]]
  exact VectorMeasure.variation_add_le
private lemma measureDualVariation_smul {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (c : ℝ) (μ : MeasureDual K) :
    measureDualVariation K (c • μ) = ‖c‖₊ • measureDualVariation K μ := by
  let : MeasurableSpace K := borel K; have : BorelSpace K := ⟨rfl⟩
  have := regular_variation_measureDualToSignedMeasure K μ
  rw [measureDualVariation_def, measureDualVariation_def, measureDualToSignedMeasure_eq_of_regular
    (μ := c • μ) VectorMeasure.regular_variation_smul fun f ↦ by
      dsimp only
      rw [VectorMeasure.integralContinuousMap_smul]
      change c • μ f =
        c • VectorMeasure.integralContinuousMap (measureDualToSignedMeasure K μ) f
      rw [integralContinuousMap_measureDualToSignedMeasure, measureDualToStrong_apply],
    VectorMeasure.variation_smul]
/-- Convert a finite Borel measure on compact `K` to an element of `MeasureDual K`. -/
noncomputable def measureToDual (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (ν : @Measure K (borel K)) [IsFiniteMeasure ν] : MeasureDual K :=
  let : MeasurableSpace K := borel K; have : BorelSpace K := ⟨rfl⟩
  (WeakDual.toStrongDual (𝕜 := ℝ) (E := C(K, ℝ))).symm
    (VectorMeasure.integralContinuousMap ν.toSignedMeasure)
lemma measureToDual_def (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (ν : @Measure K (borel K)) [IsFiniteMeasure ν] :
    measureToDual K ν = (let : MeasurableSpace K := borel K; have : BorelSpace K := ⟨rfl⟩
      (WeakDual.toStrongDual (𝕜 := ℝ) (E := C(K, ℝ))).symm
        (VectorMeasure.integralContinuousMap ν.toSignedMeasure)) := by rw [measureToDual]
@[simp] theorem measureToDual_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (ν : @Measure K (borel K)) [IsFiniteMeasure ν] (f : C(K, ℝ)) :
    let _ : MeasurableSpace K := borel K; measureToDual K ν f = ∫ x, f x ∂ν := by
  let : MeasurableSpace K := borel K; have : BorelSpace K := ⟨rfl⟩; rw [measureToDual]
  exact integralContinuousMap_toSignedMeasure ν f
private lemma measureToDual_mem_nonnegMeasures {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (ν : @Measure K (borel K)) [IsFiniteMeasure ν] :
    measureToDual K ν ∈ nonnegMeasures K :=
  (mem_nonnegMeasures_iff K).mpr fun f hf ↦ by
    let : MeasurableSpace K := borel K; rw [measureToDual_apply]
    exact integral_nonneg fun x ↦ hf x
private lemma measureDualVariation_measureToDual {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (ν : @Measure K (borel K)) [IsFiniteMeasure ν]
    (hν : let _ : MeasurableSpace K := borel K; ν.Regular) :
    measureDualVariation K (measureToDual K ν) = ν := by
  let : MeasurableSpace K := borel K; have : BorelSpace K := ⟨rfl⟩
  rw [measureDualVariation_def, measureDualToSignedMeasure_eq_of_regular (σ := ν.toSignedMeasure)
    (by rw [Measure.variation_toSignedMeasure]; exact hν) fun f ↦ by
      rw [measureToDual_apply, integralContinuousMap_toSignedMeasure],
    Measure.variation_toSignedMeasure]
/-- The positive Jordan part of `μ : MeasureDual K` viewed in `MeasureDual K`. -/
noncomputable def posPartDual (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (μ : MeasureDual K) : MeasureDual K :=
  let _ : MeasurableSpace K := borel K; let _ := isFiniteMeasure_measureDualPosPart K μ
  measureToDual K (measureDualPosPart K μ)
lemma posPartDual_def (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (μ : MeasureDual K) : posPartDual K μ = (let : MeasurableSpace K := borel K
      let _ := isFiniteMeasure_measureDualPosPart K μ
      measureToDual K (measureDualPosPart K μ)) := by rw [posPartDual]
/-- The negative Jordan part of `μ : MeasureDual K` viewed in `MeasureDual K`. -/
noncomputable def negPartDual (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (μ : MeasureDual K) : MeasureDual K :=
  let _ : MeasurableSpace K := borel K; let _ := isFiniteMeasure_measureDualNegPart K μ
  measureToDual K (measureDualNegPart K μ)
lemma negPartDual_def (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (μ : MeasureDual K) : negPartDual K μ = (let : MeasurableSpace K := borel K
      let _ := isFiniteMeasure_measureDualNegPart K μ
      measureToDual K (measureDualNegPart K μ)) := by rw [negPartDual]
@[simp] theorem posPartDual_apply {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (μ : MeasureDual K) (f : C(K, ℝ)) : let _ : MeasurableSpace K := borel K
    posPartDual K μ f = ∫ x, f x ∂(measureDualPosPart K μ) :=
  let : MeasurableSpace K := borel K; have := isFiniteMeasure_measureDualPosPart K μ
  measureToDual_apply _ f
@[simp] theorem negPartDual_apply {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (μ : MeasureDual K) (f : C(K, ℝ)) : let _ : MeasurableSpace K := borel K
    negPartDual K μ f = ∫ x, f x ∂(measureDualNegPart K μ) :=
  let : MeasurableSpace K := borel K; have := isFiniteMeasure_measureDualNegPart K μ
  measureToDual_apply _ f
/-- `posPartDual K μ` is nonnegative. -/
theorem posPartDual_mem_nonnegMeasures {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (μ : MeasureDual K) : posPartDual K μ ∈ nonnegMeasures K :=
  let : MeasurableSpace K := borel K; have := isFiniteMeasure_measureDualPosPart K μ
  measureToDual_mem_nonnegMeasures _
/-- `negPartDual K μ` is nonnegative. -/
theorem negPartDual_mem_nonnegMeasures {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (μ : MeasureDual K) : negPartDual K μ ∈ nonnegMeasures K :=
  let : MeasurableSpace K := borel K; have := isFiniteMeasure_measureDualNegPart K μ
  measureToDual_mem_nonnegMeasures _
/-- Jordan decomposition inside `MeasureDual K`: `posPartDual K μ - negPartDual K μ = μ`. -/
theorem posPartDual_sub_negPartDual (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (μ : MeasureDual K) : posPartDual K μ - negPartDual K μ = μ := DFunLike.ext _ _ fun f ↦ by
  change posPartDual K μ f - negPartDual K μ f = μ f
  rw [posPartDual_apply, negPartDual_apply, ← measureDual_apply_eq_integral K μ f]
/-- Total variation of `posPartDual K μ` is `measureDualPosPart K μ`. -/
theorem measureDualVariation_posPartDual (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (μ : MeasureDual K) :
    measureDualVariation K (posPartDual K μ) = measureDualPosPart K μ :=
  let : MeasurableSpace K := borel K; have := isFiniteMeasure_measureDualPosPart K μ
  measureDualVariation_measureToDual _ (regular_measureDualPosPart K μ)
/-- Total variation of `negPartDual K μ` is `measureDualNegPart K μ`. -/
theorem measureDualVariation_negPartDual (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (μ : MeasureDual K) :
    measureDualVariation K (negPartDual K μ) = measureDualNegPart K μ :=
  let : MeasurableSpace K := borel K; have := isFiniteMeasure_measureDualNegPart K μ
  measureDualVariation_measureToDual _ (regular_measureDualNegPart K μ)
/-- Inclusion $M_d(X) \subseteq M_R(X)$. -/
theorem isMeasureClass_d_subset_R (X : Type*) [TopologicalSpace X] :
    isMeasureClass .d X ⊆ isMeasureClass .R X := fun _ hμ ↦ by
  obtain ⟨C, hC, hμC⟩ := mem_isMeasureClass_d.mp hμ
  exact mem_isMeasureClass_R.mpr ⟨C, by simpa using isSigmaCompact_biUnion hC fun (x : X) _ ↦
    (isCompact_singleton (x := x)).isSigmaCompact, hμC⟩
/-- Inclusion $M_\beta(X) \subseteq M_R(X)$. -/
theorem isMeasureClass_beta_subset_R (X : Type*) [TopologicalSpace X] :
    isMeasureClass .beta X ⊆ isMeasureClass .R X := fun _ hμ ↦
  let ⟨K, hK, hμK⟩ := mem_isMeasureClass_beta.mp hμ
  mem_isMeasureClass_R.mpr ⟨K, hK.isSigmaCompact, hμK⟩
/-- Inclusion $M_R(X) \subseteq M_\tau(X)$. -/
theorem isMeasureClass_R_subset_tau (X : Type*) [TopologicalSpace X] :
    isMeasureClass .R X ⊆ isMeasureClass .tau X := fun _ hμ ↦
  let ⟨_, _, hμS⟩ := mem_isMeasureClass_R.mp hμ
  mem_isMeasureClass_tau.mpr fun _ _ hK ↦ nonpos_iff_eq_zero.mp
    ((measure_mono (hK.trans (compl_subset_compl.mpr (image_subset_range _ _)))).trans_eq hμS)
/-- Inclusion $M_\tau(X) \subseteq M_\sigma(X)$. -/
theorem isMeasureClass_tau_subset_sigma (X : Type*) [TopologicalSpace X] :
    isMeasureClass .tau X ⊆ isMeasureClass .sigma X := fun _ hμ ↦
  mem_isMeasureClass_sigma.mpr fun K hK _ hKs ↦ mem_isMeasureClass_tau.mp hμ K hK hKs
/-- Inclusion $M_\sigma(X) \subseteq M_a(X)$. -/
theorem isMeasureClass_sigma_subset_a (X : Type*) [TopologicalSpace X] :
    isMeasureClass .sigma X ⊆ isMeasureClass .a X := fun _ _ ↦ mem_isMeasureClass_a
/-- Identity $M_a(X) = M(\beta X)$. -/
theorem isMeasureClass_a_eq_univ (X : Type*) [TopologicalSpace X] :
    isMeasureClass .a X = Set.univ := Set.eq_univ_of_forall fun _ ↦ mem_isMeasureClass_a
/-- Monotonicity of $Q_k(X)$ with respect to inclusions of measure classes. -/
theorem measureSpace_mono (Q : FunctorClass) {p q : MeasureClass} {X : Type*} [TopologicalSpace X]
    (hpq : isMeasureClass p X ⊆ isMeasureClass q X) :
    measureSpace Q p X ⊆ measureSpace Q q X := by
  cases Q <;> simp only [measureSpace_M, measureSpace_MPlus, measureSpace_U, measureSpace_UPlus,
    measureSpace_P] <;> try exact hpq
  all_goals exact inter_subset_inter_left _ hpq
private lemma isMeasureClass_of_variation_le_smul {k : MeasureClass} {X : Type*}
    [TopologicalSpace X] {μ ν : MeasureDual (StoneCech X)} {c : ℝ≥0}
    (hμ : μ ∈ isMeasureClass k X)
    (hle : measureDualVariation (StoneCech X) ν ≤ c • measureDualVariation (StoneCech X) μ) :
    ν ∈ isMeasureClass k X :=
  let hz : ∀ s, measureDualVariation (StoneCech X) μ s = 0 →
      measureDualVariation (StoneCech X) ν s = 0 :=
    fun s hs ↦ nonpos_iff_eq_zero.mp ((hle s).trans_eq (by simp [hs]))
  match k with
  | .d => let ⟨C, hC, h⟩ := mem_isMeasureClass_d.mp hμ; mem_isMeasureClass_d.mpr ⟨C, hC, hz _ h⟩
  | .beta => let ⟨K, hK, h⟩ := mem_isMeasureClass_beta.mp hμ
    mem_isMeasureClass_beta.mpr ⟨K, hK, hz _ h⟩
  | .R => let ⟨S, hS, h⟩ := mem_isMeasureClass_R.mp hμ; mem_isMeasureClass_R.mpr ⟨S, hS, hz _ h⟩
  | .tau => mem_isMeasureClass_tau.mpr fun K hK hs ↦ hz _ (mem_isMeasureClass_tau.mp hμ K hK hs)
  | .sigma => mem_isMeasureClass_sigma.mpr fun K hK hG hs ↦
    hz _ (mem_isMeasureClass_sigma.mp hμ K hK hG hs)
  | .a => mem_isMeasureClass_a
private lemma variation_compl_image_union_eq_zero {X : Type*} [TopologicalSpace X]
    {μ ν : MeasureDual (StoneCech X)} {A B : Set X}
    (hA : measureDualVariation (StoneCech X) μ (stoneCechUnit '' A)ᶜ = 0)
    (hB : measureDualVariation (StoneCech X) ν (stoneCechUnit '' B)ᶜ = 0) :
    measureDualVariation (StoneCech X) (μ + ν) (stoneCechUnit '' (A ∪ B))ᶜ = 0 :=
  nonpos_iff_eq_zero.mp <| (measureDualVariation_add_le μ ν _).trans <|
    (add_le_add (measure_mono (compl_subset_compl.mpr (image_mono subset_union_left)))
      (measure_mono (compl_subset_compl.mpr (image_mono subset_union_right)))).trans_eq (by
        change measureDualVariation (StoneCech X) μ _ + measureDualVariation (StoneCech X) ν _ = 0
        rw [hA, hB, zero_add])
private lemma zero_mem_isMeasureClass (k : MeasureClass) (X : Type*) [TopologicalSpace X] :
    (0 : MeasureDual (StoneCech X)) ∈ isMeasureClass k X :=
  have hz := measureDualVariation_zero (StoneCech X)
  have hd : (0 : MeasureDual (StoneCech X)) ∈ isMeasureClass .d X :=
    mem_isMeasureClass_d.mpr ⟨∅, countable_empty, by simp [hz]⟩
  have hr := isMeasureClass_d_subset_R X hd; have ht := isMeasureClass_R_subset_tau X hr
  match k with
  | .d => hd | .beta => mem_isMeasureClass_beta.mpr ⟨∅, isCompact_empty, by simp [hz]⟩
  | .R => hr | .tau => ht
  | .sigma => isMeasureClass_tau_subset_sigma X ht | .a => mem_isMeasureClass_a
private lemma add_mem_isMeasureClass {k : MeasureClass} {X : Type*} [TopologicalSpace X]
    {μ ν : MeasureDual (StoneCech X)} (hμ : μ ∈ isMeasureClass k X)
    (hν : ν ∈ isMeasureClass k X) : μ + ν ∈ isMeasureClass k X :=
  have hle := measureDualVariation_add_le μ ν; match k with
  | .d => let ⟨C₁, hC₁, h₁⟩ := mem_isMeasureClass_d.mp hμ
    let ⟨C₂, hC₂, h₂⟩ := mem_isMeasureClass_d.mp hν
    mem_isMeasureClass_d.mpr ⟨C₁ ∪ C₂, hC₁.union hC₂, variation_compl_image_union_eq_zero h₁ h₂⟩
  | .beta => let ⟨K₁, hK₁, h₁⟩ := mem_isMeasureClass_beta.mp hμ
    let ⟨K₂, hK₂, h₂⟩ := mem_isMeasureClass_beta.mp hν
    mem_isMeasureClass_beta.mpr
      ⟨K₁ ∪ K₂, hK₁.union hK₂, variation_compl_image_union_eq_zero h₁ h₂⟩
  | .R => let ⟨_, ⟨K₁, hK₁, rfl⟩, h₁⟩ := mem_isMeasureClass_R.mp hμ
    let ⟨_, ⟨K₂, hK₂, rfl⟩, h₂⟩ := mem_isMeasureClass_R.mp hν
    mem_isMeasureClass_R.mpr ⟨(⋃ n, K₁ n) ∪ (⋃ n, K₂ n),
      ⟨fun n ↦ K₁ n ∪ K₂ n, fun n ↦ (hK₁ n).union (hK₂ n), by ext x; simp [exists_or]⟩,
      variation_compl_image_union_eq_zero h₁ h₂⟩
  | .tau => mem_isMeasureClass_tau.mpr fun K hK hKs ↦ nonpos_iff_eq_zero.mp ((hle K).trans_eq
      (by rw [add_apply, mem_isMeasureClass_tau.mp hμ K hK hKs,
        mem_isMeasureClass_tau.mp hν K hK hKs, zero_add]))
  | .sigma => mem_isMeasureClass_sigma.mpr fun K hK hG hKs ↦ nonpos_iff_eq_zero.mp
      ((hle K).trans_eq (by rw [add_apply, mem_isMeasureClass_sigma.mp hμ K hK hG hKs,
        mem_isMeasureClass_sigma.mp hν K hK hG hKs, zero_add]))
  | .a => mem_isMeasureClass_a
/-- Each measure class `isMeasureClass k X` forms an `ℝ`-linear submodule of
`MeasureDual (StoneCech X)`. -/
def measureClassSubmodule (k : MeasureClass) (X : Type*) [TopologicalSpace X] :
    Submodule ℝ (MeasureDual (StoneCech X)) where
  carrier := isMeasureClass k X; zero_mem' := zero_mem_isMeasureClass k X
  add_mem' hμ hν := add_mem_isMeasureClass hμ hν
  smul_mem' c _ hμ := isMeasureClass_of_variation_le_smul hμ
    (le_of_eq (measureDualVariation_smul c _))
@[simp] theorem coe_measureClassSubmodule (k : MeasureClass) (X : Type*) [TopologicalSpace X] :
    (measureClassSubmodule k X : Set (MeasureDual (StoneCech X))) = isMeasureClass k X := by
  rw [measureClassSubmodule]; rfl
@[simp] theorem mem_measureClassSubmodule_iff (k : MeasureClass) (X : Type*) [TopologicalSpace X]
    {μ : MeasureDual (StoneCech X)} :
    μ ∈ measureClassSubmodule k X ↔ μ ∈ isMeasureClass k X := by
  rw [← SetLike.mem_coe, coe_measureClassSubmodule]
/-- Closure of `isMeasureClass k X` under taking positive and negative Jordan parts. -/
theorem mem_isMeasureClass_iff_posPart_negPart (k : MeasureClass) (X : Type*) [TopologicalSpace X]
    {μ : MeasureDual (StoneCech X)} :
    μ ∈ isMeasureClass k X ↔
      posPartDual (StoneCech X) μ ∈ isMeasureClass k X ∧
        negPartDual (StoneCech X) μ ∈ isMeasureClass k X := by
  refine ⟨fun hμ ↦ ⟨isMeasureClass_of_variation_le_smul (c := 1) hμ ?_,
    isMeasureClass_of_variation_le_smul (c := 1) hμ ?_⟩, fun ⟨hp, hn⟩ ↦ ?_⟩
  · rw [one_smul, measureDualVariation_posPartDual, measureDualVariation_eq_posPart_add_negPart]
    exact Measure.le_add_right le_rfl
  · rw [one_smul, measureDualVariation_negPartDual, measureDualVariation_eq_posPart_add_negPart]
    exact Measure.le_add_left le_rfl
  · rw [← posPartDual_sub_negPartDual (StoneCech X) μ]
    exact (measureClassSubmodule k X).sub_mem ((mem_measureClassSubmodule_iff k X).mpr hp)
      ((mem_measureClassSubmodule_iff k X).mpr hn)
/-- Every Dirac measure at `stoneCechUnit x` lies in every measure class `isMeasureClass k X`. -/
theorem diracDual_stoneCechUnit_mem_isMeasureClass (k : MeasureClass) {X : Type*}
    [TopologicalSpace X] (x : X) :
    diracDual (StoneCech X) (stoneCechUnit x) ∈ isMeasureClass k X :=
  have h0 : measureDualVariation (StoneCech X)
      (diracDual (StoneCech X) (stoneCechUnit x)) (stoneCechUnit '' {x})ᶜ = 0 := by
    let : MeasurableSpace (StoneCech X) := borel _; have : BorelSpace (StoneCech X) := ⟨rfl⟩
    rw [measureDualVariation_diracDual, image_singleton,
      Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]; simp
  have hd : diracDual (StoneCech X) (stoneCechUnit x) ∈ isMeasureClass .d X :=
    mem_isMeasureClass_d.mpr ⟨{x}, countable_singleton x, h0⟩
  have hr := isMeasureClass_d_subset_R X hd; have ht := isMeasureClass_R_subset_tau X hr
  match k with
  | .d => hd | .beta => mem_isMeasureClass_beta.mpr ⟨{x}, isCompact_singleton, h0⟩
  | .R => hr | .tau => ht
  | .sigma => isMeasureClass_tau_subset_sigma X ht | .a => mem_isMeasureClass_a
/-- Every Dirac measure at `stoneCechUnit x` belongs to $P_k(X)$. -/
theorem diracDual_stoneCechUnit_mem_measureSpace_P (k : MeasureClass) {X : Type*}
    [TopologicalSpace X] (x : X) :
    diracDual (StoneCech X) (stoneCechUnit x) ∈ measureSpace .P k X :=
  measureSpace_P k X ▸ ⟨diracDual_stoneCechUnit_mem_isMeasureClass k x,
    diracDual_mem_probMeasures (StoneCech X) (stoneCechUnit x)⟩
/-- The `ℝ`-span of Dirac functionals `{δ_{β x} | x : X}` is weak*-dense in
`MeasureDual (β X)`. -/
theorem dense_finiteDiracSpan (X : Type*) [TopologicalSpace X] :
    Dense (Submodule.span ℝ (Set.range fun x : X ↦
      diracDual (StoneCech X) (stoneCechUnit x)) : Set (MeasureDual (StoneCech X))) := by
  let W := WeakBilin (topDualPairing ℝ C(StoneCech X, ℝ)); let S : Submodule ℝ W :=
    Submodule.span ℝ (Set.range fun x : X ↦ (diracDual (StoneCech X) (stoneCechUnit x) : W))
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]; intro μ; by_contra hμ
  change (μ : W) ∉ closure (S : Set W) at hμ
  obtain ⟨l, u, hlS, _⟩ := geometric_hahn_banach_closed_point S.convex.closure isClosed_closure hμ
  obtain ⟨f, hf⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ C(StoneCech X, ℝ)) l
  have hl0 : ∀ a ∈ S, l a = 0 := fun a ha ↦ by_contra fun hne ↦ by
    have h1 : (|u| + 1) / l a * l a < u := by
      simpa [map_smul, smul_eq_mul] using
        hlS (((|u| + 1) / l a) • a) (subset_closure (S.smul_mem _ ha))
    rw [div_mul_cancel₀ _ hne] at h1; linarith [le_abs_self u]
  have hf0 : ∀ x : X, f (stoneCechUnit x) = 0 := fun x ↦ by
    have h0 := hl0 _ (Submodule.subset_span (mem_range_self x))
    rw [← hf] at h0; change (diracDual (StoneCech X) (stoneCechUnit x)) f = 0 at h0
    simpa [diracDual_apply] using h0
  have hfeq0 : f = 0 := ContinuousMap.ext fun z ↦ congrFun
    (f.continuous.ext_on denseRange_stoneCechUnit continuous_const fun _ ⟨x, hx⟩ ↦ hx ▸ hf0 x) z
  have hμ0 : l μ = 0 := by rw [← hf, hfeq0, map_zero]; rfl
  linarith [(by simpa using hlS 0 (subset_closure S.zero_mem) : 0 < u)]
/-- Every measure class submodule `measureClassSubmodule k X` is weak*-dense in `M(β X)`. -/
theorem dense_measureClassSubmodule (k : MeasureClass) (X : Type*) [TopologicalSpace X] :
    Dense (measureClassSubmodule k X : Set (MeasureDual (StoneCech X))) :=
  (dense_finiteDiracSpan X).mono <| SetLike.coe_subset_coe.mpr <| Submodule.span_le.mpr <| by
    rintro _ ⟨x, rfl⟩
    exact (mem_measureClassSubmodule_iff k X).mpr (diracDual_stoneCechUnit_mem_isMeasureClass k x)
/-- For $M_p(X), M_q(X)$, $M_p(X) \cap M_q(X)$ is weak*-dense in $M_q(X)$. -/
theorem dense_measureSpace_M (p q : MeasureClass) (X : Type*) [TopologicalSpace X] :
    Dense ((Subtype.val : measureSpace .M q X → MeasureDual (StoneCech X)) ⁻¹'
      measureSpace .M p X) := by
  rw [dense_iff_inter_open]; intro U hUo ⟨⟨μ, _⟩, hμU⟩
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
  have hsp : ∀ r, (Submodule.span ℝ (Set.range fun x : X ↦ diracDual (StoneCech X)
      (stoneCechUnit x)) : Set (MeasureDual (StoneCech X))) ⊆ measureSpace .M r X := fun r ↦ by
    rw [measureSpace_M, ← coe_measureClassSubmodule r X, SetLike.coe_subset_coe]
    refine Submodule.span_le.mpr ?_; rintro _ ⟨x, rfl⟩
    exact (mem_measureClassSubmodule_iff r X).mpr (diracDual_stoneCechUnit_mem_isMeasureClass r x)
  obtain ⟨ν, hνV, hνsp⟩ := (dense_finiteDiracSpan X).inter_open_nonempty V hVo ⟨μ, hμU⟩
  exact ⟨⟨ν, hsp q hνsp⟩, hνV, hsp p hνsp⟩
private lemma mem_cone_of_nonneg {k : MeasureClass} {X : Type*} [TopologicalSpace X] [Nonempty X]
    {η : MeasureDual (StoneCech X)} (hηk : η ∈ isMeasureClass k X)
    (hηpos : η ∈ nonnegMeasures (StoneCech X)) :
    ∃ μ ∈ measureSpace .P k X, 0 ≤ η 1 ∧ η = (η 1) • μ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have ht : 0 ≤ η 1 := (mem_nonnegMeasures_iff (StoneCech X)).mp hηpos 1 fun _ ↦ zero_le_one
  by_cases ht0 : η 1 = 0
  · have hη0 : η = 0 := (map_eq_zero_iff _ (measureDualToStrong (StoneCech X)).injective).mp
      ((norm_eq_zero (a := measureDualToStrong (StoneCech X) η)).mp
        (by rw [norm_eq_apply_one_of_mem_nonnegMeasures hηpos, ht0]))
    exact ⟨diracDual (StoneCech X) (stoneCechUnit x₀),
      diracDual_stoneCechUnit_mem_measureSpace_P k x₀, ht, by rw [ht0, zero_smul, hη0]⟩
  · refine ⟨(η 1)⁻¹ • η, measureSpace_P k X ▸ ⟨(measureClassSubmodule k X).smul_mem _
        ((mem_measureClassSubmodule_iff k X).mpr hηk), (mem_probMeasures_iff _).mpr
        ⟨(mem_nonnegMeasures_iff _).mpr fun f hf ↦ smul_nonneg (inv_nonneg.mpr ht)
          ((mem_nonnegMeasures_iff (StoneCech X)).mp hηpos f hf),
        by change (η 1)⁻¹ * η 1 = 1; exact inv_mul_cancel₀ ht0⟩⟩,
      ht, by rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]⟩
private lemma exists_cone_diff_of_mem {k : MeasureClass} {X : Type*} [TopologicalSpace X]
    [Nonempty X] {ξ : MeasureDual (StoneCech X)} (hξ : ξ ∈ isMeasureClass k X) :
    ∃ μ ∈ measureSpace .P k X, ∃ ν ∈ measureSpace .P k X,
      let t := posPartDual (StoneCech X) ξ 1; let q := negPartDual (StoneCech X) ξ 1
      0 ≤ t ∧ 0 ≤ q ∧ ξ = t • μ - q • ν := by
  obtain ⟨hp, hn⟩ := (mem_isMeasureClass_iff_posPart_negPart k X).mp hξ
  obtain ⟨μ, hμ, ht, hpt⟩ := mem_cone_of_nonneg hp (posPartDual_mem_nonnegMeasures ξ)
  obtain ⟨ν, hν, hq, hnq⟩ := mem_cone_of_nonneg hn (negPartDual_mem_nonnegMeasures ξ)
  exact ⟨μ, hμ, ν, hν, ht, hq, hpt ▸ hnq ▸ (posPartDual_sub_negPartDual (StoneCech X) ξ).symm⟩
/-- For nonempty $X$, $M_k(X) = \{t\mu - q\nu : \mu, \nu \in P_k(X),\, 0 \le t, q\}$. -/
theorem isMeasureClass_eq_cone_diff (k : MeasureClass) (X : Type*) [TopologicalSpace X]
    [Nonempty X] :
    isMeasureClass k X = {ξ | ∃ μ ∈ measureSpace .P k X, ∃ ν ∈ measureSpace .P k X,
      ∃ t q : ℝ, 0 ≤ t ∧ 0 ≤ q ∧ ξ = t • μ - q • ν} := by
  ext ξ; refine ⟨fun hξ ↦ ?_, fun ⟨μ, hμ, ν, hν, t, q, _, _, hξeq⟩ ↦ ?_⟩
  · obtain ⟨μ, hμ, ν, hν, ht, hq, hξeq⟩ := exists_cone_diff_of_mem hξ
    exact ⟨μ, hμ, ν, hν, _, _, ht, hq, hξeq⟩
  · rw [measureSpace_P, mem_inter_iff] at hμ hν; rw [hξeq]
    exact (measureClassSubmodule k X).sub_mem
      ((measureClassSubmodule k X).smul_mem t ((mem_measureClassSubmodule_iff k X).mpr hμ.1))
      ((measureClassSubmodule k X).smul_mem q ((mem_measureClassSubmodule_iff k X).mpr hν.1))
/-- For nonempty $X$, $M_k^+(X) = \{t\mu : \mu \in P_k(X),\, 0 \le t\}$. -/
theorem measureSpace_MPlus_eq_cone (k : MeasureClass) (X : Type*) [TopologicalSpace X]
    [Nonempty X] :
    measureSpace .MPlus k X = {ξ | ∃ μ ∈ measureSpace .P k X, ∃ t : ℝ, 0 ≤ t ∧ ξ = t • μ} := by
  ext ξ; rw [measureSpace_MPlus, mem_inter_iff]; constructor
  · rintro ⟨hξk, hξpos⟩; obtain ⟨μ, hμ, ht, h⟩ := mem_cone_of_nonneg hξk hξpos
    exact ⟨μ, hμ, ξ 1, ht, h⟩
  · rintro ⟨μ, hμ, t, ht, rfl⟩; rw [measureSpace_P, mem_inter_iff, mem_probMeasures_iff] at hμ
    exact ⟨(measureClassSubmodule k X).smul_mem t ((mem_measureClassSubmodule_iff k X).mpr hμ.1),
      (mem_nonnegMeasures_iff _).mpr fun f hf ↦
        smul_nonneg ht ((mem_nonnegMeasures_iff _).mp hμ.2.1 f hf)⟩
/-- For nonempty $X$,
$U_k(X) = \{t\mu - q\nu : \mu, \nu \in P_k(X),\, 0 \le t, q,\, t + q \le 1\}$. -/
theorem measureSpace_U_eq_convex (k : MeasureClass) (X : Type*) [TopologicalSpace X]
    [Nonempty X] :
    measureSpace .U k X = {ξ | ∃ μ ∈ measureSpace .P k X, ∃ ν ∈ measureSpace .P k X,
      ∃ t q : ℝ, 0 ≤ t ∧ 0 ≤ q ∧ t + q ≤ 1 ∧ ξ = t • μ - q • ν} := by
  ext ξ; rw [measureSpace_U, mem_inter_iff, mem_unitBallMeasures_iff]; constructor
  · rintro ⟨hξk, hξnorm⟩; obtain ⟨μ, hμ, ν, hν, ht, hq, hξeq⟩ := exists_cone_diff_of_mem hξk
    let : MeasurableSpace (StoneCech X) := borel _
    have := isFiniteMeasure_measureDualPosPart (StoneCech X) ξ
    have := isFiniteMeasure_measureDualNegPart (StoneCech X) ξ
    refine ⟨μ, hμ, ν, hν, _, _, ht, hq, ?_, hξeq⟩
    simpa only [posPartDual_apply, negPartDual_apply, ContinuousMap.coe_one, Pi.one_apply,
      integral_const, smul_eq_mul, mul_one, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← add_apply,
      ← measureDualVariation_eq_posPart_add_negPart,
      ← norm_measureDualToStrong_eq_variation] using hξnorm
  · rintro ⟨μ, hμ, ν, hν, t, q, ht, hq, hsum, rfl⟩
    rw [measureSpace_P, mem_inter_iff] at hμ hν
    refine ⟨(measureClassSubmodule k X).sub_mem
      ((measureClassSubmodule k X).smul_mem t ((mem_measureClassSubmodule_iff k X).mpr hμ.1))
      ((measureClassSubmodule k X).smul_mem q ((mem_measureClassSubmodule_iff k X).mpr hν.1)),
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_⟩
    have hle1 : ∀ η ∈ probMeasures (StoneCech X), |η f| ≤ ‖f‖ := fun η hη ↦ by
      have h := (measureDualToStrong (StoneCech X) η).le_opNorm f
      have hp := (mem_probMeasures_iff _).mp hη
      rwa [measureDualToStrong_apply, norm_eq_apply_one_of_mem_nonnegMeasures hp.1,
        hp.2, one_mul] at h
    rw [one_mul, measureDualToStrong_apply, Real.norm_eq_abs]; change |t * μ f - q * ν f| ≤ ‖f‖
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg hq]
    nlinarith [hle1 μ hμ.2, hle1 ν hν.2, norm_nonneg f]
end MeasureClassAlgebra

/-! ### 3. Functorial pushforwards `measureDualMap` and `stoneCechMap` -/
section PushforwardProperties
/-- `measureDualMap` preserves the identity map. -/
@[simp] theorem measureDualMap_id (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    measureDualMap (ContinuousMap.id K) = ContinuousLinearMap.id ℝ (MeasureDual K) := by
  ext μ : 1; exact DFunLike.ext _ _ fun f ↦ by simp
/-- `measureDualMap` is functorial under composition of continuous maps. -/
theorem measureDualMap_comp {K L M : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace L] [CompactSpace L] [TopologicalSpace M] [CompactSpace M]
    (g : C(L, M)) (f : C(K, L)) :
    measureDualMap (g.comp f) = (measureDualMap g).comp (measureDualMap f) := by
  ext μ : 1; exact DFunLike.ext _ _ fun h ↦ by simp
/-- `stoneCechMap` preserves the identity map. -/
@[simp] theorem stoneCechMap_id (X : Type*) [TopologicalSpace X] :
    stoneCechMap (ContinuousMap.id X) = ContinuousMap.id (StoneCech X) :=
  DFunLike.coe_injective (stoneCech_hom_ext (stoneCechMap (ContinuousMap.id X)).continuous
    continuous_id (funext fun x ↦ stoneCechMap_apply_unit (ContinuousMap.id X) x))
/-- `stoneCechMap` is functorial under composition of continuous maps. -/
theorem stoneCechMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    stoneCechMap (g.comp f) = (stoneCechMap g).comp (stoneCechMap f) :=
  DFunLike.coe_injective (stoneCech_hom_ext (stoneCechMap (g.comp f)).continuous
    ((stoneCechMap g).comp (stoneCechMap f)).continuous (funext fun x ↦ by dsimp; simp))
private lemma measure_map_le_preimage_of_compact {K L : Type*} [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace L] [T2Space L] (f : C(K, L)) (ν : @Measure K (borel K))
    (hout : let _ : MeasurableSpace K := borel K; ν.OuterRegular) (B : Set L) :
    let _ : MeasurableSpace K := borel K; let _ : MeasurableSpace L := borel L
    (ν.map f) B ≤ ν (f ⁻¹' B) := by
  let : MeasurableSpace K := borel K; have : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace L := borel L; have : BorelSpace L := ⟨rfl⟩
  have : ν.OuterRegular := hout; rw [Set.measure_eq_iInf_isOpen (f ⁻¹' B) ν]
  refine le_iInf₂ fun U hBU ↦ le_iInf fun hUo ↦ ?_; have hVo : IsOpen (f '' Uᶜ)ᶜ :=
    (hUo.isClosed_compl.isCompact.image f.continuous).isClosed.isOpen_compl
  calc (ν.map f) B ≤ (ν.map f) (f '' Uᶜ)ᶜ :=
        measure_mono fun y hyB ⟨x, hxU, hxy⟩ ↦ hxU (hBU (by rw [mem_preimage, hxy]; exact hyB))
    _ = ν (f ⁻¹' (f '' Uᶜ)ᶜ) := Measure.map_apply f.continuous.measurable hVo.measurableSet
    _ ≤ ν U := measure_mono fun x hxV ↦ by_contra fun hxU ↦ hxV ⟨x, hxU, rfl⟩
private lemma measureDualToSignedMeasure_measureDualMap {K L : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [TopologicalSpace L] [CompactSpace L] [T2Space L]
    (f : C(K, L)) (μ : MeasureDual K) :
    let _ : MeasurableSpace K := borel K; let _ : MeasurableSpace L := borel L
    let _ := isFiniteMeasure_measureDualPosPart K μ
    let _ := isFiniteMeasure_measureDualNegPart K μ
    let _ := Measure.isFiniteMeasure_map (measureDualPosPart K μ) f
    let _ := Measure.isFiniteMeasure_map (measureDualNegPart K μ) f
    measureDualToSignedMeasure L (measureDualMap f μ) =
      ((measureDualPosPart K μ).map f).toSignedMeasure -
        ((measureDualNegPart K μ).map f).toSignedMeasure := by
  let : MeasurableSpace K := borel K; have : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace L := borel L; have : BorelSpace L := ⟨rfl⟩
  have := isFiniteMeasure_measureDualPosPart K μ; have := isFiniteMeasure_measureDualNegPart K μ
  have := regular_measureDualPosPart K μ; have := regular_measureDualNegPart K μ
  have := Measure.isFiniteMeasure_map (measureDualPosPart K μ) f
  have := Measure.isFiniteMeasure_map (measureDualNegPart K μ) f
  have hreg : ∀ (ν : @Measure K (borel K)) [IsFiniteMeasure ν] [ν.Regular],
      (ν.map f).toSignedMeasure.variation.Regular := fun ν _ _ ↦ by
    have : (ν.map f).InnerRegularCompactLTTop := .map_of_continuous f.continuous
    rw [Measure.variation_toSignedMeasure]; infer_instance
  have := hreg (measureDualPosPart K μ); have := hreg (measureDualNegPart K μ)
  refine measureDualToSignedMeasure_eq_of_regular VectorMeasure.regular_variation_sub fun g ↦ ?_
  rw [measureDualMap_apply, VectorMeasure.integralContinuousMap_apply,
    VectorMeasure.integral_mul_toSignedMeasure_sub
      g.continuous.integrable_of_compactSpace g.continuous.integrable_of_compactSpace]
  simp_rw [integral_map f.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  exact measureDual_apply_eq_integral K μ (g.comp f)
/-- Variation contraction under pushforward: $|M(f)(\mu)|(B) \le |\mu|(f^{-1}(B))$. -/
theorem measureDualVariation_measureDualMap_le {K L : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [TopologicalSpace L] [CompactSpace L] [T2Space L] (f : C(K, L))
    (μ : MeasureDual K) (B : Set L) :
    measureDualVariation L (measureDualMap f μ) B ≤ measureDualVariation K μ (f ⁻¹' B) := by
  let : MeasurableSpace K := borel K; have : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace L := borel L; have : BorelSpace L := ⟨rfl⟩
  have := isFiniteMeasure_measureDualPosPart K μ; have := isFiniteMeasure_measureDualNegPart K μ
  have := Measure.isFiniteMeasure_map (measureDualPosPart K μ) f
  have := Measure.isFiniteMeasure_map (measureDualNegPart K μ) f
  have := regular_measureDualVariation K μ
  refine le_trans ?_ (measure_map_le_preimage_of_compact f _ inferInstance B)
  rw [measureDualVariation_def, measureDualToSignedMeasure_measureDualMap f μ]
  refine (VectorMeasure.variation_sub_le B).trans_eq ?_
  rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure,
    ← Measure.map_add _ _ f.continuous.measurable, ← measureDualVariation_eq_posPart_add_negPart]
/-- Exact variation pushforward for nonnegative functionals on compact Hausdorff spaces. -/
theorem measureDualVariation_measureDualMap_of_mem_nonnegMeasures {K L : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [TopologicalSpace L] [CompactSpace L]
    [T2Space L] (f : C(K, L)) {μ : MeasureDual K} (hμ : μ ∈ nonnegMeasures K) :
    let _ : MeasurableSpace K := borel K; let _ : MeasurableSpace L := borel L
    measureDualVariation L (measureDualMap f μ) = (measureDualVariation K μ).map f := by
  let : MeasurableSpace K := borel K; let : MeasurableSpace L := borel L
  have := isFiniteMeasure_measureDualPosPart K μ; have := isFiniteMeasure_measureDualNegPart K μ
  have := Measure.isFiniteMeasure_map (measureDualPosPart K μ) f
  have := Measure.isFiniteMeasure_map (measureDualNegPart K μ) f
  have hts0 : ((measureDualNegPart K μ).map f).toSignedMeasure = 0 := by
    ext s hs; simp [(mem_nonnegMeasures_iff_negPart_eq_zero K).mp hμ]
  rw [measureDualVariation_def, measureDualToSignedMeasure_measureDualMap f μ, hts0, sub_zero,
    Measure.variation_toSignedMeasure, measureDualVariation_eq_posPart_of_mem_nonnegMeasures hμ]
/-- `measureDualMap f` maps `nonnegMeasures K` into `nonnegMeasures L`. -/
theorem measureDualMap_mem_nonnegMeasures {K L : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace L] [CompactSpace L] (f : C(K, L)) {μ : MeasureDual K}
    (hμ : μ ∈ nonnegMeasures K) : measureDualMap f μ ∈ nonnegMeasures L :=
  (mem_nonnegMeasures_iff L).mpr fun h hh ↦ by
    rw [measureDualMap_apply]; exact (mem_nonnegMeasures_iff K).mp hμ (h.comp f) fun x ↦ hh (f x)
/-- `measureDualMap f` maps `probMeasures K` into `probMeasures L`. -/
theorem measureDualMap_mem_probMeasures {K L : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace L] [CompactSpace L] (f : C(K, L)) {μ : MeasureDual K}
    (hμ : μ ∈ probMeasures K) : measureDualMap f μ ∈ probMeasures L :=
  (mem_probMeasures_iff L).mpr ⟨measureDualMap_mem_nonnegMeasures f
    ((mem_probMeasures_iff K).mp hμ).1,
    by rw [measureDualMap_apply]; exact ((mem_probMeasures_iff K).mp hμ).2⟩
/-- `measureDualMap f` does not increase the operator norm. -/
theorem norm_measureDualMap_le {K L : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace L] [CompactSpace L] (f : C(K, L)) (μ : MeasureDual K) :
    ‖measureDualToStrong L (measureDualMap f μ)‖ ≤ ‖measureDualToStrong K μ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (measureDualToStrong K μ)) fun h ↦ ?_
  rw [measureDualToStrong_apply, measureDualMap_apply, ← measureDualToStrong_apply K μ (h.comp f)]
  exact ((measureDualToStrong K μ).le_opNorm (h.comp f)).trans (mul_le_mul_of_nonneg_left
    ((ContinuousMap.norm_le _ (norm_nonneg h)).mpr fun x ↦ ContinuousMap.norm_coe_le_norm h (f x))
    (norm_nonneg _))
/-- Functorial invariance of every measure space $Q_k$ under $M(\beta f)$. -/
theorem measureDualMap_stoneCechMap_mapsTo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (Q : FunctorClass) (k : MeasureClass) :
    Set.MapsTo (measureDualMap (stoneCechMap f)) (measureSpace Q k X) (measureSpace Q k Y) := by
  have hk : Set.MapsTo (measureDualMap (stoneCechMap f))
      (isMeasureClass k X) (isMeasureClass k Y) := fun μ hμ ↦
    have hvar : ∀ S : Set X, measureDualVariation (StoneCech X) μ (stoneCechUnit '' S)ᶜ = 0 →
        measureDualVariation (StoneCech Y) (measureDualMap (stoneCechMap f) μ)
          (stoneCechUnit '' (f '' S))ᶜ = 0 := fun S hS ↦ by
      refine nonpos_iff_eq_zero.mp ((measureDualVariation_measureDualMap_le _ μ _).trans ?_)
      refine (measure_mono (t := (stoneCechUnit '' S)ᶜ) ?_).trans_eq hS
      intro _ hz ⟨x, hxS, hxz⟩
      exact hz ⟨f x, mem_image_of_mem f hxS, by rw [← hxz, stoneCechMap_apply_unit]⟩
    have hsub : ∀ K : Set (StoneCech Y), K ⊆ (Set.range (stoneCechUnit : Y → StoneCech Y))ᶜ →
        (stoneCechMap f) ⁻¹' K ⊆ (Set.range (stoneCechUnit : X → StoneCech X))ᶜ :=
      fun _ hK _ hz ⟨x, hx⟩ ↦
        hK hz (by rw [← hx, stoneCechMap_apply_unit]; exact mem_range_self (f x))
    match k with
    | .d => let ⟨C, hC, h⟩ := mem_isMeasureClass_d.mp hμ
      mem_isMeasureClass_d.mpr ⟨f '' C, hC.image f, hvar C h⟩
    | .beta => let ⟨K, hK, h⟩ := mem_isMeasureClass_beta.mp hμ
      mem_isMeasureClass_beta.mpr ⟨f '' K, hK.image f.continuous, hvar K h⟩
    | .R => let ⟨S, hS, h⟩ := mem_isMeasureClass_R.mp hμ
      mem_isMeasureClass_R.mpr ⟨f '' S, hS.image f.continuous, hvar S h⟩
    | .tau => mem_isMeasureClass_tau.mpr fun K hK hKs ↦ nonpos_iff_eq_zero.mp
        ((measureDualVariation_measureDualMap_le _ μ K).trans_eq (mem_isMeasureClass_tau.mp hμ _
          (hK.isClosed.preimage (stoneCechMap f).continuous).isCompact (hsub K hKs)))
    | .sigma => mem_isMeasureClass_sigma.mpr fun K hK hG hKs ↦ nonpos_iff_eq_zero.mp
        ((measureDualVariation_measureDualMap_le _ μ K).trans_eq (mem_isMeasureClass_sigma.mp hμ _
          (hK.isClosed.preimage (stoneCechMap f).continuous).isCompact
          (hG.preimage (stoneCechMap f).continuous) (hsub K hKs)))
    | .a => mem_isMeasureClass_a
  intro μ hμ; cases Q <;> simp only [measureSpace_M, measureSpace_MPlus, measureSpace_U,
    measureSpace_UPlus, measureSpace_P, mem_inter_iff, mem_unitBallNonnegMeasures_iff,
    mem_unitBallMeasures_iff] at hμ ⊢
  · exact hk hμ
  · exact ⟨hk hμ.1, measureDualMap_mem_nonnegMeasures _ hμ.2⟩
  · exact ⟨hk hμ.1, (norm_measureDualMap_le _ _).trans hμ.2⟩
  · exact ⟨hk hμ.1, (norm_measureDualMap_le _ _).trans hμ.2.1,
      measureDualMap_mem_nonnegMeasures _ hμ.2.2⟩
  · exact ⟨hk hμ.1, measureDualMap_mem_probMeasures _ hμ.2⟩
end PushforwardProperties

/-! ### 4. Banakh's embedding and weight theorem (Proposition `p:defs:2`) -/
section BanakhEmbedding
private lemma mem_measureSpace_P_iff {k : MeasureClass} {X : Type*} [TopologicalSpace X]
    {μ : MeasureDual (StoneCech X)} :
    μ ∈ measureSpace .P k X ↔ μ ∈ isMeasureClass k X ∧ μ ∈ probMeasures (StoneCech X) := by
  rw [measureSpace_P, mem_inter_iff]
/-- Continuous Stone--Čech extension $\iota : \beta X \to Y$ of `Subtype.val : ↥X → Y`. -/
noncomputable def stoneCechInclusion {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] (X : Set Y) : C(StoneCech ↥X, Y) :=
  ⟨stoneCechExtend continuous_subtype_val, continuous_stoneCechExtend continuous_subtype_val⟩
lemma stoneCechInclusion_def {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] (X : Set Y) :
    stoneCechInclusion X = ⟨stoneCechExtend continuous_subtype_val,
      continuous_stoneCechExtend continuous_subtype_val⟩ := by rw [stoneCechInclusion]
@[simp] theorem stoneCechInclusion_apply_unit {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] (X : Set Y) (x : ↥X) : stoneCechInclusion X (stoneCechUnit x) = x.1 :=
  stoneCechExtend_stoneCechUnit continuous_subtype_val x
private lemma nonempty_of_stoneCech_probMeasures {X : Type*} [TopologicalSpace X]
    {μ : MeasureDual (StoneCech X)} (hμ : μ ∈ probMeasures (StoneCech X)) : Nonempty X := by
  by_contra h; rw [not_nonempty_iff] at h
  have h10 : (1 : C(StoneCech X, ℝ)) = 0 := ContinuousMap.ext fun z ↦
    (Set.eq_empty_iff_forall_notMem.mp (by rw [← denseRange_stoneCechUnit.closure_range,
      range_eq_empty, closure_empty]) z (mem_univ z)).elim
  exact one_ne_zero (((mem_probMeasures_iff _).mp hμ).2.symm.trans (by rw [h10, map_zero]))
private lemma variation_univ_eq_one_of_prob {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {ν : MeasureDual K} (hν : ν ∈ probMeasures K) :
    measureDualVariation K ν Set.univ = 1 := by
  let : MeasurableSpace K := borel K; have h1 := norm_measureDualToStrong_eq_variation K ν
  rw [norm_eq_apply_one_of_mem_nonnegMeasures ((mem_probMeasures_iff K).mp hν).1,
    ((mem_probMeasures_iff K).mp hν).2] at h1; exact (ENNReal.toReal_eq_one_iff _).mp h1.symm
private lemma measure_eq_zero_of_disjoint_of_measure_eq_univ {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (X A : Set Y) (huniv : ν Set.univ = 1) (hX : ν X = 1)
    (hA : MeasurableSet A) (hAX : A ⊆ Xᶜ) : ν A = 0 := by
  have hAc : ν Aᶜ = 1 := le_antisymm (huniv ▸ measure_mono (subset_univ _))
    (hX ▸ measure_mono (subset_compl_comm.mp hAX))
  have hsum := (measure_add_measure_compl hA).trans huniv; rw [hAc] at hsum
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (hsum.trans (zero_add (1 : ℝ≥0∞)).symm)
section SubspaceOfCompactT2
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (X : Set Y)
private lemma preimage_stoneCechInclusion_eq_range :
    (stoneCechInclusion X) ⁻¹' X = Set.range (stoneCechUnit : ↥X → StoneCech ↥X) := by
  let ι := stoneCechInclusion X; let K₀ := ↥(closure X)
  have hmem : ∀ z : StoneCech ↥X, ι z ∈ closure X := fun z ↦
    (isClosed_closure.preimage ι.continuous).closure_subset_iff.mpr
      (Set.range_subset_iff.mpr fun x ↦ by simp [ι, subset_closure x.2])
      ((denseRange_stoneCechUnit (α := ↥X)).closure_range ▸ mem_univ z)
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let emb₀ : ↥X → K₀ := fun x ↦ ⟨x.1, subset_closure x.2⟩
  have hemb₀ : Topology.IsEmbedding emb₀ := Topology.IsEmbedding.of_comp
    (continuous_subtype_val.subtype_mk _) continuous_subtype_val Topology.IsEmbedding.subtypeVal
  have hemb₀_dense : DenseRange emb₀ := fun ⟨_, hy⟩ ↦ mem_closure_iff.mpr fun U hU hyU ↦ by
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨z, hzV, hzX⟩ := mem_closure_iff.mp hy V hVo hyU
    exact ⟨emb₀ ⟨z, hzX⟩, hzV, ⟨_, rfl⟩⟩
  rw [(by ext z; exact ⟨fun hz ↦ ⟨⟨ι z, hz⟩, rfl⟩, fun ⟨x, hx⟩ ↦ by
    have h := congrArg Subtype.val hx; dsimp [emb₀] at h; rw [mem_preimage, ← h]; exact x.2⟩ :
      ι ⁻¹' X = (fun z ↦ (⟨ι z, hmem z⟩ : K₀)) ⁻¹' Set.range emb₀)]
  exact isHausdorffCompactification_stoneCechUnit.preimage_range_eq
    ⟨inferInstance, inferInstance, ⟨⟨hemb₀.toIsInducing, hemb₀_dense⟩, hemb₀.injective⟩⟩
    (ι.continuous.subtype_mk _) (funext fun x ↦ Subtype.ext (stoneCechInclusion_apply_unit X x))
private lemma preimage_stoneCechInclusion_image_subtype (A : Set ↥X) :
    (stoneCechInclusion X) ⁻¹' (Subtype.val '' A) = stoneCechUnit '' A := by
  ext z; refine ⟨?_, ?_⟩
  · rintro ⟨x, hxA, hzx⟩
    have hzX : z ∈ (stoneCechInclusion X) ⁻¹' X := by rw [mem_preimage, ← hzx]; exact x.2
    rw [preimage_stoneCechInclusion_eq_range] at hzX; rcases hzX with ⟨y, rfl⟩
    rw [stoneCechInclusion_apply_unit] at hzx; exact ⟨y, (Subtype.ext hzx.symm) ▸ hxA, rfl⟩
  · rintro ⟨x, hxA, rfl⟩
    rw [mem_preimage, stoneCechInclusion_apply_unit]; exact mem_image_of_mem Subtype.val hxA
private def upperEnvelopeSet (f : C(StoneCech ↥X, ℝ)) : Set C(Y, ℝ) :=
  {g | ∀ x : ↥X, f (stoneCechUnit x) ≤ g x.1}
private def lowerEnvelopeSet (f : C(StoneCech ↥X, ℝ)) : Set C(Y, ℝ) :=
  {g | ∀ x : ↥X, g x.1 ≤ f (stoneCechUnit x)}
private lemma upperEnvelopeSet_le_comp {f : C(StoneCech ↥X, ℝ)} {g : C(Y, ℝ)}
    (hg : g ∈ upperEnvelopeSet X f) (z : StoneCech ↥X) : f z ≤ g (stoneCechInclusion X z) :=
  (isClosed_le f.continuous
    (g.continuous.comp (stoneCechInclusion X).continuous)).closure_subset_iff.mpr
    (Set.range_subset_iff (f := (stoneCechUnit : ↥X → StoneCech ↥X)).mpr fun x ↦ by
      simpa [stoneCechInclusion_apply_unit] using hg x)
    ((denseRange_stoneCechUnit (α := ↥X)).closure_range ▸ mem_univ z)
private lemma exists_upperEnvelopeSet_lt (f : C(StoneCech ↥X, ℝ)) (x₀ : ↥X) {ε : ℝ}
    (hε : 0 < ε) : ∃ g ∈ upperEnvelopeSet X f, g x₀.1 = f (stoneCechUnit x₀) + ε := by
  let a := f (stoneCechUnit x₀) + ε; let M := ‖f‖ + ε
  have hle : ∀ x : ↥X, f (stoneCechUnit x) ≤ ‖f‖ := fun x ↦ (le_abs_self _).trans
    (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (stoneCechUnit x))
  obtain ⟨V, hVo, hVU₀⟩ := isOpen_induced_iff.mp (isOpen_lt
    (f.continuous.comp continuous_stoneCechUnit) continuous_const :
      IsOpen {x : ↥X | f (stoneCechUnit x) < a})
  have hx₀V : x₀.1 ∈ V := by
    change x₀ ∈ Subtype.val ⁻¹' V; rw [hVU₀]; exact lt_add_of_pos_right _ hε
  obtain ⟨χ, hχ0, hχ1, hχ01⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x₀.1)) hVo.isClosed_compl (disjoint_singleton_left.mpr (· hx₀V))
  refine ⟨ContinuousMap.const Y a + (M - a) • χ, fun x ↦ ?_,
    by change a + (M - a) * χ x₀.1 = a; simp [hχ0 (mem_singleton x₀.1)]⟩
  change f (stoneCechUnit x) ≤ a + (M - a) * χ x.1; by_cases hxV : x.1 ∈ V
  · have hfa : f (stoneCechUnit x) < a := by
      change x ∈ Subtype.val ⁻¹' V at hxV; rwa [hVU₀] at hxV
    linarith [mul_nonneg (by linarith [hle x₀] : 0 ≤ M - a) (hχ01 x.1).1]
  · simp [hχ1 hxV]; linarith [hle x]
private lemma exists_upperEnvelope_apply_lt_of_tau {μ : MeasureDual (StoneCech ↥X)}
    (hμ : μ ∈ measureSpace .P .tau ↥X) (f : C(StoneCech ↥X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ upperEnvelopeSet X f, measureDualMap (stoneCechInclusion X) μ g < μ f + ε := by
  classical
  let ι := stoneCechInclusion X; rw [mem_measureSpace_P_iff] at hμ
  obtain ⟨x₀⟩ := nonempty_of_stoneCech_probMeasures hμ.2
  let : MeasurableSpace (StoneCech ↥X) := borel _; have : BorelSpace (StoneCech ↥X) := ⟨rfl⟩
  let var := measureDualVariation (StoneCech ↥X) μ
  have := regular_measureDualVariation (StoneCech ↥X) μ
  have := isFiniteMeasure_measureDualVariation (StoneCech ↥X) μ
  let M := ‖f‖ + 1; let δ := ε / (4 * (2 * M))
  let F : C(Y, ℝ) → Set (StoneCech ↥X) := fun g ↦ {z | ε / 2 ≤ g (ι z) - f z}
  have hFc : ∀ g, IsClosed (F g) :=
    fun g ↦ isClosed_le continuous_const ((g.continuous.comp ι.continuous).sub f.continuous)
  have hKc : IsCompact (⋂ g ∈ upperEnvelopeSet X f, F g) :=
    (isClosed_biInter fun g _ ↦ hFc g).isCompact
  have hK0 : var (⋂ g ∈ upperEnvelopeSet X f, F g) = 0 :=
    mem_isMeasureClass_tau.mp hμ.1 _ hKc fun z hz ⟨x, hx⟩ ↦ by
      obtain ⟨g, hg, hgx⟩ := exists_upperEnvelopeSet_lt X f x (by positivity : 0 < ε / 4)
      have hmem : ε / 2 ≤ g (ι z) - f z := mem_iInter₂.mp hz g hg
      rw [← hx] at hmem; dsimp [ι] at hmem
      rw [stoneCechInclusion_apply_unit, hgx] at hmem; linarith
  obtain ⟨W, hKW, hWo, hWlt⟩ := hKc.exists_isOpen_lt_of_lt (ENNReal.ofReal δ)
    (by rw [hK0]; exact ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨g₀, hg₀, _⟩ := exists_upperEnvelopeSet_lt X f x₀ zero_lt_one
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := isCompact_univ.elim_finite_subcover_image
    (fun g _ ↦ ((hFc g).sdiff hWo).isOpen_compl) fun z _ ↦
      if hzW : z ∈ W then mem_biUnion hg₀ (·.2 hzW) else by
        have hzK : z ∉ ⋂ g ∈ upperEnvelopeSet X f, F g := fun hz ↦ hzW (hKW hz)
        simp only [mem_iInter, not_forall] at hzK
        rcases hzK with ⟨g, hg, hzg⟩; exact mem_biUnion hg fun h ↦ hzg h.1
  let g₁ := (insert g₀ ht_fin.toFinset).inf' (Finset.insert_nonempty _ _) id
  have hg₁ : g₁ ∈ upperEnvelopeSet X f := Finset.inf'_induction (Finset.insert_nonempty _ _) id
    (fun _ ha _ hb x ↦ le_min (ha x) (hb x)) fun g hg ↦
      (Finset.mem_insert.mp hg).elim (· ▸ hg₀) fun h ↦ ht_sub (ht_fin.mem_toFinset.mp h)
  have hFW : F g₁ ⊆ W := fun z hzF ↦ by_contra fun hzW ↦ by
    obtain ⟨g, hgt, hzg⟩ := mem_iUnion₂.mp (ht_cov (mem_univ z))
    exact hzg ⟨le_trans hzF (sub_le_sub_right (Finset.inf'_le id
      (Finset.mem_insert_of_mem (ht_fin.mem_toFinset.mpr hgt)) (ι z)) _), hzW⟩
  let g := g₁ ⊓ ContinuousMap.const Y ‖f‖
  have hg_mem : g ∈ upperEnvelopeSet X f := fun x ↦ le_min (hg₁ x) ((le_abs_self _).trans
    (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (stoneCechUnit x)))
  refine ⟨g, hg_mem, ?_⟩; let h : C(StoneCech ↥X, ℝ) := g.comp ι - f
  have hdiff : measureDualMap ι μ g - μ f = ∫ z, h z ∂var := by
    rw [measureDualMap_apply, ← map_sub]
    exact measureDual_apply_eq_integral_of_mem_nonnegMeasures
      ((mem_probMeasures_iff _).mp hμ.2).1 h
  have hsplit := (integral_add_compl hWo.measurableSet h.continuous.integrable_of_compactSpace
    (μ := var)).symm
  have hint_le : ∀ {s} {C : ℝ}, (∀ᵐ z ∂var.restrict s, h z ≤ C) →
      ∫ z in s, h z ∂var ≤ C * var.real s := fun {s C} hs ↦ by
    have hm := integral_mono_of_nonneg (ae_of_all _ fun z ↦
      (sub_nonneg.mpr (upperEnvelopeSet_le_comp X hg_mem z) : 0 ≤ h z)) (integrable_const C) hs
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at hm
  have hWc_le : ∫ z in Wᶜ, h z ∂var ≤ ε / 2 :=
    (hint_le (ae_restrict_of_forall_mem hWo.isClosed_compl.measurableSet fun z hzW ↦
      (sub_le_sub_right (min_le_left _ _) _).trans (not_le.mp fun hz ↦ hzW (hFW hz)).le)).trans
      (mul_le_of_le_one_right (by positivity) <| by
        rw [measureReal_def, ← ENNReal.toReal_one, ← variation_univ_eq_one_of_prob hμ.2]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _)))
  have hW_lt : ∫ z in W, h z ∂var < ε / 2 := by
    have h1 := hint_le (s := W) (C := 2 * M) (ae_of_all _ fun z ↦ by
      have hfz := ContinuousMap.norm_coe_le_norm f z; rw [Real.norm_eq_abs, abs_le] at hfz
      have hgle : g (ι z) ≤ ‖f‖ := min_le_right _ _
      exact sub_le_iff_le_add.mpr (by dsimp [M]; linarith [hfz.1, hgle]))
    have h2 : (2 * M) * var.real W < (2 * M) * δ := mul_lt_mul_of_pos_left
      (by rw [measureReal_def]; exact ENNReal.toReal_lt_of_lt_ofReal hWlt) (by positivity)
    have h3 : (2 * M) * δ = ε / 4 := by
      dsimp [δ]; rw [← mul_div_assoc, mul_comm (2 * M) ε]
      exact mul_div_mul_right _ _ (by positivity)
    linarith
  linarith
private lemma exists_lowerEnvelope_apply_gt_of_tau {μ : MeasureDual (StoneCech ↥X)}
    (hμ : μ ∈ measureSpace .P .tau ↥X) (f : C(StoneCech ↥X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ lowerEnvelopeSet X f, μ f - ε < measureDualMap (stoneCechInclusion X) μ g := by
  obtain ⟨g, hg, hglt⟩ := exists_upperEnvelope_apply_lt_of_tau X hμ (-f) hε
  exact ⟨-g, fun x ↦ by have := hg x; simp only [ContinuousMap.neg_apply] at this ⊢; linarith,
    by simp only [map_neg] at hglt ⊢; linarith⟩
end SubspaceOfCompactT2
/-- Banakh embedding of $P_\tau(X)$ into $P(Y)$ for $X \subseteq Y$ compact Hausdorff. -/
theorem isEmbedding_measureDualMap_probMeasures_tau {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] (X : Set Y) :
    Topology.IsEmbedding (fun μ : measureSpace .P .tau ↥X ↦
      (⟨measureDualMap (stoneCechInclusion X) μ.1, measureDualMap_mem_probMeasures _
        ((Set.mem_inter_iff _ _ _).mp
          ((Set.ext_iff.mp (measureSpace_P .tau ↥X) μ.1).mp μ.2)).2⟩ :
          probMeasures Y)) := by
  let ι := stoneCechInclusion X
  let Φ : measureSpace .P .tau ↥X → probMeasures Y := fun μ ↦
    ⟨measureDualMap ι μ.1, measureDualMap_mem_probMeasures _ (mem_measureSpace_P_iff.mp μ.2).2⟩
  have hup : ∀ (ν : measureSpace .P .tau ↥X) (f : C(StoneCech ↥X, ℝ)) {g : C(Y, ℝ)},
      g ∈ upperEnvelopeSet X f → ν.1 f ≤ (Φ ν).1 g := fun ν f g hg ↦ by
    change ν.1 f ≤ measureDualMap ι ν.1 g; rw [measureDualMap_apply, ← sub_nonneg, ← map_sub]
    exact (mem_nonnegMeasures_iff _).mp ((mem_probMeasures_iff _).mp
      (mem_measureSpace_P_iff.mp ν.2).2).1 _ fun z ↦
        sub_nonneg.mpr (upperEnvelopeSet_le_comp X hg z)
  let le_of (a b : measureSpace .P .tau ↥X) (hab : Φ a = Φ b) (f : C(StoneCech ↥X, ℝ)) :
      a.1 f ≤ b.1 f := le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨_, hg, hlt⟩ := exists_upperEnvelope_apply_lt_of_tau X b.2 f hε
    exact (hab ▸ hup a f hg).trans hlt.le
  have hinj : Function.Injective Φ := fun μ₁ μ₂ hΦ ↦ Subtype.ext <|
    DFunLike.ext _ _ fun f ↦ le_antisymm (le_of μ₁ μ₂ hΦ f) (le_of μ₂ μ₁ hΦ.symm f)
  refine ⟨Topology.isInducing_iff_nhds.mpr fun μ ↦ le_antisymm
    (((measureDualMap ι).continuous.comp continuous_subtype_val).subtype_mk _
      |>.continuousAt.tendsto.le_comap) ?_, hinj⟩
  change comap Φ (𝓝 (Φ μ)) ≤ 𝓝 μ
  rw [← Filter.tendsto_id', tendsto_subtype_rng, tendsto_iff_forall_eval_tendsto_topDualPairing]
  intro f; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨gᵤ, hgᵤ, hltᵤ⟩ := exists_upperEnvelope_apply_lt_of_tau X μ.2 f (half_pos hε)
  obtain ⟨gₗ, hgₗ, hgtₗ⟩ := exists_lowerEnvelope_apply_gt_of_tau X μ.2 f (half_pos hε)
  let ev (g : C(Y, ℝ)) : IsOpen {ξ : probMeasures Y | |ξ.1 g - (Φ μ).1 g| < ε / 2} :=
    isOpen_lt (((WeakDual.eval_continuous g).comp continuous_subtype_val).sub
      continuous_const).abs continuous_const
  refine mem_comap.mpr ⟨_, ((ev gᵤ).inter (ev gₗ)).mem_nhds
    ⟨by simp [half_pos hε], by simp [half_pos hε]⟩, fun ν ⟨hνu, hνl⟩ ↦ ?_⟩
  have hlower : (Φ ν).1 gₗ ≤ ν.1 f := by
    simpa only [map_neg, neg_le_neg_iff] using hup ν (-f) (g := -gₗ) fun x ↦ neg_le_neg (hgₗ x)
  rw [Set.mem_ofPred_eq, abs_lt] at hνu hνl; change dist (ν.1 f) (μ.1 f) < ε
  rw [Real.dist_eq, abs_lt]; have := hup ν f hgᵤ; constructor <;> linarith
/-- Banakh embedding of $P_R(X)$ into $P(Y)$ for $X \subseteq Y$ compact Hausdorff. -/
theorem isEmbedding_measureDualMap_probMeasures_R {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] (X : Set Y) :
    Topology.IsEmbedding (fun μ : measureSpace .P .R ↥X ↦
      (⟨measureDualMap (stoneCechInclusion X) μ.1, measureDualMap_mem_probMeasures _
        ((Set.mem_inter_iff _ _ _).mp
          ((Set.ext_iff.mp (measureSpace_P .R ↥X) μ.1).mp μ.2)).2⟩ :
          probMeasures Y)) :=
  (isEmbedding_measureDualMap_probMeasures_tau X).comp (Topology.IsEmbedding.of_comp
    (f := fun μ : measureSpace .P .R ↥X ↦
      (⟨μ.1, measureSpace_mono .P (isMeasureClass_R_subset_tau ↥X) μ.2⟩ :
        measureSpace .P .tau ↥X))
    (continuous_subtype_val.subtype_mk _) continuous_subtype_val Topology.IsEmbedding.subtypeVal)
/-- Exact image of $P_\tau(X)$ in $P(Y)$: measures with outer variation $|\nu|^*(X) = 1$. -/
theorem image_measureDualMap_probMeasures_tau {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] (X : Set Y) :
    measureDualMap (stoneCechInclusion X) '' measureSpace .P .tau ↥X =
      {ν ∈ probMeasures Y | measureDualVariation Y ν X = 1} := by
  let ι := stoneCechInclusion X
  let : MeasurableSpace Y := borel Y; have : BorelSpace Y := ⟨rfl⟩
  let : MeasurableSpace (StoneCech ↥X) := borel _; have : BorelSpace (StoneCech ↥X) := ⟨rfl⟩
  ext ν; constructor
  · rintro ⟨μ, hμ, rfl⟩; rw [mem_measureSpace_P_iff] at hμ
    have hνp := measureDualMap_mem_probMeasures ι hμ.2
    have huniv := variation_univ_eq_one_of_prob hνp
    have := regular_measureDualVariation Y (measureDualMap ι μ)
    refine ⟨hνp, le_antisymm (huniv ▸ measure_mono (subset_univ X)) ?_⟩
    rw [Set.measure_eq_iInf_isOpen X _]; refine le_iInf₂ fun U hXU ↦ le_iInf fun hUo ↦ ?_
    have hK0 : measureDualVariation Y (measureDualMap ι μ) Uᶜ = 0 := by
      rw [measureDualVariation_measureDualMap_of_mem_nonnegMeasures ι
        ((mem_probMeasures_iff _).mp hμ.2).1,
        Measure.map_apply ι.continuous.measurable hUo.isClosed_compl.measurableSet]
      exact mem_isMeasureClass_tau.mp hμ.1 _
        (hUo.isClosed_compl.preimage ι.continuous).isCompact fun z hz ⟨x, hx⟩ ↦
          hz (by rw [← hx]; dsimp [ι]; rw [stoneCechInclusion_apply_unit]; exact hXU x.2)
    have hsum := (measure_add_measure_compl hUo.measurableSet).trans huniv
    rw [hK0, add_zero] at hsum; exact hsum.ge
  · rintro ⟨hνp, hνX⟩
    have hνprob := (mem_probMeasures_iff Y).mp hνp
    have huniv := variation_univ_eq_one_of_prob hνp
    let var := measureDualVariation Y ν
    have := regular_measureDualVariation Y ν; have := isFiniteMeasure_measureDualVariation Y ν
    let : MeasurableSpace ↥X := borel ↥X; have : BorelSpace ↥X := ⟨rfl⟩
    have hborel : borel ↥X = (borel Y).comap (Subtype.val : ↥X → Y) := by
      nth_rw 1 [Topology.IsInducing.subtypeVal.eq_induced]; exact borel_comap
    let m : OuterMeasure ↥X := OuterMeasure.comap (Subtype.val : ↥X → Y) var.toOuterMeasure
    have hcar : borel ↥X ≤ m.caratheodory := fun s hs t ↦ by
      rcases (hborel ▸ MeasurableSpace.measurableSet_comap).mp hs with ⟨B, hB, rfl⟩
      simpa [m, image_inter_preimage, image_sdiff_preimage] using
        (measure_inter_add_sdiff (Subtype.val '' t) hB).symm
    let μ_X : @Measure ↥X (borel ↥X) := m.toMeasure hcar
    have hμX_pre : ∀ {B : Set Y}, MeasurableSet B → μ_X (Subtype.val ⁻¹' B) = var B := fun hB ↦ by
      rw [toMeasure_apply m hcar (hborel ▸ MeasurableSpace.measurableSet_comap.mpr ⟨_, hB, rfl⟩)]
      simp only [m, OuterMeasure.comap_apply, Measure.toOuterMeasure_apply,
        Subtype.image_preimage_coe]
      exact le_antisymm (measure_mono inter_subset_right) (not_lt.mp fun h ↦ lt_irrefl 1 <|
        ((measure_inter_add_sdiff X hB (μ := var)).trans hνX) ▸
        ((measure_add_measure_compl hB (μ := var)).trans huniv) ▸
        ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) h
          (measure_mono (sdiff_subset_compl X _)))
    have hμX_univ : μ_X Set.univ = 1 := by simpa using (hμX_pre MeasurableSet.univ).trans huniv
    have : IsFiniteMeasure μ_X := ⟨by rw [hμX_univ]; exact ENNReal.one_lt_top⟩
    have hμX_map : μ_X.map Subtype.val = var := Measure.ext fun B hB ↦ by
      rw [Measure.map_apply continuous_subtype_val.measurable hB, hμX_pre hB]
    have := Measure.isFiniteMeasure_map μ_X stoneCechUnit
    let μ := measureToDual (StoneCech ↥X) (μ_X.map stoneCechUnit)
    have hμ_prob : μ ∈ probMeasures (StoneCech ↥X) := (mem_probMeasures_iff _).mpr
      ⟨measureToDual_mem_nonnegMeasures _, by rw [measureToDual_apply]; simp [measureReal_def,
        Measure.map_apply continuous_stoneCechUnit.measurable MeasurableSet.univ, hμX_univ]⟩
    have hmap_eq : measureDualMap ι μ = ν := DFunLike.ext _ _ fun g ↦ by
      rw [measureDualMap_apply, measureToDual_apply]
      change ∫ z, (g ∘ ι) z ∂(μ_X.map stoneCechUnit) = ν g
      rw [integral_map continuous_stoneCechUnit.measurable.aemeasurable
        (g.continuous.comp ι.continuous).aestronglyMeasurable]
      simp_rw [Function.comp_apply, ι, stoneCechInclusion_apply_unit]
      rw [← integral_map continuous_subtype_val.measurable.aemeasurable
          g.continuous.aestronglyMeasurable, hμX_map,
        ← measureDual_apply_eq_integral_of_mem_nonnegMeasures hνprob.1 g]
    refine ⟨μ, mem_measureSpace_P_iff.mpr ⟨mem_isMeasureClass_tau.mpr fun K hK hKsub ↦ ?_,
      hμ_prob⟩, hmap_eq⟩
    have := isFiniteMeasure_measureDualVariation (StoneCech ↥X) μ
    refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg)
    have hιK0 : var (ι '' K) = 0 := measure_eq_zero_of_disjoint_of_measure_eq_univ _ X _ huniv
      hνX (hK.image ι.continuous).isClosed.measurableSet fun _ ⟨z, hzK, hz⟩ hzX ↦ hKsub hzK
        (by rw [← preimage_stoneCechInclusion_eq_range X, mem_preimage, hz]; exact hzX)
    obtain ⟨V, hKV, hVo, hVlt⟩ := Set.exists_isOpen_lt_of_lt (μ := var) (ι '' K)
      (ENNReal.ofReal ε) (by rw [hιK0]; exact ENNReal.ofReal_pos.mpr hε)
    obtain ⟨g, hg0, hg1, hg01⟩ := exists_continuous_zero_one_of_isClosed hVo.isClosed_compl
      (hK.image ι.continuous).isClosed (Set.disjoint_compl_left_iff_subset.mpr hKV)
    have hμ_int : (measureDualVariation (StoneCech ↥X) μ).real K ≤ ν g := by
      have hg_on : EqOn (fun _ ↦ (1 : ℝ)) (g.comp ι) K := fun z hz ↦ by
        rw [ContinuousMap.comp_apply, hg1 (mem_image_of_mem _ hz)]; rfl
      rw [← mul_one ((measureDualVariation (StoneCech ↥X) μ).real K), ← smul_eq_mul,
        ← setIntegral_const, setIntegral_congr_fun hK.isClosed.measurableSet hg_on, ← hmap_eq,
        measureDualMap_apply, measureDual_apply_eq_integral_of_mem_nonnegMeasures
          ((mem_probMeasures_iff _).mp hμ_prob).1]
      exact setIntegral_le_integral (g.comp ι).continuous.integrable_of_compactSpace
        (ae_of_all _ fun z ↦ (hg01 _).1)
    have hν_int : ν g ≤ var.real V := by
      rw [measureDual_apply_eq_integral_of_mem_nonnegMeasures hνprob.1,
        ← integral_add_compl hVo.measurableSet g.continuous.integrable_of_compactSpace,
        setIntegral_eq_zero_of_forall_eq_zero (fun _ hy ↦ hg0 hy), add_zero]
      simpa [measureReal_def] using setIntegral_mono_on
        g.continuous.integrable_of_compactSpace.integrableOn integrableOn_const
        hVo.measurableSet fun y _ ↦ (hg01 y).2
    have hVε := ENNReal.toReal_lt_of_lt_ofReal hVlt; rw [← measureReal_def] at hVε; linarith
/-- Exact image of $P_R(X)$ in $P(Y)$: measures with inner variation $|\nu|_*(X) = 1$. -/
theorem image_measureDualMap_probMeasures_R {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] (X : Set Y) :
    measureDualMap (stoneCechInclusion X) '' measureSpace .P .R ↥X =
      {ν ∈ probMeasures Y |
        @MeasureTheory.innerMeasure Y (borel Y) (measureDualVariation Y ν) X = 1} := by
  let ι := stoneCechInclusion X
  let : MeasurableSpace Y := borel Y; have : BorelSpace Y := ⟨rfl⟩
  let : MeasurableSpace (StoneCech ↥X) := borel _; have : BorelSpace (StoneCech ↥X) := ⟨rfl⟩
  ext ν; constructor
  · rintro ⟨μ, hμ, rfl⟩; rw [mem_measureSpace_P_iff] at hμ
    have hνp := measureDualMap_mem_probMeasures ι hμ.2
    have huniv := variation_univ_eq_one_of_prob hνp
    refine ⟨hνp, le_antisymm
      ((MeasureTheory.innerMeasure_le _ X).trans (huniv ▸ measure_mono (subset_univ X))) ?_⟩
    rcases mem_isMeasureClass_R.mp hμ.1 with ⟨S, ⟨K, hK, rfl⟩, hμS⟩
    have hBm : MeasurableSet (Subtype.val '' ⋃ n, K n) := image_iUnion ▸
      MeasurableSet.iUnion fun n ↦ ((hK n).image continuous_subtype_val).isClosed.measurableSet
    have hBc : measureDualVariation Y (measureDualMap ι μ) (Subtype.val '' ⋃ n, K n)ᶜ = 0 := by
      rw [measureDualVariation_measureDualMap_of_mem_nonnegMeasures ι
        ((mem_probMeasures_iff _).mp hμ.2).1,
        Measure.map_apply ι.continuous.measurable hBm.compl,
        preimage_compl, preimage_stoneCechInclusion_image_subtype]; exact hμS
    have hsum := (measure_add_measure_compl hBm).trans huniv; rw [hBc, add_zero] at hsum
    exact hsum ▸ le_iSup₂_of_le _ hBm (le_iSup_of_le (Subtype.coe_image_subset _ _) le_rfl)
  · rintro ⟨hνp, hνX⟩; have huniv := variation_univ_eq_one_of_prob hνp
    obtain ⟨μ, hμτ, rfl⟩ := (image_measureDualMap_probMeasures_tau X).symm.subset ⟨hνp,
      le_antisymm (huniv ▸ measure_mono (subset_univ X))
        (hνX ▸ MeasureTheory.innerMeasure_le _ X)⟩
    rw [mem_measureSpace_P_iff] at hμτ
    have := isFiniteMeasure_measureDualVariation Y (measureDualMap ι μ)
    have := regular_measureDualVariation Y (measureDualMap ι μ)
    have hex : ∀ n : ℕ, ∃ K ⊆ X, IsCompact K ∧ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1)) <
        measureDualVariation Y (measureDualMap ι μ) K := fun n ↦ by
      have hlt1 : ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1)) < 1 :=
        ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
          (sub_lt_self _ (by positivity))).trans_eq ENNReal.ofReal_one
      rw [← hνX, MeasureTheory.innerMeasure_def] at hlt1
      obtain ⟨B, hBm, hBX, hltB⟩ := by simpa only [lt_iSup_iff, exists_prop] using hlt1
      obtain ⟨K, hKB, hKc, hltK⟩ := hBm.exists_lt_isCompact hltB
      exact ⟨K, hKB.trans hBX, hKc, hltK⟩
    choose K' hK'X hK'c hK'gt using hex; let K : ℕ → Set ↥X := fun n ↦ Subtype.val ⁻¹' K' n
    have hKc : ∀ n : ℕ, IsCompact (K n) := fun n ↦
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_iff.mpr <| by
        rw [Subtype.image_preimage_coe, inter_eq_right.mpr (hK'X n)]; exact hK'c n
    let S : Set ↥X := ⋃ n, K n; let U := ⋃ n, K' n; have hS_val : Subtype.val '' S = U := by
      simp only [S, image_iUnion, K, Subtype.image_preimage_coe]
      exact iUnion_congr fun n ↦ inter_eq_right.mpr (hK'X n)
    have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun n ↦ (hK'c n).isClosed.measurableSet
    have hU1 : measureDualVariation Y (measureDualMap ι μ) U = 1 :=
      le_antisymm (huniv ▸ measure_mono (subset_univ _)) <| by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_; obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
        have h1 := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
          ((hK'gt n).le.trans (measure_mono (subset_iUnion K' n)))
        have h2 : 1 / ((n : ℝ) + 1) < ε := (div_lt_iff₀ (by positivity)).mpr
          (by linarith [(div_lt_iff₀ hε).mp (hn.trans (lt_add_one _))])
        linarith
    have hS0 : measureDualVariation (StoneCech ↥X) μ (stoneCechUnit '' S)ᶜ = 0 := by
      have hUc := measure_eq_zero_of_disjoint_of_measure_eq_univ
        (measureDualVariation Y (measureDualMap ι μ)) _ _ huniv hU1 hU_meas.compl Subset.rfl
      rwa [measureDualVariation_measureDualMap_of_mem_nonnegMeasures ι
        ((mem_probMeasures_iff _).mp hμτ.2).1, Measure.map_apply ι.continuous.measurable
        hU_meas.compl, preimage_compl, ← hS_val, preimage_stoneCechInclusion_image_subtype] at hUc
    exact ⟨μ, mem_measureSpace_P_iff.mpr ⟨mem_isMeasureClass_R.mpr ⟨S, ⟨K, hKc, rfl⟩, hS0⟩,
      hμτ.2⟩, rfl⟩
private lemma mem_closure_map2 {α : Type*} [TopologicalSpace α] {s : Set α} {op : α → α → α}
    (hcont : Continuous fun p : α × α ↦ op p.1 p.2) (hs : ∀ a ∈ s, ∀ b ∈ s, op a b ∈ s)
    {a b : α} (ha : a ∈ closure s) (hb : b ∈ closure s) : op a b ∈ closure s := by
  refine closure_minimal ?_ isClosed_closure (image_closure_subset_closure_image hcont
    ⟨(a, b), by rw [closure_prod_eq]; exact ⟨ha, hb⟩, rfl⟩)
  exact image_subset_iff.mpr fun p hp ↦ subset_closure (hs p.1 hp.1 p.2 hp.2)
/-- On compact Hausdorff `K`, `engelkingWeight ↥(unitBallMeasures K) ≤ engelkingWeight K`. -/
theorem engelkingWeight_unitBallMeasures_le (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] : engelkingWeight ↥(unitBallMeasures K) ≤ engelkingWeight K := by classical
  obtain ⟨ℬ, hℬbasis, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight K
  let P : Set (↥ℬ × ↥ℬ) := {p | closure p.1.1 ⊆ p.2.1}
  choose g hg0 hg1 _ using fun p : ↥P ↦ exists_continuous_zero_one_of_isClosed isClosed_closure
    (hℬbasis.isOpen p.1.2.2).isClosed_compl (disjoint_compl_right.mono_left p.2)
  let G : Set C(K, ℝ) := Set.range g
  let evalP (p : List (ℚ × List ↥G)) : C(K, ℝ) :=
    (p.map fun c ↦ (c.1 : ℝ) • (c.2.map Subtype.val).prod).sum
  let D : Set C(K, ℝ) := Set.range evalP; have hD_add : ∀ a ∈ D, ∀ b ∈ D, a + b ∈ D := by
    rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩; exact ⟨p₁ ++ p₂, by simp [evalP]⟩
  have hM_mul : ∀ (q : ℚ) (l : List ↥G) (p : List (ℚ × List ↥G)),
      ((q : ℝ) • (l.map Subtype.val).prod) * evalP p ∈ D := fun q l p ↦ by
    induction p with | nil => exact ⟨[], by simp [evalP]⟩ | cons c r ih =>
      simp only [evalP, List.map_cons, List.sum_cons, mul_add] at ih ⊢
      exact hD_add _ ⟨[(q * c.1, l ++ c.2)],
        by simpa [evalP, mul_smul] using smul_comm (q : ℝ) (c.1 : ℝ) _⟩ _ ih
  have hD_smul_rat : ∀ q : ℚ, ∀ a ∈ D, (q : ℝ) • a ∈ D := by
    rintro q _ ⟨p, rfl⟩; simpa [smul_one_mul] using hM_mul q [] p
  have hD_mul : ∀ a ∈ D, ∀ b ∈ D, a * b ∈ D := by
    rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩; induction p₁ with
    | nil => exact ⟨[], by simp [evalP]⟩ | cons c r ih =>
      simp only [evalP, List.map_cons, List.sum_cons, add_mul] at ih ⊢
      exact hD_add _ (hM_mul c.1 c.2 p₂) _ ih
  let A : Subalgebra ℝ C(K, ℝ) :=
    { carrier := closure D, mul_mem' := fun hx hy ↦ mem_closure_map2 continuous_mul hD_mul hx hy,
      one_mem' := subset_closure ⟨[(1, [])], by simp [evalP]⟩,
      add_mem' := fun hx hy ↦ mem_closure_map2 continuous_add hD_add hx hy,
      zero_mem' := subset_closure ⟨[], by simp [evalP]⟩, algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        refine closure_minimal (image_subset_iff.mpr fun ⟨_, b⟩ ⟨⟨q, hq⟩, hb⟩ ↦ by
            dsimp at hq ⊢; rw [← hq]; exact subset_closure (hD_smul_rat q b hb))
          isClosed_closure (image_closure_subset_closure_image continuous_smul
            (s := Set.range ((↑) : ℚ → ℝ) ×ˢ D) ⟨(r, 1), by
              rw [closure_prod_eq, Rat.denseRange_cast.closure_range]
              exact ⟨mem_univ _, subset_closure ⟨[(1, [])], by simp [evalP]⟩⟩, rfl⟩) }
  have hsep : A.SeparatesPoints := fun x y hne ↦ by
    obtain ⟨V, hV, hxV, hVy⟩ :=
      hℬbasis.exists_subset_of_mem_open hne isClosed_singleton.isOpen_compl
    obtain ⟨U, hU, hxU, hUV⟩ := hℬbasis.exists_closure_subset ((hℬbasis.isOpen hV).mem_nhds hxV)
    let p : ↥P := ⟨(⟨U, hU⟩, ⟨V, hV⟩), hUV⟩
    refine ⟨⇑(g p), ⟨g p, subset_closure ⟨[(1, [⟨g p, ⟨p, rfl⟩⟩])], by simp [evalP]⟩, rfl⟩, ?_⟩
    rw [hg0 p (subset_closure hxU), hg1 p (fun hyV ↦ hVy hyV rfl)]; exact zero_ne_one
  have hD_dense : Dense D := by
    rw [dense_iff_closure_eq, ← isClosed_closure.closure_eq]; change closure (A : Set C(K, ℝ)) = _
    rw [← Subalgebra.topologicalClosure_coe A,
      ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep]; rfl
  let Φ : ↥(unitBallMeasures K) → (↥D → ℝ) := fun μ d ↦ μ.1 d.1
  have hΦ_inj : Function.Injective Φ := fun μ₁ μ₂ hΦ ↦ Subtype.ext <| DFunLike.ext _ _ fun f ↦ by
    rw [← measureDualToStrong_apply K μ₁.1 f, ← measureDualToStrong_apply K μ₂.1 f]
    exact congrFun ((measureDualToStrong K μ₁.1).continuous.ext_on hD_dense
      (measureDualToStrong K μ₂.1).continuous fun d hd ↦ by
        change (measureDualToStrong K μ₁.1) d = (measureDualToStrong K μ₂.1) d
        rw [measureDualToStrong_apply, measureDualToStrong_apply]; exact congrFun hΦ ⟨d, hd⟩) f
  have : CompactSpace ↥(unitBallMeasures K) :=
    isCompact_iff_compactSpace.mp (isCompact_unitBallMeasures K)
  let κ := engelkingWeight K; have hκ : Cardinal.aleph0 ≤ κ := aleph0_le_engelkingWeight K
  have hB : #↥ℬ ≤ κ := hℬcard.symm ▸ topologicalWeight_le_engelkingWeight K
  have hG : #↥G ≤ κ := (Cardinal.mk_range_le).trans <| (Cardinal.mk_set_le P).trans <| by
    rw [Cardinal.mk_prod, Cardinal.lift_id]; exact (mul_le_mul' hB hB).trans_eq (mul_eq_self hκ)
  have hD_card : #↥D ≤ κ := (Cardinal.mk_range_le).trans <|
    (Cardinal.mk_list_le_max (ℚ × List ↥G)).trans <| max_le hκ <| by
      rw [Cardinal.mk_prod, Cardinal.lift_uzero]
      exact (mul_le_mul' ((Cardinal.lift_le.mpr Cardinal.mk_le_aleph0).trans
        (by rw [Cardinal.lift_aleph0]; exact hκ))
        ((Cardinal.mk_list_le_max ↥G).trans (max_le hκ hG))).trans_eq (mul_eq_self hκ)
  exact max_le hκ ((topologicalWeight_le_of_isEmbedding
    ((continuous_pi fun d : ↥D ↦ (WeakDual.eval_continuous d.1).comp
      continuous_subtype_val).isClosedEmbedding hΦ_inj).isEmbedding).trans
    ((topologicalWeight_pi_real_le_max_aleph0 ↥D).trans (max_le hκ hD_card)))
/-- On compact Hausdorff `K`, `engelkingWeight ↥(probMeasures K) ≤ engelkingWeight K`. -/
theorem engelkingWeight_probMeasures_le (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] : engelkingWeight ↥(probMeasures K) ≤ engelkingWeight K :=
  (engelkingWeight_le_of_isEmbedding (Topology.IsEmbedding.of_comp
    (f := fun μ : ↥(probMeasures K) ↦ (⟨μ.1, (mem_unitBallMeasures_iff K).mpr <| by
      have h := (mem_probMeasures_iff K).mp μ.2
      rw [norm_eq_apply_one_of_mem_nonnegMeasures h.1, h.2]⟩ : ↥(unitBallMeasures K)))
    (continuous_subtype_val.subtype_mk _) continuous_subtype_val Topology.IsEmbedding.subtypeVal)
    ).trans (engelkingWeight_unitBallMeasures_le K)
/-- On compact Hausdorff `K`, `engelkingWeight ↥(probMeasures K) = engelkingWeight K`. -/
theorem engelkingWeight_probMeasures_eq (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] : engelkingWeight ↥(probMeasures K) = engelkingWeight K :=
  le_antisymm (engelkingWeight_probMeasures_le K) <| engelkingWeight_le_of_isEmbedding <|
    Topology.IsEmbedding.of_comp
      (f := fun x : K ↦ (⟨diracDual K x, diracDual_mem_probMeasures K x⟩ : ↥(probMeasures K)))
      ((isEmbedding_diracDual K).continuous.subtype_mk _) continuous_subtype_val
      (isEmbedding_diracDual K)
/-- Every Tychonoff space $Z : \mathrm{Type}\ u$ embeds into a compact Hausdorff space
$Y : \mathrm{Type}\ u$ with $w_{\aleph_0}(Y) \le w_{\aleph_0}(Z)$. -/
theorem exists_compact_t2_isEmbedding_engelkingWeight_le.{u} (Z : Type u) [TopologicalSpace Z]
    [T35Space Z] :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (e : Z → Y), Topology.IsEmbedding e ∧ engelkingWeight Y ≤ engelkingWeight Z := by
  classical
  obtain ⟨ℬ, hℬbasis, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight Z
  let P : Set (↥ℬ × ↥ℬ) :=
    {p | ∃ f : Z → unitInterval, Continuous f ∧ (∀ y ∈ p.1.1, f y ≠ 1) ∧ EqOn f 1 p.2.1ᶜ}
  choose F hF_cont hF_ne hF_one using fun p : ↥P ↦ p.2
  let Φ : Z → (↥P → unitInterval) := fun z p ↦ F p z
  have hΦ_ind : Topology.IsInducing Φ := Topology.isInducing_iff_nhds.mpr fun x ↦ by
    refine le_antisymm ((continuous_pi fun p ↦ hF_cont p).tendsto x).le_comap ?_
    rw [(nhds_basis_opens x).ge_iff]; rintro W ⟨hxW, hWopen⟩
    obtain ⟨V, hVℬ, hxV, hVW⟩ := hℬbasis.exists_subset_of_mem_open hxW hWopen
    obtain ⟨g, hg_cont, hgx, hg_one⟩ :=
      CompletelyRegularSpace.completely_regular_isOpen x V (hℬbasis.isOpen hVℬ) hxV
    obtain ⟨U, hUℬ, hxU, hUsub⟩ := hℬbasis.exists_subset_of_mem_open (hgx ▸ zero_ne_one)
      (isOpen_compl_singleton.preimage hg_cont)
    let p : ↥P := ⟨(⟨U, hUℬ⟩, ⟨V, hVℬ⟩), ⟨g, hg_cont, fun y hy ↦ hUsub hy, hg_one⟩⟩
    exact ⟨(fun h ↦ h p) ⁻¹' ({(1 : unitInterval)}ᶜ),
      (isOpen_compl_singleton.preimage (continuous_apply p)).mem_nhds (hF_ne p x hxU),
      fun z hz ↦ hVW (by_contra fun hzV ↦ hz (hF_one p hzV))⟩
  let κ := engelkingWeight Z; have hκ : Cardinal.aleph0 ≤ κ := aleph0_le_engelkingWeight Z
  have hB : #↥ℬ ≤ κ := hℬcard.symm ▸ topologicalWeight_le_engelkingWeight Z
  have hP : #↥P ≤ κ := (Cardinal.mk_set_le P).trans <| by
    rw [Cardinal.mk_prod, Cardinal.lift_id]; exact (mul_le_mul' hB hB).trans_eq (mul_eq_self hκ)
  obtain ⟨ℬI, hℬIcnt, -, hℬIbasis⟩ := exists_countable_basis unitInterval
  have : Countable ↥ℬI := hℬIcnt.to_subtype
  exact ⟨↥P → unitInterval, inferInstance, inferInstance, inferInstance, Φ,
    ⟨hΦ_ind, fun _ _ hxy ↦ T0Space.t0 (hΦ_ind.inseparable_iff.mp (hxy ▸ Inseparable.refl _))⟩,
    max_le hκ ((topologicalWeight_pi_le fun _ : ↥P ↦ unitInterval).trans <| max_le hκ <|
      (mul_le_mul' (by simpa using hP) (ciSup_le' fun _ ↦ (Cardinal.lift_le.mpr <|
        (topologicalWeight_le_card_of_isTopologicalBasis hℬIbasis).trans
          Cardinal.mk_le_aleph0).trans (by rw [Cardinal.lift_aleph0]; exact hκ))).trans_eq
        (mul_eq_self hκ))⟩
private lemma measureDualMap_stoneCechMap_inv {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (u : C(A, B)) (v : C(B, A)) (hvu : v.comp u = ContinuousMap.id A)
    (μ : MeasureDual (StoneCech A)) :
    measureDualMap (stoneCechMap v) (measureDualMap (stoneCechMap u) μ) = μ := by
  change ((measureDualMap (stoneCechMap v)).comp (measureDualMap (stoneCechMap u))) μ = μ
  rw [← measureDualMap_comp, ← stoneCechMap_comp, hvu, stoneCechMap_id, measureDualMap_id]; rfl
/-- Homeomorphic spaces induce homeomorphic measure spaces $Q_k(A) \simeq_t Q_k(B)$. -/
noncomputable def measureSpace_homeomorph_of_homeomorph (Q : FunctorClass) (k : MeasureClass)
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    ↥(measureSpace Q k A) ≃ₜ ↥(measureSpace Q k B) where
  toFun μ := ⟨measureDualMap (stoneCechMap ⟨e, e.continuous⟩) μ.1,
    measureDualMap_stoneCechMap_mapsTo ⟨e, e.continuous⟩ Q k μ.2⟩
  invFun ν := ⟨measureDualMap (stoneCechMap ⟨e.symm, e.symm.continuous⟩) ν.1,
    measureDualMap_stoneCechMap_mapsTo ⟨e.symm, e.symm.continuous⟩ Q k ν.2⟩
  left_inv μ := Subtype.ext
    (measureDualMap_stoneCechMap_inv _ _ (ContinuousMap.ext e.symm_apply_apply) μ.1)
  right_inv ν := Subtype.ext
    (measureDualMap_stoneCechMap_inv _ _ (ContinuousMap.ext e.apply_symm_apply) ν.1)
  continuous_toFun := ((measureDualMap _).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((measureDualMap _).continuous.comp continuous_subtype_val).subtype_mk _
private lemma isEmbedding_dirac_measureSpace_P (k : MeasureClass) (Z : Type*) [TopologicalSpace Z]
    [T35Space Z] :
    Topology.IsEmbedding (fun z : Z ↦ (⟨diracDual (StoneCech Z) (stoneCechUnit z),
      diracDual_stoneCechUnit_mem_measureSpace_P k z⟩ : ↥(measureSpace .P k Z))) :=
  have hemb := (isEmbedding_diracDual (StoneCech Z)).comp
    isHausdorffCompactification_stoneCechUnit.isEmbedding
  Topology.IsEmbedding.of_comp (hemb.continuous.subtype_mk _) continuous_subtype_val hemb
private noncomputable def homeomorph_image_probMeasures {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] (X : Set Y) (k : MeasureClass)
    (hemb : Topology.IsEmbedding fun μ : measureSpace .P k ↥X ↦
      (⟨measureDualMap (stoneCechInclusion X) μ.1, measureDualMap_mem_probMeasures _
        (mem_measureSpace_P_iff.mp μ.2).2⟩ : probMeasures Y)) :
    ↥(measureSpace .P k ↥X) ≃ₜ
      ↥(measureDualMap (stoneCechInclusion X) '' measureSpace .P k ↥X) :=
  (Topology.IsEmbedding.subtypeVal.comp hemb).toHomeomorph.trans
    (Homeomorph.setCongr (by ext ν; simp))
/-- Banakh's Engelking weight equality for $P_\tau(Z)$ on any Tychonoff space `Z`. -/
theorem engelkingWeight_probMeasures_tau_eq (Z : Type*) [TopologicalSpace Z] [T35Space Z] :
    engelkingWeight ↥(measureSpace .P .tau Z) = engelkingWeight Z := by
  obtain ⟨Y, _, _, _, e, he, hY⟩ := exists_compact_t2_isEmbedding_engelkingWeight_le Z
  have hZX := (measureSpace_homeomorph_of_homeomorph .P .tau he.toHomeomorph).engelkingWeight_eq
  exact le_antisymm (hZX ▸ (engelkingWeight_le_of_isEmbedding
    (isEmbedding_measureDualMap_probMeasures_tau (Set.range e))).trans
    ((engelkingWeight_probMeasures_le Y).trans hY))
    (engelkingWeight_le_of_isEmbedding (isEmbedding_dirac_measureSpace_P .tau Z))
/-- Banakh's Engelking weight equality for $P_R(Z)$ on any Tychonoff space `Z`. -/
theorem engelkingWeight_probMeasures_R_eq (Z : Type*) [TopologicalSpace Z] [T35Space Z] :
    engelkingWeight ↥(measureSpace .P .R Z) = engelkingWeight Z :=
  le_antisymm ((engelkingWeight_le_of_isEmbedding (Topology.IsEmbedding.of_comp
    (f := fun μ : ↥(measureSpace .P .R Z) ↦
      (⟨μ.1, measureSpace_mono .P (isMeasureClass_R_subset_tau Z) μ.2⟩ :
        ↥(measureSpace .P .tau Z)))
    (continuous_subtype_val.subtype_mk _) continuous_subtype_val Topology.IsEmbedding.subtypeVal)
    ).trans_eq (engelkingWeight_probMeasures_tau_eq Z))
    (engelkingWeight_le_of_isEmbedding (isEmbedding_dirac_measureSpace_P .R Z))
private lemma topologicalWeight_P_of_engelking {k : MeasureClass} {Z : Type*} [TopologicalSpace Z]
    [T35Space Z] [Infinite Z] (heq : engelkingWeight ↥(measureSpace .P k Z) = engelkingWeight Z) :
    topologicalWeight ↥(measureSpace .P k Z) = topologicalWeight Z := by
  have hZ := aleph0_le_piWeight.trans (piWeight_le_topologicalWeight Z)
  have hP := hZ.trans (topologicalWeight_le_of_isEmbedding (isEmbedding_dirac_measureSpace_P k Z))
  rw [← engelkingWeight_eq_topologicalWeight hP, ← engelkingWeight_eq_topologicalWeight hZ, heq]
/-- For any infinite Tychonoff space `Z`, $w(P_\tau(Z)) = w(Z)$. -/
theorem topologicalWeight_probMeasures_tau_eq (Z : Type*) [TopologicalSpace Z] [T35Space Z]
    [Infinite Z] : topologicalWeight ↥(measureSpace .P .tau Z) = topologicalWeight Z :=
  topologicalWeight_P_of_engelking (engelkingWeight_probMeasures_tau_eq Z)
/-- For any infinite Tychonoff space `Z`, $w(P_R(Z)) = w(Z)$. -/
theorem topologicalWeight_probMeasures_R_eq (Z : Type*) [TopologicalSpace Z] [T35Space Z]
    [Infinite Z] : topologicalWeight ↥(measureSpace .P .R Z) = topologicalWeight Z :=
  topologicalWeight_P_of_engelking (engelkingWeight_probMeasures_R_eq Z)
/-- Subspace image Engelking weight equality for $P_\tau(X)$ embedded in $P(Y)$. -/
theorem engelkingWeight_image_probMeasures_tau_eq {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] (X : Set Y) :
    engelkingWeight ↥(measureDualMap (stoneCechInclusion X) '' measureSpace .P .tau ↥X) =
      engelkingWeight ↥X := by
  rw [← (homeomorph_image_probMeasures X .tau (isEmbedding_measureDualMap_probMeasures_tau X)
    ).engelkingWeight_eq, engelkingWeight_probMeasures_tau_eq]
/-- Subspace image Engelking weight equality for $P_R(X)$ embedded in $P(Y)$. -/
theorem engelkingWeight_image_probMeasures_R_eq {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] (X : Set Y) :
    engelkingWeight ↥(measureDualMap (stoneCechInclusion X) '' measureSpace .P .R ↥X) =
      engelkingWeight ↥X := by
  rw [← (homeomorph_image_probMeasures X .R (isEmbedding_measureDualMap_probMeasures_R X)
    ).engelkingWeight_eq, engelkingWeight_probMeasures_R_eq]
/-- For infinite $X \subseteq Y$ compact Hausdorff, $w(\iota_* P_\tau(X)) = w(X)$. -/
theorem topologicalWeight_image_probMeasures_tau_eq {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] (X : Set Y) [Infinite ↥X] :
    topologicalWeight ↥(measureDualMap (stoneCechInclusion X) '' measureSpace .P .tau ↥X) =
      topologicalWeight ↥X := by
  rw [← (homeomorph_image_probMeasures X .tau (isEmbedding_measureDualMap_probMeasures_tau X)
    ).topologicalWeight_eq, topologicalWeight_probMeasures_tau_eq]
/-- For infinite $X \subseteq Y$ compact Hausdorff, $w(\iota_* P_R(X)) = w(X)$. -/
theorem topologicalWeight_image_probMeasures_R_eq {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] (X : Set Y) [Infinite ↥X] :
    topologicalWeight ↥(measureDualMap (stoneCechInclusion X) '' measureSpace .P .R ↥X) =
      topologicalWeight ↥X := by
  rw [← (homeomorph_image_probMeasures X .R (isEmbedding_measureDualMap_probMeasures_R X)
    ).topologicalWeight_eq, topologicalWeight_probMeasures_R_eq]
end BanakhEmbedding
end Papers.arxiv_2609_14414
