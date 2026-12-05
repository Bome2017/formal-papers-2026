module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Disorder transfer for the
   critical SK overlap law", arXiv:2609.14273, https://arxiv.org/abs/2609.14273. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Papers.arxiv_2609_14273.Clipping
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Critical Overlap Limit Transfer in Iterated Wasserstein-2 Topology (Corollary 1)

Formalizes Section 4 and Corollary 1 of Pei
(`arXiv:2609.14273`), transferring the critical Gaussian quenched overlap limit
$\mathcal{W}_2(\zeta_N^G, \zeta_*) \to 0$ in
$\mathcal{P}_2(\mathcal{P}_2(\mathbb{R}))$ to any bounded symmetric variance-one coupling law
$\nu$ by clipping overlaps to $[-L, L]$, identifying the clipped limit via
disjoint replica pairs and Stone--Weierstrass on $\mathcal{P}([-L, L])$, and removing the
clipping as $L \to \infty$ via the positive comparison estimate.

## Main declarations

* `Papers.arxiv_2609_14273.tendsto_rescaled_gaussian_overlap_sq`: convergence of the rescaled
  Gaussian two-replica overlap second moment $N^{2/3} \mathbb{E}_G\langle R_{12}^2 \rangle$.
* `Papers.arxiv_2609_14273.critical_limit_transfer`: Corollary 1,
  establishing $\mathcal{W}_2(\zeta_N^\nu, \zeta_*) \to 0$ whenever
  $\mathcal{W}_2(\zeta_N^G, \zeta_*) \to 0$.

## Source correspondence

* `sk-note.tex`:
  - Section 4 (`\label{sec:convergence}`, lines 386--459) and Corollary 1 (`\label{cor:critical}`,
    lines 145--159): `tendsto_rescaled_gaussian_overlap_sq`, `critical_limit_transfer`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_14273

local instance instFactOneLeTwoCritical : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instFactTwoNeTopCritical : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

/-- Under the Gaussian convergence assumption, the rescaled Gaussian overlap
second moment $N^{2/3} \mathbb{E}_G\langle R_{12}^2 \rangle$ converges to the outer second moment
of $\zeta_*$. -/
theorem tendsto_rescaled_gaussian_overlap_sq
    {ζ_star : WassersteinSpace 2 (WassersteinSpace 2 ℝ)}
    (h_input : Tendsto outerOverlapLawGaussian atTop (𝓝 ζ_star)) :
    Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ (2 / 3 : ℝ) *
        ∫ J : Coupling N, twoReplicaOverlapSqExpect N J
          ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)))
      atTop
      (𝓝 (∫ μ : WassersteinSpace 2 ℝ, dist μ diracZeroW2 ^ 2
        ∂((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
          Measure (WassersteinSpace 2 ℝ)))) := by
  have h1 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hcont : Continuous (fun μ : WassersteinSpace 2 ℝ ↦ dist μ diracZeroW2 ^ 2) :=
    (continuous_id.dist continuous_const).pow 2
  have hlim0 :=
    (WassersteinSpace.continuous_integral_dist_rpow (p := 2) diracZeroW2).continuousAt.tendsto.comp
      h_input
  simp only [Function.comp_def, ENNReal.toReal_ofNat, Real.rpow_two] at hlim0
  have hlim : Tendsto
      (fun N : ℕ ↦
        ∫ μ : WassersteinSpace 2 ℝ, dist μ diracZeroW2 ^ 2
          ∂((outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ)))
      atTop
      (𝓝 (∫ μ : WassersteinSpace 2 ℝ, dist μ diracZeroW2 ^ 2
        ∂((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
          Measure (WassersteinSpace 2 ℝ)))) := hlim0
  have heq : (fun N : ℕ ↦
      ∫ μ : WassersteinSpace 2 ℝ, dist μ diracZeroW2 ^ 2
        ∂((outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
          Measure (WassersteinSpace 2 ℝ))) =
      fun N : ℕ ↦ (N : ℝ) ^ (2 / 3 : ℝ) *
        ∫ J : Coupling N, twoReplicaOverlapSqExpect N J
          ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)) := by
    ext N
    have hG_coe :
        ((outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
          Measure (WassersteinSpace 2 ℝ)) =
        ((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)).map
          (quenchedOverlapLaw N) :=
      outerOverlapLawNu_coe N ⟨gaussianReal 0 1, inferInstance⟩
    rw [hG_coe,
      integral_map (continuous_quenchedOverlapLaw N).measurable.aemeasurable
        hcont.aestronglyMeasurable]
    have hpt : ∀ J : Coupling N,
        dist (quenchedOverlapLaw N J) diracZeroW2 ^ 2 =
          (N : ℝ) ^ (2 / 3 : ℝ) * twoReplicaOverlapSqExpect N J := fun J ↦ by
      have hd0 : edist (quenchedOverlapLaw N J) diracZeroW2 =
          eLpNorm (fun y : ℝ ↦ edist (0 : ℝ) y) 2
            ((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ) := by
        rw [WassersteinSpace.edist_def, wassersteinEDist_comm measurable_edist,
          quenchedOverlapLaw_def, diracZeroW2_coe,
          wassersteinEDist_dirac_left measurable_edist 2 (0 : ℝ) _]
      have hpow : (edist (quenchedOverlapLaw N J) diracZeroW2 ^ (2 : ℕ)).toReal =
          dist (quenchedOverlapLaw N J) diracZeroW2 ^ 2 := by
        rw [ENNReal.toReal_pow, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
      rw [← hpow, hd0, ← ENNReal.rpow_natCast,
        show ((2 : ℕ) : ℝ) = (2 : ℝ≥0∞).toReal from rfl,
        eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
          measurable_edist_right.aemeasurable]
      have hint2 : Integrable (fun y : ℝ ↦ y ^ 2)
          ((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ) := by
        have := WassersteinSpace.integrable_dist_rpow (quenchedOverlapLaw N J) (0 : ℝ)
        rw [quenchedOverlapLaw_def] at this
        simpa using this
      have hlint :
          (∫⁻ y : ℝ, edist (0 : ℝ) y ^ (2 : ℝ≥0∞).toReal
            ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ)) =
          ∫⁻ y : ℝ, ENNReal.ofReal (y ^ 2)
            ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ) := by
        refine lintegral_congr fun y ↦ ?_
        rw [ENNReal.toReal_ofNat, edist_dist, Real.dist_eq, zero_sub, abs_neg,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
      have hsq : ∀ σ : Fin 2 → SpinConfig N,
          ((N : ℝ) ^ (1 / 3 : ℝ) * pSpinOverlap (σ 0) (σ 1)) ^ 2 =
            (N : ℝ) ^ (2 / 3 : ℝ) * pSpinOverlap (σ 0) (σ 1) ^ 2 := fun σ ↦ by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 3 : ℝ)) 2,
          ← Real.rpow_mul (Nat.cast_nonneg N)]
        norm_num
      rw [hlint, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
          hint2.aestronglyMeasurable,
        integral_quenchedOverlapMeasure, twoReplicaOverlapSqExpect_def]
      simp_rw [hsq]
      rw [replicaExpect_smul]
    simp_rw [hpt, integral_const_mul]
  rwa [heq] at hlim

/-- Corollary 1: Critical limit transfer. Suppose that for Gaussian
disorder, $\mathcal{W}_2(\zeta_N^G, \zeta_*) \to 0$ for some
$\zeta_* \in \mathcal{P}_2(\mathcal{P}_2(\mathbb{R}))$. Then for every bounded symmetric
variance-one coupling law $\nu$, $\mathcal{W}_2(\zeta_N^\nu, \zeta_*) \to 0$. -/
theorem critical_limit_transfer
    {ζ_star : WassersteinSpace 2 (WassersteinSpace 2 ℝ)}
    (h_input : Tendsto outerOverlapLawGaussian atTop (𝓝 ζ_star))
    {b : ℝ} {ν : ProbabilityMeasure ℝ} (hν : IsBoundedSymmetricUnitVar b ν) :
    Tendsto (fun N ↦ outerOverlapLawNu N ν) atTop (𝓝 ζ_star) := by
  have h1 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨_, L_2b, _, hL_2b_nonneg, _, hpos_2b⟩ := finite_volume_comparison 2 b
  have hq0_lim := tendsto_rescaled_gaussian_overlap_sq h_input
  obtain ⟨M_q, hMq⟩ := hq0_lim.isBoundedUnder_le
  rw [Filter.eventually_map, Filter.eventually_atTop] at hMq
  obtain ⟨N₁, hN₁⟩ := hMq
  let M_q' : ℝ := max (max M_q 0)
    ((Finset.range (N₁ + 2)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
      fun N ↦ (N : ℝ) ^ (2 / 3 : ℝ) *
        ∫ J : Coupling N, twoReplicaOverlapSqExpect N J
          ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)))
  have hMq_all : ∀ N : ℕ,
      (N : ℝ) ^ (2 / 3 : ℝ) *
        (∫ J : Coupling N, twoReplicaOverlapSqExpect N J
          ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N))) ≤
        M_q' := fun N ↦ by
    by_cases hlt : N < N₁ + 2
    · exact le_trans
        (Finset.le_sup' (fun k : ℕ ↦ (k : ℝ) ^ (2 / 3 : ℝ) *
          ∫ J : Coupling k, twoReplicaOverlapSqExpect k J
            ∂((gaussianDisorder k : ProbabilityMeasure (Coupling k)) : Measure (Coupling k)))
          (Finset.mem_range.mpr hlt))
        (le_max_right _ _)
    · exact (hN₁ N (by omega)).trans ((le_max_left M_q 0).trans (le_max_left _ _))
  have hMq_nonneg : 0 ≤ M_q' := (le_max_right M_q 0).trans (le_max_left _ _)
  have hq0_bound : ∀ {N : ℕ}, 2 ≤ N →
      (∫ J : Coupling N, twoReplicaOverlapSqExpect N J
        ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N))) +
        (N : ℝ)⁻¹ ≤ (M_q' + 1) * (N : ℝ) ^ (-(2 / 3 : ℝ)) := fun {N} hN ↦ by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hN
    have hrpow_pos : 0 < (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hq_le :
        (∫ J : Coupling N, twoReplicaOverlapSqExpect N J
          ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N))) ≤
        M_q' * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
      have hmul := hMq_all N
      rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, le_div_iff₀' hrpow_pos]
      exact hmul
    have hinv_le : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    calc (∫ J : Coupling N, twoReplicaOverlapSqExpect N J
            ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N))) +
            (N : ℝ)⁻¹
        ≤ M_q' * (N : ℝ) ^ (-(2 / 3 : ℝ)) + (N : ℝ) ^ (-(2 / 3 : ℝ)) :=
          add_le_add hq_le hinv_le
      _ = (M_q' + 1) * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by ring
  have h_clipped_lim : ∀ {L : ℝ} (hL : 0 < L),
      Tendsto (fun N ↦ pushforwardClippedOuterLaw hL.le (outerOverlapLawNu N ν))
        atTop (𝓝 (pushforwardClippedOuterLaw hL.le ζ_star)) := by
    intro L hL
    have hG_clipped :
        Tendsto (fun N ↦ pushforwardClippedOuterLaw hL.le (outerOverlapLawGaussian N))
          atTop (𝓝 (pushforwardClippedOuterLaw hL.le ζ_star)) := by
      rw [Metric.tendsto_atTop] at h_input ⊢
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := h_input ε hε
      refine ⟨N₀, fun N hN ↦ ?_⟩
      refine lt_of_le_of_lt ?_ (hN₀ N hN)
      have h1_fact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
      refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
      have hc_pos : 0 < c := lt_of_le_of_lt dist_nonneg hc
      have hlt_edist : wassersteinEDist 2
          ((outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ))
          ((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ)) < ENNReal.ofReal c := by
        rw [← WassersteinSpace.edist_def, edist_dist]
        exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr hc
      obtain ⟨π, hπ, hπc⟩ := wassersteinEDist_lt_iff.mp hlt_edist
      let : IsProbabilityMeasure π := hπ.isProbabilityMeasure
      let f : WassersteinSpace 2 ℝ × WassersteinSpace 2 ℝ →
          WassersteinSpace 2 ℝ × WassersteinSpace 2 ℝ :=
        fun z ↦ (clipWasserstein hL.le z.1, clipWasserstein hL.le z.2)
      have hf_meas : Measurable f :=
        ((lipschitzWith_clipWasserstein hL.le).continuous.measurable.comp measurable_fst).prodMk
          ((lipschitzWith_clipWasserstein hL.le).continuous.measurable.comp measurable_snd)
      have hπL : IsCoupling (π.map f)
          ((pushforwardClippedOuterLaw hL.le (outerOverlapLawGaussian N) :
            ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ))
          ((pushforwardClippedOuterLaw hL.le ζ_star :
            ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ)) := by
        refine ⟨?_, ?_⟩
        · change Measure.map Prod.fst (Measure.map f π) = _
          have hfst : π.map Prod.fst = _ := hπ.fst_eq
          rw [Measure.map_map measurable_fst hf_meas, pushforwardClippedOuterLaw_coe,
            ← hfst,
            Measure.map_map (lipschitzWith_clipWasserstein hL.le).continuous.measurable
              measurable_fst]
          rfl
        · change Measure.map Prod.snd (Measure.map f π) = _
          have hsnd : π.map Prod.snd = _ := hπ.snd_eq
          rw [Measure.map_map measurable_snd hf_meas, pushforwardClippedOuterLaw_coe,
            ← hsnd,
            Measure.map_map (lipschitzWith_clipWasserstein hL.le).continuous.measurable
              measurable_snd]
          rfl
      have hed_le : wassersteinEDist 2
          ((pushforwardClippedOuterLaw hL.le (outerOverlapLawGaussian N) :
            ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ))
          ((pushforwardClippedOuterLaw hL.le ζ_star :
            ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ)) ≤
          ENNReal.ofReal c := by
        calc wassersteinEDist 2 _ _
            ≤ eLpNorm (fun z : WassersteinSpace 2 ℝ × WassersteinSpace 2 ℝ ↦ edist z.1 z.2) 2
                (π.map f) := wassersteinEDist_le hπL 2
          _ = eLpNorm (fun z ↦ edist (clipWasserstein hL.le z.1) (clipWasserstein hL.le z.2)) 2
                π := eLpNorm_map_measure measurable_edist.aestronglyMeasurable hf_meas.aemeasurable
          _ ≤ eLpNorm (fun z : WassersteinSpace 2 ℝ × WassersteinSpace 2 ℝ ↦ edist z.1 z.2) 2
                π := by
              refine eLpNorm_mono_eNorm_ae
                (measurable_edist.comp
                  ((lipschitzWith_clipWasserstein hL.le).continuous.measurable.prodMap
                    (lipschitzWith_clipWasserstein
                      hL.le).continuous.measurable)).aestronglyMeasurable
                (ae_of_all _ fun z ↦ ?_)
              simp only [eNorm_eq_self, edist_dist]
              simpa using ENNReal.ofReal_le_ofReal
                ((lipschitzWith_clipWasserstein hL.le).dist_le_mul z.1 z.2)
          _ ≤ ENNReal.ofReal c := hπc.le
      rw [← WassersteinSpace.edist_def, edist_dist] at hed_le
      exact (ENNReal.ofReal_le_ofReal_iff hc_pos.le).mp hed_le
    let C_L : Set (WassersteinSpace 2 ℝ) := {μ | clippingError L μ = 0}
    have hCL_closed : IsClosed C_L :=
      isClosed_singleton.preimage (lipschitzWith_clippingError hL.le).continuous
    have hCL_supp : ∀ μ ∈ C_L,
        ((μ : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Icc (-L) L)ᶜ = 0 := fun μ hμ ↦ by
      have hsq0 : clippingErrorSq L μ = 0 := by
        rw [← clippingError_sq, hμ, zero_pow two_ne_zero]
      rw [clippingErrorSq_def, integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_clippingErrorSq hL.le μ)] at hsq0
      have hsq0' : ∀ᵐ x ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ), max (|x| - L) 0 ^ 2 = 0 := hsq0
      rw [ae_iff] at hsq0'
      refine measure_mono_null (fun x hx ↦ ?_) hsq0'
      rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hx
      simp only [Set.mem_ofPred_eq, sq_eq_zero_iff, max_eq_right_iff, sub_nonpos]
      rcases hx with hlt | hgt
      · have habs : L < |x| := lt_abs.mpr (Or.inr (by linarith))
        linarith
      · have habs : L < |x| := lt_abs.mpr (Or.inl hgt)
        linarith
    have hCL_compact : IsCompact C_L := by
      rw [
    WassersteinSpace.isCompact_iff_isClosed_isTightMeasureSet_and_exists_setLIntegral_edist_rpow_le
          (p := 2) ENNReal.ofNat_ne_top (0 : ℝ)]
      refine ⟨hCL_closed, ?_, ?_⟩
      · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
        intro ε _
        exact ⟨Set.Icc (-L) L, isCompact_Icc, fun _ hμ ↦ by
          rcases hμ with ⟨μ, hμC, rfl⟩
          rw [hCL_supp μ hμC]
          exact zero_le⟩
      · intro ε _
        refine ⟨Real.toNNReal (L + 1), fun μ hμ ↦ ?_⟩
        have hsub : {y : ℝ | Real.toNNReal (L + 1) ≤ nndist (0 : ℝ) y} ⊆ (Set.Icc (-L) L)ᶜ := by
          intro y hy
          rw [Set.mem_ofPred_eq, ← NNReal.coe_le_coe, Real.coe_toNNReal (L + 1) (by linarith),
            coe_nndist, Real.dist_eq, zero_sub, abs_neg] at hy
          rw [Set.mem_compl_iff, Set.mem_Icc]
          intro hmem
          have habs : |y| ≤ L := abs_le.mpr hmem
          linarith
        have hnull : ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
            {y : ℝ | Real.toNNReal (L + 1) ≤ nndist (0 : ℝ) y} = 0 :=
          measure_mono_null hsub (hCL_supp μ hμ)
        exact (setLIntegral_measure_zero _ _ hnull).trans_le zero_le
    have : CompactSpace C_L := isCompact_iff_compactSpace.mp hCL_compact
    have hclip_mem : ∀ μ : WassersteinSpace 2 ℝ, clipWasserstein hL.le μ ∈ C_L := fun μ ↦ by
      dsimp only [C_L, Set.mem_ofPred_eq]
      rw [← dist_self_clipWasserstein_eq hL.le, dist_eq_zero]
      ext s hs
      simp only [clipWasserstein_coe,
        Measure.map_apply (continuous_clipReal L).measurable hs,
        Measure.map_apply (continuous_clipReal L).measurable
          (hs.preimage (continuous_clipReal L).measurable)]
      congr 1
      ext x
      simp only [Set.mem_preimage, clipReal_def]
      have h1 : min x L ≤ L := min_le_right x L
      have h2 : -L ≤ max (-L) (min x L) := le_max_left (-L) (min x L)
      have hmin : min (max (-L) (min x L)) L = max (-L) (min x L) :=
        min_eq_left (max_le (by linarith) h1)
      have hmax : max (-L) (max (-L) (min x L)) = max (-L) (min x L) := max_eq_right h2
      rw [hmin, hmax]
    let evalMap : BoundedContinuousFunction ℝ ℝ → C(C_L, ℝ) := fun φ ↦
      ⟨fun μ : C_L ↦ ∫ x : ℝ, φ x ∂((μ.1 : ProbabilityMeasure ℝ) : Measure ℝ),
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ).comp
          (WassersteinSpace.continuous_toProbabilityMeasure.comp continuous_subtype_val)⟩
    let 𝒜 : Subalgebra ℝ C(C_L, ℝ) := Algebra.adjoin ℝ (Set.range evalMap)
    have hsep : 𝒜.SeparatesPoints := by
      intro μ₁ μ₂ hne
      have hne_pm : (μ₁.1 : ProbabilityMeasure ℝ) ≠ (μ₂.1 : ProbabilityMeasure ℝ) :=
        fun h ↦ hne (Subtype.ext (WassersteinSpace.toProbabilityMeasure_injective h))
      have hex : ∃ φ : BoundedContinuousFunction ℝ ℝ,
          (∫ x : ℝ, φ x ∂((μ₁.1 : ProbabilityMeasure ℝ) : Measure ℝ)) ≠
          (∫ x : ℝ, φ x ∂((μ₂.1 : ProbabilityMeasure ℝ) : Measure ℝ)) := by
        by_contra hall
        push Not at hall
        apply hne_pm
        have ht2 : Tendsto (fun _ : ℕ ↦ (μ₁.1 : ProbabilityMeasure ℝ)) atTop
            (𝓝 (μ₂.1 : ProbabilityMeasure ℝ)) :=
          ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun φ ↦ by
            simp only [hall φ]
            exact tendsto_const_nhds
        exact tendsto_nhds_unique tendsto_const_nhds ht2
      obtain ⟨φ, hφ⟩ := hex
      exact ⟨evalMap φ, ⟨evalMap φ, Algebra.subset_adjoin (Set.mem_range_self φ), rfl⟩, hφ⟩
    have hdense : 𝒜.topologicalClosure = ⊤ :=
      ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints 𝒜 hsep
    let expNu : ℕ → C(C_L, ℝ) → ℝ := fun N F ↦
      ∫ μ : WassersteinSpace 2 ℝ,
        F ⟨clipWasserstein hL.le μ, hclip_mem μ⟩
        ∂((outerOverlapLawNu N ν : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
          Measure (WassersteinSpace 2 ℝ))
    let expG : ℕ → C(C_L, ℝ) → ℝ := fun N F ↦
      ∫ μ : WassersteinSpace 2 ℝ,
        F ⟨clipWasserstein hL.le μ, hclip_mem μ⟩
        ∂((outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
          Measure (WassersteinSpace 2 ℝ))
    let expStar : C(C_L, ℝ) → ℝ := fun F ↦
      ∫ μ : WassersteinSpace 2 ℝ,
        F ⟨clipWasserstein hL.le μ, hclip_mem μ⟩
        ∂((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
          Measure (WassersteinSpace 2 ℝ))
    have hint_lift : ∀ (F : C(C_L, ℝ))
        (μ_out : ProbabilityMeasure (WassersteinSpace 2 ℝ)),
        Integrable (fun μ : WassersteinSpace 2 ℝ ↦ F ⟨clipWasserstein hL.le μ, hclip_mem μ⟩)
          ((μ_out : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ)) := fun F μ_out ↦
      Integrable.of_bound
        (F.continuous.comp ((lipschitzWith_clipWasserstein hL.le).continuous.subtype_mk
          _)).aestronglyMeasurable
        ‖F‖ (ae_of_all _ fun μ ↦
          (Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm F _))
    have hexpG_tendsto : ∀ F : C(C_L, ℝ),
        Tendsto (fun N ↦ expG N F) atTop (𝓝 (expStar F)) := fun F ↦ by
      let bF : BoundedContinuousFunction (WassersteinSpace 2 ℝ) ℝ :=
        ⟨⟨fun μ ↦ F ⟨clipWasserstein hL.le μ, hclip_mem μ⟩,
          F.continuous.comp ((lipschitzWith_clipWasserstein hL.le).continuous.subtype_mk _)⟩,
          2 * ‖F‖, fun μ₁ μ₂ ↦ by
            rw [Real.dist_eq]
            calc |F ⟨clipWasserstein hL.le μ₁, hclip_mem μ₁⟩ -
                    F ⟨clipWasserstein hL.le μ₂, hclip_mem μ₂⟩|
                ≤ |F ⟨clipWasserstein hL.le μ₁, hclip_mem μ₁⟩| +
                    |F ⟨clipWasserstein hL.le μ₂, hclip_mem μ₂⟩| := abs_sub _ _
              _ ≤ ‖F‖ + ‖F‖ := add_le_add
                    ((Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm F _))
                    ((Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm F _))
              _ = 2 * ‖F‖ := by ring⟩
      have hweak : Tendsto
          (fun N ↦ (outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)))
          atTop (𝓝 (ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ))) :=
        (WassersteinSpace.continuous_toProbabilityMeasure.tendsto ζ_star).comp h_input
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hweak
      exact hweak bF
    have hprod_tendsto : ∀ (m : ℕ) (φ : Fin m → BoundedContinuousFunction ℝ ℝ),
        Tendsto (fun N ↦ expNu N (∏ j : Fin m, evalMap (φ j))) atTop
          (𝓝 (expStar (∏ j : Fin m, evalMap (φ j)))) := by
      intro m φ
      obtain ⟨C_m, _, hC_m_nonneg, _, hcomp_m, _⟩ := finite_volume_comparison (2 * m) b
      have hdiff_zero : Tendsto
          (fun N ↦ expNu N (∏ j : Fin m, evalMap (φ j)) - expG N (∏ j : Fin m, evalMap (φ j)))
          atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hrpow_tendsto : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
        rw [Metric.tendsto_atTop] at hrpow_tendsto
        let B_φ : ℝ := ∏ j : Fin m, ‖φ j‖
        have hB_nonneg : 0 ≤ B_φ := Finset.prod_nonneg fun j _ ↦ norm_nonneg (φ j)
        let K_scale : ℝ := C_m * B_φ * (M_q' + 1) + 1
        have hK_pos : 0 < K_scale := by positivity
        obtain ⟨N₀, hN₀⟩ := hrpow_tendsto (ε / K_scale) (div_pos hε hK_pos)
        refine ⟨max N₀ 2, fun N hN ↦ ?_⟩
        have hN2 : 2 ≤ N := le_of_max_le_right hN
        have hN_ge : N₀ ≤ N := le_of_max_le_left hN
        let A_obs : (Fin (2 * m) → SpinConfig N) → ℝ := fun σ ↦
          ∏ j : Fin m, (φ j) (clipReal L
            ((N : ℝ) ^ (1 / 3 : ℝ) * pSpinOverlap (σ ⟨2 * j.1, by omega⟩)
              (σ ⟨2 * j.1 + 1, by omega⟩)))
        have hA_norm : obsSupNorm A_obs ≤ B_φ := by
          rw [obsSupNorm_def]
          refine Finset.sup'_le _ _ fun σ _ ↦ ?_
          dsimp only [A_obs, B_φ]
          rw [abs_prod]
          gcongr with j _
          exact (Real.norm_eq_abs _).symm.trans_le ((φ j).norm_coe_le_norm _)
        have hrep_eq : ∀ (μ_dis : ProbabilityMeasure (Coupling N)),
            (∫ μ : WassersteinSpace 2 ℝ,
              (∏ j : Fin m, evalMap (φ j)) ⟨clipWasserstein hL.le μ, hclip_mem μ⟩
              ∂(((μ_dis.map (quenchedOverlapLaw N)) : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
                Measure (WassersteinSpace 2 ℝ))) =
            ∫ J : Coupling N, replicaExpect N (2 * m) J A_obs
              ∂((μ_dis : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)) := by
          intro μ_dis
          have hcont_prod : Continuous (fun μ : WassersteinSpace 2 ℝ ↦
              (∏ j : Fin m, evalMap (φ j)) ⟨clipWasserstein hL.le μ, hclip_mem μ⟩) :=
            (∏ j : Fin m, evalMap (φ j)).continuous.comp
              ((lipschitzWith_clipWasserstein hL.le).continuous.subtype_mk _)
          rw [ProbabilityMeasure.toMeasure_map,
            integral_map (continuous_quenchedOverlapLaw N).aemeasurable
              hcont_prod.aestronglyMeasurable]
          refine integral_congr_ae (ae_of_all _ fun J ↦ ?_)
          simp only [ContinuousMap.prod_apply, evalMap, ContinuousMap.coe_mk]
          have hfac : ∀ j : Fin m,
              (∫ x : ℝ, (φ j) x
                ∂((clipWasserstein hL.le (quenchedOverlapLaw N J) : ProbabilityMeasure ℝ) :
                  Measure ℝ)) =
              replicaExpect N 2 J fun τ ↦
                (φ j) (clipReal L ((N : ℝ) ^ (1 / 3 : ℝ) * pSpinOverlap (τ 0) (τ 1))) := by
            intro j
            rw [clipWasserstein_coe,
              integral_map (continuous_clipReal L).aemeasurable
                (φ j).continuous.aestronglyMeasurable,
              quenchedOverlapLaw_def, integral_quenchedOverlapMeasure]
          simp_rw [hfac]
          let ePair : (Fin m → (Fin 2 → SpinConfig N)) ≃ (Fin (2 * m) → SpinConfig N) :=
            { toFun := fun τ ℓ ↦
                τ ⟨ℓ.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨ℓ.1 % 2, Nat.mod_lt _ (by decide)⟩
              invFun := fun σ j ↦ ![σ ⟨2 * j.1, by omega⟩, σ ⟨2 * j.1 + 1, by omega⟩]
              left_inv := fun τ ↦ by
                funext j i
                fin_cases i
                · change τ ⟨(2 * j.1) / 2, _⟩ ⟨(2 * j.1) % 2, _⟩ = τ j 0
                  congr 1
                  · apply Fin.ext; dsimp; omega
                  · apply Fin.ext; dsimp; omega
                · change τ ⟨(2 * j.1 + 1) / 2, _⟩ ⟨(2 * j.1 + 1) % 2, _⟩ = τ j 1
                  congr 1
                  · apply Fin.ext; dsimp; omega
                  · apply Fin.ext; dsimp; omega
              right_inv := fun σ ↦ by
                funext ℓ
                have hmod : ℓ.1 % 2 = 0 ∨ ℓ.1 % 2 = 1 := by omega
                rcases hmod with h0 | h1
                · have hidx : (⟨ℓ.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := Fin.ext h0
                  dsimp only
                  rw [hidx]
                  change σ ⟨2 * (ℓ.1 / 2), _⟩ = σ ℓ
                  congr 1; apply Fin.ext; dsimp; omega
                · have hidx : (⟨ℓ.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := Fin.ext h1
                  dsimp only
                  rw [hidx]
                  change σ ⟨2 * (ℓ.1 / 2) + 1, _⟩ = σ ℓ
                  congr 1; apply Fin.ext; dsimp; omega }
          rw [replicaExpect_def, ← Equiv.sum_comp ePair]
          have hterm_eq : ∀ τ : Fin m → (Fin 2 → SpinConfig N),
              A_obs (ePair τ) * ∏ ℓ : Fin (2 * m), skGibbsWeight N J (ePair τ ℓ) =
              ∏ j : Fin m,
                ((φ j) (clipReal L ((N : ℝ) ^ (1 / 3 : ℝ) * pSpinOverlap (τ j 0) (τ j 1))) *
                  ∏ i : Fin 2, skGibbsWeight N J (τ j i)) := fun τ ↦ by
            rw [Finset.prod_mul_distrib]
            congr 1
            · dsimp only [A_obs]
              refine Finset.prod_congr rfl fun j _ ↦ ?_
              have h0 : ePair τ ⟨2 * j.1, by omega⟩ = τ j 0 := by
                change τ ⟨(2 * j.1) / 2, _⟩ ⟨(2 * j.1) % 2, _⟩ = τ j 0
                congr 1
                · apply Fin.ext; dsimp; omega
                · apply Fin.ext; dsimp; omega
              have h1 : ePair τ ⟨2 * j.1 + 1, by omega⟩ = τ j 1 := by
                change τ ⟨(2 * j.1 + 1) / 2, _⟩ ⟨(2 * j.1 + 1) % 2, _⟩ = τ j 1
                congr 1
                · apply Fin.ext; dsimp; omega
                · apply Fin.ext; dsimp; omega
              rw [h0, h1]
            · let eIdx : Fin m × Fin 2 ≃ Fin (2 * m) :=
                (finProdFinEquiv (m := m) (n := 2)).trans (finCongr (Nat.mul_comm m 2))
              have hprod_split :
                  (∏ ℓ : Fin (2 * m), skGibbsWeight N J (ePair τ ℓ)) =
                  ∏ j : Fin m, ∏ i : Fin 2, skGibbsWeight N J (τ j i) := by
                rw [← Equiv.prod_comp eIdx, Fintype.prod_prod_type]
                refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
                congr 1
                change τ ⟨(i.1 + 2 * j.1) / 2, _⟩ ⟨(i.1 + 2 * j.1) % 2, _⟩ = τ j i
                congr 1
                · apply Fin.ext; dsimp; omega
                · apply Fin.ext; dsimp; omega
              exact hprod_split
          simp_rw [hterm_eq, replicaExpect_def]
          rw [Fintype.prod_sum]
        have heq_nu : expNu N (∏ j : Fin m, evalMap (φ j)) =
            ∫ J : Coupling N, replicaExpect N (2 * m) J A_obs
              ∂((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)) := by
          dsimp only [expNu]
          rw [outerOverlapLawNu_coe, ← ProbabilityMeasure.toMeasure_map]
          exact hrep_eq (iidDisorder N ν)
        have heq_g : expG N (∏ j : Fin m, evalMap (φ j)) =
            ∫ J : Coupling N, replicaExpect N (2 * m) J A_obs
              ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)) := by
          dsimp only [expG]
          have hG_coe :
              ((outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
                Measure (WassersteinSpace 2 ℝ)) =
              ((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)).map
                (quenchedOverlapLaw N) :=
            outerOverlapLawNu_coe N ⟨gaussianReal 0 1, inferInstance⟩
          rw [hG_coe, ← ProbabilityMeasure.toMeasure_map]
          exact hrep_eq (gaussianDisorder N)
        rw [Real.dist_eq, sub_zero, heq_nu, heq_g]
        have hcomp := hcomp_m hN2 hν A_obs
        have hr_spec := hN₀ N hN_ge
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at hr_spec
        calc |(∫ J : Coupling N, replicaExpect N (2 * m) J A_obs
                ∂((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N))) -
              (∫ J : Coupling N, replicaExpect N (2 * m) J A_obs
                ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)))|
            ≤ C_m * obsSupNorm A_obs *
                ((∫ J : Coupling N, twoReplicaOverlapSqExpect N J
                    ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) :
                      Measure (Coupling N))) + (N : ℝ)⁻¹) := hcomp
          _ ≤ C_m * B_φ * ((M_q' + 1) * (N : ℝ) ^ (-(2 / 3 : ℝ))) := by
              have hobs : 0 ≤ obsSupNorm A_obs := obsSupNorm_nonneg A_obs
              gcongr
              · exact add_nonneg (integral_nonneg fun J ↦ twoReplicaOverlapSqExpect_nonneg N J)
                  (inv_nonneg.mpr (Nat.cast_nonneg N))
              · exact hq0_bound hN2
          _ ≤ K_scale * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
              rw [← mul_assoc]
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
              dsimp only [K_scale]
              linarith
          _ < K_scale * (ε / K_scale) :=
              mul_lt_mul_of_pos_left hr_spec hK_pos
          _ = ε := mul_div_cancel₀ ε hK_pos.ne'
      have hsum := hdiff_zero.add (hexpG_tendsto (∏ j : Fin m, evalMap (φ j)))
      simpa using hsum
    let genSet : Set C(C_L, ℝ) :=
      Set.range fun p : Σ m : ℕ, Fin m → BoundedContinuousFunction ℝ ℝ ↦
        ∏ j : Fin p.1, evalMap (p.2 j)
    let W_span : Submodule ℝ C(C_L, ℝ) := Submodule.span ℝ genSet
    have hW_tendsto : ∀ F ∈ W_span, Tendsto (fun N ↦ expNu N F) atTop (𝓝 (expStar F)) := by
      intro F hF
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
      · rintro _ ⟨⟨m, φ⟩, rfl⟩
        exact hprod_tendsto m φ
      · have h0_nu : ∀ N, expNu N 0 = 0 := fun N ↦ by simp [expNu]
        have h0_star : expStar 0 = 0 := by simp [expStar]
        simp_rw [h0_nu, h0_star]
        exact tendsto_const_nhds
      · intro F₁ F₂ _ _ h1 h2
        have hadd_nu : ∀ N, expNu N (F₁ + F₂) = expNu N F₁ + expNu N F₂ := fun N ↦
          integral_add (hint_lift F₁ _) (hint_lift F₂ _)
        have hadd_star : expStar (F₁ + F₂) = expStar F₁ + expStar F₂ :=
          integral_add (hint_lift F₁ _) (hint_lift F₂ _)
        simp_rw [hadd_nu, hadd_star]
        exact h1.add h2
      · intro c F₁ _ h1
        have hsmul_nu : ∀ N, expNu N (c • F₁) = c * expNu N F₁ := fun N ↦ by
          dsimp only [expNu]
          simpa [smul_eq_mul] using integral_const_mul c
            (fun μ : WassersteinSpace 2 ℝ ↦ F₁ ⟨clipWasserstein hL.le μ, hclip_mem μ⟩)
        have hsmul_star : expStar (c • F₁) = c * expStar F₁ := by
          dsimp only [expStar]
          simpa [smul_eq_mul] using integral_const_mul c
            (fun μ : WassersteinSpace 2 ℝ ↦ F₁ ⟨clipWasserstein hL.le μ, hclip_mem μ⟩)
        simp_rw [hsmul_nu, hsmul_star]
        exact tendsto_const_nhds.mul h1
    have hW_one : (1 : C(C_L, ℝ)) ∈ W_span := by
      refine Submodule.subset_span ⟨⟨0, Fin.elim0⟩, ?_⟩
      simp
    have hW_mul : ∀ {F₁ F₂ : C(C_L, ℝ)}, F₁ ∈ W_span → F₂ ∈ W_span → F₁ * F₂ ∈ W_span := by
      intro F₁ F₂ hF₁ hF₂
      have hgen_mul : ∀ (p₁ p₂ : Σ m : ℕ, Fin m → BoundedContinuousFunction ℝ ℝ),
          (∏ j : Fin p₁.1, evalMap (p₁.2 j)) * (∏ j : Fin p₂.1, evalMap (p₂.2 j)) ∈ W_span := by
        rintro ⟨m₁, φ₁⟩ ⟨m₂, φ₂⟩
        refine Submodule.subset_span ⟨⟨m₁ + m₂, Fin.addCases φ₁ φ₂⟩, ?_⟩
        dsimp only
        rw [Fin.prod_univ_add]
        congr 1
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          congr 1; exact Fin.addCases_left j
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          congr 1; exact Fin.addCases_right j
      have hleft : ∀ G ∈ genSet, ∀ H ∈ W_span, G * H ∈ W_span := by
        rintro _ ⟨p₁, rfl⟩ H hH
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hH
        · rintro _ ⟨p₂, rfl⟩
          exact hgen_mul p₁ p₂
        · simp [W_span.zero_mem]
        · intro H₁ H₂ _ _ ih1 ih2
          rw [mul_add]
          exact W_span.add_mem ih1 ih2
        · intro c H₁ _ ih1
          rw [mul_smul_comm]
          exact W_span.smul_mem c ih1
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hF₁
      · intro G hG
        exact hleft G hG F₂ hF₂
      · simp [W_span.zero_mem]
      · intro G₁ G₂ _ _ ih1 ih2
        rw [add_mul]
        exact W_span.add_mem ih1 ih2
      · intro c G₁ _ ih1
        rw [smul_mul_assoc]
        exact W_span.smul_mem c ih1
    let W_alg : Subalgebra ℝ C(C_L, ℝ) :=
      { carrier := W_span
        mul_mem' := hW_mul
        one_mem' := hW_one
        add_mem' := fun h1 h2 ↦ W_span.add_mem h1 h2
        zero_mem' := W_span.zero_mem
        algebraMap_mem' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one]
          exact W_span.smul_mem c hW_one }
    have hA_le_W : 𝒜 ≤ W_alg := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨φ, rfl⟩
      refine Submodule.subset_span ⟨⟨1, fun _ ↦ φ⟩, ?_⟩
      simp
    have hcont_all : ∀ F : C(C_L, ℝ), Tendsto (fun N ↦ expNu N F) atTop (𝓝 (expStar F)) := by
      intro F
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hmem_clos : F ∈ 𝒜.topologicalClosure := by
        rw [hdense]; trivial
      change F ∈ closure (𝒜 : Set C(C_L, ℝ)) at hmem_clos
      rw [Metric.mem_closure_iff] at hmem_clos
      obtain ⟨G, hG_mem, hFG⟩ := hmem_clos (ε / 3) (by linarith)
      have hG_lim := hW_tendsto G (hA_le_W hG_mem)
      rw [Metric.tendsto_atTop] at hG_lim
      obtain ⟨N₀, hN₀⟩ := hG_lim (ε / 3) (by linarith)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      rw [Real.dist_eq]
      have hdiff1 : |expNu N F - expNu N G| ≤ ‖F - G‖ := by
        dsimp only [expNu]
        rw [← integral_sub (hint_lift F _) (hint_lift G _)]
        calc |∫ μ : WassersteinSpace 2 ℝ,
                (F ⟨clipWasserstein hL.le μ, hclip_mem μ⟩ -
                  G ⟨clipWasserstein hL.le μ, hclip_mem μ⟩)
                ∂((outerOverlapLawNu N ν : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
                  Measure (WassersteinSpace 2 ℝ))|
            ≤ ∫ μ : WassersteinSpace 2 ℝ,
                |F ⟨clipWasserstein hL.le μ, hclip_mem μ⟩ -
                  G ⟨clipWasserstein hL.le μ, hclip_mem μ⟩|
                ∂((outerOverlapLawNu N ν : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
                  Measure (WassersteinSpace 2 ℝ)) := abs_integral_le_integral_abs
          _ ≤ ∫ _ : WassersteinSpace 2 ℝ, ‖F - G‖
                ∂((outerOverlapLawNu N ν : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
                  Measure (WassersteinSpace 2 ℝ)) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
                (ae_of_all _ fun μ ↦
                  (Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm (F - G) _))
          _ = ‖F - G‖ := by simp
      have hdiff2 : |expStar G - expStar F| ≤ ‖F - G‖ := by
        dsimp only [expStar]
        rw [← integral_sub (hint_lift G _) (hint_lift F _)]
        calc |∫ μ : WassersteinSpace 2 ℝ,
                (G ⟨clipWasserstein hL.le μ, hclip_mem μ⟩ -
                  F ⟨clipWasserstein hL.le μ, hclip_mem μ⟩)
                ∂((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
                  Measure (WassersteinSpace 2 ℝ))|
            ≤ ∫ μ : WassersteinSpace 2 ℝ,
                |G ⟨clipWasserstein hL.le μ, hclip_mem μ⟩ -
                  F ⟨clipWasserstein hL.le μ, hclip_mem μ⟩|
                ∂((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
                  Measure (WassersteinSpace 2 ℝ)) := abs_integral_le_integral_abs
          _ ≤ ∫ _ : WassersteinSpace 2 ℝ, ‖F - G‖
                ∂((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
                  Measure (WassersteinSpace 2 ℝ)) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
                (ae_of_all _ fun μ ↦ by
                  dsimp only
                  rw [abs_sub_comm]
                  exact (Real.norm_eq_abs _).symm.trans_le
                    (ContinuousMap.norm_coe_le_norm (F - G) _))
          _ = ‖F - G‖ := by simp
      have hG_spec := hN₀ N hN
      rw [Real.dist_eq] at hG_spec
      rw [dist_eq_norm] at hFG
      calc |expNu N F - expStar F|
          = |(expNu N F - expNu N G) + (expNu N G - expStar G) + (expStar G - expStar F)| := by
            ring_nf
        _ ≤ |expNu N F - expNu N G| + |expNu N G - expStar G| + |expStar G - expStar F| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ ‖F - G‖ + |expNu N G - expStar G| + ‖F - G‖ :=
            add_le_add (add_le_add hdiff1 le_rfl) hdiff2
        _ < ε / 3 + ε / 3 + ε / 3 := by linarith
        _ = ε := by ring
    rw [WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
      ENNReal.ofNat_ne_top diracZeroW2]
    refine ⟨?_, ?_⟩
    · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro G
      let F_G : C(C_L, ℝ) :=
        ⟨fun μ : C_L ↦ G μ.1, G.continuous.comp continuous_subtype_val⟩
      have hrew_nu : ∀ N,
          (∫ μ : WassersteinSpace 2 ℝ, G μ
            ∂((pushforwardClippedOuterLaw hL.le (outerOverlapLawNu N ν) :
              ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ))) =
          expNu N F_G := fun N ↦ by
        rw [pushforwardClippedOuterLaw_coe,
          integral_map (lipschitzWith_clipWasserstein hL.le).continuous.aemeasurable
            G.continuous.aestronglyMeasurable]
        rfl
      have hrew_star :
          (∫ μ : WassersteinSpace 2 ℝ, G μ
            ∂((pushforwardClippedOuterLaw hL.le ζ_star :
              ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ))) =
          expStar F_G := by
        rw [pushforwardClippedOuterLaw_coe,
          integral_map (lipschitzWith_clipWasserstein hL.le).continuous.aemeasurable
            G.continuous.aestronglyMeasurable]
        rfl
      simp_rw [hrew_nu, hrew_star]
      exact hcont_all F_G
    · have hcont_d2 : Continuous (fun μ : WassersteinSpace 2 ℝ ↦ dist μ diracZeroW2 ^ 2) :=
        (continuous_id.dist continuous_const).pow 2
      let F_mom : C(C_L, ℝ) :=
        ⟨fun μ : C_L ↦ dist μ.1 diracZeroW2 ^ 2, hcont_d2.comp continuous_subtype_val⟩
      have hm_nu : ∀ N,
          (∫⁻ μ : WassersteinSpace 2 ℝ, edist diracZeroW2 μ ^ (2 : ℝ≥0∞).toReal
            ∂((pushforwardClippedOuterLaw hL.le (outerOverlapLawNu N ν) :
              ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ))) =
          ENNReal.ofReal (expNu N F_mom) := fun N ↦ by
        have hint_d2 : Integrable (fun μ : WassersteinSpace 2 ℝ ↦ dist μ diracZeroW2 ^ 2)
            ((pushforwardClippedOuterLaw hL.le (outerOverlapLawNu N ν) :
              ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ)) := by
          simpa using WassersteinSpace.integrable_dist_rpow
            (pushforwardClippedOuterLaw hL.le (outerOverlapLawNu N ν)) diracZeroW2
        have h_int_eq :
            (∫ μ : WassersteinSpace 2 ℝ, dist μ diracZeroW2 ^ 2
              ∂((pushforwardClippedOuterLaw hL.le (outerOverlapLawNu N ν) :
                ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ))) =
            expNu N F_mom := by
          rw [pushforwardClippedOuterLaw_coe,
            integral_map (lipschitzWith_clipWasserstein hL.le).continuous.aemeasurable
              hcont_d2.aestronglyMeasurable]
          rfl
        rw [← h_int_eq,
          ofReal_integral_eq_lintegral_ofReal hint_d2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun μ ↦ ?_
        rw [ENNReal.toReal_ofNat, edist_comm, edist_dist,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]
      have hm_star :
          (∫⁻ μ : WassersteinSpace 2 ℝ, edist diracZeroW2 μ ^ (2 : ℝ≥0∞).toReal
            ∂((pushforwardClippedOuterLaw hL.le ζ_star :
              ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ))) =
          ENNReal.ofReal (expStar F_mom) := by
        have hint_d2 : Integrable (fun μ : WassersteinSpace 2 ℝ ↦ dist μ diracZeroW2 ^ 2)
            ((pushforwardClippedOuterLaw hL.le ζ_star :
              ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ)) := by
          simpa using WassersteinSpace.integrable_dist_rpow
            (pushforwardClippedOuterLaw hL.le ζ_star) diracZeroW2
        have h_int_eq :
            (∫ μ : WassersteinSpace 2 ℝ, dist μ diracZeroW2 ^ 2
              ∂((pushforwardClippedOuterLaw hL.le ζ_star :
                ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ))) =
            expStar F_mom := by
          rw [pushforwardClippedOuterLaw_coe,
            integral_map (lipschitzWith_clipWasserstein hL.le).continuous.aemeasurable
              hcont_d2.aestronglyMeasurable]
          rfl
        rw [← h_int_eq,
          ofReal_integral_eq_lintegral_ofReal hint_d2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun μ ↦ ?_
        rw [ENNReal.toReal_ofNat, edist_comm, edist_dist,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]
      simp_rw [hm_nu, hm_star]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hcont_all F_mom)
  have h_star_tail_lim : Tendsto
      (fun L : ℝ ↦ ∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
        ∂((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
          Measure (WassersteinSpace 2 ℝ)))
      atTop (𝓝 0) := by
    have hint_dom : Integrable (fun μ : WassersteinSpace 2 ℝ ↦ dist μ diracZeroW2 ^ 2)
        ((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
          Measure (WassersteinSpace 2 ℝ)) := by
      simpa using WassersteinSpace.integrable_dist_rpow ζ_star diracZeroW2
    have hpt_lim : ∀ μ : WassersteinSpace 2 ℝ,
        Tendsto (fun L : ℝ ↦ clippingErrorSq L μ) atTop (𝓝 0) := by
      intro μ
      have hint_x2 : Integrable (fun x : ℝ ↦ x ^ 2) ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
        simpa using WassersteinSpace.integrable_dist_rpow μ (0 : ℝ)
      have hpt_x : ∀ x : ℝ, Tendsto (fun L : ℝ ↦ (max (|x| - L) 0) ^ 2) atTop (𝓝 0) := fun x ↦ by
        have hev : ∀ᶠ L : ℝ in atTop, (max (|x| - L) 0) ^ 2 = 0 := by
          filter_upwards [eventually_ge_atTop |x|] with L hL
          rw [max_eq_right (by linarith), zero_pow two_ne_zero]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      have hdom := tendsto_integral_filter_of_dominated_convergence
        (f := fun _ : ℝ ↦ (0 : ℝ))
        (fun x : ℝ ↦ x ^ 2)
        (eventually_of_mem (Ici_mem_atTop (0 : ℝ)) fun L _ ↦
          (((continuous_abs.sub continuous_const).max continuous_const).pow 2).aestronglyMeasurable)
        (eventually_of_mem (Ici_mem_atTop (0 : ℝ)) fun L (hL : 0 ≤ L) ↦ ae_of_all _ fun x ↦ by
          dsimp only [Pi.pow_apply, Pi.sub_apply, id_eq]
          rw [Real.norm_of_nonneg (sq_nonneg (max (|x| - L) 0))]
          have h1 : 0 ≤ max (|x| - L) 0 := le_max_right _ _
          have h2 : max (|x| - L) 0 ≤ |x| := max_le (by linarith) (abs_nonneg x)
          calc (max (|x| - L) 0) ^ 2 ≤ |x| ^ 2 := sq_le_sq.mpr (by
                rw [abs_of_nonneg h1, abs_abs]; exact h2)
            _ = x ^ 2 := sq_abs x)
        hint_x2 (ae_of_all _ hpt_x)
      simpa [clippingErrorSq_def] using hdom
    have hdom_outer := tendsto_integral_filter_of_dominated_convergence
      (f := fun _ : WassersteinSpace 2 ℝ ↦ (0 : ℝ))
      (fun μ : WassersteinSpace 2 ℝ ↦ dist μ diracZeroW2 ^ 2)
      (eventually_of_mem (Ici_mem_atTop (0 : ℝ)) fun L (hL : 0 ≤ L) ↦
        (((lipschitzWith_clippingError hL).continuous.pow 2).congr fun μ ↦
          clippingError_sq L μ).aestronglyMeasurable)
      (eventually_of_mem (Ici_mem_atTop (0 : ℝ)) fun L (hL : 0 ≤ L) ↦ ae_of_all _ fun μ ↦ by
        rw [Real.norm_of_nonneg (clippingErrorSq_nonneg L μ)]
        have hle : clippingError L μ ≤ dist μ diracZeroW2 := by
          rw [← dist_self_clipWasserstein_eq hL]
          have h0_eq : clippingErrorSq L μ ≤ dist μ diracZeroW2 ^ 2 := by
            have hd0 : dist μ diracZeroW2 ^ 2 =
                ∫ x : ℝ, x ^ 2 ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
              have h0 : edist μ diracZeroW2 =
                  eLpNorm (fun y : ℝ ↦ edist (0 : ℝ) y) 2
                    ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
                rw [WassersteinSpace.edist_def, wassersteinEDist_comm measurable_edist,
                  diracZeroW2_coe, wassersteinEDist_dirac_left measurable_edist 2 (0 : ℝ) _]
              have hpow0 :
                  (edist μ diracZeroW2 ^ (2 : ℕ)).toReal = dist μ diracZeroW2 ^ 2 := by
                rw [ENNReal.toReal_pow, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
              rw [← hpow0, h0, ← ENNReal.rpow_natCast,
                show ((2 : ℕ) : ℝ) = (2 : ℝ≥0∞).toReal from rfl,
                eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
                  measurable_edist_right.aemeasurable]
              have hint2 : Integrable (fun y : ℝ ↦ y ^ 2)
                  ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
                simpa using WassersteinSpace.integrable_dist_rpow μ (0 : ℝ)
              rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
                hint2.aestronglyMeasurable]
              congr 1
              refine lintegral_congr fun y ↦ ?_
              rw [ENNReal.toReal_ofNat, edist_dist, Real.dist_eq, zero_sub, abs_neg,
                ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
                Real.rpow_two, sq_abs]
            rw [hd0, clippingErrorSq_def]
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
              (by simpa using WassersteinSpace.integrable_dist_rpow μ (0 : ℝ))
              (ae_of_all _ fun x ↦ ?_)
            have h1 : 0 ≤ max (|x| - L) 0 := le_max_right _ _
            have h2 : max (|x| - L) 0 ≤ |x| := max_le (by linarith) (abs_nonneg x)
            calc (max (|x| - L) 0) ^ 2 ≤ |x| ^ 2 := sq_le_sq.mpr (by
                  rw [abs_of_nonneg h1, abs_abs]; exact h2)
              _ = x ^ 2 := sq_abs x
          rw [dist_self_clipWasserstein_eq hL]
          calc clippingError L μ = Real.sqrt (clippingErrorSq L μ) := rfl
            _ ≤ Real.sqrt (dist μ diracZeroW2 ^ 2) := Real.sqrt_le_sqrt h0_eq
            _ = dist μ diracZeroW2 := Real.sqrt_sq dist_nonneg
        rw [← clippingError_sq]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (clippingError_nonneg L μ), abs_of_nonneg dist_nonneg]
          exact hle))
      hint_dom (ae_of_all _ hpt_lim)
    simpa using hdom_outer
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := (ε / (6 * (Real.exp (L_2b / 2) + 1))) ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos (div_pos hε (by positivity))
  rw [Metric.tendsto_atTop] at h_star_tail_lim
  obtain ⟨L₀, hL₀⟩ := h_star_tail_lim (δ / 2) (half_pos hδ_pos)
  let L : ℝ := max L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right L₀ 1)
  have hL_ge : L₀ ≤ L := le_max_left L₀ 1
  have htail_star_le :
      (∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
        ∂((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
          Measure (WassersteinSpace 2 ℝ))) ≤ δ / 2 := by
    have hspec := hL₀ L hL_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ clippingErrorSq_nonneg L _)]
      at hspec
    exact hspec.le
  have h_clip_nu := h_clipped_lim hL_pos
  rw [Metric.tendsto_atTop] at h_clip_nu h_input
  obtain ⟨N_clip, hN_clip⟩ := h_clip_nu (ε / 3) (by linarith)
  obtain ⟨N_in, hN_in⟩ := h_input (Real.sqrt (δ / 2)) (Real.sqrt_pos.mpr (half_pos hδ_pos))
  refine ⟨max (max N_clip N_in) 2, fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := le_of_max_le_right hN
  have hN_clip_ge : N_clip ≤ N := le_trans (le_max_left _ _) (le_of_max_le_left hN)
  have hN_in_ge : N_in ≤ N := le_trans (le_max_right _ _) (le_of_max_le_left hN)
  have hG_err_le :
      (∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
        ∂((outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
          Measure (WassersteinSpace 2 ℝ))) ≤
      2 * dist (outerOverlapLawGaussian N) ζ_star ^ 2 +
        2 * ∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
          ∂((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ)) := by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    let c₀ : ℝ := dist (outerOverlapLawGaussian N) ζ_star + 1
    have hc₀_pos : 0 < c₀ := by
      linarith [dist_nonneg (x := outerOverlapLawGaussian N) (y := ζ_star)]
    have h_eps : ∀ r > 0,
        (∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
          ∂((outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ))) ≤
        2 * (dist (outerOverlapLawGaussian N) ζ_star + r) ^ 2 +
          2 * ∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
            ∂((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
              Measure (WassersteinSpace 2 ℝ)) := by
      intro r hr
      have hlt_edist : wassersteinEDist 2
          ((outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ))
          ((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ)) <
          ENNReal.ofReal (dist (outerOverlapLawGaussian N) ζ_star + r) := by
        rw [← WassersteinSpace.edist_def, edist_dist]
        exact (ENNReal.ofReal_lt_ofReal_iff
          (by linarith [dist_nonneg (x := outerOverlapLawGaussian N) (y := ζ_star)])).mpr
          (by linarith)
      obtain ⟨π, hπ, hπc⟩ := wassersteinEDist_lt_iff.mp hlt_edist
      let : IsProbabilityMeasure π := hπ.isProbabilityMeasure
      have hint_err_g : Integrable (fun μ : WassersteinSpace 2 ℝ ↦ clippingErrorSq L μ)
          ((outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ)) := by
        have hd : Integrable (fun μ : WassersteinSpace 2 ℝ ↦ dist μ diracZeroW2 ^ 2)
            ((outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
              Measure (WassersteinSpace 2 ℝ)) := by
          simpa using WassersteinSpace.integrable_dist_rpow (outerOverlapLawGaussian N) diracZeroW2
        refine Integrable.mono' hd
          (((lipschitzWith_clippingError hL_pos.le).continuous.pow 2).congr fun μ ↦
            clippingError_sq L μ).aestronglyMeasurable
          (ae_of_all _ fun μ ↦ ?_)
        rw [Real.norm_of_nonneg (clippingErrorSq_nonneg L μ)]
        have hle : clippingError L μ ≤ dist μ diracZeroW2 := by
          rw [← dist_self_clipWasserstein_eq hL_pos.le]
          have h0_eq : clippingErrorSq L μ ≤ dist μ diracZeroW2 ^ 2 := by
            have hd0 : dist μ diracZeroW2 ^ 2 =
                ∫ x : ℝ, x ^ 2 ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
              have h0 : edist μ diracZeroW2 =
                  eLpNorm (fun y : ℝ ↦ edist (0 : ℝ) y) 2
                    ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
                rw [WassersteinSpace.edist_def, wassersteinEDist_comm measurable_edist,
                  diracZeroW2_coe, wassersteinEDist_dirac_left measurable_edist 2 (0 : ℝ) _]
              have hpow0 : (edist μ diracZeroW2 ^ (2 : ℕ)).toReal = dist μ diracZeroW2 ^ 2 := by
                rw [ENNReal.toReal_pow, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
              rw [← hpow0, h0, ← ENNReal.rpow_natCast,
                show ((2 : ℕ) : ℝ) = (2 : ℝ≥0∞).toReal from rfl,
                eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
                  measurable_edist_right.aemeasurable]
              have hint2 : Integrable (fun y : ℝ ↦ y ^ 2)
                  ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
                simpa using WassersteinSpace.integrable_dist_rpow μ (0 : ℝ)
              rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
                hint2.aestronglyMeasurable]
              congr 1
              refine lintegral_congr fun y ↦ ?_
              rw [ENNReal.toReal_ofNat, edist_dist, Real.dist_eq, zero_sub, abs_neg,
                ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
            rw [hd0, clippingErrorSq_def]
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
              (by simpa using WassersteinSpace.integrable_dist_rpow μ (0 : ℝ))
              (ae_of_all _ fun x ↦ ?_)
            have h1 : 0 ≤ max (|x| - L) 0 := le_max_right _ _
            have h2 : max (|x| - L) 0 ≤ |x| := max_le (by linarith) (abs_nonneg x)
            calc (max (|x| - L) 0) ^ 2 ≤ |x| ^ 2 := sq_le_sq.mpr (by
                  rw [abs_of_nonneg h1, abs_abs]; exact h2)
              _ = x ^ 2 := sq_abs x
          rw [dist_self_clipWasserstein_eq hL_pos.le]
          calc clippingError L μ = Real.sqrt (clippingErrorSq L μ) := rfl
            _ ≤ Real.sqrt (dist μ diracZeroW2 ^ 2) := Real.sqrt_le_sqrt h0_eq
            _ = dist μ diracZeroW2 := Real.sqrt_sq dist_nonneg
        rw [← clippingError_sq]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (clippingError_nonneg L μ), abs_of_nonneg dist_nonneg]
          exact hle)
      have hint_err_star : Integrable (fun μ : WassersteinSpace 2 ℝ ↦ clippingErrorSq L μ)
          ((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ)) := by
        have hd : Integrable (fun μ : WassersteinSpace 2 ℝ ↦ dist μ diracZeroW2 ^ 2)
            ((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
              Measure (WassersteinSpace 2 ℝ)) := by
          simpa using WassersteinSpace.integrable_dist_rpow ζ_star diracZeroW2
        refine Integrable.mono' hd
          (((lipschitzWith_clippingError hL_pos.le).continuous.pow 2).congr fun μ ↦
            clippingError_sq L μ).aestronglyMeasurable
          (ae_of_all _ fun μ ↦ ?_)
        rw [Real.norm_of_nonneg (clippingErrorSq_nonneg L μ)]
        have hle : clippingError L μ ≤ dist μ diracZeroW2 := by
          rw [← dist_self_clipWasserstein_eq hL_pos.le]
          have h0_eq : clippingErrorSq L μ ≤ dist μ diracZeroW2 ^ 2 := by
            have hd0 : dist μ diracZeroW2 ^ 2 =
                ∫ x : ℝ, x ^ 2 ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
              have h0 : edist μ diracZeroW2 =
                  eLpNorm (fun y : ℝ ↦ edist (0 : ℝ) y) 2
                    ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
                rw [WassersteinSpace.edist_def, wassersteinEDist_comm measurable_edist,
                  diracZeroW2_coe, wassersteinEDist_dirac_left measurable_edist 2 (0 : ℝ) _]
              have hpow0 : (edist μ diracZeroW2 ^ (2 : ℕ)).toReal = dist μ diracZeroW2 ^ 2 := by
                rw [ENNReal.toReal_pow, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
              rw [← hpow0, h0, ← ENNReal.rpow_natCast,
                show ((2 : ℕ) : ℝ) = (2 : ℝ≥0∞).toReal from rfl,
                eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
                  measurable_edist_right.aemeasurable]
              have hint2 : Integrable (fun y : ℝ ↦ y ^ 2)
                  ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
                simpa using WassersteinSpace.integrable_dist_rpow μ (0 : ℝ)
              rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
                hint2.aestronglyMeasurable]
              congr 1
              refine lintegral_congr fun y ↦ ?_
              rw [ENNReal.toReal_ofNat, edist_dist, Real.dist_eq, zero_sub, abs_neg,
                ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
            rw [hd0, clippingErrorSq_def]
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
              (by simpa using WassersteinSpace.integrable_dist_rpow μ (0 : ℝ))
              (ae_of_all _ fun x ↦ ?_)
            have h1 : 0 ≤ max (|x| - L) 0 := le_max_right _ _
            have h2 : max (|x| - L) 0 ≤ |x| := max_le (by linarith) (abs_nonneg x)
            calc (max (|x| - L) 0) ^ 2 ≤ |x| ^ 2 := sq_le_sq.mpr (by
                  rw [abs_of_nonneg h1, abs_abs]; exact h2)
              _ = x ^ 2 := sq_abs x
          rw [dist_self_clipWasserstein_eq hL_pos.le]
          calc clippingError L μ = Real.sqrt (clippingErrorSq L μ) := rfl
            _ ≤ Real.sqrt (dist μ diracZeroW2 ^ 2) := Real.sqrt_le_sqrt h0_eq
            _ = dist μ diracZeroW2 := Real.sqrt_sq dist_nonneg
        rw [← clippingError_sq]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (clippingError_nonneg L μ), abs_of_nonneg dist_nonneg]
          exact hle)
      have hpow := ENNReal.rpow_lt_rpow hπc (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      rw [eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
        measurable_edist.aemeasurable, ENNReal.toReal_ofNat] at hpow
      have hnn : 0 ≤ dist (outerOverlapLawGaussian N) ζ_star + r :=
        add_nonneg dist_nonneg hr.le
      have hrhs_eq :
          (ENNReal.ofReal (dist (outerOverlapLawGaussian N) ζ_star + r)) ^ (2 : ℝ) =
          ENNReal.ofReal ((dist (outerOverlapLawGaussian N) ζ_star + r) ^ 2) := by
        simpa using (ENNReal.ofReal_pow hnn 2).symm
      rw [hrhs_eq] at hpow
      have hint_pi_d2 : Integrable
          (fun z : WassersteinSpace 2 ℝ × WassersteinSpace 2 ℝ ↦ dist z.1 z.2 ^ 2) π := by
        refine ⟨(continuous_dist.pow 2).aestronglyMeasurable, ?_⟩
        have hlint_eq :
            (∫⁻ z : WassersteinSpace 2 ℝ × WassersteinSpace 2 ℝ,
              ‖dist z.1 z.2 ^ 2‖ₑ ∂π) =
            ∫⁻ z : WassersteinSpace 2 ℝ × WassersteinSpace 2 ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂π := by
          refine lintegral_congr fun z ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), edist_dist,
            ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]
        rw [HasFiniteIntegral, hlint_eq]
        exact lt_trans hpow ENNReal.ofReal_lt_top
      have hd2_le : (∫ z : WassersteinSpace 2 ℝ × WassersteinSpace 2 ℝ, dist z.1 z.2 ^ 2 ∂π) ≤
          (dist (outerOverlapLawGaussian N) ζ_star + r) ^ 2 := by
        have hlint_eq2 :
            (∫⁻ z : WassersteinSpace 2 ℝ × WassersteinSpace 2 ℝ,
              ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂π) =
            ∫⁻ z : WassersteinSpace 2 ℝ × WassersteinSpace 2 ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂π := by
          refine lintegral_congr fun z ↦ ?_
          rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]
        have hlint_le :
            (∫⁻ z : WassersteinSpace 2 ℝ × WassersteinSpace 2 ℝ,
              ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂π) ≤
            ENNReal.ofReal ((dist (outerOverlapLawGaussian N) ζ_star + r) ^ 2) := by
          rw [hlint_eq2]
          exact hpow.le
        rw [← ofReal_integral_eq_lintegral_ofReal hint_pi_d2
          (ae_of_all _ fun _ ↦ sq_nonneg _)] at hlint_le
        exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hlint_le
      have hfst : π.map Prod.fst =
          ((outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ)) := hπ.fst_eq
      have hsnd : π.map Prod.snd =
          ((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ)) := hπ.snd_eq
      have hint_z1 : Integrable
          (fun z : WassersteinSpace 2 ℝ × WassersteinSpace 2 ℝ ↦ clippingErrorSq L z.1) π := by
        have h1 : Integrable (fun μ : WassersteinSpace 2 ℝ ↦ clippingErrorSq L μ)
            (π.map Prod.fst) := by
          rw [hfst]
          exact hint_err_g
        exact h1.comp_measurable measurable_fst
      have hint_z2 : Integrable
          (fun z : WassersteinSpace 2 ℝ × WassersteinSpace 2 ℝ ↦ clippingErrorSq L z.2) π := by
        have h2 : Integrable (fun μ : WassersteinSpace 2 ℝ ↦ clippingErrorSq L μ)
            (π.map Prod.snd) := by
          rw [hsnd]
          exact hint_err_star
        exact h2.comp_measurable measurable_snd
      calc (∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
              ∂((outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
                Measure (WassersteinSpace 2 ℝ)))
          = ∫ z : WassersteinSpace 2 ℝ × WassersteinSpace 2 ℝ, clippingErrorSq L z.1 ∂π := by
            rw [← hfst,
              integral_map measurable_fst.aemeasurable
                (((lipschitzWith_clippingError hL_pos.le).continuous.pow 2).congr fun μ ↦
                  clippingError_sq L μ).aestronglyMeasurable]
        _ ≤ ∫ z : WassersteinSpace 2 ℝ × WassersteinSpace 2 ℝ,
              (2 * dist z.1 z.2 ^ 2 + 2 * clippingErrorSq L z.2) ∂π := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ clippingErrorSq_nonneg L _)
              ((hint_pi_d2.const_mul 2).add (hint_z2.const_mul 2)) (ae_of_all _ fun z ↦ ?_)
            have hlip : clippingError L z.1 ≤ dist z.1 z.2 + clippingError L z.2 := by
              have hdist := (lipschitzWith_clippingError hL_pos.le).dist_le_mul z.1 z.2
              rw [NNReal.coe_one, one_mul, Real.dist_eq] at hdist
              linarith [(abs_le.mp hdist).2]
            have hsq_ineq : clippingError L z.1 ^ 2 ≤
                2 * dist z.1 z.2 ^ 2 + 2 * clippingError L z.2 ^ 2 := by
              nlinarith [sq_nonneg (dist z.1 z.2 - clippingError L z.2),
                clippingError_nonneg L z.1, dist_nonneg (x := z.1) (y := z.2),
                clippingError_nonneg L z.2]
            simpa only [clippingError_sq] using hsq_ineq
        _ = 2 * (∫ z, dist z.1 z.2 ^ 2 ∂π) +
              2 * (∫ z, clippingErrorSq L z.2 ∂π) := by
            rw [integral_add (hint_pi_d2.const_mul 2) (hint_z2.const_mul 2),
              integral_const_mul, integral_const_mul]
        _ ≤ 2 * (dist (outerOverlapLawGaussian N) ζ_star + r) ^ 2 +
              2 * (∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
                ∂((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
                  Measure (WassersteinSpace 2 ℝ))) := by
            rw [← hsnd,
              integral_map measurable_snd.aemeasurable
                (((lipschitzWith_clippingError hL_pos.le).continuous.pow 2).congr fun μ ↦
                  clippingError_sq L μ).aestronglyMeasurable]
            gcongr
    have hcont_r : Continuous (fun r : ℝ ↦
        2 * (dist (outerOverlapLawGaussian N) ζ_star + r) ^ 2 +
          2 * ∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
            ∂((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
              Measure (WassersteinSpace 2 ℝ))) := by fun_prop
    have hlim0 := hcont_r.tendsto 0
    simp only [add_zero] at hlim0
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
          ∂((outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ))) ≤
        2 * (dist (outerOverlapLawGaussian N) ζ_star + r) ^ 2 +
          2 * ∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
            ∂((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
              Measure (WassersteinSpace 2 ℝ)) :=
      eventually_of_mem self_mem_nhdsWithin fun r hr ↦ h_eps r hr
    exact (ge_of_tendsto (hlim0.mono_left nhdsWithin_le_nhds) hev).trans hc.le
  have hnu_err_sq :
      dist (outerOverlapLawNu N ν)
        (pushforwardClippedOuterLaw hL_pos.le (outerOverlapLawNu N ν)) ^ 2 ≤
      Real.exp L_2b * (2 * δ) := by
    have h_int_nu :
        (∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
          ∂((outerOverlapLawNu N ν : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ))) =
        ∫ J : Coupling N, replicaExpect N 2 J (fun σ ↦
          (max (|(N : ℝ) ^ (1 / 3 : ℝ) * pSpinOverlap (σ 0) (σ 1)| - L) 0) ^ 2)
          ∂((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)) := by
      rw [outerOverlapLawNu_coe,
        integral_map (continuous_quenchedOverlapLaw N).aemeasurable
          (((lipschitzWith_clippingError hL_pos.le).continuous.pow 2).congr fun μ ↦
            clippingError_sq L μ).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun J ↦ ?_)
      dsimp only
      rw [clippingErrorSq_def, quenchedOverlapLaw_def, integral_quenchedOverlapMeasure]
    have h_int_g :
        (∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
          ∂((outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ))) =
        ∫ J : Coupling N, replicaExpect N 2 J (fun σ ↦
          (max (|(N : ℝ) ^ (1 / 3 : ℝ) * pSpinOverlap (σ 0) (σ 1)| - L) 0) ^ 2)
          ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)) := by
      have hG_coe :
          ((outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ)) =
          ((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)).map
            (quenchedOverlapLaw N) :=
        outerOverlapLawNu_coe N ⟨gaussianReal 0 1, inferInstance⟩
      rw [hG_coe, integral_map (continuous_quenchedOverlapLaw N).measurable.aemeasurable
          (((lipschitzWith_clippingError hL_pos.le).continuous.pow 2).congr fun μ ↦
            clippingError_sq L μ).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun J ↦ ?_)
      dsimp only
      rw [clippingErrorSq_def, quenchedOverlapLaw_def, integral_quenchedOverlapMeasure]
    have hpos_app := (hpos_2b hN2 hν
      (A := fun σ ↦ (max (|(N : ℝ) ^ (1 / 3 : ℝ) * pSpinOverlap (σ 0) (σ 1)| - L) 0) ^ 2)
      (fun _ ↦ sq_nonneg _)).2
    rw [← h_int_nu, ← h_int_g] at hpos_app
    have hd_in : dist (outerOverlapLawGaussian N) ζ_star < Real.sqrt (δ / 2) := hN_in N hN_in_ge
    have hd_in_sq : dist (outerOverlapLawGaussian N) ζ_star ^ 2 ≤ δ / 2 := by
      calc dist (outerOverlapLawGaussian N) ζ_star ^ 2
          ≤ Real.sqrt (δ / 2) ^ 2 :=
            pow_le_pow_left₀ dist_nonneg hd_in.le 2
        _ = δ / 2 := Real.sq_sqrt (by positivity)
    calc dist (outerOverlapLawNu N ν)
            (pushforwardClippedOuterLaw hL_pos.le (outerOverlapLawNu N ν)) ^ 2
        ≤ ∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
            ∂((outerOverlapLawNu N ν : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
              Measure (WassersteinSpace 2 ℝ)) :=
          dist_self_pushforwardClippedOuterLaw_sq_le hL_pos.le _
      _ ≤ Real.exp L_2b *
            ∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
              ∂((outerOverlapLawGaussian N : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
                Measure (WassersteinSpace 2 ℝ)) := hpos_app
      _ ≤ Real.exp L_2b *
            (2 * dist (outerOverlapLawGaussian N) ζ_star ^ 2 +
              2 * ∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
                ∂((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
                  Measure (WassersteinSpace 2 ℝ))) :=
          mul_le_mul_of_nonneg_left hG_err_le (Real.exp_nonneg _)
      _ ≤ Real.exp L_2b * (2 * (δ / 2) + 2 * (δ / 2)) := by
          gcongr
      _ = Real.exp L_2b * (2 * δ) := by ring
  have h1_dist :
      dist (outerOverlapLawNu N ν)
        (pushforwardClippedOuterLaw hL_pos.le (outerOverlapLawNu N ν)) ≤ ε / 3 := by
    have hsq_le : Real.exp L_2b * (2 * δ) ≤ (ε / 3) ^ 2 := by
      dsimp only [δ]
      have hexp_eq : Real.exp L_2b = (Real.exp (L_2b / 2)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        ring_nf
      rw [hexp_eq]
      have hpos_den : 0 < Real.exp (L_2b / 2) + 1 := by positivity
      calc (Real.exp (L_2b / 2)) ^ 2 * (2 * (ε / (6 * (Real.exp (L_2b / 2) + 1))) ^ 2)
          ≤ (2 * (Real.exp (L_2b / 2) + 1)) ^ 2 *
              (ε / (6 * (Real.exp (L_2b / 2) + 1))) ^ 2 := by
            have hexp1 : 1 ≤ Real.exp (L_2b / 2) := Real.one_le_exp (by linarith)
            have h1 : 2 * (Real.exp (L_2b / 2)) ^ 2 ≤ (2 * (Real.exp (L_2b / 2) + 1)) ^ 2 := by
              nlinarith [sq_nonneg (Real.exp (L_2b / 2))]
            nlinarith [sq_nonneg (ε / (6 * (Real.exp (L_2b / 2) + 1)))]
        _ = (ε / 3) ^ 2 := by
            field_simp [hpos_den.ne']
            norm_num
    calc dist (outerOverlapLawNu N ν)
            (pushforwardClippedOuterLaw hL_pos.le (outerOverlapLawNu N ν))
        = Real.sqrt (dist (outerOverlapLawNu N ν)
            (pushforwardClippedOuterLaw hL_pos.le (outerOverlapLawNu N ν)) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt ((ε / 3) ^ 2) := Real.sqrt_le_sqrt (hnu_err_sq.trans hsq_le)
      _ = ε / 3 := Real.sqrt_sq (by linarith)
  have h2_dist :
      dist (pushforwardClippedOuterLaw hL_pos.le (outerOverlapLawNu N ν))
        (pushforwardClippedOuterLaw hL_pos.le ζ_star) < ε / 3 := hN_clip N hN_clip_ge
  have h3_dist :
      dist (pushforwardClippedOuterLaw hL_pos.le ζ_star) ζ_star ≤ ε / 3 := by
    have hsq_le :
        dist (pushforwardClippedOuterLaw hL_pos.le ζ_star) ζ_star ^ 2 ≤ (ε / 3) ^ 2 := by
      rw [dist_comm]
      calc dist ζ_star (pushforwardClippedOuterLaw hL_pos.le ζ_star) ^ 2
          ≤ ∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
              ∂((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
                Measure (WassersteinSpace 2 ℝ)) :=
            dist_self_pushforwardClippedOuterLaw_sq_le hL_pos.le ζ_star
        _ ≤ δ / 2 := htail_star_le
        _ ≤ (ε / 3) ^ 2 := by
            dsimp only [δ]
            have hden : 1 ≤ Real.exp (L_2b / 2) + 1 := by
              linarith [Real.exp_pos (L_2b / 2)]
            have hdiv_le : ε / (6 * (Real.exp (L_2b / 2) + 1)) ≤ ε / 3 :=
              div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
            have hsq1 : (ε / (6 * (Real.exp (L_2b / 2) + 1))) ^ 2 ≤ (ε / 3) ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
                exact hdiv_le)
            linarith [sq_nonneg (ε / (6 * (Real.exp (L_2b / 2) + 1)))]
    calc dist (pushforwardClippedOuterLaw hL_pos.le ζ_star) ζ_star
        = Real.sqrt (dist (pushforwardClippedOuterLaw hL_pos.le ζ_star) ζ_star ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt ((ε / 3) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = ε / 3 := Real.sqrt_sq (by linarith)
  calc dist (outerOverlapLawNu N ν) ζ_star
      ≤ dist (outerOverlapLawNu N ν)
          (pushforwardClippedOuterLaw hL_pos.le (outerOverlapLawNu N ν)) +
        dist (pushforwardClippedOuterLaw hL_pos.le (outerOverlapLawNu N ν))
          (pushforwardClippedOuterLaw hL_pos.le ζ_star) +
        dist (pushforwardClippedOuterLaw hL_pos.le ζ_star) ζ_star :=
        (dist_triangle _ _ _).trans (add_le_add (dist_triangle _ _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end Papers.arxiv_2609_14273
