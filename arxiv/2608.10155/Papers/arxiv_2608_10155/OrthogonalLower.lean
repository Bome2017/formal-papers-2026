module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Abhinav Chakraborty, Edward
   Kennedy, Larry Wasserman, Sivaraman Balakrishnan, "Optimal Inference with Black-box
   Predictions", arXiv:2608.10155, https://arxiv.org/abs/2608.10155. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10155.PredOrthSVD

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Pointwise Adaptive Lower Bounds for Orthogonal Predictions (`arXiv:2608.10155`, Appendix D.2)

This module formalizes the Ingster–Suslina mixture-prior lower bounds for adapting to $m$ pairwise
orthogonal predictions in the $d$-dimensional Gaussian sequence model from Appendix D.2 (Lemmas D.1
and D.2) of `arXiv:2608.10155`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10155.lemma_alt_point_lb_union_multiple_orthogonal_gaussian_seq_l2_testing`:
  Lemma D.1, using
  a uniform-sphere prior on $\mathrm{span}(\hat{U})$ under loose invariance.
* `Papers.arxiv_2608_10155.lemma_point_lb_union_multiple_orthogonal_gaussian_seq_l2_testing`:
  Lemma D.2, using a
  sparse uniform $\lceil \sqrt{m} \rceil$-subset prior and hypergeometric-binomial convex ordering.

## Source correspondence

* `guess.tex` (`arXiv:2608.10155`):
  - `\label{lemma:alt_point_lb_union_multiple_orthogonal_gaussian_seq_l2_testing}`
    (`guess.tex:1158-1206`)
  - `\label{lemma:point_lb_union_multiple_orthogonal_gaussian_seq_l2_testing}`
    (`guess.tex:1217-1274`)

## Formalization Notes

None in this module; see `Papers/arxiv_2608_10155/Orthogonal.lean` and
`README.md#formalization-notes` for the disjoint-regime note on Lemma 4.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_10155

open MeasureTheory ProbabilityTheory Metric Submodule InformationTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Shared Mixture-Prior Infrastructure -/

private lemma isProb_of_mem_adaptiveAlt {d m n : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {εCurve : (Fin m → ℝ≥0) → ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : P ∈ adaptiveAltMeasures n θHat εCurve) :
    IsProbabilityMeasure P := by
  rw [adaptiveAltMeasures_def] at hP; rcases hP with ⟨_, _, rfl⟩; infer_instance

private lemma minimaxTestingRisk_gt_of_zero_mem_adaptiveParamSet {d m n : ℕ} (hn : 0 < n)
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {εTilde : (Fin m → ℝ≥0) → ℝ}
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α + β < 1)
    (hZero : (0 : EuclideanSpace ℝ (Fin d)) ∈ adaptiveParamSet θHat εTilde) :
    β < minimaxTestingRisk α {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εTilde) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := Measure.dirac 0
  have hZeroMeas : gaussianSeqMeasure d n 0 ∈ adaptiveAltMeasures n θHat εTilde := by
    rw [adaptiveAltMeasures_def]; exact ⟨0, hZero, rfl⟩
  have hSupp : ∀ᵐ θ ∂μ, gaussianSeqMeasure d n θ ∈ adaptiveAltMeasures n θHat εTilde := by
    have hSub : {θ | gaussianSeqMeasure d n θ ∉ adaptiveAltMeasures n θHat εTilde} ⊆
        ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ := by
      rintro θ hθ (rfl : θ = 0); exact hθ hZeroMeas
    rw [ae_iff]
    refine le_antisymm ((measure_mono hSub).trans ?_) zero_le
    rw [Measure.dirac_apply' 0 (measurableSet_singleton 0).compl]; simp
  have hId := one_add_chiSqDiv_bind_gaussianSeqMeasure hn μ
  have hProd : μ.prod μ = Measure.dirac ((0 : EuclideanSpace ℝ (Fin d)), 0) :=
    Measure.dirac_prod_dirac
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * ⟪p.1, p.2⟫))
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun p :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.exp ((n : ℝ) * ⟪p.1, p.2⟫)).measurable
  have hRhs : ∫⁻ p, g p ∂(μ.prod μ) = 1 := by rw [hProd, lintegral_dirac' _ hg_meas]; simp [g]
  change 1 + chiSqDiv _ _ = ∫⁻ p, g p ∂(μ.prod μ) at hId
  rw [hRhs] at hId
  have hChi0 : chiSqDiv (μ.bind (gaussianSeqMeasure d n)) (nullSeqMeasure d n) = 0 :=
    (ENNReal.add_left_inj ENNReal.one_ne_top).mp (by rw [add_comm, zero_add]; exact hId)
  refine minimaxTestingRisk_gt_of_chiSqDiv_bind_le (fun _ hP ↦ isProb_of_mem_adaptiveAlt hP)
    (measurable_gaussianSeqMeasure d hn) (isProbabilityMeasure_gaussianSeqMeasure d n)
    μ hSupp hα hαβ ?_
  rw [hChi0]; exact zero_le

private lemma ennr_nat_lt_mul_inf_imp {C γ ε : ℝ} {d m n : ℕ}
    (hC : 0 < C) (hγ : 0 ≤ γ) (hε : 0 < ε)
    (hlt : (n : ℝ≥0∞) < ENNReal.ofReal C *
      ((ENNReal.ofReal (Real.sqrt (m : ℝ)) / ENNReal.ofReal (γ ^ 2)) ⊓
        (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)))) :
    (n : ℝ) * γ ^ 2 ≤ C * Real.sqrt (m : ℝ) ∧ (n : ℝ) * ε ^ 2 ≤ C * Real.sqrt (d : ℝ) := by
  have hStep : ∀ {A B : ℝ}, 0 ≤ A → 0 < B →
      (n : ℝ≥0∞) ≤ ENNReal.ofReal C * (ENNReal.ofReal A / ENNReal.ofReal B) →
      (n : ℝ) * B ≤ C * A := by
    intro A B hA hB hLe
    rw [← ENNReal.ofReal_div_of_pos hB, ← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_natCast n] at hLe
    have hReal : (n : ℝ) ≤ C * (A / B) :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (div_nonneg hA hB.le))).mp hLe
    have hMul := mul_le_mul_of_nonneg_right hReal hB.le
    rwa [mul_assoc, div_mul_cancel₀ _ hB.ne'] at hMul
  refine ⟨?_, hStep (Real.sqrt_nonneg _) (sq_pos_of_pos hε)
    (hlt.le.trans (mul_le_mul_of_nonneg_left inf_le_right zero_le))⟩
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]; positivity
  · exact hStep (Real.sqrt_nonneg _) (sq_pos_of_pos hγ_pos)
      (hlt.le.trans (mul_le_mul_of_nonneg_left inf_le_left zero_le))

private lemma orth_inner_sum_smul {d m : ℕ} {u : Fin m → EuclideanSpace ℝ (Fin d)}
    (hON : Orthonormal ℝ u) (c₁ c₂ : Fin m → ℝ) :
    ⟪∑ i : Fin m, c₁ i • u i, ∑ j : Fin m, c₂ j • u j⟫ = ∑ i : Fin m, c₁ i * c₂ i := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      hON.1 i, one_pow, mul_one]
  · intro j _ hij; rw [inner_smul_left, inner_smul_right, hON.2 hij.symm, mul_zero, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private def matchingAcc {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε γ : ℝ) (y : Fin m → ℝ) (i : Fin m) : ℝ≥0 :=
  Real.toNNReal (Real.sqrt (ε ^ 2 + predNorm θHat i ^ 2 - 2 * predNorm θHat i * γ * y i))

private lemma matchingAcc_coordLowerBound {d m : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} (hNz : IsNonzeroPredictions θHat)
    {ε γ : ℝ} (hγ0 : 0 ≤ γ) (hγε : γ ≤ ε) {y : Fin m → ℝ} (hy : ∀ i, y i ≤ 1) (i : Fin m) :
    coordLowerBound θHat ε (matchingAcc θHat ε γ y) i = γ * y i := by
  set h := predNorm θHat i
  have hh_pos : 0 < h := by
    dsimp [h]; rw [predNorm_apply]; exact norm_pos_iff.mpr (isNonzeroPredictions_iff.mp hNz i)
  have hRadNonneg : 0 ≤ ε ^ 2 + h ^ 2 - 2 * h * γ * y i := by
    have h1 : 2 * h * γ * y i ≤ 2 * h * γ * 1 :=
      mul_le_mul_of_nonneg_left (hy i) (by positivity)
    have h2 : 2 * h * γ ≤ 2 * h * ε := mul_le_mul_of_nonneg_left hγε (by positivity)
    nlinarith [sq_nonneg (ε - h)]
  have hSqEq : ((matchingAcc θHat ε γ y i : ℝ)) ^ 2 = ε ^ 2 + h ^ 2 - 2 * h * γ * y i := by
    unfold matchingAcc; rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt hRadNonneg]
  rw [coordLowerBound_def]
  change (ε ^ 2 + h ^ 2 - ((matchingAcc θHat ε γ y i : ℝ)) ^ 2) / (2 * h) = γ * y i
  rw [hSqEq]; field_simp [hh_pos.ne']; ring

private lemma matchingEmbedding_mem_altParamSet {d m : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    (hNz : IsNonzeroPredictions θHat) (hOrth : AreOrthogonalPredictions θHat)
    {ε γ : ℝ} (hγ0 : 0 ≤ γ) (hγε : γ ≤ ε) (hε : 0 ≤ ε)
    {y : Fin m → ℝ} (hy_le : ∀ i, y i ≤ 1) (hy_sq : ∑ i : Fin m, y i ^ 2 = 1)
    (z : Metric.sphere (0 : (predSpan θHat)ᗮ) 1) :
    (∑ i : Fin m, (γ * y i) • predDir θHat i) +
      Real.sqrt (ε ^ 2 - γ ^ 2) • ((z.1 : (predSpan θHat)ᗮ) : EuclideanSpace ℝ (Fin d)) ∈
      altParamSet θHat ε (matchingAcc θHat ε γ y) := by
  have hON := orthonormal_predDir hNz hOrth
  set w : EuclideanSpace ℝ (Fin d) := ∑ i : Fin m, (γ * y i) • predDir θHat i
  set u : EuclideanSpace ℝ (Fin d) :=
    Real.sqrt (ε ^ 2 - γ ^ 2) • ((z.1 : (predSpan θHat)ᗮ) : EuclideanSpace ℝ (Fin d))
  have hw_span : w ∈ predSpan θHat :=
    (predSpan θHat).sum_mem fun i _ ↦ (predSpan θHat).smul_mem _ (predDir_mem_predSpan θHat i)
  have hu_orth : u ∈ (predSpan θHat)ᗮ := (predSpan θHat)ᗮ.smul_mem _ z.1.2
  have hOrthWU : ⟪w, u⟫ = 0 := by
    rw [real_inner_comm u w]
    exact (Submodule.mem_orthogonal' (predSpan θHat) u).mp hu_orth w hw_span
  have hw_normSq : ‖w‖ ^ 2 = γ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, orth_inner_sum_smul hON]
    calc
      ∑ i : Fin m, (γ * y i) * (γ * y i) = γ ^ 2 * ∑ i : Fin m, y i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = γ ^ 2 := by rw [hy_sq, mul_one]
  have hz_norm : ‖((z.1 : (predSpan θHat)ᗮ) : EuclideanSpace ℝ (Fin d))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp z.2
  have hDiffNonneg : 0 ≤ ε ^ 2 - γ ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hγε)
  have hu_normSq : ‖u‖ ^ 2 = ε ^ 2 - γ ^ 2 := by
    dsimp [u]; rw [norm_smul, Real.norm_eq_abs, hz_norm, mul_one, sq_abs, Real.sq_sqrt hDiffNonneg]
  have hNormθ : ‖w + u‖ = ε := by
    have hSq : ‖w + u‖ ^ 2 = ε ^ 2 := by
      rw [norm_add_sq_real, hOrthWU, mul_zero, add_zero, hw_normSq, hu_normSq, add_sub_cancel]
    have h := congrArg Real.sqrt hSq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε] at h
  refine mem_altParamSet_iff.mpr ⟨hNormθ.ge, (mem_predBall_iff_inner_ge_of_norm_eq hNz hNormθ).mpr
    fun i ↦ ?_⟩
  rw [matchingAcc_coordLowerBound hNz hγ0 hγε hy_le i, inner_add_left,
    inner_predDir_of_mem_orthogonal hu_orth i, add_zero]
  have hIn : ⟪w, predDir θHat i⟫ = γ * y i := by
    dsimp [w]; rw [sum_inner, Finset.sum_eq_single i]
    · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hON.1 i, one_pow,
        mul_one]
    · intro j _ hij; rw [inner_smul_left, RCLike.conj_to_real, hON.2 hij, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact hIn.ge

private lemma minimaxTestingRisk_gt_of_orth_product_prior {d m n : ℕ}
    (hm : 0 < m) (hdm : 2 * m ≤ d) (hn : 0 < n)
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    (hNz : IsNonzeroPredictions θHat) (hOrth : AreOrthogonalPredictions θHat)
    {εTilde : (Fin m → ℝ≥0) → ℝ}
    {α β γ ε B₁ : ℝ} (hα : 0 ≤ α) (hαβ : α + β < 1) (hγ0 : 0 ≤ γ) (hγε : γ ≤ ε)
    {Ω : Type*} [MeasurableSpace Ω] (σ₁ : Measure Ω) [IsProbabilityMeasure σ₁]
    (a : Ω → Fin m → ℝ) (ha_meas : ∀ i, Measurable (fun ω ↦ a ω i))
    (hAE : ∀ᵐ ω ∂σ₁, ∀ z : Metric.sphere (0 : (predSpan θHat)ᗮ) 1,
      (∑ i : Fin m, a ω i • predDir θHat i) +
        Real.sqrt (ε ^ 2 - γ ^ 2) • ((z.1 : (predSpan θHat)ᗮ) : EuclideanSpace ℝ (Fin d)) ∈
        adaptiveParamSet θHat εTilde)
    (hMGF₁ : ∫⁻ ω', (∫⁻ ω, ENNReal.ofReal
        (Real.exp ((n : ℝ) * ∑ i : Fin m, a ω i * a ω' i)) ∂σ₁) ∂σ₁ ≤
      ENNReal.ofReal (Real.exp B₁))
    (hSumBound : B₁ + 4 * (n : ℝ) ^ 2 * ε ^ 4 / (d : ℝ) ≤
      Real.log (1 + fuzzyHypothesesConst α β)) :
    β < minimaxTestingRisk α {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εTilde) := by
  have hd_pos : 0 < d := by omega
  have hON := orthonormal_predDir hNz hOrth
  set E₂ := (predSpan θHat)ᗮ
  set k₂ : ℕ := Module.finrank ℝ E₂
  have hk₂_eq : k₂ = d - m := by
    dsimp [k₂, E₂]; rw [finrank_predSpan_orth_eq, finrank_predSpan_eq_of_orthogonal hNz hOrth]
  have hk₂_pos : 0 < k₂ := by omega
  have : Nontrivial E₂ := Module.nontrivial_of_finrank_pos hk₂_pos
  set S₂ := Metric.sphere (0 : E₂) 1
  set σ₂ : Measure S₂ := TauCeti.Probability.uniformSphereMeasure E₂
  have : IsProbabilityMeasure σ₂ := inferInstance
  set ν : Measure (Ω × S₂) := σ₁.prod σ₂
  set ρ : ℝ := Real.sqrt (ε ^ 2 - γ ^ 2)
  have hDiffNonneg : 0 ≤ ε ^ 2 - γ ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hγε)
  have hρ_sq : ρ ^ 2 = ε ^ 2 - γ ^ 2 := Real.sq_sqrt hDiffNonneg
  let Φ : Ω × S₂ → EuclideanSpace ℝ (Fin d) := fun p ↦
    (∑ i : Fin m, a p.1 i • predDir θHat i) + ρ • ((p.2.1 : E₂) : EuclideanSpace ℝ (Fin d))
  have hΦ_meas : Measurable Φ :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      ((ha_meas i).comp measurable_fst).smul_const (predDir θHat i)).add
      (((continuous_subtype_val.comp continuous_subtype_val).measurable.comp
        measurable_snd).const_smul ρ)
  have hSupp : ∀ᵐ p ∂ν, gaussianSeqMeasure d n (Φ p) ∈ adaptiveAltMeasures n θHat εTilde := by
    set bad : Set Ω := {ω | ¬ ∀ z : S₂,
      (∑ i : Fin m, a ω i • predDir θHat i) +
        ρ • ((z.1 : E₂) : EuclideanSpace ℝ (Fin d)) ∈ adaptiveParamSet θHat εTilde}
    have hBad0 : σ₁ bad = 0 := by simpa [ae_iff, bad] using hAE
    set N : Set Ω := toMeasurable σ₁ bad
    have hN0 : σ₁ N = 0 := by rw [measure_toMeasurable, hBad0]
    have hProd0 : ν (N ×ˢ Set.univ) = 0 := by dsimp [ν]; rw [Measure.prod_prod, hN0, zero_mul]
    rw [ae_iff]
    refine le_antisymm ((measure_mono fun p hp ↦ ?_).trans hProd0.le) zero_le
    refine ⟨subset_toMeasurable σ₁ bad fun hGood ↦ hp ?_, trivial⟩
    rw [adaptiveAltMeasures_def]; exact ⟨Φ p, hGood p.2, rfl⟩
  set μ : Measure (EuclideanSpace ℝ (Fin d)) := ν.map Φ
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hBindEq : ν.bind (gaussianSeqMeasure d n ∘ Φ) = μ.bind (gaussianSeqMeasure d n) :=
    (Measure.bind_map hΦ_meas.aemeasurable (measurable_gaussianSeqMeasure d hn).aemeasurable).symm
  let f₁ : Ω → Ω → ℝ≥0∞ := fun ω ω' ↦
    ENNReal.ofReal (Real.exp ((n : ℝ) * ∑ i : Fin m, a ω i * a ω' i))
  let f₂ : S₂ → S₂ → ℝ≥0∞ := fun z z' ↦
    ENNReal.ofReal (Real.exp ((n : ℝ) * (ε ^ 2 - γ ^ 2) * ⟪z.1, z'.1⟫))
  have hf₁_meas : Measurable (Function.uncurry f₁) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        ((ha_meas i).comp measurable_fst).mul ((ha_meas i).comp measurable_snd))))
  have hf₂_meas : Measurable (Function.uncurry f₂) :=
    ENNReal.measurable_ofReal.comp
      (by fun_prop : Continuous fun q : S₂ × S₂ ↦
        Real.exp ((n : ℝ) * (ε ^ 2 - γ ^ 2) * ⟪q.1.1, q.2.1⟫)).measurable
  have hInnerΦ : ∀ p p' : Ω × S₂,
      ENNReal.ofReal (Real.exp ((n : ℝ) * ⟪Φ p, Φ p'⟫)) = f₁ p.1 p'.1 * f₂ p.2 p'.2 := by
    intro p p'
    set w₁ : EuclideanSpace ℝ (Fin d) := ∑ i : Fin m, a p.1 i • predDir θHat i
    set w₂ : EuclideanSpace ℝ (Fin d) := ∑ i : Fin m, a p'.1 i • predDir θHat i
    set u₁ : EuclideanSpace ℝ (Fin d) := ρ • ((p.2.1 : E₂) : EuclideanSpace ℝ (Fin d))
    set u₂ : EuclideanSpace ℝ (Fin d) := ρ • ((p'.2.1 : E₂) : EuclideanSpace ℝ (Fin d))
    have hw₁ : w₁ ∈ predSpan θHat :=
      (predSpan θHat).sum_mem fun i _ ↦ (predSpan θHat).smul_mem _ (predDir_mem_predSpan θHat i)
    have hw₂ : w₂ ∈ predSpan θHat :=
      (predSpan θHat).sum_mem fun i _ ↦ (predSpan θHat).smul_mem _ (predDir_mem_predSpan θHat i)
    have hu₁ : u₁ ∈ (predSpan θHat)ᗮ := (predSpan θHat)ᗮ.smul_mem _ p.2.1.2
    have hu₂ : u₂ ∈ (predSpan θHat)ᗮ := (predSpan θHat)ᗮ.smul_mem _ p'.2.1.2
    have hCross1 : ⟪w₁, u₂⟫ = 0 := by
      rw [real_inner_comm u₂ w₁]; exact (Submodule.mem_orthogonal' _ u₂).mp hu₂ w₁ hw₁
    have hCross2 : ⟪u₁, w₂⟫ = 0 := (Submodule.mem_orthogonal' _ u₁).mp hu₁ w₂ hw₂
    have hInW : ⟪w₁, w₂⟫ = ∑ i : Fin m, a p.1 i * a p'.1 i := orth_inner_sum_smul hON _ _
    have hInU : ⟪u₁, u₂⟫ = (ε ^ 2 - γ ^ 2) * ⟪p.2.1, p'.2.1⟫ := by
      dsimp [u₁, u₂]
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc, ← sq, hρ_sq]
    change ENNReal.ofReal (Real.exp ((n : ℝ) * ⟪w₁ + u₁, w₂ + u₂⟫)) = _
    rw [inner_add_left, inner_add_right, inner_add_right, hCross1, hCross2, add_zero, zero_add,
      hInW, hInU, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    dsimp [f₁, f₂]; rw [← mul_assoc (n : ℝ) (ε ^ 2 - γ ^ 2)]
  have hFactor : ∫⁻ q, ENNReal.ofReal (Real.exp ((n : ℝ) * ⟪q.1, q.2⟫)) ∂(μ.prod μ) =
      (∫⁻ ω', (∫⁻ ω, f₁ ω ω' ∂σ₁) ∂σ₁) * (∫⁻ z', (∫⁻ z, f₂ z z' ∂σ₂) ∂σ₂) := by
    have hMapProd : μ.prod μ = (ν.prod ν).map (Prod.map Φ Φ) :=
      Measure.map_prod_map ν ν hΦ_meas hΦ_meas
    have hExpMeas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (Real.exp ((n : ℝ) * ⟪q.1, q.2⟫))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop : Continuous _).measurable
    rw [hMapProd, lintegral_map hExpMeas (hΦ_meas.prodMap hΦ_meas)]
    have hStepEq : (fun r : (Ω × S₂) × (Ω × S₂) ↦
        ENNReal.ofReal (Real.exp ((n : ℝ) * ⟪(Prod.map Φ Φ r).1, (Prod.map Φ Φ r).2⟫))) =
        fun r ↦ f₁ r.1.1 r.2.1 * f₂ r.1.2 r.2.2 := funext fun r ↦ hInnerΦ r.1 r.2
    rw [hStepEq]
    let coordS₂ : Fin d → S₂ → ℝ := fun j z ↦ ((z.1 : E₂) : EuclideanSpace ℝ (Fin d)).ofLp j
    have hCoord : ∀ j, Measurable (coordS₂ j) := fun j ↦
      (by dsimp [coordS₂]; fun_prop : Continuous (coordS₂ j)).measurable
    have hInnerS₂ : ∀ z z' : S₂, ⟪z.1, z'.1⟫ = ∑ j : Fin d, coordS₂ j z' * coordS₂ j z :=
      fun z z' ↦ by
        change ⟪((z.1 : E₂) : EuclideanSpace ℝ (Fin d)),
          ((z'.1 : E₂) : EuclideanSpace ℝ (Fin d))⟫ = _
        simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]; rfl
    have hf₁_pair : Measurable (fun r : (Ω × S₂) × (Ω × S₂) ↦ f₁ r.1.1 r.2.1) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
          ((ha_meas i).comp (measurable_fst.comp measurable_fst)).mul
            ((ha_meas i).comp (measurable_fst.comp measurable_snd)))))
    have hf₂_pair : Measurable (fun r : (Ω × S₂) × (Ω × S₂) ↦ f₂ r.1.2 r.2.2) := by
      have hEq : (fun r : (Ω × S₂) × (Ω × S₂) ↦ f₂ r.1.2 r.2.2) = fun r ↦
          ENNReal.ofReal (Real.exp ((n : ℝ) * (ε ^ 2 - γ ^ 2) *
            ∑ j : Fin d, coordS₂ j r.2.2 * coordS₂ j r.1.2)) := funext fun r ↦ by
        change ENNReal.ofReal (Real.exp ((n : ℝ) * (ε ^ 2 - γ ^ 2) * ⟪r.1.2.1, r.2.2.1⟫)) = _
        rw [hInnerS₂]
      rw [hEq]
      exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
          ((hCoord j).comp (measurable_snd.comp measurable_snd)).mul
            ((hCoord j).comp (measurable_snd.comp measurable_fst)))))
    rw [lintegral_prod_symm (fun r : (Ω × S₂) × (Ω × S₂) ↦ f₁ r.1.1 r.2.1 * f₂ r.1.2 r.2.2)
      (hf₁_pair.mul hf₂_pair).aemeasurable]
    have hInnerSplit : ∀ p' : Ω × S₂,
        (∫⁻ p : Ω × S₂, f₁ p.1 p'.1 * f₂ p.2 p'.2 ∂(σ₁.prod σ₂)) =
          (∫⁻ ω, f₁ ω p'.1 ∂σ₁) * (∫⁻ z, f₂ z p'.2 ∂σ₂) := fun p' ↦ by
      have hm1 : Measurable (fun ω : Ω ↦ f₁ ω p'.1) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
            (ha_meas i).mul measurable_const)))
      have hm2 : Measurable (fun z : S₂ ↦ f₂ z p'.2) :=
        ENNReal.measurable_ofReal.comp
          (by fun_prop : Continuous fun z : S₂ ↦
            Real.exp ((n : ℝ) * (ε ^ 2 - γ ^ 2) * ⟪z.1, p'.2.1⟫)).measurable
      rw [lintegral_prod (fun p : Ω × S₂ ↦ f₁ p.1 p'.1 * f₂ p.2 p'.2)
        ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd)).aemeasurable]
      simp_rw [lintegral_const_mul _ hm2]; exact lintegral_mul_const _ hm1
    dsimp only [ν]; simp_rw [hInnerSplit]
    have hInt1Meas : Measurable (fun ω' : Ω ↦ ∫⁻ ω, f₁ ω ω' ∂σ₁) := hf₁_meas.lintegral_prod_left'
    have hInt2Meas : Measurable (fun z' : S₂ ↦ ∫⁻ z, f₂ z z' ∂σ₂) := hf₂_meas.lintegral_prod_left'
    rw [lintegral_prod
      (fun p' : Ω × S₂ ↦ (∫⁻ ω, f₁ ω p'.1 ∂σ₁) * (∫⁻ z, f₂ z p'.2 ∂σ₂))
      ((hInt1Meas.comp measurable_fst).mul (hInt2Meas.comp measurable_snd)).aemeasurable]
    simp_rw [lintegral_const_mul _ hInt2Meas]; exact lintegral_mul_const _ hInt1Meas
  set B₂ : ℝ := 4 * (n : ℝ) ^ 2 * ε ^ 4 / (d : ℝ)
  have hMGF₂ : ∫⁻ z', (∫⁻ z, f₂ z z' ∂σ₂) ∂σ₂ ≤ ENNReal.ofReal (Real.exp B₂) := by
    have hk₂_real_pos : (0 : ℝ) < k₂ := Nat.cast_pos.mpr hk₂_pos
    have hSqrtNe : Real.sqrt (k₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk₂_real_pos).ne'
    have hInnerBound : ∀ z' : S₂, (∫⁻ z, f₂ z z' ∂σ₂) ≤ ENNReal.ofReal (Real.exp B₂) := by
      intro z'
      let v : E₂ := ((n : ℝ) * (ε ^ 2 - γ ^ 2) / Real.sqrt (k₂ : ℝ)) • z'.1
      have hArgEq : ∀ z : S₂, (n : ℝ) * (ε ^ 2 - γ ^ 2) * ⟪z.1, z'.1⟫ =
          ⟪v, Real.sqrt (k₂ : ℝ) • z.1⟫ := fun z ↦ by
        rw [show v = ((n : ℝ) * (ε ^ 2 - γ ^ 2) / Real.sqrt (k₂ : ℝ)) • z'.1 from rfl,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm z'.1 z.1]
        field_simp [hSqrtNe]
      have hIntSphere : Integrable (fun z : S₂ ↦ Real.exp ⟪v, Real.sqrt (k₂ : ℝ) • z.1⟫) σ₂ := by
        refine (TauCeti.Probability.integrable_exp_inner_uniformSphereMeasure
          (E := E₂) (Real.sqrt (k₂ : ℝ) • v)).congr (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hLintEq : (∫⁻ z, f₂ z z' ∂σ₂) =
          ENNReal.ofReal (∫ z : S₂, Real.exp ⟪v, Real.sqrt (k₂ : ℝ) • z.1⟫ ∂σ₂) := by
        change (∫⁻ z : S₂, ENNReal.ofReal (Real.exp ((n : ℝ) * (ε ^ 2 - γ ^ 2) * ⟪z.1, z'.1⟫))
          ∂σ₂) = _
        simp_rw [hArgEq]
        exact (ofReal_integral_eq_lintegral_ofReal hIntSphere
          (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)).symm
      rw [hLintEq]
      refine ENNReal.ofReal_le_ofReal ((integral_exp_inner_uniformSphereMeasure_le E₂ v).trans
        (Real.exp_le_exp.mpr ?_))
      have hz'_norm : ‖z'.1‖ = 1 := mem_sphere_zero_iff_norm.mp z'.2
      have hv_normSq : ‖v‖ ^ 2 = (n : ℝ) ^ 2 * (ε ^ 2 - γ ^ 2) ^ 2 / (k₂ : ℝ) := by
        rw [show v = ((n : ℝ) * (ε ^ 2 - γ ^ 2) / Real.sqrt (k₂ : ℝ)) • z'.1 from rfl,
          norm_smul, Real.norm_eq_abs, hz'_norm, mul_one, sq_abs, div_pow,
          Real.sq_sqrt hk₂_real_pos.le, mul_pow]
      have hDiffSqLe : (ε ^ 2 - γ ^ 2) ^ 2 ≤ ε ^ 4 := by
        have hLe : ε ^ 2 - γ ^ 2 ≤ ε ^ 2 := sub_le_self _ (sq_nonneg γ)
        calc
          (ε ^ 2 - γ ^ 2) ^ 2 ≤ (ε ^ 2) ^ 2 := sq_le_sq' (by linarith) hLe
          _ = ε ^ 4 := by ring
      have hd_half_le : (d : ℝ) / 2 ≤ (k₂ : ℝ) := by
        have hReal : (d : ℝ) ≤ 2 * (k₂ : ℝ) := by exact_mod_cast (by omega : d ≤ 2 * k₂)
        linarith
      rw [hv_normSq]
      calc
        2 * ((n : ℝ) ^ 2 * (ε ^ 2 - γ ^ 2) ^ 2 / (k₂ : ℝ))
          ≤ 2 * ((n : ℝ) ^ 2 * ε ^ 4 / (k₂ : ℝ)) := by
            have hNum := mul_le_mul_of_nonneg_left hDiffSqLe (sq_nonneg (n : ℝ))
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hNum hk₂_real_pos.le) zero_le_two
        _ ≤ 2 * ((n : ℝ) ^ 2 * ε ^ 4 / ((d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hd_half_le) zero_le_two
        _ = B₂ := by dsimp [B₂]; ring
    exact (lintegral_mono hInnerBound).trans (by rw [lintegral_const, measure_univ, mul_one])
  set η := fuzzyHypothesesConst α β
  have hη_pos : 0 < η := fuzzyHypothesesConst_pos hαβ
  have hChiId := one_add_chiSqDiv_bind_gaussianSeqMeasure hn μ
  have hOneAddLe : 1 + chiSqDiv (ν.bind (gaussianSeqMeasure d n ∘ Φ)) (nullSeqMeasure d n) ≤
      1 + ENNReal.ofReal η := by
    rw [hBindEq, hChiId, hFactor]
    calc
      (∫⁻ ω', (∫⁻ ω, f₁ ω ω' ∂σ₁) ∂σ₁) * (∫⁻ z', (∫⁻ z, f₂ z z' ∂σ₂) ∂σ₂)
        ≤ ENNReal.ofReal (Real.exp B₁) * ENNReal.ofReal (Real.exp B₂) := mul_le_mul' hMGF₁ hMGF₂
      _ = ENNReal.ofReal (Real.exp (B₁ + B₂)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg B₁), ← Real.exp_add]
      _ ≤ ENNReal.ofReal (Real.exp (Real.log (1 + η))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hSumBound)
      _ = 1 + ENNReal.ofReal η := by
          rw [Real.exp_log (by linarith), ENNReal.ofReal_add zero_le_one hη_pos.le,
            ENNReal.ofReal_one]
  exact minimaxTestingRisk_gt_of_chiSqDiv_bind_le (fun _ hP ↦ isProb_of_mem_adaptiveAlt hP)
    ((measurable_gaussianSeqMeasure d hn).comp hΦ_meas)
    (fun p ↦ isProbabilityMeasure_gaussianSeqMeasure d n (Φ p))
    ν hSupp hα hαβ ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hOneAddLe)

/-! ### 2. Lemma D.1: Loose Pointwise Lower Bound via Uniform-Sphere Prior -/

/-- **Lemma D.1**:
for $\alpha \ge 0$ and $\alpha + \beta < 1$, there exists $C > 0$ depending only on $\alpha$ and
$\beta$ such that for $0 < m$, $2 m \le d$, $0 < n$, nonzero orthogonal predictions $\hat{\theta}$,
any separation curve $\tilde{\epsilon}$ satisfying `HasLooseSameSeparationForEquivAccuracies`, and
any $r \in \mathbb{R}_+^m$ with $0 \le \tilde{\epsilon}(r)$,
$\|A(\tilde{\epsilon}(r), r)\|_2 \le \tilde{\epsilon}(r)$, and
$n < C \cdot (\frac{\sqrt{m}}{\|A(\tilde{\epsilon}(r), r)\|_2^2} \wedge
\frac{\sqrt{d}}{\tilde{\epsilon}(r)^2})$, the minimax testing risk satisfies
$R_*(\mathcal{P}(\tilde{\epsilon})) > \beta$. -/
theorem lemma_alt_point_lb_union_multiple_orthogonal_gaussian_seq_l2_testing
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α + β < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d m n : ℕ}, 0 < m → 2 * m ≤ d → 0 < n →
      ∀ {θHat : Fin m → EuclideanSpace ℝ (Fin d)},
        IsNonzeroPredictions θHat → AreOrthogonalPredictions θHat →
      ∀ {εTilde : (Fin m → ℝ≥0) → ℝ},
        HasLooseSameSeparationForEquivAccuracies θHat εTilde →
      ∀ (r : Fin m → ℝ≥0),
        0 ≤ εTilde r →
        ‖coordLowerVec θHat (εTilde r) r‖ ≤ εTilde r →
        (n : ℝ≥0∞) < ENNReal.ofReal C *
          ((ENNReal.ofReal (Real.sqrt (m : ℝ)) /
              ENNReal.ofReal (‖coordLowerVec θHat (εTilde r) r‖ ^ 2)) ⊓
            (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (εTilde r ^ 2))) →
        β < minimaxTestingRisk α {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εTilde) := by
  set η := fuzzyHypothesesConst α β
  have hη_pos : 0 < η := fuzzyHypothesesConst_pos hαβ
  have hLogPos : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
  set C : ℝ := Real.sqrt (Real.log (1 + η) / 6)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have hC_sq : 6 * C ^ 2 = Real.log (1 + η) := by
    dsimp [C]; rw [Real.sq_sqrt (by positivity)]; ring
  refine ⟨C, hC_pos, fun {d m n} hm hdm hn {θHat} hNz hOrth {εTilde} hLoose r hε0 hγ_le hRate ↦ ?_⟩
  set ε := εTilde r
  set γ := ‖coordLowerVec θHat ε r‖
  have hγ0 : 0 ≤ γ := norm_nonneg _
  rcases eq_or_lt_of_le hε0 with hε_zero | hε_pos
  · have hε_eq0 : εTilde r = 0 := hε_zero.symm
    have hVec0 : coordLowerVec θHat ε r = 0 := norm_eq_zero.mp (le_antisymm (by linarith) hγ0)
    have hZeroBall : (0 : EuclideanSpace ℝ (Fin d)) ∈ predBall θHat r := by
      rw [mem_predBall_iff]
      intro i
      have hCoord0 : coordLowerBound θHat ε r i = 0 := by
        rw [← coordLowerVec_apply, hVec0]; simp
      have hi_pos : 0 < predNorm θHat i := by
        rw [predNorm_apply]; exact norm_pos_iff.mpr (isNonzeroPredictions_iff.mp hNz i)
      rw [coordLowerBound_def] at hCoord0
      change ((εTilde r) ^ 2 + predNorm θHat i ^ 2 - (r i : ℝ) ^ 2) /
        (2 * predNorm θHat i) = 0 at hCoord0
      rw [hε_eq0, div_eq_zero_iff] at hCoord0
      rcases hCoord0 with hNum | hDen
      · have hEq : predNorm θHat i = (r i : ℝ) :=
          (sq_eq_sq₀ hi_pos.le (r i).coe_nonneg).mp (by linarith)
        simpa [predNorm_apply] using hEq.le
      · linarith
    exact minimaxTestingRisk_gt_of_zero_mem_adaptiveParamSet hn hα hαβ
      (mem_adaptiveParamSet_iff.mpr ⟨r, mem_altParamSet_iff.mpr ⟨by simp [hε_eq0], hZeroBall⟩⟩)
  · obtain ⟨hRateM, hRateD⟩ := ennr_nat_lt_mul_inf_imp hC_pos hγ0 hε_pos hRate
    have hRank1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
    have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
      Module.nontrivial_of_finrank_pos (by rw [hRank1]; exact hm)
    set S₁ := Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1
    set σ₁ : Measure S₁ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
    have : IsProbabilityMeasure σ₁ := inferInstance
    let a : S₁ → Fin m → ℝ := fun u i ↦ γ * u.1.ofLp i
    have ha_meas : ∀ i : Fin m, Measurable (fun u : S₁ ↦ a u i) := fun i ↦
      (by dsimp [a]; fun_prop : Continuous fun u : S₁ ↦ γ * u.1.ofLp i).measurable
    have hAE : ∀ᵐ u ∂σ₁, ∀ z : Metric.sphere (0 : (predSpan θHat)ᗮ) 1,
        (∑ i : Fin m, a u i • predDir θHat i) +
          Real.sqrt (ε ^ 2 - γ ^ 2) • ((z.1 : (predSpan θHat)ᗮ) : EuclideanSpace ℝ (Fin d)) ∈
          adaptiveParamSet θHat εTilde := by
      refine Filter.Eventually.of_forall fun u z ↦ ?_
      have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hu_le : ∀ i : Fin m, u.1.ofLp i ≤ 1 := fun i ↦ by
        calc
          u.1.ofLp i ≤ |u.1.ofLp i| := le_abs_self _
          _ = ‖u.1.ofLp i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖u.1‖ := PiLp.norm_apply_le u.1 i
          _ = 1 := hu_norm
      have hu_sq : ∑ i : Fin m, (u.1.ofLp i) ^ 2 = 1 := by
        have h1 : ‖u.1‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at h1
        refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h1
        rw [Real.norm_eq_abs, sq_abs]
      set r' := matchingAcc θHat ε γ (fun i ↦ u.1.ofLp i)
      have hVecEq : coordLowerVec θHat ε r' = γ • u.1 := by
        ext i
        rw [coordLowerVec_apply, matchingAcc_coordLowerBound hNz hγ0 hγ_le hu_le i]
        rfl
      have hNormVecEq : ‖coordLowerVec θHat ε r‖ = ‖coordLowerVec θHat ε r'‖ := by
        rw [hVecEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ0, hu_norm, mul_one]
      have hε_r' : εTilde r' = ε :=
        (hasLooseSameSeparationForEquivAccuracies_iff.mp hLoose) r r' ε rfl hNormVecEq
      have hAltEq : altParamSet θHat ε r' = altParamSet θHat (εTilde r') r' := by rw [hε_r']
      have hMemAlt := matchingEmbedding_mem_altParamSet hNz hOrth hγ0 hγ_le hε_pos.le
        hu_le hu_sq z
      rw [hAltEq] at hMemAlt
      exact mem_adaptiveParamSet_iff.mpr ⟨r', hMemAlt⟩
    set B₁ : ℝ := 2 * (n : ℝ) ^ 2 * γ ^ 4 / (m : ℝ)
    have hMGF₁ : ∫⁻ u', (∫⁻ u, ENNReal.ofReal
        (Real.exp ((n : ℝ) * ∑ i : Fin m, a u i * a u' i)) ∂σ₁) ∂σ₁ ≤
        ENNReal.ofReal (Real.exp B₁) := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hSqrtNe : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      have hStep : ∀ u' : S₁, (∫⁻ u, ENNReal.ofReal
          (Real.exp ((n : ℝ) * ∑ i : Fin m, a u i * a u' i)) ∂σ₁) ≤
          ENNReal.ofReal (Real.exp B₁) := by
        intro u'
        set v : EuclideanSpace ℝ (Fin m) := ((n : ℝ) * γ ^ 2 / Real.sqrt (m : ℝ)) • u'.1
        have hArg : ∀ u : S₁, (n : ℝ) * ∑ i : Fin m, a u i * a u' i =
            ⟪v, Real.sqrt (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) • u.1⟫ := fun u ↦ by
          rw [hRank1]; dsimp [v, a]
          rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, PiLp.inner_apply]
          have hSum : (∑ i : Fin m, (γ * u.1.ofLp i) * (γ * u'.1.ofLp i)) =
              γ ^ 2 * ∑ x : Fin m, u.1.ofLp x * u'.1.ofLp x := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hSum]; simp only [RCLike.inner_apply, RCLike.conj_to_real]; field_simp [hSqrtNe]
        have hInt1 : Integrable (fun u : S₁ ↦
            Real.exp ⟪v, Real.sqrt (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) • u.1⟫)
            σ₁ := by
          refine (TauCeti.Probability.integrable_exp_inner_uniformSphereMeasure
            (E := EuclideanSpace ℝ (Fin m))
            (Real.sqrt (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) • v)).congr
            (Filter.Eventually.of_forall fun u ↦ ?_)
          dsimp only; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        simp_rw [hArg]
        rw [← ofReal_integral_eq_lintegral_ofReal hInt1
          (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hSub := integral_exp_inner_uniformSphereMeasure_le (EuclideanSpace ℝ (Fin m)) v
        have hu'_norm : ‖u'.1‖ = 1 := mem_sphere_zero_iff_norm.mp u'.2
        have hv_sq : 2 * ‖v‖ ^ 2 = B₁ := by
          dsimp [v, B₁]
          rw [norm_smul, Real.norm_eq_abs, hu'_norm, mul_one, sq_abs, div_pow,
            Real.sq_sqrt hm_pos.le]; ring
        rwa [hv_sq] at hSub
      exact (lintegral_mono hStep).trans (by rw [lintegral_const, measure_univ, mul_one])
    have hSumBound : B₁ + 4 * (n : ℝ) ^ 2 * ε ^ 4 / (d : ℝ) ≤ Real.log (1 + η) := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      have hSqM : (n : ℝ) ^ 2 * γ ^ 4 ≤ C ^ 2 * (m : ℝ) := by
        have h := pow_le_pow_left₀ (by positivity) hRateM 2
        rwa [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le, ← pow_mul] at h
      have hSqD : (n : ℝ) ^ 2 * ε ^ 4 ≤ C ^ 2 * (d : ℝ) := by
        have h := pow_le_pow_left₀ (by positivity) hRateD 2
        rwa [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, ← pow_mul] at h
      have hB₁_le : B₁ ≤ 2 * C ^ 2 := by dsimp [B₁]; rw [div_le_iff₀ hm_pos]; linarith
      have hB₂_le : 4 * (n : ℝ) ^ 2 * ε ^ 4 / (d : ℝ) ≤ 4 * C ^ 2 := by
        rw [div_le_iff₀ hd_pos]; linarith
      linarith [hC_sq]
    exact minimaxTestingRisk_gt_of_orth_product_prior hm hdm hn hNz hOrth hα hαβ hγ0 hγ_le
      σ₁ a ha_meas hAE hMGF₁ hSumBound

/-! ### 3. Lemma D.2: Sharp Pointwise Lower Bound via Sparse Hypergeometric Prior -/

/-- **Lemma D.2**: for
$\alpha \ge 0$ and $\alpha + \beta < 1$, there exists $C > 0$ depending only on $\alpha$ and
$\beta$ such that for $0 < m$, $2 m \le d$, $0 < n$, nonzero orthogonal predictions $\hat{\theta}$,
any separation curve $\tilde{\epsilon}$ satisfying `HasSameSeparationForEquivAccuracies`, and any
$r \in \mathbb{R}_+^m$ with $S_{\tilde{\epsilon}(r)} \cap B_r \neq \emptyset$ and
$n < C \cdot (\frac{\sqrt{m}}{\gamma_*^2(\tilde{\epsilon}(r), r)} \wedge
\frac{\sqrt{d}}{\tilde{\epsilon}(r)^2})$, the minimax testing risk satisfies
$R_*(\mathcal{P}(\tilde{\epsilon})) > \beta$. -/
theorem lemma_point_lb_union_multiple_orthogonal_gaussian_seq_l2_testing
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α + β < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d m n : ℕ}, 0 < m → 2 * m ≤ d → 0 < n →
      ∀ {θHat : Fin m → EuclideanSpace ℝ (Fin d)},
        IsNonzeroPredictions θHat → AreOrthogonalPredictions θHat →
      ∀ {εTilde : (Fin m → ℝ≥0) → ℝ},
        HasSameSeparationForEquivAccuracies θHat εTilde →
      ∀ (r : Fin m → ℝ≥0),
        (sepSphere d (εTilde r) ∩ predBall θHat r).Nonempty →
        (n : ℝ≥0∞) < ENNReal.ofReal C * orthAdaptiveCapRate θHat (εTilde r) r →
        β < minimaxTestingRisk α {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εTilde) := by
  set η := fuzzyHypothesesConst α β
  have hη_pos : 0 < η := fuzzyHypothesesConst_pos hαβ
  have hLogPos : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
  set C : ℝ := min (1 / 2) (Real.log (1 + η) / 12)
  have hC_pos : 0 < C := lt_min (by norm_num) (by positivity)
  have hC_half : C ≤ 1 / 2 := min_le_left _ _
  have hC_log : 12 * C ≤ Real.log (1 + η) := by
    have h : C ≤ Real.log (1 + η) / 12 := min_le_right _ _; linarith
  refine ⟨C, hC_pos, fun {d m n} hm hdm hn {θHat} hNz hOrth {εTilde} hSame r hNe hRate ↦ ?_⟩
  have hm_lt : m < d := by omega
  set ε := εTilde r
  obtain ⟨hε0, hPosVecLe⟩ :=
    (sepSphere_inter_predBall_nonempty_iff_of_orthogonal hNz hOrth hm_lt).mp hNe
  set γ := minProjNorm θHat ε r
  have hγ_eq : γ = ‖coordLowerPosVec θHat ε r‖ :=
    minProjNorm_eq_norm_coordLowerPosVec hNz hOrth hm_lt hNe
  have hγ0 : 0 ≤ γ := by rw [hγ_eq]; exact norm_nonneg _
  have hγ_le : γ ≤ ε := by rwa [hγ_eq]
  rcases eq_or_lt_of_le hε0 with hε_zero | hε_pos
  · have hε_eq0 : εTilde r = 0 := hε_zero.symm
    obtain ⟨θ₀, hS₀, hB₀⟩ := hNe
    have hθ₀_zero : θ₀ = 0 := norm_eq_zero.mp (by rw [mem_sepSphere_iff.mp hS₀]; exact hε_eq0)
    rw [hθ₀_zero] at hB₀
    exact minimaxTestingRisk_gt_of_zero_mem_adaptiveParamSet hn hα hαβ
      (mem_adaptiveParamSet_iff.mpr ⟨r, mem_altParamSet_iff.mpr ⟨by simp [hε_eq0], hB₀⟩⟩)
  · rw [orthAdaptiveCapRate_def] at hRate
    obtain ⟨hRateM, hRateD⟩ := ennr_nat_lt_mul_inf_imp hC_pos hγ0 hε_pos hRate
    set M : ℕ := Nat.ceil (Real.sqrt (m : ℝ))
    have hSqrtM_ge1 : 1 ≤ Real.sqrt (m : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hm)
    have hSqrtM_le_M : Real.sqrt (m : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
    have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
    have hM_le_m : M ≤ m := Nat.ceil_le.mpr <| by
      conv_rhs => rw [← Real.sqrt_sq (Nat.cast_nonneg m)]
      exact Real.sqrt_le_sqrt (by have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; nlinarith)
    have hM_le_two : (M : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (m : ℝ))]
    set 𝒜 : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard M
    have h𝒜_card : 0 < 𝒜.card := by
      dsimp [𝒜]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos hM_le_m
    set σ₁ : Measure (Finset (Fin m)) := ProbabilityTheory.uniformOn (𝒜 : Set (Finset (Fin m)))
    have : IsProbabilityMeasure σ₁ := ProbabilityTheory.isProbabilityMeasure_uniformOn
      𝒜.finite_toSet (Finset.coe_nonempty.mpr (Finset.card_pos.mp h𝒜_card))
    have hAE_𝒜 : ∀ᵐ S ∂σ₁, S ∈ 𝒜 := by
      rw [ae_iff]
      change ProbabilityTheory.uniformOn (𝒜 : Set (Finset (Fin m)))
        (𝒜 : Set (Finset (Fin m)))ᶜ = 0
      rw [← ProbabilityTheory.uniformOn_inter_self 𝒜.finite_toSet, Set.inter_compl_self,
        measure_empty]
    let yOf : Finset (Fin m) → Fin m → ℝ :=
      fun S i ↦ if i ∈ S then (Real.sqrt (M : ℝ))⁻¹ else 0
    let a : Finset (Fin m) → Fin m → ℝ := fun S i ↦ γ * yOf S i
    have ha_meas : ∀ i : Fin m, Measurable (fun S : Finset (Fin m) ↦ a S i) := fun _ ↦
      measurable_of_countable _
    have hAE : ∀ᵐ S ∂σ₁, ∀ z : Metric.sphere (0 : (predSpan θHat)ᗮ) 1,
        (∑ i : Fin m, a S i • predDir θHat i) +
          Real.sqrt (ε ^ 2 - γ ^ 2) • ((z.1 : (predSpan θHat)ᗮ) : EuclideanSpace ℝ (Fin d)) ∈
          adaptiveParamSet θHat εTilde := by
      filter_upwards [hAE_𝒜] with S hS z
      have hCardS : S.card = M := (Finset.mem_powersetCard.mp hS).2
      have hy_le : ∀ i : Fin m, yOf S i ≤ 1 := fun i ↦ by
        dsimp [yOf]; split_ifs
        · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hM_pos))
        · exact zero_le_one
      have hy_sq : ∑ i : Fin m, yOf S i ^ 2 = 1 := by
        have hTerm : ∀ i : Fin m, yOf S i ^ 2 = if i ∈ S then ((M : ℝ))⁻¹ else 0 := fun i ↦ by
          dsimp [yOf]; split_ifs
          · rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
          · simp
        simp_rw [hTerm]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hCardS,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM_pos.ne')]
      set r' := matchingAcc θHat ε γ (yOf S)
      have hPosVecEq : ‖coordLowerPosVec θHat ε r'‖ = γ := by
        refine (sq_eq_sq₀ (norm_nonneg _) hγ0).mp ?_
        rw [EuclideanSpace.norm_sq_eq]
        calc
          ∑ i : Fin m, ‖(coordLowerPosVec θHat ε r').ofLp i‖ ^ 2
            = ∑ i : Fin m, (γ * yOf S i) ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [coordLowerPosVec_apply, Real.norm_eq_abs, sq_abs, coordLowerBoundPos_def,
                  matchingAcc_coordLowerBound hNz hγ0 hγ_le hy_le i]
                rw [max_eq_right (by dsimp [yOf]; split_ifs <;> positivity)]
          _ = γ ^ 2 * ∑ i : Fin m, yOf S i ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = γ ^ 2 := by rw [hy_sq, mul_one]
      have hNe_r' : (sepSphere d ε ∩ predBall θHat r').Nonempty :=
        (sepSphere_inter_predBall_nonempty_iff_of_orthogonal hNz hOrth hm_lt).mpr
          ⟨hε_pos.le, by rw [hPosVecEq]; exact hγ_le⟩
      have hε_r' : εTilde r' = ε :=
        (hasSameSeparationForEquivAccuracies_iff.mp hSame) r r' ε rfl hNe hNe_r'
          (by rw [minProjNorm_eq_norm_coordLowerPosVec hNz hOrth hm_lt hNe_r', hPosVecEq])
      have hMemAlt := matchingEmbedding_mem_altParamSet hNz hOrth hγ0 hγ_le hε_pos.le
        hy_le hy_sq z
      rw [show altParamSet θHat ε r' = altParamSet θHat (εTilde r') r' by rw [hε_r']] at hMemAlt
      exact mem_adaptiveParamSet_iff.mpr ⟨r', hMemAlt⟩
    set B₁ : ℝ := 4 * (Real.exp ((n : ℝ) * γ ^ 2 / Real.sqrt (m : ℝ)) - 1)
    have hMGF₁ : ∫⁻ S', (∫⁻ S, ENNReal.ofReal
        (Real.exp ((n : ℝ) * ∑ i : Fin m, a S i * a S' i)) ∂σ₁) ∂σ₁ ≤
        ENNReal.ofReal (Real.exp B₁) := by
      set t : ℝ := (n : ℝ) * γ ^ 2 / (M : ℝ)
      have ht_nonneg : 0 ≤ t := by positivity
      have hAEBound : ∀ᵐ S' ∂σ₁, (∫⁻ S, ENNReal.ofReal
          (Real.exp ((n : ℝ) * ∑ i : Fin m, a S i * a S' i)) ∂σ₁) ≤
          ENNReal.ofReal (Real.exp B₁) := by
        filter_upwards [hAE_𝒜] with S' hS'
        have hCardS' : S'.card = M := (Finset.mem_powersetCard.mp hS').2
        have hDot : ∀ S : Finset (Fin m),
            (n : ℝ) * ∑ i : Fin m, a S i * a S' i = t * (((S ∩ S').card : ℕ) : ℝ) := fun S ↦ by
          have hProd : ∀ i : Fin m, a S i * a S' i =
              if i ∈ S ∩ S' then γ ^ 2 / (M : ℝ) else 0 := fun i ↦ by
            dsimp [a, yOf]
            by_cases hiS : i ∈ S <;> by_cases hiS' : i ∈ S' <;>
              simp only [Finset.mem_inter, hiS, hiS', and_self, and_false, false_and, ↓reduceIte,
                mul_zero, zero_mul]
            rw [show γ * (Real.sqrt (M : ℝ))⁻¹ * (γ * (Real.sqrt (M : ℝ))⁻¹) =
              γ ^ 2 * ((Real.sqrt (M : ℝ))⁻¹ * (Real.sqrt (M : ℝ))⁻¹) by ring,
              ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg M), div_eq_mul_inv]
          simp_rw [hProd]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          dsimp [t]; ring
        simp_rw [hDot]
        have hIntFin : Integrable (fun S : Finset (Fin m) ↦
            Real.exp (t * (((S ∩ S').card : ℕ) : ℝ))) σ₁ :=
          Finset.integrable_uniformOn_finset 𝒜 _
        rw [← ofReal_integral_eq_lintegral_ofReal hIntFin
          (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hLawCard : σ₁.map (fun S : Finset (Fin m) ↦ (S ∩ S').card) =
            TauCeti.Probability.hypergeometricMeasure m M M := by
          simpa [σ₁, 𝒜, Finset.univ_inter, hCardS'] using
            Finset.map_card_inter_uniformOn_powersetCard (Finset.univ : Finset (Fin m)) S' M
        have hMap1 := integral_map (μ := σ₁) (φ := fun S : Finset (Fin m) ↦ (S ∩ S').card)
          (measurable_of_countable _).aemeasurable (f := fun k : ℕ ↦ Real.exp (t * (k : ℝ)))
          (measurable_of_countable _).aestronglyMeasurable
        set μHyp := TauCeti.Probability.hypergeometricMeasure m M M
        have hMap2 := integral_map (μ := μHyp)
          (φ := (Nat.cast : ℕ → ℝ)) (measurable_of_countable _).aemeasurable
          (f := fun x : ℝ ↦ Real.exp (t * x)) (by fun_prop)
        have hEqMGF : ∫ S : Finset (Fin m), Real.exp (t * (((S ∩ S').card : ℕ) : ℝ)) ∂σ₁ =
            mgf id (μHyp.map (Nat.cast : ℕ → ℝ)) t := by
          rw [← hMap1, hLawCard, ← hMap2, mgf]; simp
        rw [hEqMGF]
        let p : unitInterval := ⟨(M : ℝ) / m, ⟨by positivity,
          (div_le_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_le.mpr hM_le_m)⟩⟩
        obtain ⟨hLeBin, hBinEq, hBinExp⟩ := (prop_convex_ordering hM_le_m hM_le_m (p := p) rfl).2 t
        have hConvBound : mgf id (μHyp.map (Nat.cast : ℕ → ℝ)) t ≤
            Real.exp (((M : ℝ) * M / m) * (Real.exp t - 1)) := by linarith
        refine hConvBound.trans (Real.exp_le_exp.mpr ?_)
        have ht_le : t ≤ (n : ℝ) * γ ^ 2 / Real.sqrt (m : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hSqrtM_le_M
        have hExpDiffNonneg : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht_nonneg)
        have hExpDiffLe : Real.exp t - 1 ≤
            Real.exp ((n : ℝ) * γ ^ 2 / Real.sqrt (m : ℝ)) - 1 :=
          sub_le_sub_right (Real.exp_le_exp.mpr ht_le) 1
        have hRatioLe4 : (M : ℝ) * M / m ≤ 4 := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
          have hSqM2 : (M : ℝ) * M ≤ (2 * Real.sqrt (m : ℝ)) * (2 * Real.sqrt (m : ℝ)) :=
            mul_self_le_mul_self (Nat.cast_nonneg M) hM_le_two
          have hRhs : (2 * Real.sqrt (m : ℝ)) * (2 * Real.sqrt (m : ℝ)) = 4 * (m : ℝ) := by
            calc
              (2 * Real.sqrt (m : ℝ)) * (2 * Real.sqrt (m : ℝ))
                = 4 * (Real.sqrt (m : ℝ)) ^ 2 := by ring
              _ = 4 * (m : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg m)]
          linarith
        exact mul_le_mul hRatioLe4 hExpDiffLe hExpDiffNonneg zero_le_four
      exact (lintegral_mono_ae hAEBound).trans (by rw [lintegral_const, measure_univ, mul_one])
    have hSumBound : B₁ + 4 * (n : ℝ) ^ 2 * ε ^ 4 / (d : ℝ) ≤ Real.log (1 + η) := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      have hArgLeC : (n : ℝ) * γ ^ 2 / Real.sqrt (m : ℝ) ≤ C :=
        (div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)).mpr hRateM
      have hExpC_le : Real.exp C - 1 ≤ 2 * C := by
        have hMul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-C)) (Real.exp_nonneg C)
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hMul
        nlinarith [Real.one_le_exp hC_pos.le]
      have hB₁_le : B₁ ≤ 8 * C := by
        have h1 : Real.exp ((n : ℝ) * γ ^ 2 / Real.sqrt (m : ℝ)) - 1 ≤ Real.exp C - 1 :=
          sub_le_sub_right (Real.exp_le_exp.mpr hArgLeC) 1
        dsimp [B₁]; linarith
      have hSqD : (n : ℝ) ^ 2 * ε ^ 4 ≤ C ^ 2 * (d : ℝ) := by
        have h := pow_le_pow_left₀ (by positivity) hRateD 2
        rwa [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, ← pow_mul] at h
      have hC2 : C ^ 2 ≤ C := by nlinarith
      have hCd : C ^ 2 * (d : ℝ) ≤ C * (d : ℝ) := mul_le_mul_of_nonneg_right hC2 hd_pos.le
      have hB₂_le : 4 * (n : ℝ) ^ 2 * ε ^ 4 / (d : ℝ) ≤ 4 * C := by
        rw [div_le_iff₀ hd_pos]; linarith
      linarith
    exact minimaxTestingRisk_gt_of_orth_product_prior hm hdm hn hNz hOrth hα hαβ hγ0 hγ_le
      σ₁ a ha_meas hAE hMGF₁ hSumBound

end Papers.arxiv_2608_10155
