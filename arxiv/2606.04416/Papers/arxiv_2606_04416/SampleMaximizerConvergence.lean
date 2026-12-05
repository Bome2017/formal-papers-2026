module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bekerman, Anurag Mehta, Rebecca E.
   Hasson, Leah E. Robinson, Dylan S. Small, Colin B. Fogarty, "Powerful Multivariate
   Sensitivity Analysis via Sample Splitting in an Observational Study of the Effects of Poverty
   on Cardiovascular Disease Risk Factors", arXiv:2606.04416 (v1),
   https://arxiv.org/abs/2606.04416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04416.SampleSensitivity

import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Convergence in Probability of Sample Sensitivity Maxima and Sample Maximizers

Formalization of Theorem 2(i) and Corollary 2 from
Section 4.3 and Appendix B of Bekerman, Mehta, Hasson, Robinson, Small, and Fogarty
(`arXiv:2606.04416v1`), proved under standard Lean axioms.

## Main declarations

- **Theorem 2(i), part 1** (`tendstoInMeasure_sSup_sampleSensitivityValue`):
  $\sup_{\lambda \in \Delta_+} \widehat{\Gamma}_s(\lambda) \xrightarrow{p} \Gamma^\star$.
- **Theorem 2(i), part 2** (`tendstoInMeasure_infDist_maximizer_optimalDirections`,
  `tendstoInMeasure_infDist_lexSampleMaximizer_optimalDirections`):
  $\mathrm{dist}(\widehat{\lambda}_s, \mathcal{M}) \xrightarrow{p} 0$ for any sample
  maximizer sequence `wHat` (and in particular `lexSampleMaximizer`).
- **Corollary 2** (`planningMaximizer_dist_optimalDirections_tendstoInMeasure`,
  `tendstoInMeasure_popDesignSensitivity_maximizer`): planning-sample maximizer consistency
  $\mathrm{dist}(\widehat{\lambda}_p, \mathcal{M}) \xrightarrow{p} 0$ and
  $\widetilde{\Gamma}(\widehat{\lambda}_p) \xrightarrow{p} \Gamma^\star$.

## Source correspondence

- `main.tex` (`arXiv:2606.04416v1`), Section 4.3 (`Theorem 2(i)`
   and `Corollary 2` , lines 476--503) and Appendix B
  (lines 1761--1825).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_04416

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace

/-! ### 1. Sample Maximizer and Sensitivity Value Consistency -/

section SampleConvergence

private lemma abs_sSup_sub_sSup_le {X : Type*} [TopologicalSpace X] {D : Set X}
    (hD : IsCompact D) (hDne : D.Nonempty) {f g : X → ℝ}
    (hf : ContinuousOn f D) (hg : ContinuousOn g D) :
    |sSup (f '' D) - sSup (g '' D)| ≤ sSup ((fun x ↦ |f x - g x|) '' D) := by
  obtain ⟨xf, hxf, hmaxf⟩ := hD.exists_isMaxOn hDne hf
  obtain ⟨xg, hxg, hmaxg⟩ := hD.exists_isMaxOn hDne hg
  have hsup_f : sSup (f '' D) = f xf :=
    le_antisymm (csSup_le (hDne.image _) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hmaxf hx)
      (le_csSup (hD.bddAbove_image hf) ⟨xf, hxf, rfl⟩)
  have hsup_g : sSup (g '' D) = g xg :=
    le_antisymm (csSup_le (hDne.image _) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hmaxg hx)
      (le_csSup (hD.bddAbove_image hg) ⟨xg, hxg, rfl⟩)
  have hbdd_diff : BddAbove ((fun x ↦ |f x - g x|) '' D) := hD.bddAbove_image (hf.sub hg).abs
  rw [hsup_f, hsup_g, abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · calc f xf - g xg ≤ f xf - g xf := sub_le_sub_left (hmaxg hxf) (f xf)
      _ ≤ |f xf - g xf| := le_abs_self _
      _ ≤ sSup ((fun x ↦ |f x - g x|) '' D) := le_csSup hbdd_diff ⟨xf, hxf, rfl⟩
  · calc g xg - f xf ≤ g xg - f xg := sub_le_sub_left (hmaxf hxg) (g xg)
      _ ≤ |f xg - g xg| := by rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ sSup ((fun x ↦ |f x - g x|) '' D) := le_csSup hbdd_diff ⟨xg, hxg, rfl⟩

/-- Under `DesignSensitivityRegularity` and `SampleSensitivityRegularity`, the supremum of sample
sensitivity values over the probability simplex converges in probability to the optimal population
design sensitivity:
$\sup_{\lambda \in \Delta_+} \widehat{\Gamma}_s(\lambda) \xrightarrow{p} \Gamma^\star$. -/
theorem tendstoInMeasure_sSup_sampleSensitivityValue
    {Ω ι : Type*} [MeasurableSpace Ω] {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {S : ℕ → Finset ι} {K : ℕ} {Γ_L Γ_U c_crit : ℝ}
    {ξ : ∀ i : ι, Ω → Ξ i}
    {scoreMap : ∀ i : ι, Ξ i → EuclideanSpace ℝ (Fin K)}
    {meanMap varMap : ∀ i : ι, EuclideanSpace ℝ (Fin K) → ℝ → Ξ i → ℝ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    (hA1 : DesignSensitivityRegularity P S Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2 : SampleSensitivityRegularity P S Γ_L Γ_U c_crit ξ scoreMap meanMap varMap νSq) :
    TendstoInMeasure P
      (fun n ω ↦ sSup ((sampleSensitivityValue S Γ_L Γ_U c_crit
        (fun i ω' ↦ scoreMap i (ξ i ω'))
        (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
        (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω) '' probSimplex K))
      atTop (fun _ ↦ maxDesignSensitivity θ μ Γ_L Γ_U) := by
  let T_i : ι → Ω → EuclideanSpace ℝ (Fin K) := fun i ω ↦ scoreMap i (ξ i ω)
  let μ_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ meanMap i w Γ (ξ i ω)
  let νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ varMap i w Γ (ξ i ω)
  have hcont_tilde := continuousOn_popDesignSensitivity hA1.hΓ_lt hA1.hgap_cont hA1.hgap_anti
    hA1.hgap_L hA1.hgap_U
  obtain ⟨w₀, hw₀⟩ := id (probSimplex_nonempty hA1.hK)
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hunif := (tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_sSup_sampleSensitivityValue_sub_pop P hA1 hA2)) ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (μ := P)
    fun ω hω ↦ ?_) hunif
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
  have hf_cont : ContinuousOn
      (sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω) (probSimplex K) :=
    continuousOn_sampleSensitivityValue S hA1.hΓ_lt c_crit T_i ω
      (fun i _ ↦ hA2.hmean_cont i (ξ i ω)) (fun i _ ↦ hA2.hvar_cont i (ξ i ω))
  have hle := abs_sSup_sub_sSup_le (isCompact_probSimplex K) (probSimplex_nonempty hA1.hK)
    hf_cont hcont_tilde
  rw [← maxDesignSensitivity_def] at hle
  have h0 : 0 ≤ sSup ((fun w ↦ |sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w -
      popDesignSensitivity θ μ Γ_L Γ_U w|) '' probSimplex K) :=
    (abs_nonneg _).trans (le_csSup ((isCompact_probSimplex K).bddAbove_image
      (hf_cont.sub hcont_tilde).abs) ⟨w₀, hw₀, rfl⟩)
  rw [abs_of_nonneg h0]
  exact hω.trans hle

/-- Under `DesignSensitivityRegularity` and `SampleSensitivityRegularity`, for any sample maximizer
sequence $\widehat{\lambda}_s \in \arg\max_{\lambda \in \Delta_+} \widehat{\Gamma}_s(\lambda)$, the
Euclidean distance to the population optimal direction set converges in probability to zero:
$\mathrm{dist}(\widehat{\lambda}_s, \mathcal{M}) \xrightarrow{p} 0$. -/
theorem tendstoInMeasure_infDist_maximizer_optimalDirections
    {Ω ι : Type*} [MeasurableSpace Ω] {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {S : ℕ → Finset ι} {K : ℕ} {Γ_L Γ_U c_crit : ℝ}
    {ξ : ∀ i : ι, Ω → Ξ i}
    {scoreMap : ∀ i : ι, Ξ i → EuclideanSpace ℝ (Fin K)}
    {meanMap varMap : ∀ i : ι, EuclideanSpace ℝ (Fin K) → ℝ → Ξ i → ℝ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    (hA1 : DesignSensitivityRegularity P S Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2 : SampleSensitivityRegularity P S Γ_L Γ_U c_crit ξ scoreMap meanMap varMap νSq)
    {wHat : ℕ → Ω → EuclideanSpace ℝ (Fin K)}
    (hw_mem : ∀ n ω, wHat n ω ∈ probSimplex K)
    (hw_max : ∀ n ω, sampleSensitivityValue S Γ_L Γ_U c_crit
      (fun i ω' ↦ scoreMap i (ξ i ω'))
      (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
      (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω (wHat n ω) =
        sSup ((sampleSensitivityValue S Γ_L Γ_U c_crit
          (fun i ω' ↦ scoreMap i (ξ i ω'))
          (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
          (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω) '' probSimplex K)) :
    TendstoInMeasure P
      (fun n ω ↦ Metric.infDist (wHat n ω) (optimalDirections θ μ Γ_L Γ_U))
      atTop (fun _ ↦ 0) := by
  let T_i : ι → Ω → EuclideanSpace ℝ (Fin K) := fun i ω ↦ scoreMap i (ξ i ω)
  let μ_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ meanMap i w Γ (ξ i ω)
  let νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ varMap i w Γ (ξ i ω)
  let M := optimalDirections θ μ Γ_L Γ_U
  obtain ⟨wStar, hwStar, hgStar⟩ := optimalDirections_nonempty hA1.hK hA1.hΓ_lt hA1.hgap_cont
    hA1.hgap_anti hA1.hgap_L hA1.hgap_U
  have hcont_tilde := continuousOn_popDesignSensitivity hA1.hΓ_lt hA1.hgap_cont hA1.hgap_anti
    hA1.hgap_L hA1.hgap_U
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  by_cases hAne : {w ∈ probSimplex K | ε ≤ Metric.infDist w M}.Nonempty
  · obtain ⟨κ, hκ_pos, hgap⟩ := exists_gap_on_infDist_ge hA1.hΓ_lt hA1.hgap_cont hA1.hgap_anti
      hA1.hgap_L hA1.hgap_U hε hAne
    have hunif := (tendstoInMeasure_iff_measureReal_norm.mp
      (tendstoInMeasure_sSup_sampleSensitivityValue_sub_pop P hA1 hA2)) (κ / 3) (by positivity)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (μ := P)
      fun ω hω ↦ ?_) hunif
    by_contra hlt
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_of_nonneg Metric.infDist_nonneg,
      not_le] at hω hlt
    have hf_cont : ContinuousOn
        (sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω) (probSimplex K) :=
      continuousOn_sampleSensitivityValue S hA1.hΓ_lt c_crit T_i ω
        (fun i _ ↦ hA2.hmean_cont i (ξ i ω)) (fun i _ ↦ hA2.hvar_cont i (ξ i ω))
    have hbdd : BddAbove ((fun w ↦ |sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w -
        popDesignSensitivity θ μ Γ_L Γ_U w|) '' probSimplex K) :=
      (isCompact_probSimplex K).bddAbove_image (hf_cont.sub hcont_tilde).abs
    rw [Real.norm_of_nonneg ((abs_nonneg _).trans (le_csSup hbdd ⟨wStar, hwStar, rfl⟩))] at hlt
    have hd_star : |sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω wStar -
        popDesignSensitivity θ μ Γ_L Γ_U wStar| < κ / 3 :=
      (le_csSup hbdd ⟨wStar, hwStar, rfl⟩).trans_lt hlt
    have hd_hat : |sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω (wHat n ω) -
        popDesignSensitivity θ μ Γ_L Γ_U (wHat n ω)| < κ / 3 :=
      (le_csSup hbdd ⟨wHat n ω, hw_mem n ω, rfl⟩).trans_lt hlt
    have hle_max : sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω wStar ≤
        sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω (wHat n ω) := by
      rw [hw_max n ω]
      exact le_csSup ((isCompact_probSimplex K).bddAbove_image hf_cont) ⟨wStar, hwStar, rfl⟩
    have hgap_hat := hgap (wHat n ω) (hw_mem n ω) hω
    rw [hgStar] at hd_star
    rw [abs_lt] at hd_star hd_hat
    linarith
  · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) tendsto_const_nhds
    have hemp : {ω | ε ≤ ‖Metric.infDist (wHat n ω) M - 0‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_of_nonneg Metric.infDist_nonneg,
        Set.mem_empty_iff_false, iff_false, not_le]
      by_contra hge
      push Not at hge
      exact hAne ⟨wHat n ω, hw_mem n ω, hge⟩
    rw [hemp]
    simp

/-- Convergence in probability to `optimalDirections` specialized to the canonical Borel measurable
maximizer `lexSampleMaximizer`. -/
theorem tendstoInMeasure_infDist_lexSampleMaximizer_optimalDirections
    {Ω ι : Type*} [MeasurableSpace Ω] {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {S : ℕ → Finset ι} {K : ℕ} {Γ_L Γ_U c_crit : ℝ}
    {ξ : ∀ i : ι, Ω → Ξ i}
    {scoreMap : ∀ i : ι, Ξ i → EuclideanSpace ℝ (Fin K)}
    {meanMap varMap : ∀ i : ι, EuclideanSpace ℝ (Fin K) → ℝ → Ξ i → ℝ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    (hA1 : DesignSensitivityRegularity P S Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2 : SampleSensitivityRegularity P S Γ_L Γ_U c_crit ξ scoreMap meanMap varMap νSq) :
    TendstoInMeasure P
      (fun n ω ↦ Metric.infDist
        (lexSampleMaximizer S Γ_L Γ_U c_crit
          (fun i ω' ↦ scoreMap i (ξ i ω'))
          (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
          (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω)
        (optimalDirections θ μ Γ_L Γ_U))
      atTop (fun _ ↦ 0) :=
  tendstoInMeasure_infDist_maximizer_optimalDirections P hA1 hA2
    (fun _ ω ↦ lexSampleMaximizer_mem_probSimplex S hA1.hK hA1.hΓ_lt c_crit _
      (fun i _ ω' ↦ hA2.hmean_cont i (ξ i ω')) (fun i _ ω' ↦ hA2.hvar_cont i (ξ i ω')) ω)
    (fun _ ω ↦ lexSampleMaximizer_eq_sSup S hA1.hK hA1.hΓ_lt c_crit _
      (fun i _ ω' ↦ hA2.hmean_cont i (ξ i ω')) (fun i _ ω' ↦ hA2.hvar_cont i (ξ i ω')) ω)

/-- On the planning subsample `S_plan` with planning critical value `c_plan`, any planning
maximizer $\widehat{\lambda}_p$ converges in probability in distance to the optimal direction set
$\mathcal{M}$: $\mathrm{dist}(\widehat{\lambda}_p, \mathcal{M}) \xrightarrow{p} 0$. -/
theorem planningMaximizer_dist_optimalDirections_tendstoInMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {S_plan : ℕ → Finset ι} {K : ℕ} {Γ_L Γ_U c_plan : ℝ}
    {ξ : ∀ i : ι, Ω → Ξ i}
    {scoreMap : ∀ i : ι, Ξ i → EuclideanSpace ℝ (Fin K)}
    {meanMap varMap : ∀ i : ι, EuclideanSpace ℝ (Fin K) → ℝ → Ξ i → ℝ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    (hA1_plan : DesignSensitivityRegularity P S_plan Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2_plan : SampleSensitivityRegularity P S_plan Γ_L Γ_U c_plan ξ scoreMap meanMap varMap νSq)
    {wHat_plan : ℕ → Ω → EuclideanSpace ℝ (Fin K)}
    (hw_mem : ∀ n ω, wHat_plan n ω ∈ probSimplex K)
    (hw_max : ∀ n ω, sampleSensitivityValue S_plan Γ_L Γ_U c_plan
      (fun i ω' ↦ scoreMap i (ξ i ω'))
      (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
      (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω (wHat_plan n ω) =
        sSup ((sampleSensitivityValue S_plan Γ_L Γ_U c_plan
          (fun i ω' ↦ scoreMap i (ξ i ω'))
          (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
          (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω) '' probSimplex K)) :
    TendstoInMeasure P
      (fun n ω ↦ Metric.infDist (wHat_plan n ω) (optimalDirections θ μ Γ_L Γ_U))
      atTop (fun _ ↦ 0) :=
  tendstoInMeasure_infDist_maximizer_optimalDirections P hA1_plan hA2_plan hw_mem hw_max

/-- Population design sensitivity evaluated at any planning maximizer converges in probability to
$\Gamma^\star$: $\widetilde{\Gamma}(\widehat{\lambda}_p) \xrightarrow{p} \Gamma^\star$. -/
theorem tendstoInMeasure_popDesignSensitivity_maximizer
    {Ω ι : Type*} [MeasurableSpace Ω] {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {S_plan : ℕ → Finset ι} {K : ℕ} {Γ_L Γ_U c_plan : ℝ}
    {ξ : ∀ i : ι, Ω → Ξ i}
    {scoreMap : ∀ i : ι, Ξ i → EuclideanSpace ℝ (Fin K)}
    {meanMap varMap : ∀ i : ι, EuclideanSpace ℝ (Fin K) → ℝ → Ξ i → ℝ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    (hA1_plan : DesignSensitivityRegularity P S_plan Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2_plan : SampleSensitivityRegularity P S_plan Γ_L Γ_U c_plan ξ scoreMap meanMap varMap νSq)
    {wHat_plan : ℕ → Ω → EuclideanSpace ℝ (Fin K)}
    (hw_mem : ∀ n ω, wHat_plan n ω ∈ probSimplex K)
    (hw_max : ∀ n ω, sampleSensitivityValue S_plan Γ_L Γ_U c_plan
      (fun i ω' ↦ scoreMap i (ξ i ω'))
      (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
      (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω (wHat_plan n ω) =
        sSup ((sampleSensitivityValue S_plan Γ_L Γ_U c_plan
          (fun i ω' ↦ scoreMap i (ξ i ω'))
          (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
          (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω) '' probSimplex K)) :
    TendstoInMeasure P
      (fun n ω ↦ popDesignSensitivity θ μ Γ_L Γ_U (wHat_plan n ω))
      atTop (fun _ ↦ maxDesignSensitivity θ μ Γ_L Γ_U) := by
  have hMne := optimalDirections_nonempty hA1_plan.hK hA1_plan.hΓ_lt hA1_plan.hgap_cont
    hA1_plan.hgap_anti hA1_plan.hgap_L hA1_plan.hgap_U
  have hunif_cont := (isCompact_probSimplex K).uniformContinuousOn_of_continuous
    (continuousOn_popDesignSensitivity hA1_plan.hΓ_lt hA1_plan.hgap_cont hA1_plan.hgap_anti
      hA1_plan.hgap_L hA1_plan.hgap_U)
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp hunif_cont ε hε
  have hdist_conv := (tendstoInMeasure_iff_measureReal_norm.mp
    (planningMaximizer_dist_optimalDirections_tendstoInMeasure P hA1_plan hA2_plan hw_mem hw_max))
    (δ / 2) (half_pos hδ_pos)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (μ := P)
    fun ω hω ↦ ?_) hdist_conv
  by_contra hlt
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_of_nonneg Metric.infDist_nonneg,
    not_le] at hlt
  obtain ⟨wStar, hwStarM, hd⟩ := (Metric.infDist_lt_iff hMne).mp hlt
  have hclose := huc (wHat_plan n ω) (hw_mem n ω) wStar hwStarM.1 (hd.trans (half_lt_self hδ_pos))
  rw [Real.dist_eq, hwStarM.2] at hclose
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
  exact hω.not_gt hclose

end SampleConvergence

end

end Papers.arxiv_2606_04416
