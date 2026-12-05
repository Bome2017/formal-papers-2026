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

public import Papers.arxiv_2606_04416.StochasticFiniteNet

/-!
# Uniform Convergence of the Sample Sensitivity Criterion and High-Probability Root Well-Posedness

Formalization of $\mathbb{P}(B_s^\nu) \to 1$, uniform stochastic convergence
$\sup_{\Delta_+ \times [\Gamma_L, \Gamma_U]} |\Psi_s(\lambda, \Gamma) - \Psi(\lambda, \Gamma)|
\xrightarrow{p} 0$, and $\mathbb{P}(E_s) \to 1$ from Appendix B of Bekerman, Mehta, Hasson,
Robinson, Small, and Fogarty (`arXiv:2606.04416v1`), proved under standard Lean axioms.

## Main declarations

- **Variance positivity in probability** (`tendsto_probReal_posVarEvent`):
  $\mathbb{P}(B_s^\nu) \to 1$ under `(A1)` and `(A2)`.
- **Uniform convergence of the standardized sample criterion**
  (`tendstoInMeasure_sSup_sampleCriterion_sub_pop`):
  $\sup_{\Delta_+ \times [\Gamma_L, \Gamma_U]} |\Psi_s - \Psi| \xrightarrow{p} 0$.
- **High-probability root well-posedness** (`tendsto_probReal_goodSampleEvent`):
  $\mathbb{P}(E_s) \to 1$ under `(A1)` and `(A2)`.

## Source correspondence

- `main.tex` (`arXiv:2606.04416v1`), Appendix B (lines 1637--1717).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_04416

@[expose] public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace

/-! ### 1. Uniform Convergence of $\Psi_s \xrightarrow{p} \Psi$ and $\mathbb{P}(E_s) \to 1$ -/

section CriterionUniformConvergence

/-- Helper converting `P.real (A n)ᶜ → 0` into `P.real (A n) → 1` for measurable events. -/
theorem tendsto_probReal_compl_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (hcompl : Tendsto (fun n ↦ P.real (A n)ᶜ) atTop (nhds 0)) :
    Tendsto (fun n ↦ P.real (A n)) atTop (nhds 1) := by
  have huniv : P.real Set.univ = 1 := by simp [Measure.real]
  have heq : ∀ n, P.real (A n) = 1 - P.real (A n)ᶜ := fun n ↦ by
    rw [measureReal_compl (hA n), huniv, sub_sub_cancel]
  simp_rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl

private lemma continuousOn_popScore_of_regularity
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
    ContinuousOn θ (probSimplex K) := by
  let T_i : ι → Ω → EuclideanSpace ℝ (Fin K) := fun i ω ↦ scoreMap i (ξ i ω)
  have hT_aem : ∀ i, AEStronglyMeasurable (T_i i) P :=
    fun i ↦ ((hA2.hscore_meas i).comp (hA2.hξ_meas i)).aestronglyMeasurable
  have hT_L1 : ∀ i, Integrable (fun ω ↦ ‖T_i i ω‖) P :=
    fun i ↦ integrable_of_nonneg_rpow_integrable P (fun _ ↦ norm_nonneg _)
      (by linarith [hA2.hδ_pos]) (hA2.hT_int i)
  have hdet := detScoreAvg_tendsto_uniformOn P S hA1.hS_ne T_i hA2.hδ_pos hT_aem
    hA2.hT_int hA2.hT_mom hA1.hθ_pt
  refine Metric.continuousOn_iff.mpr fun w hw r hr ↦ ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hdet (r / 3) (by positivity))
  set B : ℝ := max 1 (((S N).card : ℝ)⁻¹ * ∑ i ∈ S N, ∫ ω, ‖T_i i ω‖ ∂P)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨r / (3 * B), by positivity, fun w' hw' hdist ↦ ?_⟩
  have hwN := hN N le_rfl w hw
  have hw'N := hN N le_rfl w' hw'
  have hlipN : |detScoreAvg P S T_i N w' - detScoreAvg P S T_i N w| ≤ B * dist w' w := by
    rw [detScoreAvg_apply, detScoreAvg_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), dist_eq_norm]
    have hsum : |∑ i ∈ S N, (∫ ω, ⟪w', T_i i ω⟫_ℝ ∂P - ∫ ω, ⟪w, T_i i ω⟫_ℝ ∂P)| ≤
        ∑ i ∈ S N, (∫ ω, ‖T_i i ω‖ ∂P) * ‖w' - w‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hint_u : ∀ u : EuclideanSpace ℝ (Fin K), Integrable (fun ω ↦ ⟪u, T_i i ω⟫_ℝ) P :=
        fun u ↦ ((hT_L1 i).const_mul ‖u‖).mono'
          ((continuous_const.inner continuous_id).measurable.comp
            ((hA2.hscore_meas i).comp (hA2.hξ_meas i))).aestronglyMeasurable
          (ae_of_all P fun ω ↦ by
            rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm u (T_i i ω))
      rw [← integral_sub (hint_u w') (hint_u w)]
      calc |∫ ω, (⟪w', T_i i ω⟫_ℝ - ⟪w, T_i i ω⟫_ℝ) ∂P|
          ≤ ∫ ω, |⟪w' - w, T_i i ω⟫_ℝ| ∂P := by
            simp_rw [← inner_sub_left]
            simpa using norm_integral_le_integral_norm (fun ω ↦ ⟪w' - w, T_i i ω⟫_ℝ)
        _ ≤ ∫ ω, ‖T_i i ω‖ * ‖w' - w‖ ∂P :=
            integral_mono (hint_u (w' - w)).abs ((hT_L1 i).mul_const _) fun ω ↦ by
              simpa [mul_comm] using abs_real_inner_le_norm (w' - w) (T_i i ω)
        _ = (∫ ω, ‖T_i i ω‖ ∂P) * ‖w' - w‖ := integral_mul_const _ _
    calc ((S N).card : ℝ)⁻¹ * |∑ i ∈ S N, (∫ ω, ⟪w', T_i i ω⟫_ℝ ∂P - ∫ ω, ⟪w, T_i i ω⟫_ℝ ∂P)|
        ≤ ((S N).card : ℝ)⁻¹ * ∑ i ∈ S N, (∫ ω, ‖T_i i ω‖ ∂P) * ‖w' - w‖ :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = (((S N).card : ℝ)⁻¹ * ∑ i ∈ S N, ∫ ω, ‖T_i i ω‖ ∂P) * ‖w' - w‖ := by
          rw [← Finset.sum_mul]; ring
      _ ≤ B * ‖w' - w‖ := mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _)
  have hmid : B * dist w' w < r / 3 := by
    calc B * dist w' w < B * (r / (3 * B)) := mul_lt_mul_of_pos_left hdist hB_pos
      _ = r / 3 := by field_simp [hB_pos.ne']
  rw [Real.dist_eq]
  have htri : |θ w' - θ w| ≤ |detScoreAvg P S T_i N w' - θ w'| +
      |detScoreAvg P S T_i N w' - detScoreAvg P S T_i N w| +
      |detScoreAvg P S T_i N w - θ w| := by
    have hid : θ w' - θ w = -(detScoreAvg P S T_i N w' - θ w') +
        (detScoreAvg P S T_i N w' - detScoreAvg P S T_i N w) +
        (detScoreAvg P S T_i N w - θ w) := by ring
    rw [hid]
    linarith [abs_add_le (-(detScoreAvg P S T_i N w' - θ w') +
        (detScoreAvg P S T_i N w' - detScoreAvg P S T_i N w))
        (detScoreAvg P S T_i N w - θ w),
      abs_add_le (-(detScoreAvg P S T_i N w' - θ w'))
        (detScoreAvg P S T_i N w' - detScoreAvg P S T_i N w),
      abs_neg (detScoreAvg P S T_i N w' - θ w')]
  linarith

/-- Under `DesignSensitivityRegularity` and `SampleSensitivityRegularity`, the sample variance
positivity event $B_s^\nu$ has probability converging to `1`: $P.\mathrm{real}(B_s^\nu) \to 1$. -/
theorem tendsto_probReal_posVarEvent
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
    Tendsto (fun n ↦ P.real (posVarEvent S Γ_L Γ_U
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) n)) atTop (nhds 1) := by
  let νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ varMap i w Γ (ξ i ω)
  let D : Set (EuclideanSpace ℝ (Fin K) × ℝ) := probSimplex K ×ˢ Set.Icc Γ_L Γ_U
  have hD_comp : IsCompact D := (isCompact_probSimplex K).prod isCompact_Icc
  have hD_ne : D.Nonempty := (probSimplex_nonempty hA1.hK).prod ⟨Γ_L, left_mem_Icc.mpr hA1.hΓ_lt.le⟩
  obtain ⟨p_min, hp_min, hmin⟩ := hD_comp.exists_isMinOn hD_ne hA2.hν_cont
  set m_ν : ℝ := νSq p_min.1 p_min.2
  have hm_pos : 0 < m_ν := hA2.hν_pos p_min.1 hp_min.1 p_min.2 hp_min.2
  have hvar_conv := (tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_sSup_sampleWorstVar_sub_pop P hA1 hA2)) (m_ν / 2) (by positivity)
  refine tendsto_probReal_compl_zero P
    (fun n ↦ measurableSet_posVarEvent S hA1.hK hA1.hΓ_lt.le n
      (fun i _ w _ Γ _ ↦ (hA2.hvar_meas i w Γ).comp (hA2.hξ_meas i))
      (fun i _ ω ↦ hA2.hvar_cont i (ξ i ω)))
    (squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_) hvar_conv)
  by_contra hlt
  simp only [Set.mem_ofPred_eq, sub_zero, not_le] at hlt
  have hbdd : BddAbove ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
      |sampleWorstVar S νSq_i n p.1 p.2 ω - νSq p.1 p.2|) '' D) :=
    hD_comp.bddAbove_image (((continuousOn_const.mul
      (continuousOn_sum_finset_real (S n) fun i _ ↦ hA2.hvar_cont i (ξ i ω))).sub hA2.hν_cont).abs)
  have h0 : 0 ≤ sSup ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
      |sampleWorstVar S νSq_i n p.1 p.2 ω - νSq p.1 p.2|) '' D) :=
    (abs_nonneg _).trans (le_csSup hbdd ⟨p_min, hp_min, rfl⟩)
  rw [Real.norm_of_nonneg h0] at hlt
  have hall : ∀ p ∈ D, m_ν / 2 ≤ sampleWorstVar S νSq_i n p.1 p.2 ω := by
    intro p hp
    have hle : |sampleWorstVar S νSq_i n p.1 p.2 ω - νSq p.1 p.2| < m_ν / 2 :=
      (le_csSup hbdd ⟨p, hp, rfl⟩).trans_lt hlt
    have hp_ge : m_ν ≤ νSq p.1 p.2 := hmin hp
    rw [abs_lt] at hle
    linarith
  have hinf_ge : m_ν / 2 ≤ sInf ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
      sampleWorstVar S νSq_i n p.1 p.2 ω) '' D) :=
    le_csInf (hD_ne.image _) fun _ ⟨p, hp, hy⟩ ↦ hy ▸ hall p hp
  exact hω (lt_of_lt_of_le (by positivity) hinf_ge)

/-- **Uniform stochastic convergence of the sample criterion $\Psi_s \xrightarrow{p} \Psi$**:
under `DesignSensitivityRegularity` and `SampleSensitivityRegularity`,
$\sup_{(\lambda, \Gamma) \in \Delta_+ \times [\Gamma_L, \Gamma_U]}
|\Psi_s(\lambda, \Gamma) - \Psi(\lambda, \Gamma)| \xrightarrow{p} 0$. -/
theorem tendstoInMeasure_sSup_sampleCriterion_sub_pop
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
      (fun n ω ↦ sSup ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        |sampleCriterion S Γ_L Γ_U c_crit
          (fun i ω' ↦ scoreMap i (ξ i ω'))
          (fun i w Γ ω' ↦ meanMap i w Γ (ξ i ω'))
          (fun i w Γ ω' ↦ varMap i w Γ (ξ i ω')) n ω p.1 p.2 -
          popCriterion θ μ νSq p.1 p.2|) '' (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)))
      atTop (fun _ ↦ 0) := by
  let T_i : ι → Ω → EuclideanSpace ℝ (Fin K) := fun i ω ↦ scoreMap i (ξ i ω)
  let μ_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ meanMap i w Γ (ξ i ω)
  let νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ varMap i w Γ (ξ i ω)
  let D : Set (EuclideanSpace ℝ (Fin K) × ℝ) := probSimplex K ×ˢ Set.Icc Γ_L Γ_U
  have hD_comp : IsCompact D := (isCompact_probSimplex K).prod isCompact_Icc
  have hD_ne : D.Nonempty := (probSimplex_nonempty hA1.hK).prod ⟨Γ_L, left_mem_Icc.mpr hA1.hΓ_lt.le⟩
  have hθ_cont : ContinuousOn θ (probSimplex K) := continuousOn_popScore_of_regularity P hA1 hA2
  have hμ_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ μ p.1 p.2) D := by
    have heq : ∀ p : EuclideanSpace ℝ (Fin K) × ℝ, μ p.1 p.2 = θ p.1 - popGap θ μ p.1 p.2 :=
      fun p ↦ by rw [popGap_apply]; ring
    exact ((hθ_cont.comp continuousOn_fst
      fun (p : EuclideanSpace ℝ (Fin K) × ℝ) (hp : p ∈ D) ↦ hp.1).sub hA1.hgap_cont).congr
      fun p _ ↦ heq p
  have hΨ_pop_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
      popCriterion θ μ νSq p.1 p.2) D :=
    continuousOn_popCriterion hA1.hgap_cont hA2.hν_cont hA2.hν_pos
  obtain ⟨p_min, hp_min, hmin_ν⟩ := hD_comp.exists_isMinOn hD_ne hA2.hν_cont
  set m_ν : ℝ := νSq p_min.1 p_min.2
  have hm_pos : 0 < m_ν := hA2.hν_pos p_min.1 hp_min.1 p_min.2 hp_min.2
  obtain ⟨p_max, hp_max, hmax_g⟩ := hD_comp.exists_isMaxOn hD_ne hA1.hgap_cont.abs
  set M_g : ℝ := max 1 |popGap θ μ p_max.1 p_max.2|
  have hMg_pos : 0 < M_g := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  set τ₁ : ℝ := ε * √(m_ν / 2) / 8
  have hτ₁_pos : 0 < τ₁ := by dsimp [τ₁]; positivity
  set τ₂ : ℝ := min (m_ν / 2) (ε * √(m_ν / 2) * m_ν / (4 * M_g))
  have hτ₂_pos : 0 < τ₂ := lt_min (by positivity) (by positivity)
  have hT_conv := (tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_sSup_sampleScoreAvg_sub_pop P hA1 hA2)) τ₁ hτ₁_pos
  have hμ_conv := (tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_sSup_sampleWorstMean_sub_pop P hA1 hA2)) τ₁ hτ₁_pos
  have hν_conv := (tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_sSup_sampleWorstVar_sub_pop P hA1 hA2)) τ₂ hτ₂_pos
  have hcrit_zero : Tendsto (fun n ↦ |c_crit| / √((S n).card : ℝ)) atTop (nhds 0) := by
    have hsqrt_top : Tendsto (fun n ↦ √((S n).card : ℝ)) atTop atTop :=
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun x hx ↦ by
        calc b ≤ max 0 b := le_max_right 0 b
          _ = √(max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
          _ ≤ √x := Real.sqrt_le_sqrt hx⟩).comp (tendsto_natCast_atTop_atTop.comp hA1.hS_card)
    simpa [div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsqrt_top)
  obtain ⟨N_c, hNc⟩ := Metric.tendsto_atTop.mp hcrit_zero (ε / 4) (by positivity)
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hT_conv (η / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hμ_conv (η / 3) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hν_conv (η / 3) (by positivity)
  refine ⟨max (max N_c N₁) (max N₂ N₃), fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hcrit_lt : |c_crit| / √((S n).card : ℝ) < ε / 4 := by
    have hd := hNc n ((le_max_left _ _).trans (le_of_max_le_left hn))
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))] at hd
  let E₁ : Set Ω := {ω | τ₁ ≤ ‖sSup ((fun w ↦
    |sampleScoreAvg S T_i n w ω - θ w|) '' probSimplex K) - 0‖}
  let E₂ : Set Ω := {ω | τ₁ ≤ ‖sSup ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
    |sampleWorstMean S μ_i n p.1 p.2 ω - μ p.1 p.2|) '' D) - 0‖}
  let E₃ : Set Ω := {ω | τ₂ ≤ ‖sSup ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
    |sampleWorstVar S νSq_i n p.1 p.2 ω - νSq p.1 p.2|) '' D) - 0‖}
  have hsub : {ω | ε ≤ ‖sSup ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
      |sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω p.1 p.2 -
        popCriterion θ μ νSq p.1 p.2|) '' D) - 0‖} ⊆ E₁ ∪ (E₂ ∪ E₃) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, E₁, E₂, E₃, Set.mem_ofPred_eq, sub_zero, not_or, not_le] at hnot
    rcases hnot with ⟨hlt1, ⟨hlt2, hlt3⟩⟩
    have hbdd_T : BddAbove ((fun w ↦ |sampleScoreAvg S T_i n w ω - θ w|) '' probSimplex K) :=
      (isCompact_probSimplex K).bddAbove_image (((continuous_const.mul
        (continuous_sum_finset_real (S n) fun i _ ↦
          continuous_id.inner continuous_const)).continuousOn.sub hθ_cont).abs)
    have hbdd_μ : BddAbove ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        |sampleWorstMean S μ_i n p.1 p.2 ω - μ p.1 p.2|) '' D) :=
      hD_comp.bddAbove_image (((continuousOn_const.mul
        (continuousOn_sum_finset_real (S n) fun i _ ↦ hA2.hmean_cont i (ξ i ω))).sub hμ_cont).abs)
    have hbdd_ν : BddAbove ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        |sampleWorstVar S νSq_i n p.1 p.2 ω - νSq p.1 p.2|) '' D) :=
      hD_comp.bddAbove_image (((continuousOn_const.mul
        (continuousOn_sum_finset_real (S n) fun i _ ↦ hA2.hvar_cont i (ξ i ω))).sub
        hA2.hν_cont).abs)
    rw [Real.norm_of_nonneg ((abs_nonneg _).trans
      (le_csSup hbdd_T ⟨p_min.1, hp_min.1, rfl⟩))] at hlt1
    rw [Real.norm_of_nonneg ((abs_nonneg _).trans (le_csSup hbdd_μ ⟨p_min, hp_min, rfl⟩))] at hlt2
    rw [Real.norm_of_nonneg ((abs_nonneg _).trans (le_csSup hbdd_ν ⟨p_min, hp_min, rfl⟩))] at hlt3
    have hvn_ge : ∀ p ∈ D, m_ν / 2 ≤ sampleWorstVar S νSq_i n p.1 p.2 ω := by
      intro p hp
      have hv_lt : |sampleWorstVar S νSq_i n p.1 p.2 ω - νSq p.1 p.2| < m_ν / 2 :=
        ((le_csSup hbdd_ν ⟨p, hp, rfl⟩).trans_lt hlt3).trans_le (min_le_left _ _)
      have hp_min_le : m_ν ≤ νSq p.1 p.2 := hmin_ν hp
      rw [abs_lt] at hv_lt
      linarith
    have hω_pos : ω ∈ posVarEvent S Γ_L Γ_U νSq_i n :=
      lt_of_lt_of_le (by positivity : 0 < m_ν / 2)
        (le_csInf (hD_ne.image _) fun _ ⟨p, hp, hy⟩ ↦ hy ▸ hvn_ge p hp)
    have hall_Ψ : ∀ p ∈ D, |sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω p.1 p.2 -
        popCriterion θ μ νSq p.1 p.2| ≤ 3 * ε / 4 := by
      intro p hp
      rw [sampleCriterion_of_mem_posVarEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i hω_pos,
        popCriterion_apply]
      set g_n : ℝ := sampleScoreAvg S T_i n p.1 ω - sampleWorstMean S μ_i n p.1 p.2 ω
      set g : ℝ := θ p.1 - μ p.1 p.2
      set v_n : ℝ := sampleWorstVar S νSq_i n p.1 p.2 ω
      set v : ℝ := νSq p.1 p.2
      have hvn_pos : 0 < v_n := lt_of_lt_of_le (by positivity) (hvn_ge p hp)
      have hv_pos : 0 < v := hA2.hν_pos p.1 hp.1 p.2 hp.2
      have hsqrt_vn : √(m_ν / 2) ≤ √v_n := Real.sqrt_le_sqrt (hvn_ge p hp)
      have hsqrt_vn_pos : 0 < √v_n := Real.sqrt_pos.mpr hvn_pos
      have hsqrt_v_pos : 0 < √v := Real.sqrt_pos.mpr hv_pos
      have hT_p : |sampleScoreAvg S T_i n p.1 ω - θ p.1| < τ₁ :=
        (le_csSup hbdd_T ⟨p.1, hp.1, rfl⟩).trans_lt hlt1
      have hμ_p : |sampleWorstMean S μ_i n p.1 p.2 ω - μ p.1 p.2| < τ₁ :=
        (le_csSup hbdd_μ ⟨p, hp, rfl⟩).trans_lt hlt2
      have hgn_diff : |g_n - g| ≤ 2 * τ₁ := by
        have hid : g_n - g = (sampleScoreAvg S T_i n p.1 ω - θ p.1) -
            (sampleWorstMean S μ_i n p.1 p.2 ω - μ p.1 p.2) := by dsimp [g_n, g]; ring
        rw [hid]
        linarith [abs_sub (sampleScoreAvg S T_i n p.1 ω - θ p.1)
          (sampleWorstMean S μ_i n p.1 p.2 ω - μ p.1 p.2)]
      have hterm1 : |g_n - g| / √v_n ≤ ε / 4 := by
        have hsm : 0 < √(m_ν / 2) := Real.sqrt_pos.mpr (by positivity)
        calc |g_n - g| / √v_n ≤ (2 * τ₁) / √(m_ν / 2) :=
              div_le_div₀ (by positivity) hgn_diff hsm hsqrt_vn
          _ = ε / 4 := by dsimp [τ₁]; field_simp [hsm.ne']; ring
      have hv_p : |v_n - v| ≤ τ₂ := (le_csSup hbdd_ν ⟨p, hp, rfl⟩).trans hlt3.le
      have hsqrt_diff : |√v - √v_n| ≤ |v_n - v| / √v := by
        rw [le_div_iff₀ hsqrt_v_pos]
        have hprod : |√v - √v_n| * (√v + √v_n) = |v - v_n| := by
          rw [← abs_of_pos (add_pos hsqrt_v_pos hsqrt_vn_pos), ← abs_mul]
          congr 1
          nlinarith [Real.mul_self_sqrt hv_pos.le, Real.mul_self_sqrt hvn_pos.le]
        rw [abs_sub_comm v_n v, ← hprod]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have hg_le : |g| ≤ M_g := (hmax_g hp).trans (le_max_right 1 _)
      have hterm2 : |g| * (|√v - √v_n| / (√v_n * √v)) ≤ ε / 4 := by
        have hsm : 0 < √(m_ν / 2) := Real.sqrt_pos.mpr (by positivity)
        have hden : √(m_ν / 2) * m_ν ≤ √v_n * v :=
          mul_le_mul hsqrt_vn (hmin_ν hp) hm_pos.le hsqrt_vn_pos.le
        have hinv_diff : |√v - √v_n| / (√v_n * √v) ≤ τ₂ / (√(m_ν / 2) * m_ν) := by
          calc |√v - √v_n| / (√v_n * √v)
              ≤ (|v_n - v| / √v) / (√v_n * √v) :=
                div_le_div_of_nonneg_right hsqrt_diff (by positivity)
            _ = |v_n - v| / (√v_n * (√v * √v)) := by rw [div_div]; ring
            _ = |v_n - v| / (√v_n * v) := by rw [Real.mul_self_sqrt hv_pos.le]
            _ ≤ τ₂ / (√(m_ν / 2) * m_ν) := div_le_div₀ hτ₂_pos.le hv_p (by positivity) hden
        calc |g| * (|√v - √v_n| / (√v_n * √v))
            ≤ M_g * (τ₂ / (√(m_ν / 2) * m_ν)) :=
              mul_le_mul hg_le hinv_diff (by positivity) hMg_pos.le
          _ ≤ M_g * ((ε * √(m_ν / 2) * m_ν / (4 * M_g)) / (√(m_ν / 2) * m_ν)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)) hMg_pos.le
          _ = ε / 4 := by field_simp [hMg_pos.ne', hsm.ne', hm_pos.ne']
      have hdecomp : (g_n / √v_n - c_crit / √((S n).card : ℝ)) - g / √v =
          (g_n - g) / √v_n + g * (√v - √v_n) / (√v_n * √v) - c_crit / √((S n).card : ℝ) := by
        field_simp [hsqrt_vn_pos.ne', hsqrt_v_pos.ne']
        ring
      rw [hdecomp]
      have htri : |(g_n - g) / √v_n + g * (√v - √v_n) / (√v_n * √v) -
          c_crit / √((S n).card : ℝ)| ≤
          |g_n - g| / √v_n + |g| * (|√v - √v_n| / (√v_n * √v)) +
            |c_crit| / √((S n).card : ℝ) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_div, abs_of_pos hsqrt_vn_pos]
          · rw [mul_div_assoc, abs_mul, abs_div,
              abs_of_pos (mul_pos hsqrt_vn_pos hsqrt_v_pos)]
        · rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      linarith
    have hbdd_Ψ : BddAbove ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        |sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω p.1 p.2 -
          popCriterion θ μ νSq p.1 p.2|) '' D) :=
      hD_comp.bddAbove_image (((continuousOn_sampleCriterion S Γ_L Γ_U c_crit T_i ω
        (fun i _ ↦ hA2.hmean_cont i (ξ i ω))
        (fun i _ ↦ hA2.hvar_cont i (ξ i ω))).sub hΨ_pop_cont).abs)
    have h0_Ψ : 0 ≤ sSup ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        |sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω p.1 p.2 -
          popCriterion θ μ νSq p.1 p.2|) '' D) :=
      (abs_nonneg _).trans (le_csSup hbdd_Ψ ⟨p_min, hp_min, rfl⟩)
    have hsup_le : sSup ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        |sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω p.1 p.2 -
          popCriterion θ μ νSq p.1 p.2|) '' D) ≤ 3 * ε / 4 :=
      csSup_le (hD_ne.image _) fun _ ⟨p, hp, hy⟩ ↦ hy ▸ hall_Ψ p hp
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_of_nonneg h0_Ψ] at hω
    linarith
  have hd1 := hN₁ n ((le_max_right _ _).trans (le_of_max_le_left hn))
  have hd2 := hN₂ n ((le_max_left _ _).trans (le_of_max_le_right hn))
  have hd3 := hN₃ n ((le_max_right _ _).trans (le_of_max_le_right hn))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd1 hd2 hd3
  have hm := measureReal_mono (μ := P) hsub
  have hu1 := measureReal_union_le (μ := P) E₁ (E₂ ∪ E₃)
  have hu2 := measureReal_union_le (μ := P) E₂ E₃
  linarith

/-- **High-probability root-well-posedness**: under `DesignSensitivityRegularity` and
`SampleSensitivityRegularity`, the event `goodSampleEvent` satisfies
$P.\mathrm{real}(E_s) \to 1$. -/
theorem tendsto_probReal_goodSampleEvent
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
    Tendsto (fun n ↦ P.real (goodSampleEvent S Γ_L Γ_U c_crit
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) n)) atTop (nhds 1) := by
  let T_i : ι → Ω → EuclideanSpace ℝ (Fin K) := fun i ω ↦ scoreMap i (ξ i ω)
  let μ_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ meanMap i w Γ (ξ i ω)
  let νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ varMap i w Γ (ξ i ω)
  let D : Set (EuclideanSpace ℝ (Fin K) × ℝ) := probSimplex K ×ˢ Set.Icc Γ_L Γ_U
  have hD_comp : IsCompact D := (isCompact_probSimplex K).prod isCompact_Icc
  have hD_ne : D.Nonempty := (probSimplex_nonempty hA1.hK).prod ⟨Γ_L, left_mem_Icc.mpr hA1.hΓ_lt.le⟩
  obtain ⟨η_L, hηL_pos, η_U, hηU_pos, hpopL, hpopU⟩ := exists_endpoint_margins_pos
    hA1.hK hA1.hΓ_lt.le hA1.hgap_cont hA2.hν_cont hA2.hν_pos hA1.hgap_L hA1.hgap_U
  set η₀ : ℝ := min η_L η_U / 2
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; positivity
  let A_anti : ℕ → Set Ω := fun n ↦ {ω | ∀ w ∈ probSimplex K,
    StrictAntiOn (sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w) (Set.Icc Γ_L Γ_U)}
  have hA_eq : ∀ n, A_anti n = {ω | ω ∈ posVarEvent S Γ_L Γ_U νSq_i n ∧
      ∀ w ∈ probSimplex K,
        StrictAntiOn (sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w)
          (Set.Icc Γ_L Γ_U)} := by
    intro n
    ext ω
    simp only [A_anti, Set.mem_ofPred_eq]
    refine ⟨fun hanti ↦ ⟨?_, hanti⟩, fun h ↦ h.2⟩
    by_contra hnotB
    obtain ⟨w₀, hw₀⟩ := probSimplex_nonempty hA1.hK
    have hlt := hanti w₀ hw₀ (left_mem_Icc.mpr hA1.hΓ_lt.le) (right_mem_Icc.mpr hA1.hΓ_lt.le)
      hA1.hΓ_lt
    rw [sampleCriterion_of_notMem_posVarEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i hnotB,
      sampleCriterion_of_notMem_posVarEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i hnotB] at hlt
    exact lt_irrefl 0 hlt
  have hA_meas : ∀ n, MeasurableSet (A_anti n) := fun n ↦ by
    rw [hA_eq n]
    exact measurableSet_forall_strictAntiOn hA1.hK
      (measurableSet_posVarEvent S hA1.hK hA1.hΓ_lt.le n
        (fun i _ w _ Γ _ ↦ (hA2.hvar_meas i w Γ).comp (hA2.hξ_meas i))
        (fun i _ ω ↦ hA2.hvar_cont i (ξ i ω)))
      (fun w hw Γ hΓm ↦ measurable_sampleCriterion S hA1.hK hA1.hΓ_lt.le c_crit n
        (fun i _ ↦ (hA2.hscore_meas i).comp (hA2.hξ_meas i))
        (fun i _ w' _ Γ' _ ↦ (hA2.hmean_meas i w' Γ').comp (hA2.hξ_meas i))
        (fun i _ w' _ Γ' _ ↦ (hA2.hvar_meas i w' Γ').comp (hA2.hξ_meas i))
        (fun i _ ω ↦ hA2.hvar_cont i (ξ i ω)) hw hΓm)
      fun ω _ ↦ continuousOn_sampleCriterion S Γ_L Γ_U c_crit T_i ω
        (fun i _ ↦ hA2.hmean_cont i (ξ i ω)) (fun i _ ↦ hA2.hvar_cont i (ξ i ω))
  have huniv : P.real Set.univ = 1 := by simp [Measure.real]
  have hA_compl : Tendsto (fun n ↦ P.real (A_anti n)ᶜ) atTop (nhds 0) := by
    have heq : (fun n ↦ P.real (A_anti n)ᶜ) = fun n ↦ 1 - P.real (A_anti n) :=
      funext fun n ↦ by rw [measureReal_compl (hA_meas n), huniv]
    rw [heq]
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hA2.hΨ_anti_prob
    rwa [sub_self] at h1
  have hΨ_conv := (tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_sSup_sampleCriterion_sub_pop P hA1 hA2)) η₀ hη₀_pos
  have hgood_meas : ∀ n,
      MeasurableSet (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n) := fun n ↦
    measurableSet_goodSampleEvent S hA1.hK hA1.hΓ_lt.le c_crit n
      (fun i _ ↦ (hA2.hscore_meas i).comp (hA2.hξ_meas i))
      (fun i _ w _ Γ _ ↦ (hA2.hmean_meas i w Γ).comp (hA2.hξ_meas i))
      (fun i _ w _ Γ _ ↦ (hA2.hvar_meas i w Γ).comp (hA2.hξ_meas i))
      (fun i _ ω ↦ hA2.hmean_cont i (ξ i ω))
      (fun i _ ω ↦ hA2.hvar_cont i (ξ i ω))
  have hsum0 : Tendsto (fun n ↦ P.real (A_anti n)ᶜ +
      P.real {ω | η₀ ≤ ‖sSup ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        |sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω p.1 p.2 -
          popCriterion θ μ νSq p.1 p.2|) '' D) - 0‖}) atTop (nhds 0) := by
    have h := hA_compl.add hΨ_conv
    rwa [add_zero] at h
  refine tendsto_probReal_compl_zero P hgood_meas
    (squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum0)
  have hsub : (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)ᶜ ⊆
      (A_anti n)ᶜ ∪ {ω | η₀ ≤ ‖sSup ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        |sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω p.1 p.2 -
          popCriterion θ μ νSq p.1 p.2|) '' D) - 0‖} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, sub_zero, not_or,
      not_le] at hnot
    rcases hnot with ⟨hωA_not, hltΨ⟩
    have hωA : ω ∈ A_anti n := Classical.not_not.mp hωA_not
    have hωB : ω ∈ posVarEvent S Γ_L Γ_U νSq_i n := ((Set.ext_iff.mp (hA_eq n) ω).mp hωA).1
    have hbdd_Ψ : BddAbove ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        |sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω p.1 p.2 -
          popCriterion θ μ νSq p.1 p.2|) '' D) :=
      hD_comp.bddAbove_image (((continuousOn_sampleCriterion S Γ_L Γ_U c_crit T_i ω
        (fun i _ ↦ hA2.hmean_cont i (ξ i ω)) (fun i _ ↦ hA2.hvar_cont i (ξ i ω))).sub
        (continuousOn_popCriterion hA1.hgap_cont hA2.hν_cont hA2.hν_pos)).abs)
    obtain ⟨p₀, hp₀⟩ := id hD_ne
    rw [Real.norm_of_nonneg ((abs_nonneg _).trans (le_csSup hbdd_Ψ ⟨p₀, hp₀, rfl⟩))] at hltΨ
    have hinf_pos : 0 < sInf ((fun w ↦
        sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γ_L) '' probSimplex K) := by
      refine lt_of_lt_of_le hη₀_pos (le_csInf ((probSimplex_nonempty hA1.hK).image _) ?_)
      rintro _ ⟨w, hw, rfl⟩
      have hd : |sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γ_L -
          popCriterion θ μ νSq w Γ_L| < η₀ :=
        (le_csSup hbdd_Ψ ⟨(w, Γ_L), ⟨hw, left_mem_Icc.mpr hA1.hΓ_lt.le⟩, rfl⟩).trans_lt hltΨ
      have hge := hpopL w hw
      have hηL_ge : 2 * η₀ ≤ η_L := by dsimp [η₀]; linarith [min_le_left η_L η_U]
      rw [abs_lt] at hd
      linarith
    have hsup_neg : sSup ((fun w ↦
        sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γ_U) '' probSimplex K) < 0 := by
      refine lt_of_le_of_lt (csSup_le ((probSimplex_nonempty hA1.hK).image _) ?_)
        (neg_lt_zero.mpr hη₀_pos)
      rintro _ ⟨w, hw, rfl⟩
      have hd : |sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γ_U -
          popCriterion θ μ νSq w Γ_U| < η₀ :=
        (le_csSup hbdd_Ψ ⟨(w, Γ_U), ⟨hw, right_mem_Icc.mpr hA1.hΓ_lt.le⟩, rfl⟩).trans_lt hltΨ
      have hle := hpopU w hw
      have hηU_ge : 2 * η₀ ≤ η_U := by dsimp [η₀]; linarith [min_le_right η_L η_U]
      rw [abs_lt] at hd
      linarith
    exact hω ⟨hωB, hωA, hinf_pos, hsup_neg⟩
  exact (measureReal_mono (μ := P) hsub).trans (measureReal_union_le (μ := P) _ _)

end CriterionUniformConvergence

end

end Papers.arxiv_2606_04416
