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

public import Papers.arxiv_2606_04416.MinimaxPayoff
public import Papers.arxiv_2606_04416.SampleMaximizerConvergence
public import Papers.arxiv_2606_04416.SampleSplittingFWER

/-!
# Equal Population Design Sensitivity of Whole-Sample and Split-Sample Procedures

Formalization of Theorem 2(ii) and the exact finite-sample minimax
`extendedPayoff` rejection equivalence from Section 4.3 and Appendix B of Bekerman, Mehta, Hasson,
Robinson, Small, and Fogarty (`arXiv:2606.04416v1`), proved under standard Lean axioms.

## Main declarations

- **Whole-sample and split-sample sensitivity value limits**
  (`wholeSampleSensitivityValue_tendstoInMeasure`,
  `splitSampleSensitivityValue_tendstoInMeasure`): both $\widehat{\Gamma}_w(\widehat{\lambda}_w)$
  and $\widehat{\Gamma}_a(\widehat{\lambda}_p)$ converge in probability to
  $\Gamma^\star = \max_{\lambda \in \Delta_+} \widetilde{\Gamma}(\lambda)$.
- **Asymptotic power transitions and equal design sensitivity**
  (`rejectionProb_tendsto_of_sampleSensitivity`,
  `wholeSampleRejection_tendsto_one_and_zero`,
  `wholeAndSplit_equal_designSensitivity`,
  `wholeAndSplit_equal_designSensitivity_lex`): for $\Gamma \in [\Gamma_L, \Gamma^\star)$, rejection
  probabilities of both the whole-sample minimax test and the sample-splitting test converge to `1`;
  for $\Gamma \in (\Gamma^\star, \Gamma_U]$, both converge to `0`.
- **Exact finite-sample `extendedPayoff` rejection equivalence**
  (`minimax_nonnegOrthant_gt_iff_exists_probSimplex`): exact equivalence between whole-sample
  minimax rejection over $\Lambda^+ \setminus \{0\}$ and directional maximin rejection over
  $\Delta_+$ on `sensitivityPolyhedron`.

## Source correspondence

- `main.tex` (`arXiv:2606.04416v1`), Section 4.3 (`Theorem 2(ii)`
  , lines 476--503) and Appendix B (lines 1904--1970).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_04416

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace

/-! ### 1. Equal Design Sensitivity of Whole-Sample and Split-Sample Tests -/

section WholeAndSplitPower

/-- Under `DesignSensitivityRegularity` and `SampleSensitivityRegularity` on `S_whole`, the
whole-sample sensitivity value evaluated at any whole-sample maximizer converges in probability to
the optimal population design sensitivity:
$\widehat{\Gamma}_w(\widehat{\lambda}_w) \xrightarrow{p} \Gamma^\star$. -/
theorem wholeSampleSensitivityValue_tendstoInMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {S_whole : ℕ → Finset ι} {K : ℕ} {Γ_L Γ_U c_whole : ℝ}
    {ξ : ∀ i : ι, Ω → Ξ i}
    {scoreMap : ∀ i : ι, Ξ i → EuclideanSpace ℝ (Fin K)}
    {meanMap varMap : ∀ i : ι, EuclideanSpace ℝ (Fin K) → ℝ → Ξ i → ℝ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    (hA1 : DesignSensitivityRegularity P S_whole Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2 : SampleSensitivityRegularity P S_whole Γ_L Γ_U c_whole ξ scoreMap meanMap varMap νSq)
    {wHat_whole : ℕ → Ω → EuclideanSpace ℝ (Fin K)}
    (hw_max : ∀ n ω, sampleSensitivityValue S_whole Γ_L Γ_U c_whole
      (fun i ω' ↦ scoreMap i (ξ i ω'))
      (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
      (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω (wHat_whole n ω) =
        sSup ((sampleSensitivityValue S_whole Γ_L Γ_U c_whole
          (fun i ω' ↦ scoreMap i (ξ i ω'))
          (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
          (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω) '' probSimplex K)) :
    TendstoInMeasure P
      (fun n ω ↦ sampleSensitivityValue S_whole Γ_L Γ_U c_whole
        (fun i ω' ↦ scoreMap i (ξ i ω'))
        (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
        (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω (wHat_whole n ω))
      atTop (fun _ ↦ maxDesignSensitivity θ μ Γ_L Γ_U) := by
  simp_rw [hw_max]
  exact tendstoInMeasure_sSup_sampleSensitivityValue P hA1 hA2

/-- When `S_plan` and `S_analysis` share the population limits `(θ, μ, νSq)`, evaluating the
analysis-sample sensitivity value at any planning maximizer $\widehat{\lambda}_p$ converges in
probability to $\Gamma^\star$:
$\widehat{\Gamma}_a(\widehat{\lambda}_p) \xrightarrow{p} \Gamma^\star$. -/
theorem splitSampleSensitivityValue_tendstoInMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {S_plan S_analysis : ℕ → Finset ι} {K : ℕ} {Γ_L Γ_U c_plan c_analysis : ℝ}
    {ξ : ∀ i : ι, Ω → Ξ i}
    {scoreMap : ∀ i : ι, Ξ i → EuclideanSpace ℝ (Fin K)}
    {meanMap varMap : ∀ i : ι, EuclideanSpace ℝ (Fin K) → ℝ → Ξ i → ℝ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    (hA1_plan : DesignSensitivityRegularity P S_plan Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2_plan : SampleSensitivityRegularity P S_plan Γ_L Γ_U c_plan ξ scoreMap meanMap varMap νSq)
    (hA1_ana : DesignSensitivityRegularity P S_analysis Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2_ana :
      SampleSensitivityRegularity P S_analysis Γ_L Γ_U c_analysis ξ scoreMap meanMap varMap νSq)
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
      (fun n ω ↦ sampleSensitivityValue S_analysis Γ_L Γ_U c_analysis
        (fun i ω' ↦ scoreMap i (ξ i ω'))
        (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
        (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω (wHat_plan n ω))
      atTop (fun _ ↦ maxDesignSensitivity θ μ Γ_L Γ_U) := by
  let T_i : ι → Ω → EuclideanSpace ℝ (Fin K) := fun i ω ↦ scoreMap i (ξ i ω)
  let μ_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ meanMap i w Γ (ξ i ω)
  let νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ varMap i w Γ (ξ i ω)
  have hcont_tilde := continuousOn_popDesignSensitivity hA1_ana.hΓ_lt hA1_ana.hgap_cont
    hA1_ana.hgap_anti hA1_ana.hgap_L hA1_ana.hgap_U
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have h1 := (tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_sSup_sampleSensitivityValue_sub_pop P hA1_ana hA2_ana)) (ε / 2)
    (half_pos hε)
  have h2 := (tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_popDesignSensitivity_maximizer P hA1_plan hA2_plan hw_mem hw_max))
    (ε / 2) (half_pos hε)
  have hsum0 : Tendsto (fun n ↦
      P.real {ω | ε / 2 ≤ ‖sSup ((fun w ↦
        |sampleSensitivityValue S_analysis Γ_L Γ_U c_analysis T_i μ_i νSq_i n ω w -
          popDesignSensitivity θ μ Γ_L Γ_U w|) '' probSimplex K) - 0‖} +
      P.real {ω | ε / 2 ≤ ‖popDesignSensitivity θ μ Γ_L Γ_U (wHat_plan n ω) -
        maxDesignSensitivity θ μ Γ_L Γ_U‖}) atTop (nhds 0) := by
    have h := h1.add h2
    rwa [add_zero] at h
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum0
  have hsub : {ω | ε ≤ ‖sampleSensitivityValue S_analysis Γ_L Γ_U c_analysis T_i μ_i νSq_i n ω
      (wHat_plan n ω) - maxDesignSensitivity θ μ Γ_L Γ_U‖} ⊆
      {ω | ε / 2 ≤ ‖sSup ((fun w ↦
        |sampleSensitivityValue S_analysis Γ_L Γ_U c_analysis T_i μ_i νSq_i n ω w -
          popDesignSensitivity θ μ Γ_L Γ_U w|) '' probSimplex K) - 0‖} ∪
      {ω | ε / 2 ≤ ‖popDesignSensitivity θ μ Γ_L Γ_U (wHat_plan n ω) -
        maxDesignSensitivity θ μ Γ_L Γ_U‖} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, not_or,
      not_le] at hω hnot
    rcases hnot with ⟨hlt1, hlt2⟩
    have hf_cont : ContinuousOn
        (sampleSensitivityValue S_analysis Γ_L Γ_U c_analysis T_i μ_i νSq_i n ω) (probSimplex K) :=
      continuousOn_sampleSensitivityValue S_analysis hA1_ana.hΓ_lt c_analysis T_i ω
        (fun i _ ↦ hA2_ana.hmean_cont i (ξ i ω)) (fun i _ ↦ hA2_ana.hvar_cont i (ξ i ω))
    have hbdd : BddAbove ((fun w ↦
        |sampleSensitivityValue S_analysis Γ_L Γ_U c_analysis T_i μ_i νSq_i n ω w -
          popDesignSensitivity θ μ Γ_L Γ_U w|) '' probSimplex K) :=
      (isCompact_probSimplex K).bddAbove_image (hf_cont.sub hcont_tilde).abs
    have hpt : |sampleSensitivityValue S_analysis Γ_L Γ_U c_analysis T_i μ_i νSq_i n ω
        (wHat_plan n ω) - popDesignSensitivity θ μ Γ_L Γ_U (wHat_plan n ω)| < ε / 2 :=
      ((le_csSup hbdd ⟨wHat_plan n ω, hw_mem n ω, rfl⟩).trans (le_abs_self _)).trans_lt hlt1
    have htri := abs_sub_le
      (sampleSensitivityValue S_analysis Γ_L Γ_U c_analysis T_i μ_i νSq_i n ω (wHat_plan n ω))
      (popDesignSensitivity θ μ Γ_L Γ_U (wHat_plan n ω))
      (maxDesignSensitivity θ μ Γ_L Γ_U)
    linarith
  exact (measureReal_mono (μ := P) hsub).trans (measureReal_union_le (μ := P) _ _)

private lemma measurableSet_pos_comp_simplex {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {Γ_L Γ_U : ℝ} (Ψ : Ω → EuclideanSpace ℝ (Fin K) → ℝ → ℝ)
    {Γ : ℝ} (hΓm : Γ ∈ Set.Icc Γ_L Γ_U)
    (hΨ_meas : ∀ w ∈ probSimplex K, Measurable (fun ω ↦ Ψ ω w Γ))
    (hΨ_cont : ∀ ω, ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ Ψ ω p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    {g : Ω → EuclideanSpace ℝ (Fin K)} (hg_meas : Measurable g)
    (hg_mem : ∀ ω, g ω ∈ probSimplex K) :
    MeasurableSet {ω | 0 < Ψ ω (g ω) Γ} :=
  measurableSet_lt measurable_const (measurable_comp_of_continuousOn_compact
    (isCompact_probSimplex K) hΨ_meas
    (fun ω ↦ (hΨ_cont ω).comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hu ↦ ⟨hu, hΓm⟩) hg_meas hg_mem)

/-- Sharp asymptotic power transition for any measurable direction selector `w_sel` whose
sample sensitivity value $\widehat{\Gamma}_s(w_n) \xrightarrow{p} \Gamma^\star$: rejection
probability converges to `1` for $\Gamma \in [\Gamma_L, \Gamma^\star)$ and to `0` for
$\Gamma \in (\Gamma^\star, \Gamma_U]$. -/
theorem rejectionProb_tendsto_of_sampleSensitivity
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
    {w_sel : ℕ → Ω → EuclideanSpace ℝ (Fin K)}
    (hw_meas : ∀ n, Measurable (w_sel n))
    (hw_mem : ∀ n ω, w_sel n ω ∈ probSimplex K)
    (hΓhat_conv : TendstoInMeasure P
      (fun n ω ↦ sampleSensitivityValue S Γ_L Γ_U c_crit
        (fun i ω' ↦ scoreMap i (ξ i ω'))
        (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
        (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω (w_sel n ω))
      atTop (fun _ ↦ maxDesignSensitivity θ μ Γ_L Γ_U)) :
    (∀ Γ ∈ Set.Ico Γ_L (maxDesignSensitivity θ μ Γ_L Γ_U),
      Tendsto (fun n ↦ P.real {ω | 0 < sampleCriterion S Γ_L Γ_U c_crit
        (fun i ω' ↦ scoreMap i (ξ i ω'))
        (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
        (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω (w_sel n ω) Γ}) atTop (nhds 1)) ∧
    (∀ Γ ∈ Set.Ioc (maxDesignSensitivity θ μ Γ_L Γ_U) Γ_U,
      Tendsto (fun n ↦ P.real {ω | 0 < sampleCriterion S Γ_L Γ_U c_crit
        (fun i ω' ↦ scoreMap i (ξ i ω'))
        (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
        (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω (w_sel n ω) Γ}) atTop (nhds 0)) := by
  let T_i : ι → Ω → EuclideanSpace ℝ (Fin K) := fun i ω ↦ scoreMap i (ξ i ω)
  let μ_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ meanMap i w Γ (ξ i ω)
  let νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ varMap i w Γ (ξ i ω)
  set Γstar := maxDesignSensitivity θ μ Γ_L Γ_U
  have hΓstar_Ioo := maxDesignSensitivity_mem_Ioo hA1.hK hA1.hΓ_lt hA1.hgap_cont hA1.hgap_anti
    hA1.hgap_L hA1.hgap_U
  have hgood_meas : ∀ n, MeasurableSet (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n) :=
    fun n ↦ measurableSet_goodSampleEvent S hA1.hK hA1.hΓ_lt.le c_crit n
      (fun i _ ↦ (hA2.hscore_meas i).comp (hA2.hξ_meas i))
      (fun i _ w _ Γ _ ↦ (hA2.hmean_meas i w Γ).comp (hA2.hξ_meas i))
      (fun i _ w _ Γ _ ↦ (hA2.hvar_meas i w Γ).comp (hA2.hξ_meas i))
      (fun i _ ω ↦ hA2.hmean_cont i (ξ i ω))
      (fun i _ ω ↦ hA2.hvar_cont i (ξ i ω))
  have huniv : P.real Set.univ = 1 := by simp [Measure.real]
  have hE_compl : Tendsto
      (fun n ↦ P.real (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)ᶜ) atTop (nhds 0) := by
    have heq : (fun n ↦ P.real (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)ᶜ) =
        fun n ↦ 1 - P.real (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n) :=
      funext fun n ↦ by rw [measureReal_compl (hgood_meas n), huniv]
    rw [heq]
    have hprob := tendsto_probReal_goodSampleEvent P hA1 hA2
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hprob
    rwa [sub_self] at h1
  have hrej_meas : ∀ {Γ : ℝ}, Γ ∈ Set.Icc Γ_L Γ_U → ∀ n,
      MeasurableSet {ω | 0 < sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω (w_sel n ω) Γ} :=
    fun {Γ} hΓm n ↦ measurableSet_pos_comp_simplex
      (sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n) hΓm
      (fun _ hw ↦ measurable_sampleCriterion S hA1.hK hA1.hΓ_lt.le c_crit n
        (fun i _ ↦ (hA2.hscore_meas i).comp (hA2.hξ_meas i))
        (fun i _ u _ r _ ↦ (hA2.hmean_meas i u r).comp (hA2.hξ_meas i))
        (fun i _ u _ r _ ↦ (hA2.hvar_meas i u r).comp (hA2.hξ_meas i))
        (fun i _ ω ↦ hA2.hvar_cont i (ξ i ω)) hw hΓm)
      (fun ω ↦ continuousOn_sampleCriterion S Γ_L Γ_U c_crit T_i ω
        (fun i _ ↦ hA2.hmean_cont i (ξ i ω)) (fun i _ ↦ hA2.hvar_cont i (ξ i ω)))
      (hw_meas n) (hw_mem n)
  refine ⟨fun Γ hΓ ↦ ?_, fun Γ hΓ ↦ ?_⟩
  · have hΓm : Γ ∈ Set.Icc Γ_L Γ_U := ⟨hΓ.1, hΓ.2.le.trans hΓstar_Ioo.2.le⟩
    set η : ℝ := (Γstar - Γ) / 2
    have hη : 0 < η := by dsimp [η]; linarith [hΓ.2]
    have hconv := (tendstoInMeasure_iff_measureReal_norm.mp hΓhat_conv) η hη
    have hsum0 : Tendsto (fun n ↦
        P.real (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)ᶜ +
          P.real {ω | η ≤ ‖sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω
            (w_sel n ω) - Γstar‖}) atTop (nhds 0) := by
      have h := hE_compl.add hconv
      rwa [add_zero] at h
    refine tendsto_probReal_compl_zero P (hrej_meas hΓm)
      (squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum0)
    have hsub : {ω | 0 < sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω (w_sel n ω) Γ}ᶜ ⊆
        (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)ᶜ ∪
          {ω | η ≤ ‖sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω
            (w_sel n ω) - Γstar‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, Real.norm_eq_abs,
        not_or, not_le] at hω hnot
      rcases hnot with ⟨hωE_not, hd⟩
      have hωE : ω ∈ goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n :=
        Classical.not_not.mp hωE_not
      rw [abs_lt] at hd
      have hlt_root : Γ < sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω
          (w_sel n ω) := by dsimp [η] at hd; linarith
      exact hω ((lt_sampleSensitivityValue_iff_pos S hA1.hΓ_lt c_crit T_i
        (fun i _ ↦ hA2.hmean_cont i (ξ i ω)) (fun i _ ↦ hA2.hvar_cont i (ξ i ω))
        hωE (hw_mem n ω) hΓm).mp hlt_root)
    exact (measureReal_mono (μ := P) hsub).trans (measureReal_union_le (μ := P) _ _)
  · have hΓm : Γ ∈ Set.Icc Γ_L Γ_U := ⟨hΓstar_Ioo.1.le.trans hΓ.1.le, hΓ.2⟩
    set η : ℝ := (Γ - Γstar) / 2
    have hη : 0 < η := by dsimp [η]; linarith [hΓ.1]
    have hconv := (tendstoInMeasure_iff_measureReal_norm.mp hΓhat_conv) η hη
    have hsum0 : Tendsto (fun n ↦
        P.real (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)ᶜ +
          P.real {ω | η ≤ ‖sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω
            (w_sel n ω) - Γstar‖}) atTop (nhds 0) := by
      have h := hE_compl.add hconv
      rwa [add_zero] at h
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum0
    have hsub : {ω | 0 < sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω (w_sel n ω) Γ} ⊆
        (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)ᶜ ∪
          {ω | η ≤ ‖sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω
            (w_sel n ω) - Γstar‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, Real.norm_eq_abs,
        not_or, not_le] at hω hnot
      rcases hnot with ⟨hωE_not, hd⟩
      have hωE : ω ∈ goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n :=
        Classical.not_not.mp hωE_not
      rw [abs_lt] at hd
      have hgt_root : sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω
          (w_sel n ω) < Γ := by dsimp [η] at hd; linarith
      have hneg := (sampleSensitivityValue_lt_iff_neg S hA1.hΓ_lt c_crit T_i
        (fun i _ ↦ hA2.hmean_cont i (ξ i ω)) (fun i _ ↦ hA2.hvar_cont i (ξ i ω))
        hωE (hw_mem n ω) hΓm).mp hgt_root
      linarith
    exact (measureReal_mono (μ := P) hsub).trans (measureReal_union_le (μ := P) _ _)

/-- Whole-sample minimax rejection (`∃ w ∈ probSimplex K, 0 < sampleCriterion ... w Γ`) converges
in probability to `1` on $[\Gamma_L, \Gamma^\star)$ and to `0` on $(\Gamma^\star, \Gamma_U]$. -/
theorem wholeSampleRejection_tendsto_one_and_zero
    {Ω ι : Type*} [MeasurableSpace Ω] {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {S_whole : ℕ → Finset ι} {K : ℕ} {Γ_L Γ_U c_whole : ℝ}
    {ξ : ∀ i : ι, Ω → Ξ i}
    {scoreMap : ∀ i : ι, Ξ i → EuclideanSpace ℝ (Fin K)}
    {meanMap varMap : ∀ i : ι, EuclideanSpace ℝ (Fin K) → ℝ → Ξ i → ℝ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    (hA1 : DesignSensitivityRegularity P S_whole Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2 : SampleSensitivityRegularity P S_whole Γ_L Γ_U c_whole ξ scoreMap meanMap varMap νSq) :
    (∀ Γ ∈ Set.Ico Γ_L (maxDesignSensitivity θ μ Γ_L Γ_U),
      Tendsto (fun n ↦ P.real {ω | ∃ w ∈ probSimplex K,
        0 < sampleCriterion S_whole Γ_L Γ_U c_whole
          (fun i ω' ↦ scoreMap i (ξ i ω'))
          (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
          (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω w Γ}) atTop (nhds 1)) ∧
    (∀ Γ ∈ Set.Ioc (maxDesignSensitivity θ μ Γ_L Γ_U) Γ_U,
      Tendsto (fun n ↦ P.real {ω | ∃ w ∈ probSimplex K,
        0 < sampleCriterion S_whole Γ_L Γ_U c_whole
          (fun i ω' ↦ scoreMap i (ξ i ω'))
          (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
          (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω w Γ}) atTop (nhds 0)) := by
  let T_i : ι → Ω → EuclideanSpace ℝ (Fin K) := fun i ω ↦ scoreMap i (ξ i ω)
  let μ_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ meanMap i w Γ (ξ i ω)
  let νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ varMap i w Γ (ξ i ω)
  let wHat := lexSampleMaximizer S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i
  have hw_meas : ∀ n, Measurable (wHat n) := fun n ↦
    measurable_lexSampleMaximizer S_whole hA1.hK hA1.hΓ_lt c_whole n
      (fun i _ ↦ (hA2.hscore_meas i).comp (hA2.hξ_meas i))
      (fun i _ w _ Γ _ ↦ (hA2.hmean_meas i w Γ).comp (hA2.hξ_meas i))
      (fun i _ w _ Γ _ ↦ (hA2.hvar_meas i w Γ).comp (hA2.hξ_meas i))
      (fun i _ ω ↦ hA2.hmean_cont i (ξ i ω))
      (fun i _ ω ↦ hA2.hvar_cont i (ξ i ω))
  have hw_mem : ∀ n ω, wHat n ω ∈ probSimplex K := fun n ω ↦
    lexSampleMaximizer_mem_probSimplex S_whole hA1.hK hA1.hΓ_lt c_whole T_i
      (fun i _ ω' ↦ hA2.hmean_cont i (ξ i ω')) (fun i _ ω' ↦ hA2.hvar_cont i (ξ i ω')) ω
  have hw_max : ∀ n ω, sampleSensitivityValue S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i n ω
      (wHat n ω) = sSup ((sampleSensitivityValue S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i n ω) ''
        probSimplex K) := fun n ω ↦
    lexSampleMaximizer_eq_sSup S_whole hA1.hK hA1.hΓ_lt c_whole T_i
      (fun i _ ω' ↦ hA2.hmean_cont i (ξ i ω')) (fun i _ ω' ↦ hA2.hvar_cont i (ξ i ω')) ω
  obtain ⟨hone, hzero⟩ := rejectionProb_tendsto_of_sampleSensitivity P hA1 hA2 hw_meas hw_mem
    (wholeSampleSensitivityValue_tendstoInMeasure P hA1 hA2 hw_max)
  have hΓstar_Ioo := maxDesignSensitivity_mem_Ioo hA1.hK hA1.hΓ_lt hA1.hgap_cont hA1.hgap_anti
    hA1.hgap_L hA1.hgap_U
  refine ⟨fun Γ hΓ ↦ ?_, fun Γ hΓ ↦ ?_⟩
  · have hle1 : ∀ n, P.real {ω | ∃ w ∈ probSimplex K,
        0 < sampleCriterion S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i n ω w Γ} ≤ 1 := fun n ↦ by
      have huniv : P.real Set.univ = 1 := by simp [Measure.real]
      exact huniv ▸ measureReal_mono (μ := P) (Set.subset_univ _)
    have hge : ∀ n, P.real {ω | 0 < sampleCriterion S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i n ω
        (wHat n ω) Γ} ≤ P.real {ω | ∃ w ∈ probSimplex K,
          0 < sampleCriterion S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i n ω w Γ} :=
      fun n ↦ measureReal_mono (μ := P) fun ω hpos ↦ ⟨wHat n ω, hw_mem n ω, hpos⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hone Γ hΓ) tendsto_const_nhds hge hle1
  · have hΓm : Γ ∈ Set.Icc Γ_L Γ_U := ⟨hΓstar_Ioo.1.le.trans hΓ.1.le, hΓ.2⟩
    have hgood_meas :
        ∀ n, MeasurableSet (goodSampleEvent S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i n) :=
      fun n ↦ measurableSet_goodSampleEvent S_whole hA1.hK hA1.hΓ_lt.le c_whole n
        (fun i _ ↦ (hA2.hscore_meas i).comp (hA2.hξ_meas i))
        (fun i _ w _ r _ ↦ (hA2.hmean_meas i w r).comp (hA2.hξ_meas i))
        (fun i _ w _ r _ ↦ (hA2.hvar_meas i w r).comp (hA2.hξ_meas i))
        (fun i _ ω ↦ hA2.hmean_cont i (ξ i ω))
        (fun i _ ω ↦ hA2.hvar_cont i (ξ i ω))
    have hE_compl : Tendsto
        (fun n ↦ P.real (goodSampleEvent S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i n)ᶜ)
        atTop (nhds 0) := by
      have huniv : P.real Set.univ = 1 := by simp [Measure.real]
      have heq : (fun n ↦ P.real (goodSampleEvent S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i n)ᶜ) =
          fun n ↦ 1 - P.real (goodSampleEvent S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i n) :=
        funext fun n ↦ by rw [measureReal_compl (hgood_meas n), huniv]
      rw [heq]
      have hp := tendsto_probReal_goodSampleEvent P hA1 hA2
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hp
      rwa [sub_self] at h1
    have hsum0 : Tendsto (fun n ↦
        P.real (goodSampleEvent S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i n)ᶜ +
          P.real {ω | 0 < sampleCriterion S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i n ω
            (wHat n ω) Γ}) atTop (nhds 0) := by
      have h := hE_compl.add (hzero Γ hΓ)
      rwa [add_zero] at h
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum0
    have hsub : {ω | ∃ w ∈ probSimplex K,
        0 < sampleCriterion S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i n ω w Γ} ⊆
        (goodSampleEvent S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i n)ᶜ ∪
          {ω | 0 < sampleCriterion S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i n ω (wHat n ω) Γ} := by
      rintro ω ⟨w, hw, hpos⟩
      by_cases hωE : ω ∈ goodSampleEvent S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i n
      · right
        have hlt_w := (lt_sampleSensitivityValue_iff_pos S_whole hA1.hΓ_lt c_whole T_i
          (fun i _ ↦ hA2.hmean_cont i (ξ i ω)) (fun i _ ↦ hA2.hvar_cont i (ξ i ω))
          hωE hw hΓm).mpr hpos
        have hf_cont : ContinuousOn
            (sampleSensitivityValue S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i n ω) (probSimplex K) :=
          continuousOn_sampleSensitivityValue S_whole hA1.hΓ_lt c_whole T_i ω
            (fun i _ ↦ hA2.hmean_cont i (ξ i ω)) (fun i _ ↦ hA2.hvar_cont i (ξ i ω))
        have hlt_hat : Γ < sampleSensitivityValue S_whole Γ_L Γ_U c_whole T_i μ_i νSq_i n ω
            (wHat n ω) := by
          rw [hw_max n ω]
          exact hlt_w.trans_le (le_csSup ((isCompact_probSimplex K).bddAbove_image hf_cont)
            ⟨w, hw, rfl⟩)
        exact (lt_sampleSensitivityValue_iff_pos S_whole hA1.hΓ_lt c_whole T_i
          (fun i _ ↦ hA2.hmean_cont i (ξ i ω)) (fun i _ ↦ hA2.hvar_cont i (ξ i ω))
          hωE (hw_mem n ω) hΓm).mp hlt_hat
      · exact Or.inl hωE
    exact (measureReal_mono (μ := P) hsub).trans (measureReal_union_le (μ := P) _ _)

/-- Under `DesignSensitivityRegularity` and `SampleSensitivityRegularity` on `S_whole`, `S_plan`,
and `S_analysis` with common population limits `(θ, μ, νSq)`, both the whole-sample minimax test
and the sample-splitting test share the exact same population design sensitivity
$\Gamma^\star = \max_{\lambda \in \Delta_+} \widetilde{\Gamma}(\lambda)$, rejecting with probability
converging to `1` on $[\Gamma_L, \Gamma^\star)$ and to `0` on $(\Gamma^\star, \Gamma_U]$. -/
theorem wholeAndSplit_equal_designSensitivity
    {Ω ι : Type*} [MeasurableSpace Ω] {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {S_whole S_plan S_analysis : ℕ → Finset ι} {K : ℕ} {Γ_L Γ_U c_whole c_plan c_analysis : ℝ}
    {ξ : ∀ i : ι, Ω → Ξ i}
    {scoreMap : ∀ i : ι, Ξ i → EuclideanSpace ℝ (Fin K)}
    {meanMap varMap : ∀ i : ι, EuclideanSpace ℝ (Fin K) → ℝ → Ξ i → ℝ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    (hA1_whole : DesignSensitivityRegularity P S_whole Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2_whole :
      SampleSensitivityRegularity P S_whole Γ_L Γ_U c_whole ξ scoreMap meanMap varMap νSq)
    (hA1_plan : DesignSensitivityRegularity P S_plan Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2_plan : SampleSensitivityRegularity P S_plan Γ_L Γ_U c_plan ξ scoreMap meanMap varMap νSq)
    (hA1_ana : DesignSensitivityRegularity P S_analysis Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2_ana :
      SampleSensitivityRegularity P S_analysis Γ_L Γ_U c_analysis ξ scoreMap meanMap varMap νSq)
    {wHat_plan : ℕ → Ω → EuclideanSpace ℝ (Fin K)}
    (hw_meas : ∀ n, Measurable (wHat_plan n))
    (hw_mem : ∀ n ω, wHat_plan n ω ∈ probSimplex K)
    (hw_max : ∀ n ω, sampleSensitivityValue S_plan Γ_L Γ_U c_plan
      (fun i ω' ↦ scoreMap i (ξ i ω'))
      (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
      (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω (wHat_plan n ω) =
        sSup ((sampleSensitivityValue S_plan Γ_L Γ_U c_plan
          (fun i ω' ↦ scoreMap i (ξ i ω'))
          (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
          (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω) '' probSimplex K)) :
    (∀ Γ ∈ Set.Ico Γ_L (maxDesignSensitivity θ μ Γ_L Γ_U),
      Tendsto (fun n ↦ P.real {ω | ∃ w ∈ probSimplex K,
        0 < sampleCriterion S_whole Γ_L Γ_U c_whole
          (fun i ω' ↦ scoreMap i (ξ i ω'))
          (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
          (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω w Γ}) atTop (nhds 1) ∧
      Tendsto (fun n ↦ P.real {ω | 0 < sampleCriterion S_analysis Γ_L Γ_U c_analysis
        (fun i ω' ↦ scoreMap i (ξ i ω'))
        (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
        (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω (wHat_plan n ω) Γ}) atTop (nhds 1)) ∧
    (∀ Γ ∈ Set.Ioc (maxDesignSensitivity θ μ Γ_L Γ_U) Γ_U,
      Tendsto (fun n ↦ P.real {ω | ∃ w ∈ probSimplex K,
        0 < sampleCriterion S_whole Γ_L Γ_U c_whole
          (fun i ω' ↦ scoreMap i (ξ i ω'))
          (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
          (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω w Γ}) atTop (nhds 0) ∧
      Tendsto (fun n ↦ P.real {ω | 0 < sampleCriterion S_analysis Γ_L Γ_U c_analysis
        (fun i ω' ↦ scoreMap i (ξ i ω'))
        (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
        (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω (wHat_plan n ω) Γ}) atTop (nhds 0)) := by
  obtain ⟨hw1, hw0⟩ := wholeSampleRejection_tendsto_one_and_zero P hA1_whole hA2_whole
  obtain ⟨hs1, hs0⟩ := rejectionProb_tendsto_of_sampleSensitivity P hA1_ana hA2_ana hw_meas hw_mem
    (splitSampleSensitivityValue_tendstoInMeasure P hA1_plan hA2_plan hA1_ana hA2_ana
      hw_mem hw_max)
  exact ⟨fun Γ hΓ ↦ ⟨hw1 Γ hΓ, hs1 Γ hΓ⟩, fun Γ hΓ ↦ ⟨hw0 Γ hΓ, hs0 Γ hΓ⟩⟩

/-- Specialization of `wholeAndSplit_equal_designSensitivity` to the canonical Borel measurable
planning-sample maximizer `lexSampleMaximizer`. -/
theorem wholeAndSplit_equal_designSensitivity_lex
    {Ω ι : Type*} [MeasurableSpace Ω] {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {S_whole S_plan S_analysis : ℕ → Finset ι} {K : ℕ} {Γ_L Γ_U c_whole c_plan c_analysis : ℝ}
    {ξ : ∀ i : ι, Ω → Ξ i}
    {scoreMap : ∀ i : ι, Ξ i → EuclideanSpace ℝ (Fin K)}
    {meanMap varMap : ∀ i : ι, EuclideanSpace ℝ (Fin K) → ℝ → Ξ i → ℝ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    (hA1_whole : DesignSensitivityRegularity P S_whole Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2_whole :
      SampleSensitivityRegularity P S_whole Γ_L Γ_U c_whole ξ scoreMap meanMap varMap νSq)
    (hA1_plan : DesignSensitivityRegularity P S_plan Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2_plan : SampleSensitivityRegularity P S_plan Γ_L Γ_U c_plan ξ scoreMap meanMap varMap νSq)
    (hA1_ana : DesignSensitivityRegularity P S_analysis Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2_ana :
      SampleSensitivityRegularity P S_analysis Γ_L Γ_U c_analysis ξ scoreMap meanMap varMap νSq) :
    let wHat_plan := lexSampleMaximizer S_plan Γ_L Γ_U c_plan
      (fun i ω' ↦ scoreMap i (ξ i ω'))
      (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
      (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω'))
    (∀ Γ ∈ Set.Ico Γ_L (maxDesignSensitivity θ μ Γ_L Γ_U),
      Tendsto (fun n ↦ P.real {ω | ∃ w ∈ probSimplex K,
        0 < sampleCriterion S_whole Γ_L Γ_U c_whole
          (fun i ω' ↦ scoreMap i (ξ i ω'))
          (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
          (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω w Γ}) atTop (nhds 1) ∧
      Tendsto (fun n ↦ P.real {ω | 0 < sampleCriterion S_analysis Γ_L Γ_U c_analysis
        (fun i ω' ↦ scoreMap i (ξ i ω'))
        (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
        (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω (wHat_plan n ω) Γ}) atTop (nhds 1)) ∧
    (∀ Γ ∈ Set.Ioc (maxDesignSensitivity θ μ Γ_L Γ_U) Γ_U,
      Tendsto (fun n ↦ P.real {ω | ∃ w ∈ probSimplex K,
        0 < sampleCriterion S_whole Γ_L Γ_U c_whole
          (fun i ω' ↦ scoreMap i (ξ i ω'))
          (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
          (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω w Γ}) atTop (nhds 0) ∧
      Tendsto (fun n ↦ P.real {ω | 0 < sampleCriterion S_analysis Γ_L Γ_U c_analysis
        (fun i ω' ↦ scoreMap i (ξ i ω'))
        (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
        (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω (wHat_plan n ω) Γ}) atTop (nhds 0)) := by
  intro wHat_plan
  exact wholeAndSplit_equal_designSensitivity P hA1_whole hA2_whole hA1_plan hA2_plan
    hA1_ana hA2_ana
    (fun n ↦ measurable_lexSampleMaximizer S_plan hA1_plan.hK hA1_plan.hΓ_lt c_plan n
      (fun i _ ↦ (hA2_plan.hscore_meas i).comp (hA2_plan.hξ_meas i))
      (fun i _ w _ r _ ↦ (hA2_plan.hmean_meas i w r).comp (hA2_plan.hξ_meas i))
      (fun i _ w _ r _ ↦ (hA2_plan.hvar_meas i w r).comp (hA2_plan.hξ_meas i))
      (fun i _ ω ↦ hA2_plan.hmean_cont i (ξ i ω))
      (fun i _ ω ↦ hA2_plan.hvar_cont i (ξ i ω)))
    (fun _ ω ↦ lexSampleMaximizer_mem_probSimplex S_plan hA1_plan.hK hA1_plan.hΓ_lt c_plan _
      (fun i _ ω' ↦ hA2_plan.hmean_cont i (ξ i ω'))
      (fun i _ ω' ↦ hA2_plan.hvar_cont i (ξ i ω')) ω)
    (fun _ ω ↦ lexSampleMaximizer_eq_sSup S_plan hA1_plan.hK hA1_plan.hΓ_lt c_plan _
      (fun i _ ω' ↦ hA2_plan.hmean_cont i (ξ i ω'))
      (fun i _ ω' ↦ hA2_plan.hvar_cont i (ξ i ω')) ω)

/-- Exact finite-sample minimax rejection equivalence on `sensitivityPolyhedron`: for `0 < K`,
`∀ i, 0 < n i`, and `1 ≤ Γ`, the whole-sample minimax `extendedPayoff` over
`nonnegOrthant K \ {0}` exceeds threshold `c` if and only if there exists a direction
`w ∈ probSimplex K` whose worst-case `extendedPayoff` over `sensitivityPolyhedron I n Γ` exceeds
`c`. -/
theorem minimax_nonnegOrthant_gt_iff_exists_probSimplex
    {I K : ℕ} {n : Fin I → ℕ}
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    (hK : 0 < K) (hI : ∀ i, 0 < n i) {Γ : ℝ} (hΓ : 1 ≤ Γ) (c : EReal) :
    c < sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) ''
        (nonnegOrthant K \ {0}))) '' sensitivityPolyhedron I n Γ) ↔
      ∃ w ∈ probSimplex K,
        c < sInf ((fun ϱ ↦ extendedPayoff q t w ϱ) '' sensitivityPolyhedron I n Γ) := by
  rw [minimax_nonnegOrthant_ne_zero_eq_probSimplex q t hK hI hΓ, lt_sSup_iff]
  exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hlt⟩ ↦ ⟨w, hw, hlt⟩, fun ⟨w, hw, hlt⟩ ↦ ⟨_, ⟨w, hw, rfl⟩, hlt⟩⟩

end WholeAndSplitPower

end

end Papers.arxiv_2606_04416
