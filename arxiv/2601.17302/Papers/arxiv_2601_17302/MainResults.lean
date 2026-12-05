module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John H. J. Einmahl, Yi He, "Tighter
   confidence intervals for quantiles of heterogeneous data", arXiv:2601.17302,
   https://arxiv.org/abs/2601.17302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Papers.arxiv_2601_17302.BinomialVariance
public import Papers.arxiv_2601_17302.EmpiricalRate

/-!
# Ratio Consistency, Studentized Central Limit Theorem, and Confidence Interval Coverage

Formalizes the main asymptotic inference results from Sections 2 and 4 of Einmahl and He
(`arXiv:2601.17302v1`) under standard Lean axioms:

- **Proposition 1**: ratio consistency
  $\widehat{V}(\tau) / V_n(\tau) \xrightarrow{p} 1$ and its square-root corollary
  $\sqrt{\widehat{V}(\tau) / V_n(\tau)} \xrightarrow{p} 1$.
- **Equation (1)**: Lindeberg central limit theorem
  $\sqrt{n / V_n(\tau)}(\widehat{F}(\bar{Q}_n(\tau)) - \tau) \xrightarrow{d} \mathcal{N}(0, 1)$.
- **Theorem 1**: studentized central limit theorem
  $\sqrt{n / \widehat{V}(\tau)}(\widehat{F}(\bar{Q}_n(\tau)) - \tau) \xrightarrow{d}
  \mathcal{N}(0, 1)$.
- **Confidence Interval Coverage**: asymptotic $100(1 - \alpha)\%$ coverage
  $P(\widehat{Q}(\tau - \widehat{c}(\alpha)) < \bar{Q}_n(\tau) <
  \widehat{Q}(\tau + \widehat{c}(\alpha))) \to 1 - \alpha$.

## Main declarations

- `Papers.arxiv_2601_17302.tendsto_prob_abs_estimatedQuantileVar_sub_oracleQuantileVar_div`:
  $|\widehat{V}(\tau) - \widetilde{V}(\tau)| / V_n(\tau) \xrightarrow{p} 0$.
- `Papers.arxiv_2601_17302.tendsto_prob_abs_estimatedQuantileVar_div_sub_one`:
  Proposition 1, $\widehat{V}(\tau) / V_n(\tau) \xrightarrow{p} 1$.
- `Papers.arxiv_2601_17302.tendsto_prob_abs_sqrt_estimatedQuantileVar_div_sub_one`:
  $\sqrt{\widehat{V}(\tau) / V_n(\tau)} \xrightarrow{p} 1$.
- `Papers.arxiv_2601_17302.centeredQuantileIndicator`,
  `Papers.arxiv_2601_17302.isLindebergArray_centeredQuantileIndicator`:
  standardized triangular array of centered quantile indicators and Lindeberg verification.
- `Papers.arxiv_2601_17302.tendstoInDistribution_unstudentized_sampleEmpiricalCdf`:
  Equation (1), unstudentized Lindeberg CLT.
- `Papers.arxiv_2601_17302.tendstoInDistribution_studentized_sampleEmpiricalCdf`:
  Theorem 1, studentized CLT.
- `Papers.arxiv_2601_17302.confidenceRadius`,
  `Papers.arxiv_2601_17302.tendsto_prob_confidenceRadius_zero`,
  `Papers.arxiv_2601_17302.tendsto_prob_averageQuantile_mem_confidenceInterval`:
  confidence radius $\widehat{c}(\alpha)$ and asymptotic $100(1 - \alpha)\%$ interval coverage.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_17302

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### Private Helpers -/

section PrivateHelpers

private lemma tendstoInDistribution_congr' {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : TendstoInDistribution X atTop Z P P')
    (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hev : ∀ᶠ n in atTop, X n = Y n) :
    TendstoInDistribution Y atTop Z P P' := by
  refine ⟨hY, hX.aemeasurable_limit, hX.tendsto.congr' (hev.mono fun n hn ↦ ?_)⟩
  exact ProbabilityMeasure.toMeasure_injective (by simp [hn])

private lemma eventually_pos_mul_heterogeneousQuantileVar {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) (X : ∀ n, Fin n → Ω n → ℝ)
    {τ : ℝ} (hL : SatisfiesLindebergVarianceDivergence P X τ) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ :=
  ((satisfiesLindebergVarianceDivergence_iff P X τ).mp hL).eventually (eventually_gt_atTop 0)

private lemma variance_sampleEmpiricalCdf_averageQuantile {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (τ : ℝ) :
    Var[fun ω ↦ sampleEmpiricalCdf X ω (averageQuantile P X τ); P] =
      heterogeneousQuantileVar P X τ / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hvar := variance_sqrt_mul_sampleEmpiricalCdf_averageQuantile P X hn hX hindep τ
  rw [variance_const_mul, Real.sq_sqrt hn_pos.le] at hvar
  rw [eq_div_iff hn_pos.ne', mul_comm]
  exact hvar

private lemma memLp_sampleEmpiricalCdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (x : ℝ) :
    MemLp (fun ω ↦ sampleEmpiricalCdf X ω x) 2 P := by
  refine MemLp.of_bound (measurable_sampleEmpiricalCdf X hX x).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sampleEmpiricalCdf_nonneg X ω x)]
  exact sampleEmpiricalCdf_le_one X ω x

private lemma stdNormalQuantile_one_sub_half_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < stdNormalQuantile (1 - α / 2) := by
  rw [← stdNormalQuantile_one_half]
  exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩
    (by linarith)

private lemma measurable_studentizedStat {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (ℐ : Finpartition (Finset.univ : Finset (Fin n))) (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (τ : ℝ) :
    Measurable (fun ω ↦ √((n : ℝ) / estimatedQuantileVar ℐ X τ ω) *
      (sampleEmpiricalCdf X ω (averageQuantile P X τ) - τ)) :=
  ((measurable_const.div (measurable_estimatedQuantileVar ℐ X hX τ)).sqrt).mul
    ((measurable_sampleEmpiricalCdf X hX _).sub measurable_const)

private lemma integral_indicator_Iic_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ) {i : Fin n} (hXi : Measurable (X i))
    (x : ℝ) :
    ∫ ω, (Set.Iic x).indicator (1 : ℝ → ℝ) (X i ω) ∂P = marginalCdf P X i x := by
  rw [marginalCdf_eq_measureReal P X hXi.aemeasurable x]
  have hpre : (fun ω ↦ (Set.Iic x).indicator (1 : ℝ → ℝ) (X i ω)) =
      {ω | X i ω ≤ x}.indicator (1 : Ω → ℝ) := by
    ext ω; by_cases h : X i ω ≤ x <;> simp [h]
  rw [hpre, integral_indicator_one (measurableSet_le hXi measurable_const)]

end PrivateHelpers

/-! ### 1. Proposition 1: Ratio Consistency of $\widehat{V}(\tau)$ -/

section Proposition1Consistency

/-- Under Assumptions 1 and 2, the difference between the estimated variance $\widehat{V}(\tau)$
and the oracle variance $\widetilde{V}(\tau)$, normalized by $V_n(\tau)$, converges in probability
to $0$. -/
theorem tendsto_prob_abs_estimatedQuantileVar_sub_oracleQuantileVar_div
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Fin n → Ω n → ℝ)
    (ℐ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (hX : ∀ n i, Measurable (X n i)) (hindep : ∀ n, iIndepFun (X n) (P n))
    (hcont : ∀ n, 0 < n → Continuous (averageCdf (P n) (X n)))
    (hpair : ∀ n, 2 ≤ n → IsPairedHeterogeneousPartition (P n) (X n) (ℐ n))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hL : SatisfiesLindebergVarianceDivergence P X τ) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |estimatedQuantileVar (ℐ n) (X n) τ ω - oracleQuantileVar (P n) (ℐ n) (X n) τ ω| /
          heterogeneousQuantileVar (P n) (X n) τ})
        atTop (𝓝 0) := by
  intro ε hε
  have hinv_zero : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((satisfiesLindebergVarianceDivergence_iff P X τ).mp hL)
  have hlim : Tendsto
      (fun n : ℕ ↦ 4 / (ε ^ 2 * ((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ)))
      atTop (𝓝 0) := by
    have hmul : Tendsto
        (fun n : ℕ ↦ (4 / ε ^ 2) * ((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ)⁻¹)
        atTop (𝓝 0) := by
      simpa [mul_zero] using hinv_zero.const_mul (4 / ε ^ 2)
    refine hmul.congr fun n ↦ ?_
    ring
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ measureReal_nonneg) ?_ hlim
  have hpos_ev := eventually_pos_mul_heterogeneousQuantileVar P X hL
  have hsmall_ev : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ)⁻¹ ≤ ε / 2 :=
    hinv_zero.eventually (ge_mem_nhds (half_pos hε))
  filter_upwards [eventually_ge_atTop 2, hpos_ev, hsmall_ev] with n hn2 hpos hsmall
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set V : ℝ := heterogeneousQuantileVar (P n) (X n) τ
  have hV_pos : 0 < V := by nlinarith
  have hcard : ∀ I ∈ (ℐ n).parts, 2 ≤ I.card := (hpair n hn2).two_le_card
  set N : Set (Ω n) := {ω | ¬ Function.Injective (fun i : Fin n ↦ X n i ω)}
  set q : ℝ := averageQuantile (P n) (X n) τ
  have hN_zero : (P n) N = 0 :=
    ae_iff.mp (ae_injective_of_continuous_averageCdf (P n) hn_pos (X n) (hX n)
      (hindep n) (hcont n hn_pos))
  have hsub :
      {ω | ε ≤ |estimatedQuantileVar (ℐ n) (X n) τ ω -
          oracleQuantileVar (P n) (ℐ n) (X n) τ ω| / V} ⊆
        N ∪ {ω | ε * V / 2 ≤ |sampleEmpiricalCdf (X n) ω q - τ|} := by
    intro ω hω
    by_cases hinj : Function.Injective (fun i : Fin n ↦ X n i ω)
    · right
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hlip := abs_estimatedQuantileVar_sub_oracleQuantileVar_le (P n) hcard (X n) τ ω
      have htri := abs_sub_le (sampleEmpiricalCdf (X n) ω (sampleEmpiricalQuantile (X n) τ ω)) τ
        (sampleEmpiricalCdf (X n) ω q)
      have hjump := abs_sampleEmpiricalCdf_sampleEmpiricalQuantile_sub_le_inv_of_injective
        hn_pos (X n) hinj hτ0 hτ1
      have hbd : |estimatedQuantileVar (ℐ n) (X n) τ ω -
            oracleQuantileVar (P n) (ℐ n) (X n) τ ω| ≤
          (n : ℝ)⁻¹ + |sampleEmpiricalCdf (X n) ω q - τ| := by
        rw [abs_sub_comm τ] at htri
        linarith
      have hdiv_le : |estimatedQuantileVar (ℐ n) (X n) τ ω -
            oracleQuantileVar (P n) (ℐ n) (X n) τ ω| / V ≤
          ((n : ℝ) * V)⁻¹ + |sampleEmpiricalCdf (X n) ω q - τ| / V := by
        calc |estimatedQuantileVar (ℐ n) (X n) τ ω -
              oracleQuantileVar (P n) (ℐ n) (X n) τ ω| / V
            ≤ ((n : ℝ)⁻¹ + |sampleEmpiricalCdf (X n) ω q - τ|) / V :=
              div_le_div_of_nonneg_right hbd hV_pos.le
          _ = ((n : ℝ) * V)⁻¹ + |sampleEmpiricalCdf (X n) ω q - τ| / V := by
              rw [add_div, div_eq_mul_inv, mul_inv]
      have h1 : ε / 2 ≤ |sampleEmpiricalCdf (X n) ω q - τ| / V := by linarith
      have h2 : ε / 2 * V ≤ |sampleEmpiricalCdf (X n) ω q - τ| :=
        (le_div_iff₀ hV_pos).mp h1
      linarith
    · exact Or.inl hinj
  have hmeas_union :
      (P n).real {ω | ε ≤ |estimatedQuantileVar (ℐ n) (X n) τ ω -
          oracleQuantileVar (P n) (ℐ n) (X n) τ ω| / V} ≤
        (P n).real {ω | ε * V / 2 ≤ |sampleEmpiricalCdf (X n) ω q - τ|} := by
    calc (P n).real {ω | ε ≤ |estimatedQuantileVar (ℐ n) (X n) τ ω -
            oracleQuantileVar (P n) (ℐ n) (X n) τ ω| / V}
        ≤ (P n).real (N ∪ {ω | ε * V / 2 ≤ |sampleEmpiricalCdf (X n) ω q - τ|}) :=
          measureReal_mono hsub
      _ ≤ (P n).real N + (P n).real {ω | ε * V / 2 ≤ |sampleEmpiricalCdf (X n) ω q - τ|} :=
          measureReal_union_le _ _
      _ = (P n).real {ω | ε * V / 2 ≤ |sampleEmpiricalCdf (X n) ω q - τ|} := by
          rw [measureReal_def, hN_zero, ENNReal.toReal_zero, zero_add]
  have hF_mem : MemLp (fun ω ↦ sampleEmpiricalCdf (X n) ω q) 2 (P n) :=
    memLp_sampleEmpiricalCdf (P n) (X n) (hX n) q
  have hF_mean : ∫ ω, sampleEmpiricalCdf (X n) ω q ∂(P n) = τ := by
    rw [integral_sampleEmpiricalCdf (X n) (P n) (hX n) q]
    exact averageCdf_averageQuantile (P n) (X n) hn_pos
      (fun i ↦ (hX n i).aemeasurable) (hcont n hn_pos) hτ0 hτ1
  have hF_var : Var[fun ω ↦ sampleEmpiricalCdf (X n) ω q; P n] = V / (n : ℝ) :=
    variance_sampleEmpiricalCdf_averageQuantile (P n) hn_pos (X n) (hX n) (hindep n) τ
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hF_mem
    (show 0 < ε * V / 2 by positivity)
  rw [hF_mean, hF_var] at hcheb
  have hcheb_real :
      (P n).real {ω | ε * V / 2 ≤ |sampleEmpiricalCdf (X n) ω q - τ|} ≤
        (V / (n : ℝ)) / (ε * V / 2) ^ 2 := by
    rw [measureReal_def]
    calc ((P n) {ω | ε * V / 2 ≤ |sampleEmpiricalCdf (X n) ω q - τ|}).toReal
        ≤ (ENNReal.ofReal ((V / (n : ℝ)) / (ε * V / 2) ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = (V / (n : ℝ)) / (ε * V / 2) ^ 2 :=
          ENNReal.toReal_ofReal (by positivity)
  refine hmeas_union.trans (hcheb_real.trans_eq ?_)
  field_simp [hε.ne', hV_pos.ne', hn_r.ne']
  ring

/-- **Proposition 1**: under Assumptions 1 and 2 and continuous average CDF $\bar{F}_n$, the
heterogeneous quantile variance estimator is ratio-consistent:
$\widehat{V}(\tau) / V_n(\tau) \xrightarrow{p} 1$ as $n \to \infty$. -/
theorem tendsto_prob_abs_estimatedQuantileVar_div_sub_one
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Fin n → Ω n → ℝ)
    (ℐ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (hX : ∀ n i, Measurable (X n i)) (hindep : ∀ n, iIndepFun (X n) (P n))
    (hcont : ∀ n, 0 < n → Continuous (averageCdf (P n) (X n)))
    (hpair : ∀ n, 2 ≤ n → IsPairedHeterogeneousPartition (P n) (X n) (ℐ n))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hL : SatisfiesLindebergVarianceDivergence P X τ) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |estimatedQuantileVar (ℐ n) (X n) τ ω /
          heterogeneousQuantileVar (P n) (X n) τ - 1|})
        atTop (𝓝 0) := by
  intro ε hε
  have h1 := tendsto_prob_abs_estimatedQuantileVar_sub_oracleQuantileVar_div
    P X ℐ hX hindep hcont hpair hτ0 hτ1 hL (ε / 2) (half_pos hε)
  have h2 := tendsto_prob_abs_oracleQuantileVar_div_sub_one
    P X ℐ hX hindep hpair hL (ε / 2) (half_pos hε)
  have hsum : Tendsto (fun n ↦
      (P n).real {ω | ε / 2 ≤
        |estimatedQuantileVar (ℐ n) (X n) τ ω - oracleQuantileVar (P n) (ℐ n) (X n) τ ω| /
          heterogeneousQuantileVar (P n) (X n) τ} +
      (P n).real {ω | ε / 2 ≤
        |oracleQuantileVar (P n) (ℐ n) (X n) τ ω /
          heterogeneousQuantileVar (P n) (X n) τ - 1|}) atTop (𝓝 0) := by
    simpa [add_zero] using h1.add h2
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [eventually_gt_atTop 0,
    eventually_pos_mul_heterogeneousQuantileVar P X hL] with n hn hpos
  have hV_pos : 0 < heterogeneousQuantileVar (P n) (X n) τ := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    nlinarith
  set V : ℝ := heterogeneousQuantileVar (P n) (X n) τ
  have hsub :
      {ω | ε ≤ |estimatedQuantileVar (ℐ n) (X n) τ ω / V - 1|} ⊆
        {ω | ε / 2 ≤ |estimatedQuantileVar (ℐ n) (X n) τ ω -
            oracleQuantileVar (P n) (ℐ n) (X n) τ ω| / V} ∪
        {ω | ε / 2 ≤ |oracleQuantileVar (P n) (ℐ n) (X n) τ ω / V - 1|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    have htri : |estimatedQuantileVar (ℐ n) (X n) τ ω / V - 1| ≤
        |estimatedQuantileVar (ℐ n) (X n) τ ω / V - oracleQuantileVar (P n) (ℐ n) (X n) τ ω / V| +
        |oracleQuantileVar (P n) (ℐ n) (X n) τ ω / V - 1| :=
      abs_sub_le _ _ _
    have hdiff : |estimatedQuantileVar (ℐ n) (X n) τ ω / V -
        oracleQuantileVar (P n) (ℐ n) (X n) τ ω / V| =
        |estimatedQuantileVar (ℐ n) (X n) τ ω -
          oracleQuantileVar (P n) (ℐ n) (X n) τ ω| / V := by
      rw [← sub_div, abs_div, abs_of_pos hV_pos]
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Square-root ratio consistency corollary of Proposition 1:
$\sqrt{\widehat{V}(\tau) / V_n(\tau)} \xrightarrow{p} 1$ as $n \to \infty$. -/
theorem tendsto_prob_abs_sqrt_estimatedQuantileVar_div_sub_one
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Fin n → Ω n → ℝ)
    (ℐ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (hX : ∀ n i, Measurable (X n i)) (hindep : ∀ n, iIndepFun (X n) (P n))
    (hcont : ∀ n, 0 < n → Continuous (averageCdf (P n) (X n)))
    (hpair : ∀ n, 2 ≤ n → IsPairedHeterogeneousPartition (P n) (X n) (ℐ n))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hL : SatisfiesLindebergVarianceDivergence P X τ) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |√(estimatedQuantileVar (ℐ n) (X n) τ ω /
          heterogeneousQuantileVar (P n) (X n) τ) - 1|})
        atTop (𝓝 0) := by
  intro ε hε
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ measureReal_nonneg) ?_
    (tendsto_prob_abs_estimatedQuantileVar_div_sub_one
      P X ℐ hX hindep hcont hpair hτ0 hτ1 hL ε hε)
  filter_upwards [eventually_ge_atTop 2,
    eventually_pos_mul_heterogeneousQuantileVar P X hL] with n hn2 hpos
  have hV_pos : 0 < heterogeneousQuantileVar (P n) (X n) τ := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  set a : ℝ := estimatedQuantileVar (ℐ n) (X n) τ ω / heterogeneousQuantileVar (P n) (X n) τ
  have ha : 0 ≤ a := div_nonneg
    (estimatedQuantileVar_nonneg (hpair n hn2).two_le_card (X n) τ ω) hV_pos.le
  have hsq : |√a - 1| ≤ |a - 1| := by
    have hfac : a - 1 = (√a - 1) * (√a + 1) := by
      have : √a * √a = a := Real.mul_self_sqrt ha
      linarith
    have hpos1 : (1 : ℝ) ≤ √a + 1 := by linarith [Real.sqrt_nonneg a]
    calc |√a - 1|
        = |√a - 1| * 1 := (mul_one _).symm
      _ ≤ |√a - 1| * (√a + 1) := mul_le_mul_of_nonneg_left hpos1 (abs_nonneg _)
      _ = |√a - 1| * |√a + 1| := by rw [abs_of_nonneg (show 0 ≤ √a + 1 by linarith)]
      _ = |(√a - 1) * (√a + 1)| := (abs_mul _ _).symm
      _ = |a - 1| := by rw [hfac]
  exact hω.trans hsq

end Proposition1Consistency

/-! ### 2. Equation (1): Lindeberg Central Limit Theorem -/

section LindebergCLT

/-- Standardized triangular array of centered quantile indicators
$Z_{n,j} = (n V_n(\tau))^{-1/2}(\mathbf{1}\{X_j^{(n)} \le \bar{Q}_n(\tau)\} -
F_{n,j}(\bar{Q}_n(\tau)))$ for $j < n$ and $0$ otherwise. -/
def centeredQuantileIndicator {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Fin n → Ω n → ℝ) (τ : ℝ) (n j : ℕ) (ω : Ω n) : ℝ :=
  if h : j < n then
    (√((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ))⁻¹ *
      ((Set.Iic (averageQuantile (P n) (X n) τ)).indicator (1 : ℝ → ℝ) (X n ⟨j, h⟩ ω) -
        marginalCdf (P n) (X n) ⟨j, h⟩ (averageQuantile (P n) (X n) τ))
  else 0

theorem centeredQuantileIndicator_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Fin n → Ω n → ℝ) (τ : ℝ) (n j : ℕ) (ω : Ω n) :
    centeredQuantileIndicator P X τ n j ω =
      if h : j < n then
        (√((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ))⁻¹ *
          ((Set.Iic (averageQuantile (P n) (X n) τ)).indicator (1 : ℝ → ℝ) (X n ⟨j, h⟩ ω) -
            marginalCdf (P n) (X n) ⟨j, h⟩ (averageQuantile (P n) (X n) τ))
      else 0 := by rfl

theorem centeredQuantileIndicator_of_lt {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Fin n → Ω n → ℝ) (τ : ℝ) {n j : ℕ} (h : j < n)
    (ω : Ω n) :
    centeredQuantileIndicator P X τ n j ω =
      (√((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ))⁻¹ *
        ((Set.Iic (averageQuantile (P n) (X n) τ)).indicator (1 : ℝ → ℝ) (X n ⟨j, h⟩ ω) -
          marginalCdf (P n) (X n) ⟨j, h⟩ (averageQuantile (P n) (X n) τ)) := by
  rw [centeredQuantileIndicator_def]
  split_ifs
  rfl

private lemma abs_centeredQuantileIndicator_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Fin n → Ω n → ℝ) (τ : ℝ) {n j : ℕ} (h : j < n)
    (ω : Ω n) :
    |centeredQuantileIndicator P X τ n j ω| ≤
      (√((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ))⁻¹ := by
  rw [centeredQuantileIndicator_of_lt P X τ h ω, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hind : |(Set.Iic (averageQuantile (P n) (X n) τ)).indicator (1 : ℝ → ℝ) (X n ⟨j, h⟩ ω) -
      marginalCdf (P n) (X n) ⟨j, h⟩ (averageQuantile (P n) (X n) τ)| ≤ 1 := by
    have h0 := marginalCdf_nonneg (P n) (X n) ⟨j, h⟩ (averageQuantile (P n) (X n) τ)
    have h1 := marginalCdf_le_one (P n) (X n) ⟨j, h⟩ (averageQuantile (P n) (X n) τ)
    rw [abs_le]
    by_cases hle : X n ⟨j, h⟩ ω ∈ Set.Iic (averageQuantile (P n) (X n) τ)
    · simp only [Set.indicator_of_mem hle, Pi.one_apply]
      constructor <;> linarith
    · simp only [Set.indicator_of_notMem hle]
      constructor <;> linarith
  calc (√((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ))⁻¹ *
        |(Set.Iic (averageQuantile (P n) (X n) τ)).indicator (1 : ℝ → ℝ) (X n ⟨j, h⟩ ω) -
          marginalCdf (P n) (X n) ⟨j, h⟩ (averageQuantile (P n) (X n) τ)|
      ≤ (√((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hind (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (√((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ))⁻¹ := mul_one _

/-- Under Assumption 2 ($n V_n(\tau) \to \infty$), the standardized array of centered quantile
indicators satisfies the Lindeberg condition (`ProbabilityTheory.IsLindebergArray`). -/
theorem isLindebergArray_centeredQuantileIndicator
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Fin n → Ω n → ℝ) (hX : ∀ n i, Measurable (X n i))
    {τ : ℝ} (hL : SatisfiesLindebergVarianceDivergence P X τ) :
    IsLindebergArray (centeredQuantileIndicator P X τ) id P := by
  rw [isLindebergArray_iff]
  refine ⟨fun n j hj ↦ ?_, fun ε hε ↦ ?_⟩
  · have hmeas : Measurable (centeredQuantileIndicator P X τ n j) := by
      have hfun : centeredQuantileIndicator P X τ n j =
          fun ω ↦ (√((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ))⁻¹ *
            ((Set.Iic (averageQuantile (P n) (X n) τ)).indicator (1 : ℝ → ℝ) (X n ⟨j, hj⟩ ω) -
              marginalCdf (P n) (X n) ⟨j, hj⟩ (averageQuantile (P n) (X n) τ)) :=
        funext fun ω ↦ centeredQuantileIndicator_of_lt P X τ hj ω
      rw [hfun]
      exact measurable_const.mul
        (((measurable_const.indicator measurableSet_Iic).comp (hX n ⟨j, hj⟩)).sub measurable_const)
    exact MemLp.of_bound hmeas.aestronglyMeasurable
      (√((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ))⁻¹
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_centeredQuantileIndicator_le P X τ hj ω)
  · have hbig : ∀ᶠ n : ℕ in atTop,
        (ε⁻¹) ^ 2 < (n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ :=
      ((satisfiesLindebergVarianceDivergence_iff P X τ).mp hL).eventually
        (eventually_gt_atTop ((ε⁻¹) ^ 2))
    refine tendsto_const_nhds.congr' (hbig.mono fun n hn ↦ ?_)
    have hsq_gt : ε⁻¹ < √((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ) := by
      have hlt := Real.sqrt_lt_sqrt (sq_nonneg ε⁻¹) hn
      rwa [Real.sqrt_sq (inv_nonneg.mpr hε.le)] at hlt
    have hinv_lt : (√((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ))⁻¹ < ε := by
      have h1 := inv_strictAnti₀ (inv_pos.mpr hε) hsq_gt
      rwa [inv_inv] at h1
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hemp : {ω : Ω n | ε < |centeredQuantileIndicator P X τ n j ω|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (abs_centeredQuantileIndicator_le P X τ hj_lt ω).trans hinv_lt.le
    rw [hemp, setIntegral_empty]

/-- **Equation (1)**: under Assumption 2 ($n V_n(\tau) \to \infty$), mutual independence, and
continuity of $\bar{F}_n$, the unstudentized empirical CDF at $\bar{Q}_n(\tau)$ is asymptotically
standard normal:
$$\sqrt{\frac{n}{V_n(\tau)}}\bigl(\widehat{F}(\bar{Q}_n(\tau)) - \tau\bigr)
\xrightarrow{d} \mathcal{N}(0, 1).$$ -/
theorem tendstoInDistribution_unstudentized_sampleEmpiricalCdf
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Fin n → Ω n → ℝ) (hX : ∀ n i, Measurable (X n i))
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hcont : ∀ n, 0 < n → Continuous (averageCdf (P n) (X n)))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hL : SatisfiesLindebergVarianceDivergence P X τ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) / heterogeneousQuantileVar (P n) (X n) τ) *
        (sampleEmpiricalCdf (X n) ω (averageQuantile (P n) (X n) τ) - τ))
      atTop Z P P' := by
  have hlind := isLindebergArray_centeredQuantileIndicator P X hX hL
  have hind_arr : ∀ n, iIndepFun ((Finset.range n).restrict (centeredQuantileIndicator P X τ n))
      (P n) := fun n ↦ by
    let e : {j : ℕ // j ∈ Finset.range n} → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have he_inj : Function.Injective e := fun j₁ j₂ h ↦ Subtype.ext (congrArg Fin.val h)
    have hpre : iIndepFun (fun j : {j : ℕ // j ∈ Finset.range n} ↦ X n (e j)) (P n) :=
      (hindep n).precomp he_inj
    let g : {j : ℕ // j ∈ Finset.range n} → ℝ → ℝ := fun j x ↦
      (√((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ))⁻¹ *
        ((Set.Iic (averageQuantile (P n) (X n) τ)).indicator (1 : ℝ → ℝ) x -
          marginalCdf (P n) (X n) (e j) (averageQuantile (P n) (X n) τ))
    have hg_meas : ∀ j : {j : ℕ // j ∈ Finset.range n}, Measurable (g j) := fun j ↦
      measurable_const.mul ((measurable_const.indicator measurableSet_Iic).sub measurable_const)
    have hcomp := hpre.comp g hg_meas
    have heq : (fun j : {j : ℕ // j ∈ Finset.range n} ↦ g j ∘ X n (e j)) =
        (Finset.range n).restrict (centeredQuantileIndicator P X τ n) := by
      funext j ω
      exact (centeredQuantileIndicator_of_lt P X τ (Finset.mem_range.mp j.2) ω).symm
    rwa [heq] at hcomp
  have hmean : ∀ n, ∀ j < n, ∫ ω, centeredQuantileIndicator P X τ n j ω ∂(P n) = 0 := by
    intro n j hj
    have hfun : centeredQuantileIndicator P X τ n j =
        fun ω ↦ (√((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ))⁻¹ *
          ((Set.Iic (averageQuantile (P n) (X n) τ)).indicator (1 : ℝ → ℝ) (X n ⟨j, hj⟩ ω) -
            marginalCdf (P n) (X n) ⟨j, hj⟩ (averageQuantile (P n) (X n) τ)) :=
      funext fun ω ↦ centeredQuantileIndicator_of_lt P X τ hj ω
    rw [hfun, integral_const_mul]
    have hint : Integrable
        (fun ω ↦ (Set.Iic (averageQuantile (P n) (X n) τ)).indicator (1 : ℝ → ℝ) (X n ⟨j, hj⟩ ω))
        (P n) :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).comp_measurable (hX n ⟨j, hj⟩)
    rw [integral_sub hint (integrable_const _),
      integral_indicator_Iic_eq (P n) (X n) (hX n ⟨j, hj⟩),
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hvar : Tendsto
      (fun n ↦ ∑ j ∈ Finset.range n, ∫ ω, centeredQuantileIndicator P X τ n j ω ^ 2 ∂(P n))
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr'
      ((eventually_pos_mul_heterogeneousQuantileVar P X hL).and (eventually_gt_atTop 0) |>.mono
        fun n ⟨hpos, hn⟩ ↦ ?_)
    dsimp only
    symm
    set c : ℝ := (√((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ))⁻¹
    set q : ℝ := averageQuantile (P n) (X n) τ
    have hterm : ∀ (j : ℕ) (hj : j ∈ Finset.range n),
        ∫ ω, centeredQuantileIndicator P X τ n j ω ^ 2 ∂(P n) =
          c ^ 2 * (marginalCdf (P n) (X n) ⟨j, Finset.mem_range.mp hj⟩ q *
            (1 - marginalCdf (P n) (X n) ⟨j, Finset.mem_range.mp hj⟩ q)) := by
      intro j hj
      have hj_lt : j < n := Finset.mem_range.mp hj
      set p : ℝ := marginalCdf (P n) (X n) ⟨j, hj_lt⟩ q
      have hsq_eq : ∀ ω, centeredQuantileIndicator P X τ n j ω ^ 2 =
          c ^ 2 * ((1 - 2 * p) *
            (Set.Iic q).indicator (1 : ℝ → ℝ) (X n ⟨j, hj_lt⟩ ω) + p ^ 2) := fun ω ↦ by
        rw [centeredQuantileIndicator_of_lt P X τ hj_lt ω]
        dsimp only [c, p, q]
        by_cases hle : X n ⟨j, hj_lt⟩ ω ∈ Set.Iic (averageQuantile (P n) (X n) τ)
        · simp only [Set.indicator_of_mem hle, Pi.one_apply]; ring
        · simp only [Set.indicator_of_notMem hle]; ring
      have hint : Integrable
          (fun ω ↦ (Set.Iic q).indicator (1 : ℝ → ℝ) (X n ⟨j, hj_lt⟩ ω)) (P n) :=
        ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).comp_measurable (hX n ⟨j, hj_lt⟩)
      simp_rw [hsq_eq]
      rw [integral_const_mul, integral_add (hint.const_mul _) (integrable_const _),
        integral_const_mul, integral_indicator_Iic_eq (P n) (X n) (hX n ⟨j, hj_lt⟩) q,
        integral_const, probReal_univ, one_smul]
      ring
    have hsum_fin :
        (∑ j ∈ Finset.range n, ∫ ω, centeredQuantileIndicator P X τ n j ω ^ 2 ∂(P n)) =
          c ^ 2 * ∑ i : Fin n, marginalCdf (P n) (X n) i q * (1 - marginalCdf (P n) (X n) i q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j hj ↦ (⟨j, Finset.mem_range.mp hj⟩ : Fin n))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩) fun j hj ↦ hterm j hj
    rw [hsum_fin, ← mul_heterogeneousQuantileVar (P n) (X n) hn τ]
    have hc_sq : c ^ 2 = ((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ)⁻¹ := by
      dsimp only [c]
      rw [inv_pow, Real.sq_sqrt hpos.le]
    rw [hc_sq, inv_mul_cancel₀ hpos.ne', NNReal.coe_one]
  have hclt := hlind.tendstoInDistribution_sum hind_arr hmean hvar hZ
  refine tendstoInDistribution_congr' hclt
    (fun n ↦ (measurable_const.mul
      ((measurable_sampleEmpiricalCdf (X n) (hX n) _).sub measurable_const)).aemeasurable) ?_
  filter_upwards [eventually_gt_atTop 0,
    eventually_pos_mul_heterogeneousQuantileVar P X hL] with n hn hpos
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hV_pos : 0 < heterogeneousQuantileVar (P n) (X n) τ := by nlinarith
  ext ω
  simp only [id_eq]
  set V : ℝ := heterogeneousQuantileVar (P n) (X n) τ
  set q : ℝ := averageQuantile (P n) (X n) τ
  have hsum_eq :
      (∑ j ∈ Finset.range n, centeredQuantileIndicator P X τ n j ω) =
        (√((n : ℝ) * V))⁻¹ *
          ((∑ i : Fin n, (Set.Iic q).indicator (1 : ℝ → ℝ) (X n i ω)) -
            ∑ i : Fin n, marginalCdf (P n) (X n) i q) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_bij (fun j hj ↦ (⟨j, Finset.mem_range.mp hj⟩ : Fin n))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩) fun j hj ↦ ?_
    exact centeredQuantileIndicator_of_lt P X τ (Finset.mem_range.mp hj) ω
  rw [hsum_eq, sum_marginalCdf_averageQuantile (P n) (X n) hn
    (fun i ↦ (hX n i).aemeasurable) (hcont n hn) hτ0 hτ1]
  have hF_mul : (∑ i : Fin n, (Set.Iic q).indicator (1 : ℝ → ℝ) (X n i ω)) =
      (n : ℝ) * sampleEmpiricalCdf (X n) ω q := by
    rw [sampleEmpiricalCdf_def, mul_inv_cancel_left₀ hn_r.ne']
  rw [hF_mul, ← mul_sub, ← mul_assoc]
  congr 1
  rw [Real.sqrt_mul hn_r.le, mul_inv, Real.sqrt_div hn_r.le]
  have hsqn : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_r.le
  have hsqn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_r).ne'
  have hsqV_ne : √V ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
  field_simp [hsqn_ne, hsqV_ne]
  linarith [hsqn]

end LindebergCLT

/-! ### 3. Theorem 1: Studentized Central Limit Theorem -/

section Theorem1StudentizedCLT

/-- **Theorem 1**: under Assumptions 1 and 2, mutual independence, and continuity of $\bar{F}_n$,
the studentized empirical CDF at $\bar{Q}_n(\tau)$ is asymptotically standard normal:
$$\sqrt{\frac{n}{\widehat{V}(\tau)}}\bigl(\widehat{F}(\bar{Q}_n(\tau)) - \tau\bigr)
\xrightarrow{d} \mathcal{N}(0, 1).$$ -/
theorem tendstoInDistribution_studentized_sampleEmpiricalCdf
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Fin n → Ω n → ℝ)
    (ℐ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (hX : ∀ n i, Measurable (X n i)) (hindep : ∀ n, iIndepFun (X n) (P n))
    (hcont : ∀ n, 0 < n → Continuous (averageCdf (P n) (X n)))
    (hpair : ∀ n, 2 ≤ n → IsPairedHeterogeneousPartition (P n) (X n) (ℐ n))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hL : SatisfiesLindebergVarianceDivergence P X τ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) / estimatedQuantileVar (ℐ n) (X n) τ ω) *
        (sampleEmpiricalCdf (X n) ω (averageQuantile (P n) (X n) τ) - τ))
      atTop Z P P' := by
  have hU := tendstoInDistribution_unstudentized_sampleEmpiricalCdf
    P X hX hindep hcont hτ0 hτ1 hL hZ
  let s : ∀ n, Ω n → ℝ := fun n ω ↦
    √(estimatedQuantileVar (ℐ n) (X n) τ ω / heterogeneousQuantileVar (P n) (X n) τ)
  have hs_meas : ∀ n, AEMeasurable (s n) (P n) := fun n ↦
    (((measurable_estimatedQuantileVar (ℐ n) (X n) (hX n) τ).div_const _).sqrt).aemeasurable
  have hs_prob := tendsto_prob_abs_sqrt_estimatedQuantileVar_div_sub_one
    P X ℐ hX hindep hcont hpair hτ0 hτ1 hL
  have hdiv : TendstoInDistribution
      (fun (n : ℕ) ω ↦
        (√((n : ℝ) / heterogeneousQuantileVar (P n) (X n) τ) *
          (sampleEmpiricalCdf (X n) ω (averageQuantile (P n) (X n) τ) - τ)) / s n ω)
      atTop Z P P' := by
    simpa only [div_one] using
      hU.div_of_tendsto_measure_abs_sub_ge one_ne_zero hs_meas hs_prob
  refine tendstoInDistribution_congr' hdiv
    (fun n ↦ (measurable_studentizedStat (P n) (ℐ n) (X n) (hX n) τ).aemeasurable) ?_
  filter_upwards [eventually_ge_atTop 2,
    eventually_pos_mul_heterogeneousQuantileVar P X hL] with n hn2 hpos
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_pos : 0 < heterogeneousQuantileVar (P n) (X n) τ := by nlinarith
  ext ω
  dsimp only [s]
  set V : ℝ := heterogeneousQuantileVar (P n) (X n) τ
  set Vhat : ℝ := estimatedQuantileVar (ℐ n) (X n) τ ω
  have hVhat_nonneg : 0 ≤ Vhat :=
    estimatedQuantileVar_nonneg (hpair n hn2).two_le_card (X n) τ ω
  rcases eq_or_lt_of_le hVhat_nonneg with hzero | hVhat_pos
  · rw [← hzero, zero_div, Real.sqrt_zero, div_zero, div_zero, Real.sqrt_zero, zero_mul]
  · rw [Real.sqrt_div hn_r.le, Real.sqrt_div hVhat_pos.le, Real.sqrt_div hn_r.le]
    have hsqV_ne : √V ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
    have hsqVh_ne : √Vhat ≠ 0 := (Real.sqrt_pos.mpr hVhat_pos).ne'
    field_simp [hsqV_ne, hsqVh_ne]

end Theorem1StudentizedCLT

/-! ### 4. Asymptotic $100(1 - \alpha)\%$ Confidence Interval Coverage -/

section ConfidenceIntervalCoverage

/-- Confidence radius $\widehat{c}(\alpha) = \sqrt{\widehat{V}(\tau) / n}\, \Phi^{-1}(1 - \alpha/2)$
used to form the asymptotic $100(1 - \alpha)\%$ confidence interval
$(\widehat{Q}(\tau - \widehat{c}(\alpha)), \widehat{Q}(\tau + \widehat{c}(\alpha)))$. -/
def confidenceRadius {Ω : Type*} {n : ℕ}
    (ℐ : Finpartition (Finset.univ : Finset (Fin n))) (X : Fin n → Ω → ℝ)
    (τ α : ℝ) (ω : Ω) : ℝ :=
  √(estimatedQuantileVar ℐ X τ ω / (n : ℝ)) * stdNormalQuantile (1 - α / 2)

theorem confidenceRadius_def {Ω : Type*} {n : ℕ}
    (ℐ : Finpartition (Finset.univ : Finset (Fin n))) (X : Fin n → Ω → ℝ)
    (τ α : ℝ) (ω : Ω) :
    confidenceRadius ℐ X τ α ω =
      √(estimatedQuantileVar ℐ X τ ω / (n : ℝ)) * stdNormalQuantile (1 - α / 2) := by rfl

theorem measurable_confidenceRadius {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ℐ : Finpartition (Finset.univ : Finset (Fin n))) (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (τ α : ℝ) :
    Measurable (confidenceRadius ℐ X τ α) := by
  have hfun : confidenceRadius ℐ X τ α =
      fun ω ↦ √(estimatedQuantileVar ℐ X τ ω / (n : ℝ)) * stdNormalQuantile (1 - α / 2) :=
    funext fun ω ↦ confidenceRadius_def ℐ X τ α ω
  rw [hfun]
  exact (((measurable_estimatedQuantileVar ℐ X hX τ).div_const _).sqrt).mul measurable_const

theorem confidenceRadius_nonneg {Ω : Type*} {n : ℕ}
    (ℐ : Finpartition (Finset.univ : Finset (Fin n))) (X : Fin n → Ω → ℝ)
    {τ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ω : Ω) :
    0 ≤ confidenceRadius ℐ X τ α ω := by
  rw [confidenceRadius_def]
  exact mul_nonneg (Real.sqrt_nonneg _) (stdNormalQuantile_one_sub_half_pos hα0 hα1).le

/-- Under Assumptions 1 and 2, the confidence radius $\widehat{c}(\alpha)$ converges to $0$ in
probability as $n \to \infty$. -/
theorem tendsto_prob_confidenceRadius_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Fin n → Ω n → ℝ)
    (ℐ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (hX : ∀ n i, Measurable (X n i)) (hindep : ∀ n, iIndepFun (X n) (P n))
    (hcont : ∀ n, 0 < n → Continuous (averageCdf (P n) (X n)))
    (hpair : ∀ n, 2 ≤ n → IsPairedHeterogeneousPartition (P n) (X n) (ℐ n))
    {τ α : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hL : SatisfiesLindebergVarianceDivergence P X τ) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ confidenceRadius (ℐ n) (X n) τ α ω})
        atTop (𝓝 0) := by
  intro ε hε
  set z : ℝ := stdNormalQuantile (1 - α / 2)
  have hz_pos : 0 < z := stdNormalQuantile_one_sub_half_pos hα0 hα1
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ measureReal_nonneg) ?_
    (tendsto_prob_abs_sqrt_estimatedQuantileVar_div_sub_one
      P X ℐ hX hindep hcont hpair hτ0 hτ1 hL 1 one_pos)
  have hlarge : ∀ᶠ n : ℕ in atTop, (z / ε) ^ 2 < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((z / ε) ^ 2))
  filter_upwards [eventually_ge_atTop 2,
    eventually_pos_mul_heterogeneousQuantileVar P X hL, hlarge] with n hn2 hpos hgt
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set V : ℝ := heterogeneousQuantileVar (P n) (X n) τ
  have hV_pos : 0 < V := by nlinarith
  have hV_le : V ≤ 1 / 4 := by
    have h1 := heterogeneousQuantileVar_le_iid (P n) (X n) hn_pos
      (fun i ↦ (hX n i).aemeasurable) (hcont n hn_pos) hτ0 hτ1
    nlinarith [sq_nonneg (τ - 1 / 2)]
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  have hratio_le : √(estimatedQuantileVar (ℐ n) (X n) τ ω / V) ≤ 2 := by
    linarith [(abs_lt.mp hlt).2]
  have hVhat_nonneg : 0 ≤ estimatedQuantileVar (ℐ n) (X n) τ ω :=
    estimatedQuantileVar_nonneg (hpair n hn2).two_le_card (X n) τ ω
  have hsqrt_eq : √(estimatedQuantileVar (ℐ n) (X n) τ ω / (n : ℝ)) =
      √(estimatedQuantileVar (ℐ n) (X n) τ ω / V) * √(V / (n : ℝ)) := by
    rw [← Real.sqrt_mul (div_nonneg hVhat_nonneg hV_pos.le)]
    congr 1
    field_simp [hV_pos.ne']
  have hsqV_le : √(V / (n : ℝ)) ≤ 1 / (2 * √(n : ℝ)) := by
    rw [Real.sqrt_div hV_pos.le]
    have h1 : √V ≤ 1 / 2 := by
      calc √V ≤ √(1 / 4) := Real.sqrt_le_sqrt hV_le
        _ = 1 / 2 := by
            rw [one_div, Real.sqrt_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
              one_div]
    calc √V / √(n : ℝ) ≤ (1 / 2) / √(n : ℝ) :=
          div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = 1 / (2 * √(n : ℝ)) := by ring
  have hrad_le : confidenceRadius (ℐ n) (X n) τ α ω ≤ z / √(n : ℝ) := by
    rw [confidenceRadius_def, hsqrt_eq]
    have hprod : √(estimatedQuantileVar (ℐ n) (X n) τ ω / V) * √(V / (n : ℝ)) ≤
        (√(n : ℝ))⁻¹ := by
      calc √(estimatedQuantileVar (ℐ n) (X n) τ ω / V) * √(V / (n : ℝ))
          ≤ 2 * (1 / (2 * √(n : ℝ))) :=
            mul_le_mul hratio_le hsqV_le (Real.sqrt_nonneg _) zero_le_two
        _ = (√(n : ℝ))⁻¹ := by
            have hsqn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_r).ne'
            field_simp [hsqn_ne]
    calc √(estimatedQuantileVar (ℐ n) (X n) τ ω / V) * √(V / (n : ℝ)) * z
        ≤ (√(n : ℝ))⁻¹ * z := mul_le_mul_of_nonneg_right hprod hz_pos.le
      _ = z / √(n : ℝ) := by ring
  have hz_lt : z / √(n : ℝ) < ε := by
    have hsq_gt : z / ε < √(n : ℝ) := by
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg (z / ε)) hgt
      rwa [Real.sqrt_sq (div_pos hz_pos hε).le] at h1
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hn_r)]
    have h2 := (div_lt_iff₀ hε).mp hsq_gt
    linarith
  linarith

/-- **Asymptotic $100(1 - \alpha)\%$ Confidence Interval Coverage**: under Assumptions 1 and 2,
mutual independence, and continuity of $\bar{F}_n$, the quantile confidence interval
$(\widehat{Q}(\tau - \widehat{c}(\alpha)), \widehat{Q}(\tau + \widehat{c}(\alpha)))$ has
asymptotic coverage probability $1 - \alpha$:
$$P\bigl(\widehat{Q}(\tau - \widehat{c}(\alpha)) < \bar{Q}_n(\tau) <
\widehat{Q}(\tau + \widehat{c}(\alpha))\bigr) \to 1 - \alpha.$$ -/
theorem tendsto_prob_averageQuantile_mem_confidenceInterval
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Fin n → Ω n → ℝ)
    (ℐ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (hX : ∀ n i, Measurable (X n i)) (hindep : ∀ n, iIndepFun (X n) (P n))
    (hcont : ∀ n, 0 < n → Continuous (averageCdf (P n) (X n)))
    (hpair : ∀ n, 2 ≤ n → IsPairedHeterogeneousPartition (P n) (X n) (ℐ n))
    {τ α : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hL : SatisfiesLindebergVarianceDivergence P X τ) :
    Tendsto (fun n ↦ (P n).real
      {ω | sampleEmpiricalQuantile (X n) (τ - confidenceRadius (ℐ n) (X n) τ α ω) ω <
             averageQuantile (P n) (X n) τ ∧
           averageQuantile (P n) (X n) τ <
             sampleEmpiricalQuantile (X n) (τ + confidenceRadius (ℐ n) (X n) τ α ω) ω})
      atTop (𝓝 (1 - α)) := by
  set z : ℝ := stdNormalQuantile (1 - α / 2)
  have hz_pos : 0 < z := stdNormalQuantile_one_sub_half_pos hα0 hα1
  have hΦz : cdf (gaussianReal 0 1) z = 1 - α / 2 :=
    cdf_gaussianReal_stdNormalQuantile (by linarith) (by linarith)
  have hΦnegz : cdf (gaussianReal 0 1) (-z) = α / 2 := by
    have hneg : -z = stdNormalQuantile (α / 2) := by
      have h1 := stdNormalQuantile_one_sub (show 0 < α / 2 by linarith) (show α / 2 < 1 by linarith)
      dsimp only [z]
      linarith
    rw [hneg]
    exact cdf_gaussianReal_stdNormalQuantile (by linarith) (by linarith)
  let T : ∀ n, Ω n → ℝ := fun n ω ↦
    √((n : ℝ) / estimatedQuantileVar (ℐ n) (X n) τ ω) *
      (sampleEmpiricalCdf (X n) ω (averageQuantile (P n) (X n) τ) - τ)
  have hT_meas : ∀ n, Measurable (T n) := fun n ↦
    measurable_studentizedStat (P n) (ℐ n) (X n) (hX n) τ
  let E : ∀ n, Set (Ω n) := fun n ↦
    {ω | sampleEmpiricalQuantile (X n) (τ - confidenceRadius (ℐ n) (X n) τ α ω) ω <
           averageQuantile (P n) (X n) τ ∧
         averageQuantile (P n) (X n) τ <
           sampleEmpiricalQuantile (X n) (τ + confidenceRadius (ℐ n) (X n) τ α ω) ω}
  let B : ∀ n, Set (Ω n) := fun n ↦ {ω | -z ≤ T n ω ∧ T n ω < z}
  let A : ∀ n, Set (Ω n) := fun n ↦
    {ω | confidenceRadius (ℐ n) (X n) τ α ω < min τ (1 - τ) ∧
      0 < estimatedQuantileVar (ℐ n) (X n) τ ω}
  -- Step 1: `(P n).real (A n)ᶜ → 0`.
  have hAc_zero : Tendsto (fun n ↦ (P n).real (A n)ᶜ) atTop (𝓝 0) := by
    have hmin_pos : 0 < min τ (1 - τ) := lt_min hτ0 (sub_pos.mpr hτ1)
    have hrad := tendsto_prob_confidenceRadius_zero
      P X ℐ hX hindep hcont hpair hτ0 hτ1 hα0 hα1 hL (min τ (1 - τ)) hmin_pos
    have hvar := tendsto_prob_abs_estimatedQuantileVar_div_sub_one
      P X ℐ hX hindep hcont hpair hτ0 hτ1 hL (1 / 2) (by norm_num)
    have hsum : Tendsto (fun n ↦
        (P n).real {ω | min τ (1 - τ) ≤ confidenceRadius (ℐ n) (X n) τ α ω} +
        (P n).real {ω | 1 / 2 ≤ |estimatedQuantileVar (ℐ n) (X n) τ ω /
          heterogeneousQuantileVar (P n) (X n) τ - 1|}) atTop (𝓝 0) := by
      simpa [add_zero] using hrad.add hvar
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ measureReal_nonneg) ?_ hsum
    filter_upwards [eventually_ge_atTop 2,
      eventually_pos_mul_heterogeneousQuantileVar P X hL] with n hn2 hpos
    have hV_pos : 0 < heterogeneousQuantileVar (P n) (X n) τ := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    have hsub : (A n)ᶜ ⊆
        {ω | min τ (1 - τ) ≤ confidenceRadius (ℐ n) (X n) τ α ω} ∪
        {ω | 1 / 2 ≤ |estimatedQuantileVar (ℐ n) (X n) τ ω /
          heterogeneousQuantileVar (P n) (X n) τ - 1|} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, A] at hω ⊢
      by_cases h1 : min τ (1 - τ) ≤ confidenceRadius (ℐ n) (X n) τ α ω
      · exact Or.inl h1
      · right
        have hVhat_le : estimatedQuantileVar (ℐ n) (X n) τ ω ≤ 0 := by
          by_contra hgt
          exact hω ⟨lt_of_not_ge h1, lt_of_not_ge hgt⟩
        have hVhat_ge : 0 ≤ estimatedQuantileVar (ℐ n) (X n) τ ω :=
          estimatedQuantileVar_nonneg (hpair n hn2).two_le_card (X n) τ ω
        have hVhat_eq : estimatedQuantileVar (ℐ n) (X n) τ ω = 0 := le_antisymm hVhat_le hVhat_ge
        rw [hVhat_eq, zero_div]
        norm_num
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  -- Step 2: `|(P n).real (E n) - (P n).real (B n)| ≤ (P n).real (A n)ᶜ` for `n ≥ 1`.
  have hEB_diff : ∀ᶠ n : ℕ in atTop,
      |(P n).real (E n) - (P n).real (B n)| ≤ (P n).real (A n)ᶜ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    set q : ℝ := averageQuantile (P n) (X n) τ
    set N : Set (Ω n) := {ω | ∃ i : Fin n, X n i ω = q}
    have hN_zero : (P n) N = 0 := by
      have hN_eq : N = ⋃ i : Fin n, {ω | X n i ω = q} := by ext ω; simp [N]
      rw [hN_eq]
      exact measure_iUnion_null fun i ↦
        measure_eq_const_eq_zero_of_continuous_averageCdf (P n) (X n) hn (hX n) (hcont n hn) i q
    have hiff : ∀ ω ∈ A n, ω ∉ N → (ω ∈ E n ↔ ω ∈ B n) := by
      intro ω ⟨hrad_lt, hVhat_pos⟩ hnotN
      set c : ℝ := confidenceRadius (ℐ n) (X n) τ α ω
      have hc_nonneg : 0 ≤ c := confidenceRadius_nonneg (ℐ n) (X n) hα0 hα1 ω
      have hlo0 : 0 < τ - c := by linarith [min_le_left τ (1 - τ)]
      have hlo1 : τ - c < 1 := by linarith
      have hhi0 : 0 < τ + c := by linarith
      have hhi1 : τ + c < 1 := by linarith [min_le_right τ (1 - τ)]
      have hscale_pos : 0 < √((n : ℝ) / estimatedQuantileVar (ℐ n) (X n) τ ω) :=
        Real.sqrt_pos.mpr (div_pos hn_r hVhat_pos)
      have hc_mul : √((n : ℝ) / estimatedQuantileVar (ℐ n) (X n) τ ω) * c = z := by
        dsimp only [c]
        rw [confidenceRadius_def, ← mul_assoc,
          ← Real.sqrt_mul (div_pos hn_r hVhat_pos).le]
        have h1 : (n : ℝ) / estimatedQuantileVar (ℐ n) (X n) τ ω *
            (estimatedQuantileVar (ℐ n) (X n) τ ω / (n : ℝ)) = 1 := by
          field_simp [hn_r.ne', hVhat_pos.ne']
        rw [h1, Real.sqrt_one, one_mul]
      have hne_q : sampleEmpiricalQuantile (X n) (τ - c) ω ≠ q := by
        obtain ⟨i, hi⟩ := sampleEmpiricalQuantile_mem_sample (X n) hn hlo0 hlo1.le ω
        rw [hi]
        intro heq
        exact hnotN ⟨i, heq⟩
      have hleft : sampleEmpiricalQuantile (X n) (τ - c) ω < q ↔ -z ≤ T n ω := by
        rw [lt_iff_le_and_ne, and_iff_left hne_q,
          sampleEmpiricalQuantile_le_iff (X n) hn hlo0 hlo1 ω q]
        dsimp only [T]
        constructor
        · intro hle
          have h1 : -c ≤ sampleEmpiricalCdf (X n) ω q - τ := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hscale_pos.le
          linarith [hc_mul]
        · intro hle
          have h1 : √((n : ℝ) / estimatedQuantileVar (ℐ n) (X n) τ ω) * (-c) ≤
              √((n : ℝ) / estimatedQuantileVar (ℐ n) (X n) τ ω) *
                (sampleEmpiricalCdf (X n) ω q - τ) := by
            linarith [hc_mul]
          have h2 := le_of_mul_le_mul_left h1 hscale_pos
          linarith
      have hright : q < sampleEmpiricalQuantile (X n) (τ + c) ω ↔ T n ω < z := by
        rw [lt_sampleEmpiricalQuantile_iff (X n) hn hhi0 hhi1 ω q]
        dsimp only [T]
        constructor
        · intro hlt
          have h1 : sampleEmpiricalCdf (X n) ω q - τ < c := by linarith
          have h2 := mul_lt_mul_of_pos_left h1 hscale_pos
          linarith [hc_mul]
        · intro hlt
          have h1 : √((n : ℝ) / estimatedQuantileVar (ℐ n) (X n) τ ω) *
              (sampleEmpiricalCdf (X n) ω q - τ) <
              √((n : ℝ) / estimatedQuantileVar (ℐ n) (X n) τ ω) * c := by
            linarith [hc_mul]
          have h2 := lt_of_mul_lt_mul_left h1 hscale_pos.le
          linarith
      exact and_congr hleft hright
    have hN_real : (P n).real N = 0 := by
      rw [measureReal_def, hN_zero, ENNReal.toReal_zero]
    have hE_le : (P n).real (E n) ≤ (P n).real (B n) + (P n).real (A n)ᶜ := by
      have hsub : E n ⊆ B n ∪ (A n)ᶜ ∪ N := by
        intro ω hω
        by_cases hA : ω ∈ A n
        · by_cases hN : ω ∈ N
          · exact Or.inr hN
          · exact Or.inl (Or.inl ((hiff ω hA hN).mp hω))
        · exact Or.inl (Or.inr hA)
      calc (P n).real (E n)
          ≤ (P n).real (B n ∪ (A n)ᶜ ∪ N) := measureReal_mono hsub
        _ ≤ (P n).real (B n ∪ (A n)ᶜ) + (P n).real N := measureReal_union_le _ _
        _ ≤ (P n).real (B n) + (P n).real (A n)ᶜ + 0 := by
            rw [hN_real]
            exact add_le_add (measureReal_union_le _ _) le_rfl
        _ = (P n).real (B n) + (P n).real (A n)ᶜ := add_zero _
    have hB_le : (P n).real (B n) ≤ (P n).real (E n) + (P n).real (A n)ᶜ := by
      have hsub : B n ⊆ E n ∪ (A n)ᶜ ∪ N := by
        intro ω hω
        by_cases hA : ω ∈ A n
        · by_cases hN : ω ∈ N
          · exact Or.inr hN
          · exact Or.inl (Or.inl ((hiff ω hA hN).mpr hω))
        · exact Or.inl (Or.inr hA)
      calc (P n).real (B n)
          ≤ (P n).real (E n ∪ (A n)ᶜ ∪ N) := measureReal_mono hsub
        _ ≤ (P n).real (E n ∪ (A n)ᶜ) + (P n).real N := measureReal_union_le _ _
        _ ≤ (P n).real (E n) + (P n).real (A n)ᶜ + 0 := by
            rw [hN_real]
            exact add_le_add (measureReal_union_le _ _) le_rfl
        _ = (P n).real (E n) + (P n).real (A n)ᶜ := add_zero _
    rw [abs_le]
    constructor <;> linarith
  -- Step 3: `(P n).real (B n) → 1 - α` via Theorem 1 and Pólya's uniform CDF theorem.
  have hB_tendsto : Tendsto (fun n ↦ (P n).real (B n)) atTop (𝓝 (1 - α)) := by
    have hId_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hT_dist := tendstoInDistribution_studentized_sampleEmpiricalCdf
      P X ℐ hX hindep hcont hpair hτ0 hτ1 hL hId_law
    have hunif := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
      (v := (1 : ℝ≥0)) one_ne_zero (fun n ↦ (hT_meas n).aemeasurable) hId_law).mp hT_dist
    have hpt : ∀ x : ℝ,
        Tendsto (fun n ↦ (P n).real {ω | T n ω ≤ x}) atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
      intro x
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hunif.eventually (gt_mem_nhds hε)] with n hn
      rw [Real.dist_eq]
      have hbdd : BddAbove (Set.range fun y : ℝ ↦
          |(P n).real {ω | T n ω ≤ y} - cdf (gaussianReal 0 1) y|) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨y, rfl⟩
        rw [abs_le]
        constructor <;>
          linarith [measureReal_nonneg (μ := P n) (s := {ω | T n ω ≤ y}),
            measureReal_le_one (μ := P n) (s := {ω | T n ω ≤ y}),
            cdf_nonneg (gaussianReal 0 1) y, cdf_le_one (gaussianReal 0 1) y]
      exact (le_csSup hbdd ⟨x, rfl⟩).trans_lt hn
    have hIoc : ∀ a b : ℝ, a ≤ b →
        ∀ n, (P n).real {ω | a < T n ω ∧ T n ω ≤ b} =
          (P n).real {ω | T n ω ≤ b} - (P n).real {ω | T n ω ≤ a} := by
      intro a b hab n
      have hdiff : {ω | a < T n ω ∧ T n ω ≤ b} = {ω | T n ω ≤ b} \ {ω | T n ω ≤ a} := by
        ext ω; simp [not_le, and_comm]
      have hsub : {ω | T n ω ≤ a} ⊆ {ω | T n ω ≤ b} := fun ω hω ↦ hω.trans hab
      rw [hdiff, measureReal_sdiff hsub (measurableSet_le (hT_meas n) measurable_const)]
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hΦ_cont : Continuous (cdf (gaussianReal 0 1)) :=
      Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont_z := (Metric.continuousAt_iff.mp (hΦ_cont.continuousAt (x := z))) (ε / 2)
      (half_pos hε)
    have hcont_negz := (Metric.continuousAt_iff.mp (hΦ_cont.continuousAt (x := -z))) (ε / 2)
      (half_pos hε)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcont_z
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hcont_negz
    let δ : ℝ := min (min δ₁ δ₂) z / 2
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt1 : δ < δ₁ := by
      dsimp only [δ]; linarith [min_le_left (min δ₁ δ₂) z, min_le_left δ₁ δ₂]
    have hδ_lt2 : δ < δ₂ := by
      dsimp only [δ]; linarith [min_le_left (min δ₁ δ₂) z, min_le_right δ₁ δ₂]
    have hδ_ltz : δ < z := by
      dsimp only [δ]; linarith [min_le_right (min δ₁ δ₂) z]
    have hΦ_lo_close : |cdf (gaussianReal 0 1) (z - δ) - cdf (gaussianReal 0 1) z| < ε / 2 :=
      hδ₁ (by rw [Real.dist_eq]; simpa [abs_of_pos hδ_pos] using hδ_lt1)
    have hΦ_hi_close : |cdf (gaussianReal 0 1) (-z - δ) - cdf (gaussianReal 0 1) (-z)| < ε / 2 :=
      hδ₂ (by
        rw [Real.dist_eq, show -z - δ - -z = -δ by ring, abs_neg, abs_of_pos hδ_pos]
        exact hδ_lt2)
    have hlo_lim : Tendsto (fun n ↦ (P n).real {ω | -z < T n ω ∧ T n ω ≤ z - δ})
        atTop (𝓝 (cdf (gaussianReal 0 1) (z - δ) - cdf (gaussianReal 0 1) (-z))) := by
      simp_rw [hIoc (-z) (z - δ) (by linarith)]
      exact (hpt (z - δ)).sub (hpt (-z))
    have hhi_lim : Tendsto (fun n ↦ (P n).real {ω | -z - δ < T n ω ∧ T n ω ≤ z})
        atTop (𝓝 (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z - δ))) := by
      simp_rw [hIoc (-z - δ) z (by linarith)]
      exact (hpt z).sub (hpt (-z - δ))
    have hgap_lo : (1 - α) - ε < cdf (gaussianReal 0 1) (z - δ) - cdf (gaussianReal 0 1) (-z) := by
      linarith [(abs_lt.mp hΦ_lo_close).1, hΦz, hΦnegz]
    have hgap_hi : cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z - δ) < (1 - α) + ε := by
      linarith [(abs_lt.mp hΦ_hi_close).1, hΦz, hΦnegz]
    filter_upwards [hlo_lim.eventually (lt_mem_nhds hgap_lo),
      hhi_lim.eventually (gt_mem_nhds hgap_hi)] with n hlo hhi
    have hsub_lo : {ω | -z < T n ω ∧ T n ω ≤ z - δ} ⊆ B n := fun ω ⟨h1, h2⟩ ↦
      ⟨h1.le, by linarith⟩
    have hsub_hi : B n ⊆ {ω | -z - δ < T n ω ∧ T n ω ≤ z} := fun ω ⟨h1, h2⟩ ↦
      ⟨by linarith, h2.le⟩
    have hle1 : (P n).real {ω | -z < T n ω ∧ T n ω ≤ z - δ} ≤ (P n).real (B n) :=
      measureReal_mono hsub_lo
    have hle2 : (P n).real (B n) ≤ (P n).real {ω | -z - δ < T n ω ∧ T n ω ≤ z} :=
      measureReal_mono hsub_hi
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- Step 4: Combine Steps 1--3.
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hEB_diff, hAc_zero.eventually (gt_mem_nhds (half_pos hε)),
    (Metric.tendsto_nhds.mp hB_tendsto) (ε / 2) (half_pos hε)] with n hdiff hAc hB
  rw [Real.dist_eq] at hB ⊢
  calc |(P n).real (E n) - (1 - α)|
      ≤ |(P n).real (E n) - (P n).real (B n)| + |(P n).real (B n) - (1 - α)| :=
        abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hdiff.trans_lt hAc) hB
    _ = ε := add_halves ε

end ConfidenceIntervalCoverage

end Papers.arxiv_2601_17302
