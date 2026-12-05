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

public import Papers.arxiv_2601_17302.Defs

/-!
# Heterogeneous Variance Estimator $\widehat{V}(\tau)$, Oracle Estimator $\widetilde{V}(\tau)$,
and Rank Invariance

Formalizes the groupwise discordant-pair representation of the heterogeneous estimation variance
$V_n(\tau)$, the rank-based variance estimator $\widehat{V}(\tau)$, the oracle estimator
$\widetilde{V}(\tau)$, their factored, symmetric-difference, and binomial-count representations,
unbiasedness $E[\widetilde{V}(\tau)] = V_n(\tau)$, and rank invariance under strictly increasing
transformations of the data from Sections 2 and 4 of Einmahl and He (`arXiv:2601.17302v1`).

## Main declarations

- `Papers.arxiv_2601_17302.heterogeneousQuantileVar_eq_sum_pairs`:
  within-group discordant-pair representation of $V_n(\tau)$ under Assumption 1.
- `Papers.arxiv_2601_17302.groupPairStat`,
  `Papers.arxiv_2601_17302.groupSublevelCount`:
  general discordant-pair functional and within-group sublevel count $M_j(q)$.
- `Papers.arxiv_2601_17302.estimatedQuantileVar`,
  `Papers.arxiv_2601_17302.estimatedQuantileVar_eq_factored`:
  heterogeneous variance estimator $\widehat{V}(\tau)$ and its factored product identity.
- `Papers.arxiv_2601_17302.oracleQuantileVar`,
  `Papers.arxiv_2601_17302.oracleQuantileVar_eq_sum_groupSublevelCount`,
  `Papers.arxiv_2601_17302.oracleQuantileVar_eq_half_sum_abs_sub`,
  `Papers.arxiv_2601_17302.integral_oracleQuantileVar`:
  oracle estimator $\widetilde{V}(\tau)$, its binomial-count and symmetric-difference forms, and
  unbiasedness $E[\widetilde{V}(\tau)] = V_n(\tau)$.
- `Papers.arxiv_2601_17302.estimatedQuantileVar_comp_orderIso`,
  `Papers.arxiv_2601_17302.heterogeneousQuantileVar_comp_orderIso`:
  rank invariance of $\widehat{V}(\tau)$ and $V_n(\tau)$ under strictly increasing transformations.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_17302

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Groupwise Pair Representation of $V_n(\tau)$, Estimator $\widehat{V}(\tau)$,
and Oracle $\widetilde{V}(\tau)$ -/

section GroupPairEstimatorAndOracle

variable {Ω : Type*} {n : ℕ}

/-- Under a partition $\mathcal{I}$ of $\{1, \dots, n\}$, $V_n(\tau)$ decomposes as the sum over
groups $\mathcal{I}_{n,j}$ (Section 2, lines 130--131). -/
theorem heterogeneousQuantileVar_eq_sum_parts [MeasurableSpace Ω] (P : Measure Ω)
    (X : Fin n → Ω → ℝ) (ℐ : Finpartition (Finset.univ : Finset (Fin n))) (τ : ℝ) :
    heterogeneousQuantileVar P X τ =
      (n : ℝ)⁻¹ * ∑ I ∈ ℐ.parts, ∑ i ∈ I,
        marginalCdf P X i (averageQuantile P X τ) *
          (1 - marginalCdf P X i (averageQuantile P X τ)) := by
  have huniv : ℐ.parts.biUnion id = (Finset.univ : Finset (Fin n)) := by
    rw [← Finset.sup_eq_biUnion, ℐ.sup_parts]
  rw [heterogeneousQuantileVar_def]
  congr 1
  conv_lhs => rw [← huniv]
  exact Finset.sum_biUnion ℐ.supIndep.pairwiseDisjoint

/-- Under Assumption 1 and pairwise independence within group
$I \in \mathcal{I}$, for all $i, \ell_1, \ell_2 \in I$ with $\ell_1 \ne \ell_2$,
$F_i(\bar{Q}_n(\tau))\{1 - F_i(\bar{Q}_n(\tau))\} =
P(X_{\ell_1} \le \bar{Q}_n(\tau), X_{\ell_2} > \bar{Q}_n(\tau))$ (Section 2, lines 133--137). -/
theorem marginalCdf_mul_one_sub_eq_prob_pair [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Fin n → Ω → ℝ)
    {ℐ : Finpartition (Finset.univ : Finset (Fin n))}
    (hpair : IsPairedHeterogeneousPartition P X ℐ) (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) {I : Finset (Fin n)} (hI : I ∈ ℐ.parts)
    {i l₁ l₂ : Fin n} (hi : i ∈ I) (hl₁ : l₁ ∈ I) (hl₂ : l₂ ∈ I) (hne : l₁ ≠ l₂) (x : ℝ) :
    marginalCdf P X i x * (1 - marginalCdf P X i x) =
      P.real {ω | X l₁ ω ≤ x ∧ x < X l₂ ω} := by
  have h1 : marginalCdf P X i x = marginalCdf P X l₁ x :=
    congr_fun (hpair.ident_cdf I hI i hi l₁ hl₁) x
  have h2 : marginalCdf P X i x = marginalCdf P X l₂ x :=
    congr_fun (hpair.ident_cdf I hI i hi l₂ hl₂) x
  have hreplace :
      marginalCdf P X i x * (1 - marginalCdf P X i x) =
        marginalCdf P X l₁ x * (1 - marginalCdf P X l₂ x) :=
    congrArg₂ (fun a b ↦ a * (1 - b)) h1 h2
  rw [hreplace, marginalCdf_eq_measureReal P X (hX l₁).aemeasurable x,
    marginalCdf_eq_measureReal P X (hX l₂).aemeasurable x]
  have hset : {ω | X l₁ ω ≤ x ∧ x < X l₂ ω} =
      (X l₁ ⁻¹' Set.Iic x) ∩ (X l₂ ⁻¹' Set.Ioi x) := rfl
  have hind : P (X l₁ ⁻¹' Set.Iic x ∩ X l₂ ⁻¹' Set.Ioi x) =
      P (X l₁ ⁻¹' Set.Iic x) * P (X l₂ ⁻¹' Set.Ioi x) :=
    (hindep.indepFun hne).measure_inter_preimage_eq_mul _ _ measurableSet_Iic measurableSet_Ioi
  have hreal : P.real (X l₁ ⁻¹' Set.Iic x ∩ X l₂ ⁻¹' Set.Ioi x) =
      P.real (X l₁ ⁻¹' Set.Iic x) * P.real (X l₂ ⁻¹' Set.Ioi x) := by
    simp only [measureReal_def, hind, ENNReal.toReal_mul]
  rw [hset, hreal]
  congr 1
  have hcompl : (X l₂ ⁻¹' Set.Ioi x) = (X l₂ ⁻¹' Set.Iic x)ᶜ := by
    ext ω; simp [not_le]
  rw [hcompl, measureReal_compl (hX l₂ measurableSet_Iic), probReal_univ]
  rfl

/-- Groupwise pair-averaging representation of $V_n(\tau)$ (Section 2, lines 140--144):
under Assumption 1 and mutual independence of $X_1, \dots, X_n$,
$$V_n(\tau) = n^{-1}\sum_{I \in \mathcal{I}} \frac{1}{|I| - 1}
\sum_{\ell_1, \ell_2 \in I}
P\bigl(X_{\ell_1} \le \bar{Q}_n(\tau), X_{\ell_2} > \bar{Q}_n(\tau)\bigr).$$ -/
theorem heterogeneousQuantileVar_eq_sum_pairs [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Fin n → Ω → ℝ)
    {ℐ : Finpartition (Finset.univ : Finset (Fin n))}
    (hpair : IsPairedHeterogeneousPartition P X ℐ) (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (τ : ℝ) :
    heterogeneousQuantileVar P X τ =
      (n : ℝ)⁻¹ * ∑ I ∈ ℐ.parts, ((I.card : ℝ) - 1)⁻¹ *
        ∑ l₁ ∈ I, ∑ l₂ ∈ I,
          P.real {ω | X l₁ ω ≤ averageQuantile P X τ ∧ averageQuantile P X τ < X l₂ ω} := by
  rw [heterogeneousQuantileVar_eq_sum_parts P X ℐ τ]
  congr 1
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hm : 2 ≤ I.card := hpair.two_le_card I hI
  have hm1_ne : (I.card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ I.card := by exact_mod_cast hm
    linarith
  have hinner : ∀ l₁ ∈ I,
      ∑ l₂ ∈ I, P.real {ω | X l₁ ω ≤ averageQuantile P X τ ∧ averageQuantile P X τ < X l₂ ω} =
        ((I.card : ℝ) - 1) *
          (marginalCdf P X l₁ (averageQuantile P X τ) *
            (1 - marginalCdf P X l₁ (averageQuantile P X τ))) := fun l₁ hl₁ ↦ by
    classical
    rw [← Finset.add_sum_erase I _ hl₁]
    have hdiag :
        P.real {ω | X l₁ ω ≤ averageQuantile P X τ ∧ averageQuantile P X τ < X l₁ ω} = 0 := by
      have hemp : {ω | X l₁ ω ≤ averageQuantile P X τ ∧ averageQuantile P X τ < X l₁ ω} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hle ↦ not_lt_of_ge hle
      rw [hemp, measureReal_empty]
    rw [hdiag, zero_add]
    have hoff : ∀ l₂ ∈ I.erase l₁,
        P.real {ω | X l₁ ω ≤ averageQuantile P X τ ∧ averageQuantile P X τ < X l₂ ω} =
          marginalCdf P X l₁ (averageQuantile P X τ) *
            (1 - marginalCdf P X l₁ (averageQuantile P X τ)) := fun l₂ hl₂ ↦ by
      exact (marginalCdf_mul_one_sub_eq_prob_pair P X hpair hX hindep hI hl₁ hl₁
        (Finset.mem_of_mem_erase hl₂) (Finset.ne_of_mem_erase hl₂).symm _).symm
    rw [Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem hl₁, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ I.card), Nat.cast_one]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, inv_mul_cancel_left₀ hm1_ne]

/-- General within-group discordant-pair functional at threshold $q \in \mathbb{R}$:
$$n^{-1}\sum_{j=1}^g \frac{1}{m_j - 1}
\sum_{\ell_1, \ell_2 \in \mathcal{I}_{n,j}} \mathbf{1}\{X_{\ell_1} \le q, X_{\ell_2} > q\}.$$ -/
def groupPairStat (ℐ : Finpartition (Finset.univ : Finset (Fin n)))
    (X : Fin n → Ω → ℝ) (q : ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ I ∈ ℐ.parts, ((I.card : ℝ) - 1)⁻¹ *
    ∑ l₁ ∈ I, ∑ l₂ ∈ I,
      (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) *
        (Set.Ioi q).indicator (1 : ℝ → ℝ) (X l₂ ω)

theorem groupPairStat_def (ℐ : Finpartition (Finset.univ : Finset (Fin n)))
    (X : Fin n → Ω → ℝ) (q : ℝ) (ω : Ω) :
    groupPairStat ℐ X q ω =
      (n : ℝ)⁻¹ * ∑ I ∈ ℐ.parts, ((I.card : ℝ) - 1)⁻¹ *
        ∑ l₁ ∈ I, ∑ l₂ ∈ I,
          (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) *
            (Set.Ioi q).indicator (1 : ℝ → ℝ) (X l₂ ω) := by rfl

/-- Count $M_j(q) = \sum_{\ell \in \mathcal{I}_{n,j}} \mathbf{1}\{X_\ell \le q\}$ of observations
in group $I$ at or below threshold $q$ (Section 4, line 396). -/
def groupSublevelCount (I : Finset (Fin n)) (X : Fin n → Ω → ℝ) (q : ℝ) (ω : Ω) : ℝ :=
  ∑ l ∈ I, (Set.Iic q).indicator (1 : ℝ → ℝ) (X l ω)

theorem groupSublevelCount_def (I : Finset (Fin n)) (X : Fin n → Ω → ℝ) (q : ℝ) (ω : Ω) :
    groupSublevelCount I X q ω = ∑ l ∈ I, (Set.Iic q).indicator (1 : ℝ → ℝ) (X l ω) := by rfl

/-- Factored product identity for within-group discordant pairs (Section 2, lines 151--153, and
Section 4, lines 389--393):
$$\sum_{\ell_1, \ell_2 \in I} \mathbf{1}\{X_{\ell_1} \le q, X_{\ell_2} > q\}
= \left(\sum_{\ell \in I} \mathbf{1}\{X_\ell \le q\}\right)
  \left(\sum_{\ell \in I} \mathbf{1}\{X_\ell > q\}\right)
= M_I(q)\bigl(|I| - M_I(q)\bigr).$$ -/
theorem sum_pairs_indicator_eq_groupSublevelCount_mul (I : Finset (Fin n))
    (X : Fin n → Ω → ℝ) (q : ℝ) (ω : Ω) :
    (∑ l₁ ∈ I, ∑ l₂ ∈ I,
      (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) *
        (Set.Ioi q).indicator (1 : ℝ → ℝ) (X l₂ ω)) =
      groupSublevelCount I X q ω * ((I.card : ℝ) - groupSublevelCount I X q ω) := by
  rw [← Finset.sum_mul_sum, groupSublevelCount_def]
  congr 1
  have hcomp : ∀ l ∈ I,
      (Set.Ioi q).indicator (1 : ℝ → ℝ) (X l ω) =
        1 - (Set.Iic q).indicator (1 : ℝ → ℝ) (X l ω) := fun l _ ↦ by
    by_cases h : X l ω ≤ q
    · have hnot : ¬ (q < X l ω) := not_lt_of_ge h
      simp [h, hnot]
    · have hgt : q < X l ω := lt_of_not_ge h
      simp [h, hgt]
  rw [Finset.sum_congr rfl hcomp, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Symmetric absolute-difference representation of within-group discordant pairs
(Section 4, Proof of Lemma 2, lines 307--308):
$$\sum_{\ell_1, \ell_2 \in I} \mathbf{1}\{X_{\ell_1} \le q, X_{\ell_2} > q\}
= \frac{1}{2}\sum_{\ell_1, \ell_2 \in I}
  \bigl|\mathbf{1}\{X_{\ell_1} \le q\} - \mathbf{1}\{X_{\ell_2} \le q\}\bigr|.$$ -/
theorem sum_pairs_indicator_eq_half_sum_abs_sub (I : Finset (Fin n))
    (X : Fin n → Ω → ℝ) (q : ℝ) (ω : Ω) :
    (∑ l₁ ∈ I, ∑ l₂ ∈ I,
      (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) *
        (Set.Ioi q).indicator (1 : ℝ → ℝ) (X l₂ ω)) =
      (2 : ℝ)⁻¹ * ∑ l₁ ∈ I, ∑ l₂ ∈ I,
        |(Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) -
          (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₂ ω)| := by
  have hsymm :
      (∑ l₁ ∈ I, ∑ l₂ ∈ I,
        (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₂ ω) *
          (Set.Ioi q).indicator (1 : ℝ → ℝ) (X l₁ ω)) =
      ∑ l₁ ∈ I, ∑ l₂ ∈ I,
        (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) *
          (Set.Ioi q).indicator (1 : ℝ → ℝ) (X l₂ ω) := Finset.sum_comm
  have hpt : ∀ l₁ l₂ : Fin n,
      (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) *
          (Set.Ioi q).indicator (1 : ℝ → ℝ) (X l₂ ω) +
        (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₂ ω) *
          (Set.Ioi q).indicator (1 : ℝ → ℝ) (X l₁ ω) =
        |(Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) -
          (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₂ ω)| := fun l₁ l₂ ↦ by
    by_cases h1 : X l₁ ω ≤ q <;> by_cases h2 : X l₂ ω ≤ q
    · have h1' : ¬ (q < X l₁ ω) := not_lt_of_ge h1
      have h2' : ¬ (q < X l₂ ω) := not_lt_of_ge h2
      simp [h1, h2, h1', h2']
    · have h1' : ¬ (q < X l₁ ω) := not_lt_of_ge h1
      have h2' : q < X l₂ ω := lt_of_not_ge h2
      simp [h1, h2, h1', h2']
    · have h1' : q < X l₁ ω := lt_of_not_ge h1
      have h2' : ¬ (q < X l₂ ω) := not_lt_of_ge h2
      simp [h1, h2, h1', h2']
    · have h1' : q < X l₁ ω := lt_of_not_ge h1
      have h2' : q < X l₂ ω := lt_of_not_ge h2
      simp [h1, h2, h1', h2']
  have hsum :
      (∑ l₁ ∈ I, ∑ l₂ ∈ I,
        |(Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) -
          (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₂ ω)|) =
      2 * ∑ l₁ ∈ I, ∑ l₂ ∈ I,
        (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) *
          (Set.Ioi q).indicator (1 : ℝ → ℝ) (X l₂ ω) := by
    simp_rw [← hpt, Finset.sum_add_distrib, hsymm, two_mul]
  rw [hsum, inv_mul_cancel_left₀ two_ne_zero]

/-- **Heterogeneous quantile variance estimator $\widehat{V}(\tau)$** (Section 2, lines 147--154):
$$\widehat{V}(\tau) = n^{-1}\sum_{j=1}^g \frac{1}{m_j - 1}
\sum_{\ell_1, \ell_2 \in \mathcal{I}_{n,j}}
\mathbf{1}\bigl\{X_{\ell_1} \le \widehat{Q}(\tau), X_{\ell_2} > \widehat{Q}(\tau)\bigr\}.$$ -/
def estimatedQuantileVar (ℐ : Finpartition (Finset.univ : Finset (Fin n)))
    (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω) : ℝ :=
  groupPairStat ℐ X (sampleEmpiricalQuantile X τ ω) ω

theorem estimatedQuantileVar_def (ℐ : Finpartition (Finset.univ : Finset (Fin n)))
    (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω) :
    estimatedQuantileVar ℐ X τ ω =
      groupPairStat ℐ X (sampleEmpiricalQuantile X τ ω) ω := by rfl

/-- Factored product form of $\widehat{V}(\tau)$ (Section 2, lines 151--153):
$$\widehat{V}(\tau) = n^{-1}\sum_{j=1}^g \frac{1}{m_j - 1}
\left(\sum_{\ell \in \mathcal{I}_{n,j}} \mathbf{1}\{X_\ell \le \widehat{Q}(\tau)\}\right)
\left(\sum_{\ell \in \mathcal{I}_{n,j}} \mathbf{1}\{X_\ell > \widehat{Q}(\tau)\}\right).$$ -/
theorem estimatedQuantileVar_eq_factored (ℐ : Finpartition (Finset.univ : Finset (Fin n)))
    (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω) :
    estimatedQuantileVar ℐ X τ ω =
      (n : ℝ)⁻¹ * ∑ I ∈ ℐ.parts, ((I.card : ℝ) - 1)⁻¹ *
        ((∑ l ∈ I, (Set.Iic (sampleEmpiricalQuantile X τ ω)).indicator (1 : ℝ → ℝ) (X l ω)) *
          (∑ l ∈ I, (Set.Ioi (sampleEmpiricalQuantile X τ ω)).indicator (1 : ℝ → ℝ) (X l ω))) := by
  rw [estimatedQuantileVar_def, groupPairStat_def]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.sum_mul_sum]

theorem estimatedQuantileVar_nonneg
    {ℐ : Finpartition (Finset.univ : Finset (Fin n))}
    (hcard : ∀ I ∈ ℐ.parts, 2 ≤ I.card) (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω) :
    0 ≤ estimatedQuantileVar ℐ X τ ω := by
  rw [estimatedQuantileVar_eq_factored]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun I hI ↦ ?_)
  have hm : (2 : ℝ) ≤ I.card := by exact_mod_cast hcard I hI
  refine mul_nonneg (inv_nonneg.mpr (by linarith)) (mul_nonneg ?_ ?_)
  · refine Finset.sum_nonneg fun l _ ↦ ?_
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  · refine Finset.sum_nonneg fun l _ ↦ ?_
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

theorem measurable_estimatedQuantileVar [MeasurableSpace Ω]
    (ℐ : Finpartition (Finset.univ : Finset (Fin n)))
    (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (τ : ℝ) :
    Measurable (estimatedQuantileVar ℐ X τ) := by
  unfold estimatedQuantileVar groupPairStat
  refine measurable_const.mul (Finset.measurable_sum ℐ.parts fun I _ ↦
    measurable_const.mul (Finset.measurable_sum I fun l₁ _ ↦
      Finset.measurable_sum I fun l₂ _ ↦ ?_))
  have h1 : Measurable fun ω ↦
      (Set.Iic (sampleEmpiricalQuantile X τ ω)).indicator (1 : ℝ → ℝ) (X l₁ ω) := by
    have hpre : (fun ω ↦
        (Set.Iic (sampleEmpiricalQuantile X τ ω)).indicator (1 : ℝ → ℝ) (X l₁ ω)) =
        {ω | X l₁ ω ≤ sampleEmpiricalQuantile X τ ω}.indicator (1 : Ω → ℝ) := by
      ext ω
      by_cases h : X l₁ ω ≤ sampleEmpiricalQuantile X τ ω
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    rw [hpre]
    exact measurable_const.indicator
      (measurableSet_le (hX l₁) (measurable_sampleEmpiricalQuantile X hX τ))
  have h2 : Measurable fun ω ↦
      (Set.Ioi (sampleEmpiricalQuantile X τ ω)).indicator (1 : ℝ → ℝ) (X l₂ ω) := by
    have hpre : (fun ω ↦
        (Set.Ioi (sampleEmpiricalQuantile X τ ω)).indicator (1 : ℝ → ℝ) (X l₂ ω)) =
        {ω | sampleEmpiricalQuantile X τ ω < X l₂ ω}.indicator (1 : Ω → ℝ) := by
      ext ω
      by_cases h : sampleEmpiricalQuantile X τ ω < X l₂ ω
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    rw [hpre]
    exact measurable_const.indicator
      (measurableSet_lt (measurable_sampleEmpiricalQuantile X hX τ) (hX l₂))
  exact h1.mul h2

/-- **Oracle variance estimator $\widetilde{V}(\tau)$** (Section 4, Lemma 2, lines 295--297):
$$\widetilde{V}(\tau) = n^{-1}\sum_{j=1}^g \frac{1}{m_j - 1}
\sum_{\ell_1, \ell_2 \in \mathcal{I}_{n,j}}
\mathbf{1}\bigl[X_{\ell_1} \le \bar{Q}_n(\tau), X_{\ell_2} > \bar{Q}_n(\tau)\bigr].$$ -/
def oracleQuantileVar [MeasurableSpace Ω] (P : Measure Ω)
    (ℐ : Finpartition (Finset.univ : Finset (Fin n)))
    (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω) : ℝ :=
  groupPairStat ℐ X (averageQuantile P X τ) ω

theorem oracleQuantileVar_def [MeasurableSpace Ω] (P : Measure Ω)
    (ℐ : Finpartition (Finset.univ : Finset (Fin n)))
    (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω) :
    oracleQuantileVar P ℐ X τ ω = groupPairStat ℐ X (averageQuantile P X τ) ω := by rfl

/-- Binomial-count product form of $\widetilde{V}(\tau)$ (Section 4, lines 389--393):
$$\widetilde{V}(\tau) = n^{-1}\sum_{j=1}^g \frac{1}{m_j - 1} M_j(m_j - M_j), \qquad
M_j = \sum_{\ell \in \mathcal{I}_{n,j}} \mathbf{1}\bigl[X_\ell \le \bar{Q}_n(\tau)\bigr].$$ -/
theorem oracleQuantileVar_eq_sum_groupSublevelCount [MeasurableSpace Ω] (P : Measure Ω)
    (ℐ : Finpartition (Finset.univ : Finset (Fin n)))
    (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω) :
    oracleQuantileVar P ℐ X τ ω =
      (n : ℝ)⁻¹ * ∑ I ∈ ℐ.parts, ((I.card : ℝ) - 1)⁻¹ *
        (groupSublevelCount I X (averageQuantile P X τ) ω *
          ((I.card : ℝ) - groupSublevelCount I X (averageQuantile P X τ) ω)) := by
  rw [oracleQuantileVar_def, groupPairStat_def]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [sum_pairs_indicator_eq_groupSublevelCount_mul]

/-- Symmetric absolute-difference representation of $\widetilde{V}(\tau)$
(Section 4, Proof of Lemma 2, lines 306--308):
$$\widetilde{V}(\tau) = n^{-1}\sum_{j=1}^g \frac{1}{2(m_j - 1)}
\sum_{\ell_1, \ell_2 \in \mathcal{I}_{n,j}}
\bigl|\mathbf{1}[X_{\ell_1} \le \bar{Q}_n(\tau)] -
  \mathbf{1}[X_{\ell_2} \le \bar{Q}_n(\tau)]\bigr|.$$ -/
theorem oracleQuantileVar_eq_half_sum_abs_sub [MeasurableSpace Ω] (P : Measure Ω)
    (ℐ : Finpartition (Finset.univ : Finset (Fin n)))
    (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω) :
    oracleQuantileVar P ℐ X τ ω =
      (n : ℝ)⁻¹ * ∑ I ∈ ℐ.parts, (2 * ((I.card : ℝ) - 1))⁻¹ *
        ∑ l₁ ∈ I, ∑ l₂ ∈ I,
          |(Set.Iic (averageQuantile P X τ)).indicator (1 : ℝ → ℝ) (X l₁ ω) -
            (Set.Iic (averageQuantile P X τ)).indicator (1 : ℝ → ℝ) (X l₂ ω)| := by
  rw [oracleQuantileVar_def, groupPairStat_def]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [sum_pairs_indicator_eq_half_sum_abs_sub, mul_inv]
  ring

theorem measurable_oracleQuantileVar [MeasurableSpace Ω] (P : Measure Ω)
    (ℐ : Finpartition (Finset.univ : Finset (Fin n)))
    (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (τ : ℝ) :
    Measurable (oracleQuantileVar P ℐ X τ) := by
  unfold oracleQuantileVar groupPairStat
  exact measurable_const.mul (Finset.measurable_sum ℐ.parts fun I _ ↦
    measurable_const.mul (Finset.measurable_sum I fun l₁ _ ↦
      Finset.measurable_sum I fun l₂ _ ↦
        ((measurable_const.indicator measurableSet_Iic).comp (hX l₁)).mul
          ((measurable_const.indicator measurableSet_Ioi).comp (hX l₂))))

/-- Unbiasedness of the oracle variance estimator $\widetilde{V}(\tau)$
(Section 4, Proof of Proposition 1, lines 370--375):
under Assumption 1 and mutual independence of $X_1, \dots, X_n$,
$E[\widetilde{V}(\tau)] = V_n(\tau)$. -/
theorem integral_oracleQuantileVar [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → ℝ) {ℐ : Finpartition (Finset.univ : Finset (Fin n))}
    (hpair : IsPairedHeterogeneousPartition P X ℐ) (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (τ : ℝ) :
    ∫ ω, oracleQuantileVar P ℐ X τ ω ∂P = heterogeneousQuantileVar P X τ := by
  let q : ℝ := averageQuantile P X τ
  have hint_pair : ∀ l₁ l₂ : Fin n,
      Integrable (fun ω ↦
        (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) *
          (Set.Ioi q).indicator (1 : ℝ → ℝ) (X l₂ ω)) P := fun l₁ l₂ ↦ by
    refine Integrable.of_bound
      (((measurable_const.indicator measurableSet_Iic).comp (hX l₁)).mul
        ((measurable_const.indicator measurableSet_Ioi).comp (hX l₂))).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ ?_)
    by_cases h1 : X l₁ ω ≤ q <;> by_cases h2 : q < X l₂ ω <;> simp [h1, h2]
  have heval_pair : ∀ l₁ l₂ : Fin n,
      ∫ ω, (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) *
          (Set.Ioi q).indicator (1 : ℝ → ℝ) (X l₂ ω) ∂P =
        P.real {ω | X l₁ ω ≤ q ∧ q < X l₂ ω} := fun l₁ l₂ ↦ by
    have hpre : (fun ω ↦
        (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) *
          (Set.Ioi q).indicator (1 : ℝ → ℝ) (X l₂ ω)) =
        {ω | X l₁ ω ≤ q ∧ q < X l₂ ω}.indicator (1 : Ω → ℝ) := by
      ext ω
      by_cases h1 : X l₁ ω ≤ q <;> by_cases h2 : q < X l₂ ω <;> simp [h1, h2]
    exact (congrArg (integral P) hpre).trans
      (integral_indicator_one
        ((measurableSet_le (hX l₁) measurable_const).inter
          (measurableSet_lt measurable_const (hX l₂))))
  rw [heterogeneousQuantileVar_eq_sum_pairs P X hpair hX hindep τ]
  change ∫ ω, (n : ℝ)⁻¹ * ∑ I ∈ ℐ.parts, ((I.card : ℝ) - 1)⁻¹ *
      ∑ l₁ ∈ I, ∑ l₂ ∈ I,
        (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) *
          (Set.Ioi q).indicator (1 : ℝ → ℝ) (X l₂ ω) ∂P = _
  rw [integral_const_mul]
  congr 1
  rw [integral_finsetSum ℐ.parts fun I _ ↦
    (integrable_finsetSum I fun l₁ _ ↦
      integrable_finsetSum I fun l₂ _ ↦ hint_pair l₁ l₂).const_mul _]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  rw [integral_finsetSum I fun l₁ _ ↦ integrable_finsetSum I fun l₂ _ ↦ hint_pair l₁ l₂]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [integral_finsetSum I fun l₂ _ ↦ hint_pair l₁ l₂]
  exact Finset.sum_congr rfl fun l₂ _ ↦ heval_pair l₁ l₂

/-- Normalized expectation $E[\widetilde{V}(\tau) / V_n(\tau)] = 1$ when $V_n(\tau) \ne 0$
(Section 4, Proof of Proposition 1, lines 370--375). -/
theorem integral_oracleQuantileVar_div_heterogeneousQuantileVar [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin n → Ω → ℝ)
    {ℐ : Finpartition (Finset.univ : Finset (Fin n))}
    (hpair : IsPairedHeterogeneousPartition P X ℐ) (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) {τ : ℝ} (hV : heterogeneousQuantileVar P X τ ≠ 0) :
    ∫ ω, oracleQuantileVar P ℐ X τ ω / heterogeneousQuantileVar P X τ ∂P = 1 := by
  rw [integral_div, integral_oracleQuantileVar P X hpair hX hindep τ, div_self hV]

end GroupPairEstimatorAndOracle

/-! ### 2. Rank Invariance Under Strictly Increasing Transformations -/

section RankInvariance

variable {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ)

/-- Under any strictly increasing homeomorphism (order isomorphism) $\varphi : \mathbb{R} \simeq_o
\mathbb{R}$, the empirical CDF of the transformed data satisfies
$\widehat{F}_{\varphi \circ X}(\varphi(x)) = \widehat{F}_X(x)$. -/
theorem sampleEmpiricalCdf_comp_orderIso (φ : ℝ ≃o ℝ) (ω : Ω) (x : ℝ) :
    sampleEmpiricalCdf (fun i ω' ↦ φ (X i ω')) ω (φ x) = sampleEmpiricalCdf X ω x := by
  simp only [sampleEmpiricalCdf_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : X i ω ≤ x
  · have hφ : φ (X i ω) ≤ φ x := φ.monotone h
    simp [h, hφ]
  · have hφ : ¬ (φ (X i ω) ≤ φ x) := by rwa [φ.le_iff_le]
    simp [h, hφ]

/-- Under any order isomorphism $\varphi : \mathbb{R} \simeq_o \mathbb{R}$, the empirical quantile
at level $\tau \in (0, 1]$ transforms equivariantly:
$\widehat{Q}_{\varphi \circ X}(\tau) = \varphi(\widehat{Q}_X(\tau))$. -/
theorem sampleEmpiricalQuantile_comp_orderIso (hn : 0 < n) (φ : ℝ ≃o ℝ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (ω : Ω) :
    sampleEmpiricalQuantile (fun i ω' ↦ φ (X i ω')) τ ω =
      φ (sampleEmpiricalQuantile X τ ω) := by
  rw [sampleEmpiricalQuantile_def, sampleEmpiricalQuantile_def,
    ProbabilityTheory.empiricalQuantile_eq_orderStatistic hn hτ0 hτ1,
    ProbabilityTheory.empiricalQuantile_eq_orderStatistic hn hτ0 hτ1]
  exact TauCeti.orderStatistic_comp_of_monotone φ φ.monotone _ (fun i ↦ X i ω)

/-- **Rank invariance of $\widehat{V}(\tau)$** (Section 2, line 155):
the variance estimator $\widehat{V}(\tau)$ is invariant under strictly increasing transformations
$\varphi : \mathbb{R} \simeq_o \mathbb{R}$ of the data. -/
theorem estimatedQuantileVar_comp_orderIso (hn : 0 < n)
    (ℐ : Finpartition (Finset.univ : Finset (Fin n))) (φ : ℝ ≃o ℝ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (ω : Ω) :
    estimatedQuantileVar ℐ (fun i ω' ↦ φ (X i ω')) τ ω =
      estimatedQuantileVar ℐ X τ ω := by
  rw [estimatedQuantileVar_def, estimatedQuantileVar_def,
    sampleEmpiricalQuantile_comp_orderIso X hn φ hτ0 hτ1 ω,
    groupPairStat_def, groupPairStat_def]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
  congr 1
  · by_cases h : X l₁ ω ≤ sampleEmpiricalQuantile X τ ω
    · have hφ : φ (X l₁ ω) ≤ φ (sampleEmpiricalQuantile X τ ω) := φ.monotone h
      rw [Set.indicator_of_mem hφ, Set.indicator_of_mem h]; rfl
    · have hφ : ¬ (φ (X l₁ ω) ≤ φ (sampleEmpiricalQuantile X τ ω)) := by rwa [φ.le_iff_le]
      rw [Set.indicator_of_notMem hφ, Set.indicator_of_notMem h]
  · by_cases h : sampleEmpiricalQuantile X τ ω < X l₂ ω
    · have hφ : φ (sampleEmpiricalQuantile X τ ω) < φ (X l₂ ω) := φ.lt_iff_lt.mpr h
      rw [Set.indicator_of_mem hφ, Set.indicator_of_mem h]; rfl
    · have hφ : ¬ (φ (sampleEmpiricalQuantile X τ ω) < φ (X l₂ ω)) := by rwa [φ.lt_iff_lt]
      rw [Set.indicator_of_notMem hφ, Set.indicator_of_notMem h]

/-- **Rank invariance of $V_n(\tau)$** (Section 2, line 155):
the population variance quantity $V_n(\tau)$ is invariant under strictly increasing transformations
$\varphi : \mathbb{R} \simeq_o \mathbb{R}$ of the data. -/
theorem heterogeneousQuantileVar_comp_orderIso [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hn : 0 < n) (hX : ∀ i, Measurable (X i)) (φ : ℝ ≃o ℝ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    heterogeneousQuantileVar P (fun i ω ↦ φ (X i ω)) τ =
      heterogeneousQuantileVar P X τ := by
  have hφ_meas : Measurable φ := φ.toHomeomorph.continuous.measurable
  have hXφ : ∀ i, AEMeasurable (fun ω ↦ φ (X i ω)) P :=
    fun i ↦ (hφ_meas.comp (hX i)).aemeasurable
  have hXae : ∀ i, AEMeasurable (X i) P := fun i ↦ (hX i).aemeasurable
  have hcdf_i : ∀ (i : Fin n) (x : ℝ),
      marginalCdf P (fun j ω ↦ φ (X j ω)) i (φ x) = marginalCdf P X i x := fun i x ↦ by
    rw [marginalCdf_eq_measureReal P _ (hXφ i), marginalCdf_eq_measureReal P X (hXae i)]
    congr 1; ext ω; exact φ.le_iff_le
  have havg : ∀ x : ℝ,
      averageCdf P (fun j ω ↦ φ (X j ω)) (φ x) = averageCdf P X x := fun x ↦ by
    simp only [averageCdf_def, hcdf_i]
  have hq : averageQuantile P (fun j ω ↦ φ (X j ω)) τ = φ (averageQuantile P X τ) := by
    refine le_antisymm ?_ ?_
    · rw [averageQuantile_le_iff P _ hn hXφ hτ0 hτ1, havg,
        ← averageQuantile_le_iff P X hn hXae hτ0 hτ1]
    · obtain ⟨y, hy⟩ := φ.surjective (averageQuantile P (fun j ω ↦ φ (X j ω)) τ)
      rw [← hy, φ.le_iff_le, averageQuantile_le_iff P X hn hXae hτ0 hτ1, ← havg, hy,
        ← averageQuantile_le_iff P _ hn hXφ hτ0 hτ1]
  simp only [heterogeneousQuantileVar_def, hq, hcdf_i]

end RankInvariance

end Papers.arxiv_2601_17302
